/// QuoteLang builtin definitions for JavaScript runtime
/// All definitions use <@ ... @> quotations compiled via QuoteLang
module Js.Runtime.Builtins

open System
open System.Collections.Generic
open System.Runtime.InteropServices
open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.Patterns
open Microsoft.FSharp.Quotations.DerivedPatterns
open Microsoft.FSharp.Reflection
open Js.IR.Types
open Js.Value.Tagged
module JsTypes = Js.Value.JsTypes
open Js.Object.JsObject
open Js.Runtime.Context
open Js.Runtime.Heap
open Js.Runtime.Promise
open Js.Runtime.Microtask
open Js.QuoteLang.TypedPtr
open Js.QuoteLang.QuoteLang

/// Alias for HighLang to avoid conflicts with Quotations.Expr
module HL = Js.IR.HighLang

/// Use consolidated quotation compiler
module QLang = Js.QuoteLang.Compile

/// Markers module
module QMarkers = Js.QuoteLang.QuoteLang

// ============================================================================
// Helpers (used by live code)
// ============================================================================

/// Helper to extract field name from a lambda expression
let private extractFieldName (expr: Expr) : string * System.Type =
    match expr with
    | Patterns.Lambda(_, Patterns.FieldGet(_, fi)) -> fi.Name, fi.FieldType
    | Patterns.Lambda(_, Patterns.PropertyGet(_, pi, _)) -> pi.Name, pi.PropertyType
    | _ -> failwithf "Expected field access lambda, got: %A" expr

/// Helper to get field offset for a struct type
let private getFieldOffset (structType: System.Type) (fieldName: string) : int64 =
    int64 (Marshal.OffsetOf(structType, fieldName))

/// Helper to get field size as Width
let private getFieldWidth (fieldType: System.Type) : Width =
    if fieldType = typeof<int64> || fieldType = typeof<uint64> || fieldType = typeof<nativeint> then W64
    elif fieldType = typeof<int32> || fieldType = typeof<uint32> then W32
    elif fieldType = typeof<int16> || fieldType = typeof<uint16> then W32  // Use W32 for 16-bit
    elif fieldType = typeof<byte> || fieldType = typeof<sbyte> then W8
    else W64  // Default to 64-bit for pointers etc

// ============================================================================
// Builtin Definition
// ============================================================================

/// A builtin is an IR template with named parameters
type Builtin = {
    Name: string
    Parameters: string list
    Body: HL.Expr  // IR fragment (will be inlined and then CPS-transformed with context)
}

/// Extract parameters from nested lambdas
let rec extractParams (expr: Expr) : string list * Expr =
    match expr with
    | Patterns.Lambda(p, body) ->
        let (more, inner) = extractParams body
        (p.Name :: more, inner)
    | _ -> ([], expr)

/// Define a builtin from a quotation using consolidated compiler
let defineBuiltin (name: string) (quotation: Expr) : Builtin =
    let (parameters, body) = extractParams quotation
    // Use consolidated QuoteLang compiler with TypedPtr support
    let impBody = QLang.compileTypedQuotation body
    { Name = name; Parameters = parameters; Body = impBody }

// ============================================================================
// Compile-time helpers (F# code that runs during compilation, not runtime)
// These are acceptable because they run at compile time to set up IC data
// ============================================================================

/// Write a shape descriptor directly (compile-time only)
/// Used during JS compilation to pre-register shapes for IC initialization
/// ObjectSize uses 32-bit layout: 4 + propCount * 4 (rounded up to 8)
/// Shape ID format: (counter << 8) | HeapTag, so table index is (shapeId >> 8)
let writeShapeDescriptor (shapeTableBase: int64) (shapeId: int64) (props: (int64 * int * int32) list) (flags: int32) =
    let tableIndex = shapeId >>> 8  // Extract counter from packed ID
    let descAddr = nativeint (shapeTableBase + tableIndex * int64 ShapeDescriptorSize)
    let propCount = List.length props

    // Write header
    Marshal.WriteInt32(descAddr, propCount)
    // Object size: 8-byte header + propCount * 4-byte slots, rounded up to 8
    let rawSize = 8 + propCount * 4
    let objSize = (rawSize + 7) &&& ~~~7
    Marshal.WriteInt32(descAddr + 4n, objSize)
    Marshal.WriteInt32(descAddr + 8n, flags)     // Flags (bit 0 = HAS_PROTO)
    Marshal.WriteInt32(descAddr + 12n, 0)        // ValidityCellIdx (none initially)

    // Write property descriptors (hash, slotIndex, nameStr tagged value)
    props |> List.iteri (fun i (nameHash, slotIndex, nameStr) ->
        let propDescAddr = descAddr + 16n + nativeint (i * 16)
        Marshal.WriteInt64(propDescAddr, nameHash)
        Marshal.WriteInt32(propDescAddr + 8n, slotIndex)
        Marshal.WriteInt32(propDescAddr + 12n, nameStr)
    )

/// Write IC data directly (compile-time only)
/// Used during JS compilation to initialize IC slots
/// ByteOffset: 8-byte header + slotIndex * 4 (32-bit slots)
let writeICData (icAddr: int64) (shapeId: int64) (slotIndex: int) =
    let addrPtr = nativeint icAddr
    Marshal.WriteInt64(addrPtr, shapeId)
    Marshal.WriteInt32(addrPtr + 8n, 8 + slotIndex * 4)  // 8-byte header, 32-bit slots

// ============================================================================
// IC Slow Path Builtin
// Defined as QuoteLang quotation, compiled to native code
// ============================================================================

/// Property name hash function (FNV-1a style)
let hashPropertyName (name: string) : int64 =
    let mutable hash = 0xcbf29ce484222325UL  // FNV offset basis
    for c in name do
        hash <- hash ^^^ uint64 c
        hash <- hash * 0x100000001b3UL  // FNV prime
    int64 hash

/// Create the IC slow path builtin using struct/array accessors
/// This scans shape descriptors to find property, updates IC, returns value
/// Parameters: obj, propHash, icDataAddr
/// ctxAddr is baked in as a constant
/// Object layout: [shape:4][slot0:4][slot1:4]... (32-bit compressed slots)
let createICSlowPathBuiltin (ctxAddr: int64) : Builtin =
    // Pre-compute field offsets for use in quotation
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let flagsOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    // ICDataAllocator uses PolyICData layout even for monomorphic IC
    // Entry0.ShapeId is at offset 8, Entry0.ByteOffset is at offset 16, Entry0.ProtoValidity is at offset 20
    let icShapeIdOffset = 8L  // PolyICData.Entry0.ShapeId
    let icByteOffsetOffset = 16L  // PolyICData.Entry0.ByteOffset
    let icProtoValidityOffset = 20L  // PolyICData.Entry0.ProtoValidity
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let validityCellIdxFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let nextValidityCellOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NextValidityCell"))

    let functionProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("FunctionProtoAddr"))

    let quot = <@
        fun (obj: int64) (propHash: int64) (icDataAddr: int64) ->
            // Convert offset to absolute address for heap access
            let ptr = obj + QMarkers.heapBase()

            // Check if this is a function object (tag byte = 3)
            let headerWord = int64 (load32i ptr)
            let tag = headerWord &&& 0xFFL
            if tag = 3L then
                // Function object: look up property on Function.prototype
                let fnProtoRaw = load64i(ctxAddr + functionProtoOffset)
                if fnProtoRaw <> 0L then
                    let heapBase = load64i(ctxAddr + heapBaseOffset)
                    let fnProtoAbs = fnProtoRaw + heapBase
                    let fpShapeId = int64 (load32i(fnProtoAbs + 4L))
                    let shapeTableBase0 = load64i(ctxAddr + shapeTableOffset)
                    let fpTableIdx = fpShapeId >>> 8
                    let fpDescAddr = shapeTableBase0 + fpTableIdx * shapeDescSize
                    let fpPropCount = int64 (load32i(fpDescAddr + propCountOffset))
                    let rec scanFnProto (i: int64) : int64 =
                        if i < fpPropCount then
                            let d = fpDescAddr + shapeHeaderSize + i * propDescSize
                            if load64i(d + descNameHashOffset) = propHash then
                                let si = int64 (load32i(d + descSlotIndexOffset))
                                int64 (load32i(fnProtoAbs + 8L + si * 4L))
                            else scanFnProto (i + 1L)
                        else 3L
                    scanFnProto 0L
                else 3L
            else

            let shapeIdRaw = int64 (load32i(ptr + 4L))  // shapeId at offset 4 (after uniform header)

            // Shape table lookup
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let tableIndex = shapeIdRaw >>> 8
            let shapeDescAddr = shapeTableBase + tableIndex * shapeDescSize

            // Check descriptor 0
            let desc0Addr = shapeDescAddr + shapeHeaderSize
            let desc0Hash = load64i(desc0Addr + descNameHashOffset)
            if desc0Hash = propHash then
                let slot0 = int64 (load32i(desc0Addr + descSlotIndexOffset))
                let byteOff = 8L + slot0 * 4L
                store64i(icDataAddr + icShapeIdOffset) shapeIdRaw |> ignore
                store32i(icDataAddr + icByteOffsetOffset) (int32 byteOff) |> ignore
                store32i(icDataAddr + icProtoValidityOffset) 0 |> ignore
                int64 (load32i(ptr + byteOff))
            else
                // Check descriptor 1
                let desc1Addr = desc0Addr + propDescSize
                let desc1Hash = load64i(desc1Addr + descNameHashOffset)
                if desc1Hash = propHash then
                    let slot1 = int64 (load32i(desc1Addr + descSlotIndexOffset))
                    let byteOff = 8L + slot1 * 4L
                    store64i(icDataAddr + icShapeIdOffset) shapeIdRaw |> ignore
                    store32i(icDataAddr + icByteOffsetOffset) (int32 byteOff) |> ignore
                    store32i(icDataAddr + icProtoValidityOffset) 0 |> ignore
                    int64 (load32i(ptr + byteOff))
                else
                    // Check descriptor 2
                    let desc2Addr = desc1Addr + propDescSize
                    let desc2Hash = load64i(desc2Addr + descNameHashOffset)
                    if desc2Hash = propHash then
                        let slot2 = int64 (load32i(desc2Addr + descSlotIndexOffset))
                        let byteOff = 8L + slot2 * 4L
                        store64i(icDataAddr + icShapeIdOffset) shapeIdRaw |> ignore
                        store32i(icDataAddr + icByteOffsetOffset) (int32 byteOff) |> ignore
                        store32i(icDataAddr + icProtoValidityOffset) 0 |> ignore
                        int64 (load32i(ptr + byteOff))
                    else
                        // Check descriptor 3
                        let desc3Addr = desc2Addr + propDescSize
                        let desc3Hash = load64i(desc3Addr + descNameHashOffset)
                        if desc3Hash = propHash then
                            let slot3 = int64 (load32i(desc3Addr + descSlotIndexOffset))
                            let byteOff = 8L + slot3 * 4L
                            store64i(icDataAddr + icShapeIdOffset) shapeIdRaw |> ignore
                            store32i(icDataAddr + icByteOffsetOffset) (int32 byteOff) |> ignore
                            store32i(icDataAddr + icProtoValidityOffset) 0 |> ignore
                            int64 (load32i(ptr + byteOff))
                        else
                            // Not found on own object — walk prototype chain
                            let flags = int64 (load32i(shapeDescAddr + flagsOffset))
                            if (flags &&& 1L) = 1L then
                                // HAS_PROTO: slot 0 holds __proto__ (compressed value)
                                let protoRaw = int64 (load32i(ptr + 8L))
                                let protoSignBit = protoRaw &&& 0x80000000L
                                let protoVal = if protoSignBit > 0L then protoRaw ||| 0xFFFFFFFF00000000L else protoRaw
                                // Check tag=0 (heap pointer) and non-null
                                if (protoVal &&& 7L) = 0L && protoVal <> 0L then
                                    let heapBase = load64i(ctxAddr + heapBaseOffset)
                                    let protoAbs = protoVal + heapBase
                                    let protoShapeId = int64 (load32i(protoAbs + 4L))
                                    let protoTableIdx = protoShapeId >>> 8
                                    let protoDescAddr = shapeTableBase + protoTableIdx * shapeDescSize
                                    let protoPropCount = int64 (load32i(protoDescAddr + propCountOffset))
                                    // Scan proto's descriptors
                                    let rec scanProto (pi: int64) : int64 =
                                        if pi < protoPropCount then
                                            let pd = protoDescAddr + shapeHeaderSize + pi * propDescSize
                                            let ph = load64i(pd + descNameHashOffset)
                                            if ph = propHash then
                                                let si = int64 (load32i(pd + descSlotIndexOffset))
                                                let byteOff = 8L + si * 4L
                                                let cachedVal = load32i(protoAbs + byteOff)
                                                // Get or allocate validity cell for proto shape
                                                let existIdx = int64 (load32i(protoDescAddr + validityCellIdxFieldOffset))
                                                let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                                                let cellVal = int64 (load32i(vcBase + existIdx))
                                                let cellIdx =
                                                    if cellVal > 0L then existIdx
                                                    else
                                                        let newOff = load64i(ctxAddr + nextValidityCellOffset)
                                                        store64i(ctxAddr + nextValidityCellOffset) (newOff + 4L) |> ignore
                                                        store32i(vcBase + newOff) 1 |> ignore
                                                        store32i(protoDescAddr + validityCellIdxFieldOffset) (int32 newOff) |> ignore
                                                        newOff
                                                // Cache proto lookup: receiver shape + cached value + validity cell
                                                store64i(icDataAddr + icShapeIdOffset) shapeIdRaw |> ignore
                                                store32i(icDataAddr + icByteOffsetOffset) cachedVal |> ignore
                                                store32i(icDataAddr + icProtoValidityOffset) (int32 cellIdx) |> ignore
                                                int64 cachedVal
                                            else scanProto (pi + 1L)
                                        else
                                            // Check proto's proto (depth 2)
                                            let protoFlags = int64 (load32i(protoDescAddr + flagsOffset))
                                            if (protoFlags &&& 1L) = 1L then
                                                let proto2Raw = int64 (load32i(protoAbs + 8L))
                                                let proto2SignBit = proto2Raw &&& 0x80000000L
                                                let proto2Val = if proto2SignBit > 0L then proto2Raw ||| 0xFFFFFFFF00000000L else proto2Raw
                                                if (proto2Val &&& 7L) = 0L && proto2Val <> 0L then
                                                    let proto2Abs = proto2Val + heapBase
                                                    let proto2ShapeId = int64 (load32i(proto2Abs + 4L))
                                                    let proto2TableIdx = proto2ShapeId >>> 8
                                                    let proto2DescAddr = shapeTableBase + proto2TableIdx * shapeDescSize
                                                    let proto2PropCount = int64 (load32i(proto2DescAddr + propCountOffset))
                                                    let rec scanProto2 (pi2: int64) : int64 =
                                                        if pi2 < proto2PropCount then
                                                            let pd2 = proto2DescAddr + shapeHeaderSize + pi2 * propDescSize
                                                            let ph2 = load64i(pd2 + descNameHashOffset)
                                                            if ph2 = propHash then
                                                                let si2 = int64 (load32i(pd2 + descSlotIndexOffset))
                                                                let byteOff2 = 8L + si2 * 4L
                                                                let cachedVal2 = load32i(proto2Abs + byteOff2)
                                                                // Get or allocate validity cell for proto2 shape
                                                                let existIdx2 = int64 (load32i(proto2DescAddr + validityCellIdxFieldOffset))
                                                                let vcBase2 = load64i(ctxAddr + validityCellBaseOffset)
                                                                let cellVal2 = int64 (load32i(vcBase2 + existIdx2))
                                                                let cellIdx2 =
                                                                    if cellVal2 > 0L then existIdx2
                                                                    else
                                                                        let newOff2 = load64i(ctxAddr + nextValidityCellOffset)
                                                                        store64i(ctxAddr + nextValidityCellOffset) (newOff2 + 4L) |> ignore
                                                                        store32i(vcBase2 + newOff2) 1 |> ignore
                                                                        store32i(proto2DescAddr + validityCellIdxFieldOffset) (int32 newOff2) |> ignore
                                                                        newOff2
                                                                store64i(icDataAddr + icShapeIdOffset) shapeIdRaw |> ignore
                                                                store32i(icDataAddr + icByteOffsetOffset) cachedVal2 |> ignore
                                                                store32i(icDataAddr + icProtoValidityOffset) (int32 cellIdx2) |> ignore
                                                                int64 cachedVal2
                                                            else scanProto2 (pi2 + 1L)
                                                        else 3L
                                                    scanProto2 0L
                                                else 3L
                                            else 3L
                                    scanProto 0L
                                else 3L  // proto is null/not a heap ptr
                            else 3L  // no HAS_PROTO flag
    @>
    defineBuiltin "ic_slow_get" quot.Raw

/// Create the polymorphic IC slow path builtin
/// Supports multiple shape entries with FIFO eviction when full
/// Parameters: obj, propHash, icDataAddr
/// ctxAddr is baked in as a constant
let createPolyICSlowPathBuiltin (ctxAddr: int64) : Builtin =
    // Pre-compute field offsets
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let flagsOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let validityCellIdxFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let nextValidityCellOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NextValidityCell"))

    // PolyICData offsets
    let entryCountOffset = int64 (Marshal.OffsetOf<PolyICData>("EntryCount"))
    let stateOffset = int64 (Marshal.OffsetOf<PolyICData>("State"))
    let entry0Offset = int64 (Marshal.OffsetOf<PolyICData>("Entry0"))
    let entrySize = int64 (Marshal.SizeOf<PolyICEntry>())  // 16 bytes

    // PolyICEntry offsets
    let entryShapeIdOffset = int64 (Marshal.OffsetOf<PolyICEntry>("ShapeId"))
    let entryByteOffsetOffset = int64 (Marshal.OffsetOf<PolyICEntry>("ByteOffset"))
    let entryProtoOffsetOffset = int64 (Marshal.OffsetOf<PolyICEntry>("ProtoValidity"))

    let functionProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("FunctionProtoAddr"))

    let quot = <@
        fun (obj: int64) (propHash: int64) (icDataAddr: int64) ->
            // Convert offset to absolute address for heap access
            let ptr = obj + QMarkers.heapBase()

            // Check if this is a function object (tag byte = 3)
            let headerWord = int64 (load32i ptr)
            let tag = headerWord &&& 0xFFL
            if tag = 3L then
                // Function object: look up property on Function.prototype
                let fnProtoRaw = load64i(ctxAddr + functionProtoOffset)
                if fnProtoRaw <> 0L then
                    let heapBase = load64i(ctxAddr + heapBaseOffset)
                    let fnProtoAbs = fnProtoRaw + heapBase
                    let fpShapeId = int64 (load32i(fnProtoAbs + 4L))
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let fpTableIdx = fpShapeId >>> 8
                    let fpDescAddr = shapeTableBase + fpTableIdx * shapeDescSize
                    let fpPropCount = int64 (load32i(fpDescAddr + propCountOffset))
                    let rec scanFnProto (i: int64) : int64 =
                        if i < fpPropCount then
                            let d = fpDescAddr + shapeHeaderSize + i * propDescSize
                            if load64i(d + descNameHashOffset) = propHash then
                                let si = int64 (load32i(d + descSlotIndexOffset))
                                int64 (load32i(fnProtoAbs + 8L + si * 4L))
                            else scanFnProto (i + 1L)
                        else 3L
                    scanFnProto 0L
                else 3L
            else

            let shapeIdRaw = int64 (load32i(ptr + 4L))  // shapeId at offset 4 (after uniform header)

            // Get shape table base from context
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)

            // Shape ID format: (counter << 8) | HeapTag, so table index is (shapeId >> 8)
            let tableIndex = shapeIdRaw >>> 8

            // Calculate shape descriptor address
            let shapeDescAddr = shapeTableBase + tableIndex * shapeDescSize

            // Read property count
            let propCount = int64 (load32i(shapeDescAddr + propCountOffset))

            // Scan descriptors to find property
            let rec scanDescs (i: int64) : int64 =
                if i < propCount then
                    let descAddr = shapeDescAddr + shapeHeaderSize + i * propDescSize
                    let descHash = load64i(descAddr + descNameHashOffset)
                    if descHash = propHash then
                        int64 (load32i(descAddr + descSlotIndexOffset))
                    else scanDescs (i + 1L)
                else -1L
            let foundSlot = scanDescs 0L

            // Helper: add IC entry (own or proto) at given position
            let addEntry (entryAddr: int64) (shape: int64) (byteOff: int32) (validity: int32) =
                store64i(entryAddr + entryShapeIdOffset) shape |> ignore
                store32i(entryAddr + entryByteOffsetOffset) byteOff |> ignore
                store32i(entryAddr + entryProtoOffsetOffset) validity |> ignore

            // Helper: add IC cache entry with eviction handling
            let cacheEntry (shape: int64) (byteOff: int32) (validity: int32) =
                let entryCount = int64 (load32i(icDataAddr + entryCountOffset))
                if entryCount < 4L then
                    addEntry (icDataAddr + entry0Offset + entryCount * entrySize) shape byteOff validity
                    store32i(icDataAddr + entryCountOffset) (int32 (entryCount + 1L)) |> ignore
                    let state = int64 (load32i(icDataAddr + stateOffset))
                    if state < 2L then
                        store32i(icDataAddr + stateOffset) (int32 (state + 1L)) |> ignore
                        ()
                else
                    // FIFO eviction: shift 1,2,3 → 0,1,2, add new at 3
                    let e0 = icDataAddr + entry0Offset
                    let e1 = e0 + entrySize
                    let e2 = e0 + 2L * entrySize
                    let e3 = e0 + 3L * entrySize
                    store64i(e0 + entryShapeIdOffset) (load64i(e1 + entryShapeIdOffset)) |> ignore
                    store32i(e0 + entryByteOffsetOffset) (load32i(e1 + entryByteOffsetOffset)) |> ignore
                    store32i(e0 + entryProtoOffsetOffset) (load32i(e1 + entryProtoOffsetOffset)) |> ignore
                    store64i(e1 + entryShapeIdOffset) (load64i(e2 + entryShapeIdOffset)) |> ignore
                    store32i(e1 + entryByteOffsetOffset) (load32i(e2 + entryByteOffsetOffset)) |> ignore
                    store32i(e1 + entryProtoOffsetOffset) (load32i(e2 + entryProtoOffsetOffset)) |> ignore
                    store64i(e2 + entryShapeIdOffset) (load64i(e3 + entryShapeIdOffset)) |> ignore
                    store32i(e2 + entryByteOffsetOffset) (load32i(e3 + entryByteOffsetOffset)) |> ignore
                    store32i(e2 + entryProtoOffsetOffset) (load32i(e3 + entryProtoOffsetOffset)) |> ignore
                    addEntry e3 shape byteOff validity
                    store32i(icDataAddr + stateOffset) 3 |> ignore
                    ()

            if foundSlot >= 0L then
                let byteOffset = 8L + foundSlot * 4L
                cacheEntry shapeIdRaw (int32 byteOffset) 0  // own property (validity=0)
                int64 (load32i(ptr + byteOffset))
            else
                // Property not found on own object — walk prototype chain
                let flags = int64 (load32i(shapeDescAddr + flagsOffset))
                if (flags &&& 1L) = 1L then
                    let protoRaw = int64 (load32i(ptr + 8L))
                    let protoSignBit = protoRaw &&& 0x80000000L
                    let protoVal = if protoSignBit > 0L then protoRaw ||| 0xFFFFFFFF00000000L else protoRaw
                    if (protoVal &&& 7L) = 0L && protoVal <> 0L then
                        let heapBase = load64i(ctxAddr + heapBaseOffset)
                        let protoAbs = protoVal + heapBase
                        let protoShapeId = int64 (load32i(protoAbs + 4L))
                        let protoTableIdx = protoShapeId >>> 8
                        let protoDescAddr = shapeTableBase + protoTableIdx * shapeDescSize
                        let protoPropCount = int64 (load32i(protoDescAddr + propCountOffset))
                        let rec scanProto (pi: int64) : int64 =
                            if pi < protoPropCount then
                                let pd = protoDescAddr + shapeHeaderSize + pi * propDescSize
                                let ph = load64i(pd + descNameHashOffset)
                                if ph = propHash then
                                    let si = int64 (load32i(pd + descSlotIndexOffset))
                                    let byteOff = 8L + si * 4L
                                    let cachedVal = load32i(protoAbs + byteOff)
                                    // Inline: get or allocate validity cell for proto shape
                                    let existIdx1 = int64 (load32i(protoDescAddr + validityCellIdxFieldOffset))
                                    let vcBase1 = load64i(ctxAddr + validityCellBaseOffset)
                                    let cellVal1 = int64 (load32i(vcBase1 + existIdx1))
                                    let cellIdx =
                                        if cellVal1 > 0L then existIdx1
                                        else
                                            let newOff1 = load64i(ctxAddr + nextValidityCellOffset)
                                            store64i(ctxAddr + nextValidityCellOffset) (newOff1 + 4L) |> ignore
                                            store32i(vcBase1 + newOff1) 1 |> ignore
                                            store32i(protoDescAddr + validityCellIdxFieldOffset) (int32 newOff1) |> ignore
                                            newOff1
                                    cacheEntry shapeIdRaw cachedVal (int32 cellIdx)
                                    int64 cachedVal
                                else scanProto (pi + 1L)
                            else
                                let protoFlags = int64 (load32i(protoDescAddr + flagsOffset))
                                if (protoFlags &&& 1L) = 1L then
                                    let proto2Raw = int64 (load32i(protoAbs + 8L))
                                    let proto2SignBit = proto2Raw &&& 0x80000000L
                                    let proto2Val = if proto2SignBit > 0L then proto2Raw ||| 0xFFFFFFFF00000000L else proto2Raw
                                    if (proto2Val &&& 7L) = 0L && proto2Val <> 0L then
                                        let proto2Abs = proto2Val + heapBase
                                        let proto2ShapeId = int64 (load32i(proto2Abs + 4L))
                                        let proto2TableIdx = proto2ShapeId >>> 8
                                        let proto2DescAddr = shapeTableBase + proto2TableIdx * shapeDescSize
                                        let proto2PropCount = int64 (load32i(proto2DescAddr + propCountOffset))
                                        let rec scanProto2 (pi2: int64) : int64 =
                                            if pi2 < proto2PropCount then
                                                let pd2 = proto2DescAddr + shapeHeaderSize + pi2 * propDescSize
                                                let ph2 = load64i(pd2 + descNameHashOffset)
                                                if ph2 = propHash then
                                                    let si2 = int64 (load32i(pd2 + descSlotIndexOffset))
                                                    let byteOff2 = 8L + si2 * 4L
                                                    let cachedVal2 = load32i(proto2Abs + byteOff2)
                                                    // Inline: get or allocate validity cell for proto2 shape
                                                    let existIdx2 = int64 (load32i(proto2DescAddr + validityCellIdxFieldOffset))
                                                    let vcBase2 = load64i(ctxAddr + validityCellBaseOffset)
                                                    let cellVal2 = int64 (load32i(vcBase2 + existIdx2))
                                                    let cellIdx2 =
                                                        if cellVal2 > 0L then existIdx2
                                                        else
                                                            let newOff2 = load64i(ctxAddr + nextValidityCellOffset)
                                                            store64i(ctxAddr + nextValidityCellOffset) (newOff2 + 4L) |> ignore
                                                            store32i(vcBase2 + newOff2) 1 |> ignore
                                                            store32i(proto2DescAddr + validityCellIdxFieldOffset) (int32 newOff2) |> ignore
                                                            newOff2
                                                    cacheEntry shapeIdRaw cachedVal2 (int32 cellIdx2)
                                                    int64 cachedVal2
                                                else scanProto2 (pi2 + 1L)
                                            else 3L
                                        scanProto2 0L
                                    else 3L
                                else 3L
                        scanProto 0L
                    else 3L
                else 3L
    @>
    defineBuiltin "poly_ic_slow_get" quot.Raw

// ============================================================================
// QuoteLang Builtins for Runtime Context Management
// ============================================================================

/// Allocate a shape in the shape table
/// Parameters: ctxAddr, propCount
/// Returns: shapeId
/// ObjectSize uses 32-bit layout: 4 + propCount * 4 (rounded up to 8)
let createAllocateShapeBuiltin (ctxAddr: int64) : Builtin =
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let objectSizeFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let shapeDescSize = int64 ShapeDescriptorSize

    let quot = <@
        fun (propCount: int64) ->
            // Read current shape count (this becomes the new shape ID)
            let shapeId = load64i(ctxAddr + shapeCountOffset)

            // Increment shape count
            store64i(ctxAddr + shapeCountOffset) (shapeId + 1L) |> ignore

            // Get shape table base
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)

            // Calculate shape descriptor address
            let shapeDescAddr = shapeTableBase + shapeId * shapeDescSize

            // Initialize header: PropCount
            store32i(shapeDescAddr + propCountFieldOffset) (int32 propCount) |> ignore

            // Initialize header: ObjectSize = 8 + propCount * 4 (4-byte header + 4-byte shapeId + 32-bit slots)
            // Round up to 8-byte alignment: (rawSize + 7) & ~7
            let rawSize = 8L + propCount * 4L
            let objSize = (rawSize + 7L) &&& ~~~7L
            store32i(shapeDescAddr + objectSizeFieldOffset) (int32 objSize) |> ignore

            shapeId
    @>
    defineBuiltin "allocate_shape" quot.Raw

/// Add a property descriptor to a shape
/// Parameters: shapeDescAddr, propIndex, nameHash, slotIndex
let createAddPropDescBuiltin () : Builtin =
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let nameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let slotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))

    let quot = <@
        fun (shapeDescAddr: int64) (propIndex: int64) (nameHash: int64) (slotIndex: int64) ->
            // Calculate descriptor address
            let descAddr = shapeDescAddr + shapeHeaderSize + propIndex * propDescSize

            // Write NameHash
            store64i(descAddr + nameHashOffset) nameHash |> ignore

            // Write SlotIndex
            store32i(descAddr + slotIndexOffset) (int32 slotIndex) |> ignore

            0L  // Return unit
    @>
    defineBuiltin "add_prop_desc" quot.Raw

/// Set a property on an object by string name at runtime
/// Hashes the string, creates a new shape with the property, writes value
/// Parameters: obj (heap offset), nameStr (tagged string ptr), value, slotIdx (which slot to use)
/// ctxAddr is baked in as a constant
/// Returns: the value
let createObjSetPropBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let propFlagsBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropFlagsBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let objectSizeFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let validityCellIdxFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let maxPropsPerShape = int64 MaxPropsPerShape
    let heapTagObject = 2L

    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) ->
            // 1. Hash the string property name (FNV-1a)
            let s = Str.open_ (int32 nameStr)
            let strLen = Str.length s
            let rec hashLoop (i: int64) (h: int64) : int64 =
                if i < strLen then
                    let ch = Str.get s i
                    let h' = (h ^^^ ch) * 0x100000001b3L
                    hashLoop (i + 1L) h'
                else h
            let hash = hashLoop 0L (~~~0x340d631b7bdddcdaL)

            // 2. Read current shape
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let absPtr = obj + QMarkers.heapBase()
            let curShapeId = int64 (load32i(absPtr + 4L))
            let curTableIdx = curShapeId >>> 8
            let curDescAddr = shapeTableBase + curTableIdx * shapeDescSize
            let curPropCount = int64 (load32i(curDescAddr + propCountFieldOffset))

            // 3. Check if property already exists (scan descriptors)
            let rec scanExisting (j: int64) : int64 =
                if j < curPropCount then
                    let desc = curDescAddr + shapeHeaderSize + j * propDescSize
                    let h = load64i(desc + descNameHashOffset)
                    if h = hash then
                        // Found: overwrite slot value, invalidate validity cell, return
                        let si = int64 (load32i(desc + descSlotIndexOffset))
                        let slotAddr = absPtr + 8L + si * 4L
                        store32i slotAddr (int32 value) |> ignore
                        // Invalidate validity cell for this shape
                        let cellIdx = int64 (load32i(curDescAddr + validityCellIdxFieldOffset))
                        if cellIdx > 0L then
                            let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                            store32i(vcBase + cellIdx) 0 |> ignore
                            ()
                        value
                    else scanExisting (j + 1L)
                else -1L  // not found sentinel
            let existing = scanExisting 0L
            if existing >= 0L then existing
            else
                // 4. Property not found: create new shape (existing logic)
                let newShapeCounter = load64i(ctxAddr + shapeCountOffset)
                store64i(ctxAddr + shapeCountOffset) (newShapeCounter + 1L) |> ignore
                let newShapeId = (newShapeCounter <<< 8) ||| heapTagObject

                let newDescAddr = shapeTableBase + newShapeCounter * shapeDescSize
                let newPropCount = curPropCount + 1L
                store32i(newDescAddr + propCountFieldOffset) (int32 newPropCount) |> ignore
                let rawSize = 8L + newPropCount * 4L
                let objSize = (rawSize + 7L) &&& ~~~7L
                store32i(newDescAddr + objectSizeFieldOffset) (int32 objSize) |> ignore

                // Copy flags from old shape
                let oldFlags = load32i(curDescAddr + flagsFieldOffset)
                store32i(newDescAddr + flagsFieldOffset) oldFlags |> ignore

                // Invalidate old shape's validity cell
                let oldCellIdx = int64 (load32i(curDescAddr + validityCellIdxFieldOffset))
                if oldCellIdx > 0L then
                    let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                    store32i(vcBase + oldCellIdx) 0 |> ignore
                    ()

                // New shape starts with no validity cell
                store32i(newDescAddr + validityCellIdxFieldOffset) 0 |> ignore

                // Copy existing property descriptors and property flags
                let propFlagsBase = load64i(ctxAddr + propFlagsBaseOffset)
                let rec copyDescs (j: int64) : int64 =
                    if j < curPropCount then
                        let srcDesc = curDescAddr + shapeHeaderSize + j * propDescSize
                        let dstDesc = newDescAddr + shapeHeaderSize + j * propDescSize
                        store64i(dstDesc + descNameHashOffset) (load64i(srcDesc + descNameHashOffset)) |> ignore
                        let srcSi = load32i(srcDesc + descSlotIndexOffset)
                        store32i(dstDesc + descSlotIndexOffset) srcSi |> ignore
                        store32i(dstDesc + descNameStrOffset) (load32i(srcDesc + descNameStrOffset)) |> ignore
                        // Copy property flags from old shape to new shape
                        let srcFlagsAddr = propFlagsBase + curTableIdx * maxPropsPerShape + int64 srcSi
                        let dstFlagsAddr = propFlagsBase + newShapeCounter * maxPropsPerShape + int64 srcSi
                        store8i dstFlagsAddr (load8i srcFlagsAddr) |> ignore
                        copyDescs (j + 1L)
                    else 0L
                copyDescs 0L |> ignore

                // Add new property descriptor
                let newPropDesc = newDescAddr + shapeHeaderSize + curPropCount * propDescSize
                store64i(newPropDesc + descNameHashOffset) hash |> ignore
                store32i(newPropDesc + descSlotIndexOffset) (int32 curPropCount) |> ignore
                store32i(newPropDesc + descNameStrOffset) (int32 nameStr) |> ignore

                // Update object's shape
                store32i(absPtr + 4L) (int32 newShapeId) |> ignore

                // Write value to new slot
                let slotAddr = absPtr + 8L + curPropCount * 4L
                store32i slotAddr (int32 value) |> ignore

                value
    @>
    defineBuiltin "obj_set_prop" quot.Raw

/// Object property get by string name
/// Parameters: obj (heap offset), nameStr (tagged string)
/// Returns: property value (tagged), or undefined if not found
let createObjGetByNameBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))

    let quot = <@
        fun (obj: int64) (nameStr: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let absPtr = obj + QMarkers.heapBase()
                let heapTag = load8i absPtr
                if heapTag = 2L then
                    // Hash the string name (FNV-1a, same as __obj_set_prop)
                    let s = Str.open_ (int32 nameStr)
                    let strLen = Str.length s
                    let rec hashLoop (i: int64) (h: int64) : int64 =
                        if i < strLen then
                            let ch = Str.get s i
                            let h' = (h ^^^ ch) * 0x100000001b3L
                            hashLoop (i + 1L) h'
                        else h
                    let hash = hashLoop 0L (~~~0x340d631b7bdddcdaL)

                    // Search shape descriptor for matching hash
                    let shapeId = int64 (load32i(absPtr + 4L))
                    let tableIndex = shapeId >>> 8
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let descAddr = shapeTableBase + tableIndex * shapeDescSize
                    let propCount = int64 (load32i(descAddr + propCountFieldOffset))

                    let rec search (i: int64) : int64 =
                        if i < propCount then
                            let pd = descAddr + shapeHeaderSize + i * propDescSize
                            let h = load64i(pd + descNameHashOffset)
                            if h = hash then
                                let slotIdx = int64 (load32i(pd + descSlotIndexOffset))
                                int64 (load32i(absPtr + 8L + slotIdx * 4L))
                            else search (i + 1L)
                        else
                            // Not found — walk prototype chain
                            let flags = int64 (load32i(descAddr + flagsFieldOffset))
                            if (flags &&& 1L) = 1L then
                                let protoRaw = int64 (load32i(absPtr + 8L))
                                let protoSignBit = protoRaw &&& 0x80000000L
                                let protoVal = if protoSignBit > 0L then protoRaw ||| 0xFFFFFFFF00000000L else protoRaw
                                if (protoVal &&& 7L) = 0L && protoVal <> 0L then
                                    let heapBase = load64i(ctxAddr + heapBaseOffset)
                                    let protoAbs = protoVal + heapBase
                                    let protoShapeId = int64 (load32i(protoAbs + 4L))
                                    let protoTableIdx = protoShapeId >>> 8
                                    let protoDescAddr = shapeTableBase + protoTableIdx * shapeDescSize
                                    let protoPropCount = int64 (load32i(protoDescAddr + propCountFieldOffset))
                                    let rec searchProto (j: int64) : int64 =
                                        if j < protoPropCount then
                                            let pd2 = protoDescAddr + shapeHeaderSize + j * propDescSize
                                            let h2 = load64i(pd2 + descNameHashOffset)
                                            if h2 = hash then
                                                let si2 = int64 (load32i(pd2 + descSlotIndexOffset))
                                                int64 (load32i(protoAbs + 8L + si2 * 4L))
                                            else searchProto (j + 1L)
                                        else 3L
                                    searchProto 0L
                                else 3L
                            else 3L
                    search 0L
                else 3L  // undefined
            else 3L  // undefined
    @>
    defineBuiltin "obj_get_by_name" quot.Raw

/// Object.keys: return array of own property name strings
/// Parameters: obj (heap offset)
/// Returns: array of strings (heap offset)
let createObjKeysBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let absPtr = obj + QMarkers.heapBase()
                let heapTag = load8i absPtr
                if heapTag = 2L then
                    let shapeId = int64 (load32i(absPtr + 4L))
                    let tableIndex = shapeId >>> 8
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let descAddr = shapeTableBase + tableIndex * shapeDescSize
                    let propCount = int64 (load32i(descAddr + propCountFieldOffset))
                    let arr = Arr.create propCount
                    let rec fill (i: int64) : int64 =
                        if i < propCount then
                            let pd = descAddr + shapeHeaderSize + i * propDescSize
                            let nameStr = load32i(pd + descNameStrOffset)
                            Arr.set arr i nameStr
                            fill (i + 1L)
                        else 0L
                    fill 0L |> ignore
                    int64 (Arr.finish arr)
                else int64 (Arr.finish (Arr.create 0L))
            else int64 (Arr.finish (Arr.create 0L))
    @>
    defineBuiltin "obj_keys" quot.Raw

/// Object.values: return array of own property values
/// Parameters: obj (heap offset)
/// Returns: array of values (heap offset)
let createObjValuesBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let absPtr = obj + QMarkers.heapBase()
                let heapTag = load8i absPtr
                if heapTag = 2L then
                    let shapeId = int64 (load32i(absPtr + 4L))
                    let tableIndex = shapeId >>> 8
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let descAddr = shapeTableBase + tableIndex * shapeDescSize
                    let propCount = int64 (load32i(descAddr + propCountFieldOffset))
                    let arr = Arr.create propCount
                    let rec fill (i: int64) : int64 =
                        if i < propCount then
                            let pd = descAddr + shapeHeaderSize + i * propDescSize
                            let slotIdx = int64 (load32i(pd + descSlotIndexOffset))
                            let value = load32i(absPtr + 8L + slotIdx * 4L)
                            Arr.set arr i value
                            fill (i + 1L)
                        else 0L
                    fill 0L |> ignore
                    int64 (Arr.finish arr)
                else int64 (Arr.finish (Arr.create 0L))
            else int64 (Arr.finish (Arr.create 0L))
    @>
    defineBuiltin "obj_values" quot.Raw

/// Object.entries: return array of [key, value] pairs
/// Parameters: obj (heap offset)
/// Returns: array of 2-element arrays (heap offset)
let createObjEntriesBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let absPtr = obj + QMarkers.heapBase()
                let heapTag = load8i absPtr
                if heapTag = 2L then
                    let shapeId = int64 (load32i(absPtr + 4L))
                    let tableIndex = shapeId >>> 8
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let descAddr = shapeTableBase + tableIndex * shapeDescSize
                    let propCount = int64 (load32i(descAddr + propCountFieldOffset))
                    // Manually allocate outer array and bump allocPtr
                    // so inner pair arrays don't overlap
                    let outerBase = QMarkers.allocPtr()
                    // Write uniform header: tag=4 (Array), count in upper 16 bits
                    store32i outerBase (4 ||| (int32 propCount <<< 16)) |> ignore
                    // Bump past outer array: 4 (header) + propCount * 4 (slots), aligned to 8
                    let outerSize = 4L + propCount * 4L
                    let outerAligned = (outerSize + 7L) &&& ~~~7L
                    QMarkers.allocPtrSet (outerBase + outerAligned) |> ignore
                    // Now create inner [key, value] pairs
                    let rec fill (i: int64) : int64 =
                        if i < propCount then
                            let pd = descAddr + shapeHeaderSize + i * propDescSize
                            let nameStr = load32i(pd + descNameStrOffset)
                            let slotIdx = int64 (load32i(pd + descSlotIndexOffset))
                            let value = load32i(absPtr + 8L + slotIdx * 4L)
                            let pair = Arr.create 2L
                            Arr.set pair 0L nameStr
                            Arr.set pair 1L value
                            let pairVal = Arr.finish pair
                            // Write pair offset into outer array slot
                            store32i (outerBase + 4L + i * 4L) pairVal |> ignore
                            fill (i + 1L)
                        else 0L
                    fill 0L |> ignore
                    int64 (toOffset outerBase)
                else int64 (Arr.finish (Arr.create 0L))
            else int64 (Arr.finish (Arr.create 0L))
    @>
    defineBuiltin "obj_entries" quot.Raw

/// Object.assign: copy properties from source to target
/// Parameters: target (heap offset), source (heap offset)
/// Returns: target (heap offset)
/// Uses callIndirect to call __obj_set_prop for each property
let createObjAssignBuiltin (ctxAddr: int64) (objSetPropAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))

    let quot = <@
        fun (target: int64) (source: int64) ->
            let tag = source &&& 7L
            if tag = 0L && source <> 0L then
                let absPtr = source + QMarkers.heapBase()
                let heapTag = load8i absPtr
                if heapTag = 2L then
                    let shapeId = int64 (load32i(absPtr + 4L))
                    let tableIndex = shapeId >>> 8
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let descAddr = shapeTableBase + tableIndex * shapeDescSize
                    let propCount = int64 (load32i(descAddr + propCountFieldOffset))
                    let rec copyProps (i: int64) : int64 =
                        if i < propCount then
                            let pd = descAddr + shapeHeaderSize + i * propDescSize
                            let nameStr = int64 (load32i(pd + descNameStrOffset))
                            let slotIdx = int64 (load32i(pd + descSlotIndexOffset))
                            let value = int64 (load32i(absPtr + 8L + slotIdx * 4L))
                            callIndirect3 objSetPropAddr target nameStr value |> ignore
                            copyProps (i + 1L)
                        else 0L
                    copyProps 0L |> ignore
                target
            else target
    @>
    defineBuiltin "obj_assign" quot.Raw

/// Set property flags for defineProperty
/// Parameters: obj (heap offset), nameStr (tagged string), flags (Smi-encoded: bit0=writable, bit1=enumerable, bit2=configurable)
/// Returns: 0 (success)
let createObjSetPropFlagsBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propFlagsBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropFlagsBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let maxPropsPerShape = int64 MaxPropsPerShape

    let quot = <@
        fun (obj: int64) (nameStr: int64) (flags: int64) ->
            // Hash the property name (FNV-1a, same as __obj_set_prop)
            let s = Str.open_ (int32 nameStr)
            let strLen = Str.length s
            let rec hashLoop (i: int64) (h: int64) : int64 =
                if i < strLen then
                    let ch = Str.get s i
                    let h' = (h ^^^ ch) * 0x100000001b3L
                    hashLoop (i + 1L) h'
                else h
            let hash = hashLoop 0L (~~~0x340d631b7bdddcdaL)

            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let propFlagsBase = load64i(ctxAddr + propFlagsBaseOffset)
            let absPtr = obj + QMarkers.heapBase()
            let curShapeId = int64 (load32i(absPtr + 4L))
            let curTableIdx = curShapeId >>> 8
            let curDescAddr = shapeTableBase + curTableIdx * shapeDescSize
            let curPropCount = int64 (load32i(curDescAddr + propCountFieldOffset))

            // Find the property by hash
            let rec scanProps (j: int64) : int64 =
                if j < curPropCount then
                    let desc = curDescAddr + shapeHeaderSize + j * propDescSize
                    let h = load64i(desc + descNameHashOffset)
                    if h = hash then
                        // Found: get slot index, set flags
                        let si = int64 (load32i(desc + descSlotIndexOffset))
                        let flagsAddr = propFlagsBase + curTableIdx * maxPropsPerShape + si
                        // Decode Smi flags to raw flags, set bit 7 as "flags set" marker
                        let rawFlags = (flags >>> 3) ||| 0x80L
                        store8i flagsAddr rawFlags |> ignore
                        0L
                    else scanProps (j + 1L)
                else 0L  // property not found, no-op
            scanProps 0L
    @>
    defineBuiltin "obj_set_prop_flags" quot.Raw

/// Get property flags for getOwnPropertyDescriptor
/// Parameters: obj (heap offset), nameStr (tagged string)
/// Returns: Smi-encoded flags (bit0=writable, bit1=enumerable, bit2=configurable)
///          Returns Smi(7) if no explicit flags set (default: all true)
///          Returns Smi(-1) if property not found
let createObjGetPropFlagsBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propFlagsBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropFlagsBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let maxPropsPerShape = int64 MaxPropsPerShape

    let quot = <@
        fun (obj: int64) (nameStr: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let s = Str.open_ (int32 nameStr)
                let strLen = Str.length s
                let rec hashLoop (i: int64) (h: int64) : int64 =
                    if i < strLen then
                        let ch = Str.get s i
                        let h' = (h ^^^ ch) * 0x100000001b3L
                        hashLoop (i + 1L) h'
                    else h
                let hash = hashLoop 0L (~~~0x340d631b7bdddcdaL)

                let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                let propFlagsBase = load64i(ctxAddr + propFlagsBaseOffset)
                let absPtr = obj + QMarkers.heapBase()
                let curShapeId = int64 (load32i(absPtr + 4L))
                let curTableIdx = curShapeId >>> 8
                let curDescAddr = shapeTableBase + curTableIdx * shapeDescSize
                let curPropCount = int64 (load32i(curDescAddr + propCountFieldOffset))

                let rec scanProps (j: int64) : int64 =
                    if j < curPropCount then
                        let desc = curDescAddr + shapeHeaderSize + j * propDescSize
                        let h = load64i(desc + descNameHashOffset)
                        if h = hash then
                            let si = int64 (load32i(desc + descSlotIndexOffset))
                            let flagsAddr = propFlagsBase + curTableIdx * maxPropsPerShape + si
                            let rawFlags = int64 (load8i flagsAddr)
                            if (rawFlags &&& 0x80L) <> 0L then
                                // Explicit flags set: return them as Smi
                                int64 (mkSmi (int32 (rawFlags &&& 0x7L)))
                            else
                                // Default: all true = 7
                                int64 (mkSmi 7)
                        else scanProps (j + 1L)
                    else
                        // Property not found: return Smi(-1)
                        int64 (mkSmi (-1))
                scanProps 0L
            else
                int64 (mkSmi (-1))
    @>
    defineBuiltin "obj_get_prop_flags" quot.Raw

/// Object.keys with enumerable filtering
/// Parameters: obj (heap offset)
/// Returns: array of enumerable property name strings (heap offset)
let createObjKeysEnumBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propFlagsBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropFlagsBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let maxPropsPerShape = int64 MaxPropsPerShape

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let absPtr = obj + QMarkers.heapBase()
                let heapTag = load8i absPtr
                if heapTag = 2L then
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let propFlagsBase = load64i(ctxAddr + propFlagsBaseOffset)
                    let curShapeId = int64 (load32i(absPtr + 4L))
                    let curTableIdx = curShapeId >>> 8
                    let descAddr = shapeTableBase + curTableIdx * shapeDescSize
                    let propCount = int64 (load32i(descAddr + propCountFieldOffset))
                    // First pass: count enumerable properties
                    let rec countEnum (i: int64) (cnt: int64) : int64 =
                        if i < propCount then
                            let pd = descAddr + shapeHeaderSize + i * propDescSize
                            let si = int64 (load32i(pd + descSlotIndexOffset))
                            let flagsAddr = propFlagsBase + curTableIdx * maxPropsPerShape + si
                            let rawFlags = int64 (load8i flagsAddr)
                            let isEnum =
                                if (rawFlags &&& 0x80L) <> 0L then
                                    (rawFlags &&& 0x2L) <> 0L  // bit 1 = enumerable
                                else true  // default: enumerable
                            if isEnum then countEnum (i + 1L) (cnt + 1L)
                            else countEnum (i + 1L) cnt
                        else cnt
                    let enumCount = countEnum 0L 0L
                    let arr = Arr.create enumCount
                    // Second pass: collect enumerable keys
                    let rec fillEnum (i: int64) (arrIdx: int64) : int64 =
                        if i < propCount then
                            let pd = descAddr + shapeHeaderSize + i * propDescSize
                            let si = int64 (load32i(pd + descSlotIndexOffset))
                            let flagsAddr = propFlagsBase + curTableIdx * maxPropsPerShape + si
                            let rawFlags = int64 (load8i flagsAddr)
                            let isEnum =
                                if (rawFlags &&& 0x80L) <> 0L then
                                    (rawFlags &&& 0x2L) <> 0L
                                else true
                            if isEnum then
                                let nameStr = load32i(pd + descNameStrOffset)
                                Arr.set arr arrIdx nameStr
                                fillEnum (i + 1L) (arrIdx + 1L)
                            else fillEnum (i + 1L) arrIdx
                        else 0L
                    fillEnum 0L 0L |> ignore
                    int64 (Arr.finish arr)
                else int64 (Arr.finish (Arr.create 0L))
            else int64 (Arr.finish (Arr.create 0L))
    @>
    defineBuiltin "obj_keys_enum" quot.Raw

/// Allocate IC data slot - monomorphic version
/// Parameters: ctxAddr, shapeId, slotIndex
/// Returns: IC data address
/// ByteOffset uses 32-bit slot layout: 4 + slotIndex * 4
let createAllocateICBuiltin (ctxAddr: int64) : Builtin =
    let icDataBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICDataBase"))
    let icSlotCounterOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICSlotCount"))
    let icDataSize = int64 (Marshal.SizeOf<ICData>())

    let quot = <@
        fun (shapeId: int64) (slotIndex: int64) ->
            // Read current IC slot counter
            let icSlot = load64i(ctxAddr + icSlotCounterOffset)

            // Increment counter
            store64i(ctxAddr + icSlotCounterOffset) (icSlot + 1L) |> ignore

            // Get IC data base
            let icDataBase = load64i(ctxAddr + icDataBaseOffset)

            // Calculate IC data address
            let icAddr = icDataBase + icSlot * icDataSize

            // Initialize: CachedShapeId (64-bit for fast path comparison)
            store64i icAddr shapeId |> ignore

            // Initialize: ByteOffset (at offset 8 after 64-bit shapeId) = object header + slotIndex * slot size
            let byteOffset = Offsets.ObjectSlots + slotIndex * Sizes.ObjectSlot
            store32i(icAddr + 8L) (int32 byteOffset) |> ignore

            icAddr
    @>
    defineBuiltin "allocate_ic" quot.Raw

/// Allocate polymorphic IC data slot
/// Parameters: shapeId, slotIndex
/// Returns: IC data address
/// Initializes with one entry (monomorphic state)
let createAllocatePolyICBuiltin (ctxAddr: int64) : Builtin =
    let icDataBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICDataBase"))
    let icSlotCounterOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICSlotCount"))
    let icDataSize = int64 PolyICDataSize  // 72 bytes

    // PolyICData offsets
    let entryCountOffset = int64 (Marshal.OffsetOf<PolyICData>("EntryCount"))
    let stateOffset = int64 (Marshal.OffsetOf<PolyICData>("State"))
    let entry0Offset = int64 (Marshal.OffsetOf<PolyICData>("Entry0"))
    let entryShapeIdOffset = int64 (Marshal.OffsetOf<PolyICEntry>("ShapeId"))
    let entryByteOffsetOffset = int64 (Marshal.OffsetOf<PolyICEntry>("ByteOffset"))

    let quot = <@
        fun (shapeId: int64) (slotIndex: int64) ->
            // Read current IC slot counter
            let icSlot = load64i(ctxAddr + icSlotCounterOffset)

            // Increment counter
            store64i(ctxAddr + icSlotCounterOffset) (icSlot + 1L) |> ignore

            // Get IC data base
            let icDataBase = load64i(ctxAddr + icDataBaseOffset)

            // Calculate IC data address
            let icAddr = icDataBase + icSlot * icDataSize

            // Initialize header: entryCount = 1, state = 1 (monomorphic)
            store32i(icAddr + entryCountOffset) 1 |> ignore
            store32i(icAddr + stateOffset) 1 |> ignore

            // Initialize first entry
            let entry0Addr = icAddr + entry0Offset
            store64i(entry0Addr + entryShapeIdOffset) shapeId |> ignore
            let byteOffset = Offsets.ObjectSlots + slotIndex * Sizes.ObjectSlot
            store32i(entry0Addr + entryByteOffsetOffset) (int32 byteOffset) |> ignore

            icAddr
    @>
    defineBuiltin "allocate_poly_ic" quot.Raw

// ============================================================================
// Write Barrier for Generational GC (Old → New only)
// ============================================================================

/// Create write barrier builtin
/// Called after writing a pointer to an object slot
/// Only marks card if: object is in OLD gen AND value points to YOUNG gen
/// Parameters: objPtr (untagged pointer), valuePtr (untagged pointer being written)
/// ctxAddr is baked in as a constant
let createWriteBarrierBuiltin (ctxAddr: int64) : Builtin =
    let quot = <@
        fun (objPtr: int64) (valuePtr: int64) ->
            // Load ALL values upfront (CPS transform requires this for if branches)
            let youngFromBase = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.YoungFromBase)
            let youngSize = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.YoungSize)
            let youngEnd = youngFromBase + youngSize
            let oldGenBase = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.OldGenBase)
            let oldGenEnd = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.OldGenEnd)
            let heapBase = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.HeapBase)
            let cardTableBase = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.CardTableBase)
            let cardIndex = (objPtr - heapBase) >>> 9
            let cardAddr = cardTableBase + cardIndex

            // Only mark card if old→new write
            if objPtr >= oldGenBase && objPtr < oldGenEnd then
                if valuePtr >= youngFromBase && valuePtr < youngEnd then
                    store32i cardAddr 1 |> ignore
                    ()

            0L
    @>
    defineBuiltin "write_barrier" quot.Raw

/// Create object set with write barrier
/// Combines slot write with old→new write barrier check
/// Parameters: obj (tagged), slot_idx, value (tagged)
/// Returns: value (for chaining)
let createObjSetWithBarrierBuiltin (ctxAddr: int64) : Builtin =
    let quot = <@
        fun (obj: int64) (slot_idx: int64) (value: int64) ->
            // Untag object and write slot
            let objPtr = obj
            let slotAddr = objPtr + Offsets.ObjectSlots + slot_idx * Sizes.ObjectSlot
            let compressed = value &&& 0xFFFFFFFFL
            store32i slotAddr (int32 compressed) |> ignore

            // Pre-load all values needed for write barrier (CPS scoping requirement)
            let youngFromBase = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.YoungFromBase)
            let youngSize = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.YoungSize)
            let youngEnd = youngFromBase + youngSize
            let oldGenBase = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.OldGenBase)
            let oldGenEnd = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.OldGenEnd)
            let heapBase = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.HeapBase)
            let cardTableBase = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.CardTableBase)
            let cardIndex = (objPtr - heapBase) >>> 9
            let cardAddr = cardTableBase + cardIndex

            // Write barrier: only if value is heap pointer AND old→new
            let isHeapPtr = value &&& 1L
            if isHeapPtr = 1L then
                let valuePtr = value                // Check old→new condition
                if objPtr >= oldGenBase && objPtr < oldGenEnd then
                    if valuePtr >= youngFromBase && valuePtr < youngEnd then
                        store32i cardAddr 1 |> ignore
                        ()

            value
    @>
    defineBuiltin "obj_set_barrier" quot.Raw

/// Write polymorphic IC data directly (compile-time only)
/// Used during JS compilation to initialize IC slots
let writePolyICData (icAddr: int64) (shapeId: int64) (slotIndex: int) =
    let addrPtr = nativeint icAddr
    // EntryCount = 1
    Marshal.WriteInt32(addrPtr, 1)
    // State = 1 (monomorphic)
    Marshal.WriteInt32(addrPtr + 4n, 1)
    // Entry0.ShapeId
    Marshal.WriteInt64(addrPtr + 8n, shapeId)
    // Entry0.ByteOffset = ObjectSlots + slotIndex * ObjectSlot
    Marshal.WriteInt32(addrPtr + 16n, int Offsets.ObjectSlots + slotIndex * int Sizes.ObjectSlot)

// ============================================================================
// Generational Cheney Garbage Collector
// ============================================================================

/// Forwarding pointer marker - stored in shape slot after object is copied
/// Uses a special value that can't be a valid shape ID
let ForwardingMarker = 0x7FFFFFFFL  // Max positive 32-bit value

/// Create the copy-object builtin
/// Copies a single object from young from-space to to-space
/// Parameters: taggedPtr, youngFromBase, youngSize, shapeTableBase, freePtr
/// Returns: (newTaggedPtr, newFreePtr) packed as: newFreePtr << 32 | (newTaggedPtr & 0xFFFFFFFF)
let createCopyObjectBuiltin (shapeDescSize: int64) (objectSizeFieldOffset: int64) : Builtin =
    let quot = <@
        fun (taggedPtr: int64) (youngFromBase: int64) (youngSize: int64)
            (shapeTableBase: int64) (freePtr: int64) ->
            // Check if it's a heap pointer (LSB = 1)
            if (taggedPtr &&& 1L) = 0L then
                // Smi - return unchanged, freePtr unchanged
                (freePtr <<< 32) ||| (taggedPtr &&& 0xFFFFFFFFL)
            else
                let ptr = taggedPtr
                let youngFromEnd = youngFromBase + youngSize

                // Check if in young from-space
                if ptr < youngFromBase || ptr >= youngFromEnd then
                    // Not in from-space - return unchanged
                    (freePtr <<< 32) ||| (taggedPtr &&& 0xFFFFFFFFL)
                else
                    // Read shape header (32-bit)
                    let shapeRaw = int64 (load32i ptr)
                    let shapeSignBit = shapeRaw &&& 0x80000000L
                    let shapeId = if shapeSignBit > 0L then shapeRaw ||| 0xFFFFFFFF00000000L else shapeRaw

                    // Check for forwarding pointer (shape = 0x7FFFFFFF)
                    if shapeId = 0x7FFFFFFFL then
                        // Already copied - forwarding pointer is in slot 0
                        let fwdRaw = int64 (load32i(ptr + Offsets.ObjectSlots))
                        let fwdSignBit = fwdRaw &&& 0x80000000L
                        let fwdPtr = if fwdSignBit > 0L then fwdRaw ||| 0xFFFFFFFF00000000L else fwdRaw
                        // Return tagged forwarding pointer, freePtr unchanged
                        let newTagged = fwdPtr ||| 1L
                        (freePtr <<< 32) ||| (newTagged &&& 0xFFFFFFFFL)
                    else
                        // Get object size from shape descriptor
                        let shapeDescAddr = shapeTableBase + shapeId * shapeDescSize
                        let objSize = int64 (load32i(shapeDescAddr + objectSizeFieldOffset))

                        // Copy object to freePtr (word by word, 4 bytes at a time)
                        let newPtr = freePtr
                        let rec copyWords (offset: int64) : int64 =
                            if offset < objSize then
                                let w = load32i(ptr + offset)
                                store32i(newPtr + offset) w |> ignore
                                copyWords (offset + Sizes.ObjectSlot)
                            else 0L
                        copyWords 0L |> ignore

                        // New free pointer
                        let newFreePtr = freePtr + objSize

                        // Install forwarding pointer in old location
                        store32i ptr (int32 0x7FFFFFFFL) |> ignore
                        store32i(ptr + Offsets.ObjectSlots) (int32 (newPtr &&& 0xFFFFFFFFL)) |> ignore

                        // Return new tagged pointer and new freePtr
                        let newTagged = newPtr ||| 1L
                        (newFreePtr <<< 32) ||| (newTagged &&& 0xFFFFFFFFL)
    @>
    defineBuiltin "copy_object" quot.Raw

/// Create the Cheney GC builtin
/// Implements generational copying collection for young generation
/// Parameters: rootStackBase, rootCount (roots are tagged pointers on stack)
/// ctxAddr is baked in as a constant
let createCheneyGCBuiltin (ctxAddr: int64) : Builtin =
    // Context offsets
    let allocPtrOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AllocPtr"))
    let allocEndOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AllocEnd"))
    let youngFromBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungFromBase"))
    let youngToBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungToBase"))
    let youngSizeOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungSize"))
    let oldGenBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldGenBase"))
    let oldAllocPtrOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldAllocPtr"))
    let oldGenEndOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldGenEnd"))
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let cardTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CardTableBase"))
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))

    // Shape header offsets
    let objectSizeFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeDescSize = int64 ShapeDescriptorSize

    // Forwarding marker constant
    let fwdMarker = 0x7FFFFFFFL

    let quot = <@
        fun (rootStackBase: int64) (rootCount: int64) ->
            // Load current semispace pointers from context
            let youngFromBase = load64i(ctxAddr + youngFromBaseOffset)
            let youngToBase = load64i(ctxAddr + youngToBaseOffset)
            let youngSize = load64i(ctxAddr + youngSizeOffset)
            let youngFromEnd = youngFromBase + youngSize
            let oldGenBase = load64i(ctxAddr + oldGenBaseOffset)
            let oldGenEnd = load64i(ctxAddr + oldGenEndOffset)
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let cardTableBase = load64i(ctxAddr + cardTableBaseOffset)
            let heapBase = load64i(ctxAddr + heapBaseOffset)

            // Initialize scan and free pointers at to-space base
            let mutable scanPtr = youngToBase
            let mutable freePtr = youngToBase

            // Pre-declare ALL loop variables to avoid "not in scope" errors
            let mutable copyOff = 0L
            let mutable copyWord = 0L
            let mutable copyObjSize = 0L
            let mutable copyNewPtr = 0L

            // ================================================================
            // Phase 1: Copy root objects
            // ================================================================
            let mutable rootIdx = 0L
            let mutable rootAddr = 0L
            let mutable taggedPtr = 0L
            let mutable newTagged = 0L
            let mutable ptr = 0L
            let mutable shapeRaw = 0L
            let mutable shapeSignBit = 0L
            let mutable shapeId = 0L
            let mutable fwdRaw = 0L
            let mutable fwdSignBit = 0L
            let mutable fwdPtrVal = 0L
            let mutable shapeDescAddr = 0L
            let mutable objSize = 0L
            let mutable newPtr = 0L

            while rootIdx < rootCount do
                rootAddr <- rootStackBase + rootIdx * 8L
                taggedPtr <- load64i rootAddr
                newTagged <- taggedPtr

                if (taggedPtr &&& 1L) = 1L then
                    ptr <- taggedPtr
                    if ptr >= youngFromBase && ptr < youngFromEnd then
                        shapeRaw <- int64 (load32i ptr)
                        shapeSignBit <- shapeRaw &&& 0x80000000L
                        shapeId <- if shapeSignBit > 0L then shapeRaw ||| 0xFFFFFFFF00000000L else shapeRaw

                        if shapeId = fwdMarker then
                            // Forwarding pointer is stored in slot 0 (after header)
                            fwdRaw <- int64 (load32i(ptr + Sizes.ObjectHeader))
                            fwdSignBit <- fwdRaw &&& 0x80000000L
                            fwdPtrVal <- if fwdSignBit > 0L then fwdRaw ||| 0xFFFFFFFF00000000L else fwdRaw
                            newTagged <- fwdPtrVal ||| 1L
                        else
                            shapeDescAddr <- shapeTableBase + shapeId * shapeDescSize
                            objSize <- int64 (load32i(shapeDescAddr + objectSizeFieldOffset))
                            newPtr <- freePtr
                            copyOff <- 0L
                            while copyOff < objSize do
                                copyWord <- int64 (load32i(ptr + copyOff))
                                store32i(newPtr + copyOff) (int32 copyWord) |> ignore
                                copyOff <- copyOff + Sizes.ObjectSlot  // Copy 4 bytes at a time
                            freePtr <- freePtr + objSize
                            // Install forwarding pointer: marker in header, new address in slot 0
                            store32i ptr (int32 fwdMarker) |> ignore
                            store32i(ptr + Sizes.ObjectHeader) (int32 (newPtr &&& 0xFFFFFFFFL)) |> ignore
                            newTagged <- newPtr ||| 1L

                store64i rootAddr newTagged |> ignore
                rootIdx <- rootIdx + 1L

            // ================================================================
            // Phase 2: Cheney scan - process copied objects
            // ================================================================
            let mutable scanShapeRaw = 0L
            let mutable scanShapeSignBit = 0L
            let mutable scanShapeId = 0L
            let mutable scanShapeDescAddr = 0L
            let mutable scanObjSize = 0L
            let mutable scanPropCount = 0L
            let mutable slotIdx = 0L
            let mutable slotAddr = 0L
            let mutable slotRaw = 0L
            let mutable slotSignBit = 0L
            let mutable slotVal = 0L
            let mutable newSlotVal = 0L
            let mutable slotPtr = 0L
            let mutable slotShapeRaw = 0L
            let mutable slotShapeSignBit = 0L
            let mutable slotShapeId = 0L
            let mutable slotShapeDescAddr = 0L
            let mutable slotObjSize = 0L

            while scanPtr < freePtr do
                scanShapeRaw <- int64 (load32i scanPtr)
                scanShapeSignBit <- scanShapeRaw &&& 0x80000000L
                scanShapeId <- if scanShapeSignBit > 0L then scanShapeRaw ||| 0xFFFFFFFF00000000L else scanShapeRaw
                scanShapeDescAddr <- shapeTableBase + scanShapeId * shapeDescSize
                scanObjSize <- int64 (load32i(scanShapeDescAddr + objectSizeFieldOffset))
                scanPropCount <- int64 (load32i(scanShapeDescAddr + propCountFieldOffset))

                slotIdx <- 0L
                while slotIdx < scanPropCount do
                    // Slot address = object base + header + slot index * slot size
                    slotAddr <- scanPtr + Sizes.ObjectHeader + slotIdx * Sizes.ObjectSlot
                    slotRaw <- int64 (load32i slotAddr)
                    slotSignBit <- slotRaw &&& 0x80000000L
                    slotVal <- if slotSignBit > 0L then slotRaw ||| 0xFFFFFFFF00000000L else slotRaw
                    newSlotVal <- slotVal

                    if (slotVal &&& 1L) = 1L then
                        slotPtr <- slotVal
                        if slotPtr >= youngFromBase && slotPtr < youngFromEnd then
                            slotShapeRaw <- int64 (load32i slotPtr)
                            slotShapeSignBit <- slotShapeRaw &&& 0x80000000L
                            slotShapeId <- if slotShapeSignBit > 0L then slotShapeRaw ||| 0xFFFFFFFF00000000L else slotShapeRaw

                            if slotShapeId = fwdMarker then
                                // Follow forwarding pointer in slot 0
                                fwdRaw <- int64 (load32i(slotPtr + Sizes.ObjectHeader))
                                fwdSignBit <- fwdRaw &&& 0x80000000L
                                fwdPtrVal <- if fwdSignBit > 0L then fwdRaw ||| 0xFFFFFFFF00000000L else fwdRaw
                                newSlotVal <- fwdPtrVal ||| 1L
                            else
                                slotShapeDescAddr <- shapeTableBase + slotShapeId * shapeDescSize
                                slotObjSize <- int64 (load32i(slotShapeDescAddr + objectSizeFieldOffset))
                                newPtr <- freePtr
                                copyOff <- 0L
                                while copyOff < slotObjSize do
                                    copyWord <- int64 (load32i(slotPtr + copyOff))
                                    store32i(newPtr + copyOff) (int32 copyWord) |> ignore
                                    copyOff <- copyOff + Sizes.ObjectSlot
                                freePtr <- freePtr + slotObjSize
                                store32i slotPtr (int32 fwdMarker) |> ignore
                                store32i(slotPtr + Sizes.ObjectHeader) (int32 (newPtr &&& 0xFFFFFFFFL)) |> ignore
                                newSlotVal <- newPtr ||| 1L

                    store32i slotAddr (int32 (newSlotVal &&& 0xFFFFFFFFL)) |> ignore
                    slotIdx <- slotIdx + 1L

                scanPtr <- scanPtr + scanObjSize

            // ================================================================
            // Phase 3: Scan card table for old→young pointers
            // ================================================================
            let oldCardStart = (oldGenBase - heapBase) >>> 9
            let oldCardEnd = (oldGenEnd - heapBase) >>> 9
            let mutable cardIdx = oldCardStart
            let mutable cardAddr = 0L
            let mutable dirty = 0L
            let mutable regionStart = 0L
            let mutable regionEnd = 0L
            let mutable objPtr = 0L
            let mutable objShapeRaw = 0L
            let mutable objShapeSignBit = 0L
            let mutable objShapeId = 0L
            let mutable objShapeDescAddr = 0L
            let mutable cardObjSize = 0L
            let mutable cardPropCount = 0L
            let mutable cardSlotIdx = 0L
            let mutable cardSlotAddr = 0L
            let mutable cardSlotRaw = 0L
            let mutable cardSlotSignBit = 0L
            let mutable cardSlotVal = 0L
            let mutable newCardSlotVal = 0L
            let mutable cardSlotPtr = 0L
            let mutable csShapeRaw = 0L
            let mutable csShapeSignBit = 0L
            let mutable csShapeId = 0L
            let mutable csShapeDescAddr = 0L
            let mutable csObjSize = 0L
            let mutable advance = 0L

            while cardIdx < oldCardEnd do
                cardAddr <- cardTableBase + cardIdx
                dirty <- int64 (load32i cardAddr)

                if dirty > 0L then
                    store32i cardAddr 0 |> ignore  // Clear card
                    regionStart <- heapBase + cardIdx * 512L
                    regionEnd <- regionStart + 512L
                    objPtr <- regionStart

                    while objPtr < regionEnd && objPtr < oldGenEnd do
                        objShapeRaw <- int64 (load32i objPtr)
                        objShapeSignBit <- objShapeRaw &&& 0x80000000L
                        objShapeId <- if objShapeSignBit > 0L then objShapeRaw ||| 0xFFFFFFFF00000000L else objShapeRaw

                        if objShapeId >= 0L && objShapeId < 1024L then
                            objShapeDescAddr <- shapeTableBase + objShapeId * shapeDescSize
                            cardObjSize <- int64 (load32i(objShapeDescAddr + objectSizeFieldOffset))
                            cardPropCount <- int64 (load32i(objShapeDescAddr + propCountFieldOffset))
                            cardSlotIdx <- 0L

                            while cardSlotIdx < cardPropCount do
                                // Slot address = object base + header + slot index * slot size
                                cardSlotAddr <- objPtr + Sizes.ObjectHeader + cardSlotIdx * Sizes.ObjectSlot
                                cardSlotRaw <- int64 (load32i cardSlotAddr)
                                cardSlotSignBit <- cardSlotRaw &&& 0x80000000L
                                cardSlotVal <- if cardSlotSignBit > 0L then cardSlotRaw ||| 0xFFFFFFFF00000000L else cardSlotRaw
                                newCardSlotVal <- cardSlotVal

                                if (cardSlotVal &&& 1L) = 1L then
                                    cardSlotPtr <- cardSlotVal
                                    if cardSlotPtr >= youngFromBase && cardSlotPtr < youngFromEnd then
                                        csShapeRaw <- int64 (load32i cardSlotPtr)
                                        csShapeSignBit <- csShapeRaw &&& 0x80000000L
                                        csShapeId <- if csShapeSignBit > 0L then csShapeRaw ||| 0xFFFFFFFF00000000L else csShapeRaw

                                        if csShapeId = fwdMarker then
                                            // Follow forwarding pointer in slot 0
                                            fwdRaw <- int64 (load32i(cardSlotPtr + Sizes.ObjectHeader))
                                            fwdSignBit <- fwdRaw &&& 0x80000000L
                                            fwdPtrVal <- if fwdSignBit > 0L then fwdRaw ||| 0xFFFFFFFF00000000L else fwdRaw
                                            newCardSlotVal <- fwdPtrVal ||| 1L
                                        else
                                            csShapeDescAddr <- shapeTableBase + csShapeId * shapeDescSize
                                            csObjSize <- int64 (load32i(csShapeDescAddr + objectSizeFieldOffset))
                                            newPtr <- freePtr
                                            copyOff <- 0L
                                            while copyOff < csObjSize do
                                                copyWord <- int64 (load32i(cardSlotPtr + copyOff))
                                                store32i(newPtr + copyOff) (int32 copyWord) |> ignore
                                                copyOff <- copyOff + Sizes.ObjectSlot
                                            freePtr <- freePtr + csObjSize
                                            store32i cardSlotPtr (int32 fwdMarker) |> ignore
                                            store32i(cardSlotPtr + Sizes.ObjectHeader) (int32 (newPtr &&& 0xFFFFFFFFL)) |> ignore
                                            newCardSlotVal <- newPtr ||| 1L

                                store32i cardSlotAddr (int32 (newCardSlotVal &&& 0xFFFFFFFFL)) |> ignore
                                cardSlotIdx <- cardSlotIdx + 1L

                            advance <- if cardObjSize < Sizes.ArrayHeader then Sizes.ArrayHeader else cardObjSize
                            objPtr <- objPtr + advance
                        else
                            // Skip 8 bytes (minimum object alignment) when shape is invalid
                            objPtr <- objPtr + Sizes.ArrayHeader

                cardIdx <- cardIdx + 1L

            // ================================================================
            // Phase 4: Swap semispaces and update context
            // ================================================================
            store64i(ctxAddr + youngFromBaseOffset) youngToBase |> ignore
            store64i(ctxAddr + youngToBaseOffset) youngFromBase |> ignore
            store64i(ctxAddr + allocPtrOffset) freePtr |> ignore
            store64i(ctxAddr + allocEndOffset) (youngToBase + youngSize) |> ignore

            // Return bytes copied
            freePtr - youngToBase
    @>
    defineBuiltin "cheney_gc" quot.Raw

// ============================================================================
// Prototype Chain Support - Direct Property Lookup
// ============================================================================

/// Create direct property lookup builtin
/// Used by getPropertyWithProto for prototype chain walking
/// Does NOT update IC (we're already in slow path)
/// Parameters: obj (tagged), propHash
/// Returns: property value if found, undefined (0) otherwise
/// ctxAddr is baked in as a constant
let createLookupPropertyDirectBuiltin (ctxAddr: int64) : Builtin =
    // Pre-compute field offsets
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())

    let quot = <@
        fun (obj: int64) (propHash: int64) ->
            // Get shape ID from object header (32-bit, sign-extend)
            let ptr = obj
            let shapeIdRaw = int64 (load32i ptr)
            let shapeSignBit = shapeIdRaw &&& 0x80000000L
            let shapeId = if shapeSignBit > 0L then shapeIdRaw ||| 0xFFFFFFFF00000000L else shapeIdRaw

            // Get shape table base from context
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)

            // Calculate shape descriptor address
            let shapeDescAddr = shapeTableBase + shapeId * shapeDescSize

            // Read property count
            let propCount = int64 (load32i(shapeDescAddr + propCountOffset))

            // Scan descriptors to find property
            let rec scanDescs (i: int64) : int64 =
                if i < propCount then
                    let descAddr = shapeDescAddr + shapeHeaderSize + i * propDescSize
                    let descHash = load64i(descAddr + descNameHashOffset)
                    if descHash = propHash then
                        int64 (load32i(descAddr + descSlotIndexOffset))
                    else scanDescs (i + 1L)
                else -1L
            let foundSlot = scanDescs 0L

            if foundSlot >= 0L then
                // Load 32-bit compressed property value and sign-extend
                let byteOffset = 8L + foundSlot * 4L
                let valueAddr = ptr + byteOffset
                let compressed = int64 (load32i valueAddr)
                let signbit = compressed &&& 0x80000000L
                if signbit > 0L then compressed ||| 0xFFFFFFFF00000000L
                else compressed
            else
                // Property not found - return undefined (tag 011 = 3)
                3L
    @>
    defineBuiltin "lookup_property_direct" quot.Raw

/// Create hasOwnProperty lookup builtin
/// Used by hasOwnProperty intrinsic
/// Parameters: obj (tagged), propHash
/// Returns: slot index if found (>= 0), -1 otherwise
/// ctxAddr is baked in as a constant
let createHasOwnPropertyLookupBuiltin (ctxAddr: int64) : Builtin =
    // Pre-compute field offsets
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())

    let quot = <@
        fun (obj: int64) (propHash: int64) ->
            // Get shape ID from object header
            let ptr = obj
            let shapeIdRaw = int64 (load32i ptr)
            let shapeSignBit = shapeIdRaw &&& 0x80000000L
            let shapeId = if shapeSignBit > 0L then shapeIdRaw ||| 0xFFFFFFFF00000000L else shapeIdRaw

            // Get shape table base
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let shapeDescAddr = shapeTableBase + shapeId * shapeDescSize
            let propCount = int64 (load32i(shapeDescAddr + propCountOffset))

            // Scan for property
            let rec scanDescs (i: int64) : int64 =
                if i < propCount then
                    let descAddr = shapeDescAddr + shapeHeaderSize + i * propDescSize
                    let descHash = load64i(descAddr + descNameHashOffset)
                    if descHash = propHash then
                        int64 (load32i(descAddr + descSlotIndexOffset))
                    else scanDescs (i + 1L)
                else -1L
            scanDescs 0L
    @>
    defineBuiltin "has_own_property_lookup" quot.Raw

/// Create allocation with GC trigger builtin
/// Allocates object, triggers GC if needed
/// Parameters: numSlots
/// Returns: tagged pointer to new object
let createAllocWithGCBuiltin (ctxAddr: int64) (gcFunctionAddr: int64) : Builtin =
    let allocPtrOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AllocPtr"))
    let allocEndOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AllocEnd"))

    let quot = <@
        fun (numSlots: int64) ->
            // Calculate object size: 4 (shape) + numSlots * 4, rounded to 8
            let rawSize = 4L + numSlots * 4L
            let objSize = (rawSize + 7L) &&& ~~~7L

            // Read current allocation pointer
            let allocPtr = load64i(ctxAddr + allocPtrOffset)
            let allocEnd = load64i(ctxAddr + allocEndOffset)

            let newAllocPtr = allocPtr + objSize

            // Check if we need GC
            if newAllocPtr > allocEnd then
                // TODO: Call GC via CallAddr, then retry allocation
                // For now: return 0 (null) to signal OOM
                0L
            else
                // Bump allocate
                store64i(ctxAddr + allocPtrOffset) newAllocPtr |> ignore

                // Initialize shape to 0
                store32i allocPtr 0 |> ignore

                // Return tagged pointer
                allocPtr ||| 1L
    @>
    defineBuiltin "alloc_gc" quot.Raw

/// Invalidate the validity cell for an object's current shape
/// Called before writing to a prototype object so IC-cached proto values are invalidated
/// Parameters: obj (compressed pointer)
/// Returns: 0 (dummy)
let createInvalidateValidityCellBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let validityCellIdxFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let shapeDescSize = int64 ShapeDescriptorSize

    let quot = <@
        fun (obj: int64) ->
            let ptr = obj + QMarkers.heapBase()
            let shapeIdRaw = int64 (load32i(ptr + 4L))
            let tableIndex = shapeIdRaw >>> 8
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let descAddr = shapeTableBase + tableIndex * shapeDescSize
            let cellIdx = int64 (load32i(descAddr + validityCellIdxFieldOffset))
            if cellIdx > 0L then
                let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                store32i(vcBase + cellIdx) 0 |> ignore
                0L
            else
                0L
    @>
    defineBuiltin "invalidate_validity_cell" quot.Raw

/// JSON.stringify: split into 4 functions compiled as a batch
/// Marker functions for inter-builtin calling via registerBuiltin pattern
let jsonWrite (buf: int64) (pos: int64) (v: int64) : int64 = failwith "builtin"
let jsonWriteArr (buf: int64) (pos: int64) (arrVal: int64) : int64 = failwith "builtin"
let jsonWriteObj (buf: int64) (pos: int64) (objVal: int64) : int64 = failwith "builtin"

/// Create all 4 JSON builtins (call registerJsonBuiltins to register them)
let createJsonStringifyBuiltin () : Builtin =
    let quot = <@
        fun (value: int64) ->
            let buf = QMarkers.allocPtr()
            let finalPos = jsonWrite buf 0L value
            if finalPos = -1L then
                int64 3  // undefined
            else
                let header = (finalPos <<< 16) ||| 1L
                store32i buf (int32 header) |> ignore
                let totalBytes = 4L + finalPos * 2L
                let aligned = (totalBytes + 7L) &&& ~~~7L
                QMarkers.allocPtrSet (buf + aligned) |> ignore
                int64 (toOffset buf)
    @>
    defineBuiltin "json_stringify" quot.Raw

let createJsonWriteBuiltin () : Builtin =
    let quot = <@
        fun (buf: int64) (pos: int64) (v: int64) ->
            let vi = int32 v
            if vi = 2 then
                store16i (buf + 4L + pos * 2L) 110L |> ignore
                store16i (buf + 4L + (pos+1L) * 2L) 117L |> ignore
                store16i (buf + 4L + (pos+2L) * 2L) 108L |> ignore
                store16i (buf + 4L + (pos+3L) * 2L) 108L |> ignore
                pos + 4L
            elif vi = 3 then -1L
            elif vi = 5 then
                store16i (buf + 4L + pos * 2L) 116L |> ignore
                store16i (buf + 4L + (pos+1L) * 2L) 114L |> ignore
                store16i (buf + 4L + (pos+2L) * 2L) 117L |> ignore
                store16i (buf + 4L + (pos+3L) * 2L) 101L |> ignore
                pos + 4L
            elif vi = 4 then
                store16i (buf + 4L + pos * 2L) 102L |> ignore
                store16i (buf + 4L + (pos+1L) * 2L) 97L |> ignore
                store16i (buf + 4L + (pos+2L) * 2L) 108L |> ignore
                store16i (buf + 4L + (pos+3L) * 2L) 115L |> ignore
                store16i (buf + 4L + (pos+4L) * 2L) 101L |> ignore
                pos + 5L
            elif (vi &&& 7) = 1 then
                // Smi → decimal number
                let num = int64 vi >>> 3
                let isNeg = num < 0L
                let mutable n = if isNeg then -num else num
                let mutable digitCount = 0L
                let mutable tmp = n
                if tmp = 0L then digitCount <- 1L
                else
                    while tmp > 0L do
                        digitCount <- digitCount + 1L
                        tmp <- tmp / 10L
                let startPos = if isNeg then pos + 1L else pos
                let endPos = startPos + digitCount
                let mutable wp = endPos - 1L
                if n = 0L then store16i (buf + 4L + startPos * 2L) 48L |> ignore
                else
                    while n > 0L do
                        store16i (buf + 4L + wp * 2L) (n % 10L + 48L) |> ignore
                        n <- n / 10L
                        wp <- wp - 1L
                if isNeg then store16i (buf + 4L + pos * 2L) 45L |> ignore
                endPos
            elif (vi &&& 7) = 0 && vi <> 0 then
                let absPtr = v + QMarkers.heapBase()
                let heapTag = load8i absPtr
                if heapTag = 1L then
                    // String → quoted with escaping
                    store16i (buf + 4L + pos * 2L) 34L |> ignore
                    let mutable wp = pos + 1L
                    let strLen = (int64 (load32i absPtr)) >>> 16
                    let mutable si = 0L
                    while si < strLen do
                        let ch = load16i (absPtr + 4L + si * 2L)
                        if ch = 34L then
                            store16i (buf + 4L + wp * 2L) 92L |> ignore
                            wp <- wp + 1L
                            store16i (buf + 4L + wp * 2L) 34L |> ignore
                            wp <- wp + 1L
                        elif ch = 92L then
                            store16i (buf + 4L + wp * 2L) 92L |> ignore
                            wp <- wp + 1L
                            store16i (buf + 4L + wp * 2L) 92L |> ignore
                            wp <- wp + 1L
                        elif ch = 10L then
                            store16i (buf + 4L + wp * 2L) 92L |> ignore
                            wp <- wp + 1L
                            store16i (buf + 4L + wp * 2L) 110L |> ignore
                            wp <- wp + 1L
                        else
                            store16i (buf + 4L + wp * 2L) ch |> ignore
                            wp <- wp + 1L
                        si <- si + 1L
                    store16i (buf + 4L + wp * 2L) 34L |> ignore
                    wp + 1L
                elif heapTag = 4L then jsonWriteArr buf pos v
                elif heapTag = 2L then jsonWriteObj buf pos v
                elif heapTag = 0L then
                    store16i (buf + 4L + pos * 2L) 48L |> ignore
                    pos + 1L
                elif heapTag = 3L then -1L
                else
                    store16i (buf + 4L + pos * 2L) 110L |> ignore
                    store16i (buf + 4L + (pos+1L) * 2L) 117L |> ignore
                    store16i (buf + 4L + (pos+2L) * 2L) 108L |> ignore
                    store16i (buf + 4L + (pos+3L) * 2L) 108L |> ignore
                    pos + 4L
            else
                store16i (buf + 4L + pos * 2L) 110L |> ignore
                store16i (buf + 4L + (pos+1L) * 2L) 117L |> ignore
                store16i (buf + 4L + (pos+2L) * 2L) 108L |> ignore
                store16i (buf + 4L + (pos+3L) * 2L) 108L |> ignore
                pos + 4L
    @>
    defineBuiltin "jsonWrite" quot.Raw

let createJsonWriteArrBuiltin () : Builtin =
    let quot = <@
        fun (buf: int64) (pos: int64) (arrVal: int64) ->
            let absPtr = arrVal + QMarkers.heapBase()
            store16i (buf + 4L + pos * 2L) 91L |> ignore  // '['
            let mutable wp = pos + 1L
            let arrLen = (int64 (load32i absPtr)) >>> 16
            let mutable i = 0L
            while i < arrLen do
                if i > 0L then
                    store16i (buf + 4L + wp * 2L) 44L |> ignore
                    wp <- wp + 1L
                let elem = int64 (load32i (absPtr + 4L + i * 4L))
                let newPos = jsonWrite buf wp elem
                if newPos = -1L then
                    store16i (buf + 4L + wp * 2L) 110L |> ignore
                    store16i (buf + 4L + (wp+1L) * 2L) 117L |> ignore
                    store16i (buf + 4L + (wp+2L) * 2L) 108L |> ignore
                    store16i (buf + 4L + (wp+3L) * 2L) 108L |> ignore
                    wp <- wp + 4L
                else
                    wp <- newPos
                i <- i + 1L
            store16i (buf + 4L + wp * 2L) 93L |> ignore  // ']'
            wp + 1L
    @>
    defineBuiltin "jsonWriteArr" quot.Raw

let createJsonWriteObjBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))

    let quot = <@
        fun (buf: int64) (pos: int64) (objVal: int64) ->
            let absPtr = objVal + QMarkers.heapBase()
            store16i (buf + 4L + pos * 2L) 123L |> ignore  // '{'
            let mutable wp = pos + 1L
            let shapeId = int64 (load32i(absPtr + 4L))
            let tableIndex = shapeId >>> 8
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let descAddr = shapeTableBase + tableIndex * shapeDescSize
            let propCount = int64 (load32i(descAddr + propCountFieldOffset))
            let mutable i = 0L
            let mutable first = 1L
            while i < propCount do
                let pd = descAddr + shapeHeaderSize + i * propDescSize
                let slotIdx = int64 (load32i(pd + descSlotIndexOffset))
                let pval = int64 (load32i(absPtr + 8L + slotIdx * 4L))
                let pvi = int32 pval
                let skip =
                    if pvi = 3 then 1L
                    elif (pvi &&& 7) = 0 && pvi <> 0 then
                        if load8i (pval + QMarkers.heapBase()) = 3L then 1L else 0L
                    else 0L
                if skip = 0L then
                    if first = 0L then
                        store16i (buf + 4L + wp * 2L) 44L |> ignore
                        wp <- wp + 1L
                    first <- 0L
                    // Write key as quoted string
                    let nameAbsPtr = int64 (load32i(pd + descNameStrOffset)) + QMarkers.heapBase()
                    store16i (buf + 4L + wp * 2L) 34L |> ignore
                    wp <- wp + 1L
                    let keyLen = (int64 (load32i nameAbsPtr)) >>> 16
                    let mutable ki = 0L
                    while ki < keyLen do
                        store16i (buf + 4L + wp * 2L) (load16i (nameAbsPtr + 4L + ki * 2L)) |> ignore
                        wp <- wp + 1L
                        ki <- ki + 1L
                    store16i (buf + 4L + wp * 2L) 34L |> ignore
                    wp <- wp + 1L
                    store16i (buf + 4L + wp * 2L) 58L |> ignore  // ':'
                    wp <- wp + 1L
                    wp <- jsonWrite buf wp pval
                i <- i + 1L
            store16i (buf + 4L + wp * 2L) 125L |> ignore  // '}'
            wp + 1L
    @>
    defineBuiltin "jsonWriteObj" quot.Raw

/// Register all JSON marker functions (must be called before compilation)
let registerJsonMarkers () =
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ jsonWrite @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ jsonWriteArr @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ jsonWriteObj @>)
