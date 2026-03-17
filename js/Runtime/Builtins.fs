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

/// Write a shape descriptor directly (compile-time only, single block, ≤30 properties)
/// Used during JS compilation to pre-register shapes for IC initialization
/// ObjectSize uses 32-bit layout: 4 + propCount * 4 (rounded up to 8)
/// Shape ID format: (counter << 8) | HeapTag, so table index is (shapeId >> 8)
/// For shapes with >30 properties, use the multi-block path in syncShapeTable.
let writeShapeDescriptor (shapeTableBase: int64) (shapeId: int64) (props: (int64 * int * int32) list) (flags: int32) (slotCount: int) =
    let tableIndex = shapeId >>> 8  // Extract counter from packed ID
    let descAddr = nativeint (shapeTableBase + tableIndex * int64 ShapeDescriptorSize)
    let propCount = List.length props

    // Write header
    Marshal.WriteInt32(descAddr, propCount)
    // Object size: 8-byte header + slotCount * 4-byte slots, rounded up to 8
    let rawSize = 8 + slotCount * 4
    let objSize = (rawSize + 7) &&& ~~~7
    Marshal.WriteInt32(descAddr + 4n, objSize)
    Marshal.WriteInt32(descAddr + 8n, flags)     // Flags (bit 0 = HAS_PROTO)
    Marshal.WriteInt32(descAddr + 12n, 0)        // ValidityCellIdx (none initially)

    // Write property descriptors (hash, slotIndex in low 16 bits, nameStr tagged value)
    props |> List.iteri (fun i (nameHash, slotIndex, nameStr) ->
        let propDescAddr = descAddr + 16n + nativeint (i * 16)
        Marshal.WriteInt64(propDescAddr, nameHash)
        Marshal.WriteInt32(propDescAddr + 8n, slotIndex)  // flags=0 in upper bits (default)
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
    let icDataBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICDataBase"))
    let icSlotCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICSlotCount"))
    let polyICDataSize = int64 PolyICDataSize

    let functionProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("FunctionProtoAddr"))
    let stringProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("StringProtoAddr"))
    let numberProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NumberProtoAddr"))
    let booleanProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("BooleanProtoAddr"))
    let arrayProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ArrayProtoAddr"))
    let regexpProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RegExpProtoAddr"))
    let lengthHash = hashPropertyName "length"
    let protoNameHash = hashPropertyName "__proto__"
    let protoShadowHash = hashPropertyName "__proto_shadow__"
    let protoShadowHash = hashPropertyName "__proto_shadow__"
    let protoShadowHash = hashPropertyName "__proto_shadow__"
    let prototypeHash = hashPropertyName "prototype"
    let objectProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ObjectProtoAddr"))
    let allocPtrOffset1 = 0L  // ContextOffsets.AllocPtr
    let protoBaseShapeId1 = int64 (Js.Object.Shape.registry.ProtoBaseShape.Id)
    let protoCtorShapeId1 = int64 (Js.Object.Shape.registry.ProtoCtorShape.Id)
    let funcProtoCompShapeId1 = int64 (Js.Object.Shape.registry.FuncProtoCompanionShape.Id)
    let companionSlots1 = int64 Js.Object.JsObject.MAX_SLOTS
    let companionObjSize1 = (8L + companionSlots1 * 4L + 7L) &&& ~~~7L

    let maxPB = int64 MaxPropsPerBlock  // max properties per block before link
    let accessorGetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorGetterFn"))
    let accessorThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorThisObj"))
    let proxyTargetOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyTarget"))
    let proxyPropKeyOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyPropKey"))
    let proxyReceiverOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyReceiver"))
    let shapeCountOffset1 = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let objectSizeFieldOffset1 = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let descNameStrOffset1 = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    // Runtime transition-cache entries used to live in the tail of the 4KB shape block.
    // Now that descriptors can legitimately use the full block via overflow links, that
    // cache overlaps real property descriptors on large shapes and corrupts them. Disable
    // the runtime cache; shape sharing still works through the descriptor chain itself.
    let transitionAreaOffsetL1 = int64 (ShapeDescriptorSize - 16)
    let maxTransitionsL1 = 0L
    let maxPropsForTransCacheL1 = -1L

    let quot = <@
        fun (obj: int64) (propHash: int64) (icDataAddr: int64) ->
            // Safety: compressed pointers must have upper 32 bits = 0
            // If not, return undefined rather than crash
            if (obj >>> 32) <> 0L then 3L
            else

            let objTag = obj &&& 7L

            // Phase 1: Determine prototype offset or early result
            // protoOff >= 0 means scan the prototype at that context offset
            // protoOff = -1 means use earlyResult directly
            // protoOff = -2 means fall through to own-property scan below
            let mutable protoOff = -2L
            let mutable earlyResult = 3L

            if objTag <> 0L then
                // Non-heap value: dispatch to prototype by tag
                if objTag = 1L then protoOff <- numberProtoOffset      // Smi → Number
                elif objTag = 4L || objTag = 5L then protoOff <- booleanProtoOffset  // Bool
                else protoOff <- -1L  // null/undefined/symbol → undefined
            else
                // Convert offset to absolute address for heap access
                let mutable ptr = obj + QMarkers.heapBase()
                let mutable headerWord = int64 (load32i ptr)
                let mutable tag = headerWord &&& 0xFFL
                // Follow forwarding pointers (tag=7) for relocated arrays
                while tag = 7L do
                    let fwd = int64 (load32i(ptr + 4L))
                    ptr <- fwd + QMarkers.heapBase()
                    headerWord <- int64 (load32i ptr)
                    tag <- headerWord &&& 0xFFL
                if tag = 4L then
                    // Array: check for .length intrinsic, then Array.prototype
                    if propHash = lengthHash then
                        // Array header is packed: [tag:16|length:16] at offset 0.
                        let arrLen = (int64 (load32i ptr)) >>> 16
                        earlyResult <- (arrLen <<< 3) ||| 1L    // encode as Smi
                        protoOff <- -1L
                    elif propHash = protoNameHash then
                        // __proto__ on array → return ArrayProtoAddr
                        earlyResult <- load64i(ctxAddr + arrayProtoOffset)
                        protoOff <- -1L
                    else
                        // Array expando companion lookup: companion object pointer at +4
                        let companionRaw = int64 (load32i(ptr + 4L))
                        let mutable found = 0L
                        if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                            let compAbs = companionRaw + QMarkers.heapBase()
                            let shapeId = int64 (load32i(compAbs + 4L))
                            let tableIdx = shapeId >>> 8
                            let shapeTableBase2 = load64i(ctxAddr + shapeTableOffset)
                            let descAddr = shapeTableBase2 + tableIdx * shapeDescSize
                            let propCount = int64 (load32i(descAddr + propCountOffset))
                            let mutable blk = descAddr
                            let mutable bj = 0L
                            let mutable ci = 0L
                            while ci < propCount && found = 0L do
                                if bj >= maxPB then
                                    blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                    bj <- 0L
                                let d = blk + shapeHeaderSize + bj * propDescSize
                                if load64i(d + descNameHashOffset) = propHash then
                                    let si = (int64 (load32i(d + descSlotIndexOffset))) &&& 0xFFFFL
                                    let v = int64 (load32i(compAbs + 8L + si * 4L))
                                    earlyResult <- if v = 7L then 3L else v
                                    found <- 1L
                                else
                                    bj <- bj + 1L
                                    ci <- ci + 1L
                        if found = 1L then protoOff <- -1L else protoOff <- arrayProtoOffset
                elif tag = 3L then
                    // Function: check companion first, then Function.prototype
                    let companionRaw = int64 (load32i(ptr + 8L))
                    let mutable hasExistingComp = 0L
                    let companionResult =
                        if propHash = lengthHash && (companionRaw &&& 7L) = 1L then
                            companionRaw
                        elif (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                            hasExistingComp <- 1L
                            let heapBase0 = load64i(ctxAddr + heapBaseOffset)
                            let compAbs = companionRaw + heapBase0
                            let compShapeId = int64 (load32i(compAbs + 4L))
                            let stBase0 = load64i(ctxAddr + shapeTableOffset)
                            let compTableIdx = compShapeId >>> 8
                            let compDescAddr = stBase0 + compTableIdx * shapeDescSize
                            let compPropCount = int64 (load32i(compDescAddr + propCountOffset))
                            let rec scanComp (blk: int64) (j: int64) (i: int64) : int64 =
                                if i < compPropCount then
                                    if j >= maxPB then
                                        let nextBlk = load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                        scanComp nextBlk 0L i
                                    else
                                        let d = blk + shapeHeaderSize + j * propDescSize
                                        if load64i(d + descNameHashOffset) = propHash then
                                            let si = (int64 (load32i(d + descSlotIndexOffset))) &&& 0xFFFFL
                                            int64 (load32i(compAbs + 8L + si * 4L))
                                        else scanComp blk (j + 1L) (i + 1L)
                                else -1L
                            scanComp compDescAddr 0L 0L
                        else -1L
                    if companionResult >= 0L then
                        earlyResult <- companionResult
                        protoOff <- -1L
                    elif propHash = prototypeHash then
                        // Auto-create function.prototype lazily
                        // 1. Allocate prototype object (with __proto__ and constructor)
                        let protoAllocPtr = load64i(ctxAddr + allocPtrOffset1)
                        store32i protoAllocPtr (int32 (2L ||| (0x42L <<< 8) ||| (126L <<< 16))) |> ignore
                        store32i (protoAllocPtr + 4L) (int32 protoCtorShapeId1) |> ignore
                        let mutable pzi = 8L
                        while pzi < 512L do
                            store64i (protoAllocPtr + pzi) 0L |> ignore
                            pzi <- pzi + 8L
                        let objProtoVal = load64i(ctxAddr + objectProtoOffset)
                        if objProtoVal <> 0L then
                            store32i (protoAllocPtr + 8L) (int32 objProtoVal) |> ignore
                        else
                            store32i (protoAllocPtr + 8L) 2 |> ignore
                        // Set constructor = this function (slot 1, offset 12)
                        store32i (protoAllocPtr + 12L) (int32 obj) |> ignore
                        let hb1 = load64i(ctxAddr + heapBaseOffset)
                        let protoObjOff1 = protoAllocPtr - hb1
                        if hasExistingComp = 0L then
                            // No companion — allocate new companion with {prototype} shape
                            let afterProto = protoAllocPtr + 512L
                            store32i afterProto (int32 (2L ||| (0x42L <<< 8) ||| (companionSlots1 <<< 16))) |> ignore
                            store32i (afterProto + 4L) (int32 funcProtoCompShapeId1) |> ignore
                            let mutable czi2 = 8L
                            while czi2 < companionObjSize1 do
                                store64i (afterProto + czi2) 0L |> ignore
                                czi2 <- czi2 + 8L
                            store32i (afterProto + 8L) (int32 protoObjOff1) |> ignore
                            let compOff1 = afterProto - hb1
                            store32i (ptr + 8L) (int32 compOff1) |> ignore
                            store64i(ctxAddr + allocPtrOffset1) (afterProto + companionObjSize1) |> ignore
                        else
                            // Companion exists — add prototype via shape transition
                            store64i(ctxAddr + allocPtrOffset1) (protoAllocPtr + 512L) |> ignore
                            let compAbs2 = companionRaw + hb1
                            let compShapeId2 = int64 (load32i(compAbs2 + 4L))
                            let stBase2 = load64i(ctxAddr + shapeTableOffset)
                            let compTableIdx2 = compShapeId2 >>> 8
                            let compDescAddr2 = stBase2 + compTableIdx2 * shapeDescSize
                            let compPropCount2 = int64 (load32i(compDescAddr2 + propCountOffset))
                            let compFlags2 = int64 (load32i(compDescAddr2 + flagsOffset))
                            let hasProtoSlot2 = compFlags2 &&& 1L
                            let newSlotIdx2 = compPropCount2 + hasProtoSlot2
                            let transArea = compDescAddr2 + transitionAreaOffsetL1
                            let transCount = int64 (load32i transArea)
                            let mutable cachedIdx = -1L
                            if compPropCount2 <= maxPropsForTransCacheL1 then
                                let mutable ti = 0L
                                while ti < transCount && ti < maxTransitionsL1 && cachedIdx < 0L do
                                    if load64i(transArea + 8L + ti * 16L) = prototypeHash then
                                        cachedIdx <- load64i(transArea + 8L + ti * 16L + 8L)
                                    ti <- ti + 1L
                            if cachedIdx >= 0L then
                                let childShapeId = (cachedIdx <<< 8) ||| 2L
                                store32i(compAbs2 + 4L) (int32 childShapeId) |> ignore
                                store32i(compAbs2 + 8L + newSlotIdx2 * 4L) (int32 protoObjOff1) |> ignore
                            else
                                let newShapeCounter = load64i(ctxAddr + shapeCountOffset1)
                                store64i(ctxAddr + shapeCountOffset1) (newShapeCounter + 1L) |> ignore
                                let newShapeId = (newShapeCounter <<< 8) ||| 2L
                                let newDescAddr = stBase2 + newShapeCounter * shapeDescSize
                                let newPropCount = compPropCount2 + 1L
                                store32i(newDescAddr + propCountOffset) (int32 newPropCount) |> ignore
                                let rawSize = 8L + (newPropCount + hasProtoSlot2) * 4L
                                store32i(newDescAddr + objectSizeFieldOffset1) (int32 ((rawSize + 7L) &&& ~~~7L)) |> ignore
                                store32i(newDescAddr + flagsOffset) (int32 compFlags2) |> ignore
                                store32i(newDescAddr + validityCellIdxFieldOffset) 0 |> ignore
                                let mutable cpI = 0L
                                while cpI < compPropCount2 do
                                    let srcD = compDescAddr2 + shapeHeaderSize + cpI * propDescSize
                                    let dstD = newDescAddr + shapeHeaderSize + cpI * propDescSize
                                    store64i(dstD + descNameHashOffset) (load64i(srcD + descNameHashOffset)) |> ignore
                                    store32i(dstD + descSlotIndexOffset) (load32i(srcD + descSlotIndexOffset)) |> ignore
                                    store32i(dstD + descNameStrOffset1) (load32i(srcD + descNameStrOffset1)) |> ignore
                                    cpI <- cpI + 1L
                                let newPropDesc = newDescAddr + shapeHeaderSize + compPropCount2 * propDescSize
                                store64i(newPropDesc + descNameHashOffset) prototypeHash |> ignore
                                store32i(newPropDesc + descSlotIndexOffset) (int32 newSlotIdx2) |> ignore
                                store32i(newPropDesc + descNameStrOffset1) 0 |> ignore
                                store32i(compAbs2 + 4L) (int32 newShapeId) |> ignore
                                store32i(compAbs2 + 8L + newSlotIdx2 * 4L) (int32 protoObjOff1) |> ignore
                                if transCount < maxTransitionsL1 && compPropCount2 <= maxPropsForTransCacheL1 then
                                    store64i(transArea + 8L + transCount * 16L) prototypeHash |> ignore
                                    store64i(transArea + 8L + transCount * 16L + 8L) newShapeCounter |> ignore
                                    store32i transArea (int32 (transCount + 1L)) |> ignore
                        earlyResult <- protoObjOff1
                        protoOff <- -1L
                    else
                        protoOff <- functionProtoOffset
                elif tag = 1L then
                    // String: check for .length intrinsic, then String.prototype
                    if propHash = lengthHash then
                        let strLen = headerWord >>> 16
                        earlyResult <- (strLen <<< 3) ||| 1L
                        protoOff <- -1L
                    else
                        protoOff <- stringProtoOffset
                elif tag = 0L then
                    protoOff <- numberProtoOffset  // HeapNumber
                elif tag = 6L then
                    if propHash = protoNameHash then
                        // __proto__ on RegExp → return RegExpProto directly
                        earlyResult <- load64i(ctxAddr + regexpProtoOffset)
                        protoOff <- -1L
                    else
                        protoOff <- regexpProtoOffset  // RegExp

            // Phase 2: Scan prototype chain if needed (walks full chain)
            let icDataBase = load64i(ctxAddr + icDataBaseOffset)
            let icSlotCount = load64i(ctxAddr + icSlotCountOffset)
            let icDataEnd = icDataBase + icSlotCount * polyICDataSize
            let icAddrOk = if icDataAddr >= icDataBase && (icDataAddr + 24L) <= icDataEnd then 1L else 0L

            if protoOff >= 0L then
                let protoRaw = load64i(ctxAddr + protoOff)
                if protoRaw <> 0L then
                    let heapBaseP = load64i(ctxAddr + heapBaseOffset)
                    let stBaseP = load64i(ctxAddr + shapeTableOffset)
                    // Walk prototype chain iteratively
                    let mutable chainResult = 3L
                    let mutable curProtoAbs = protoRaw + heapBaseP
                    let mutable chainWalking = 1L
                    while chainWalking > 0L do
                        // Follow forwarding pointers
                        let mutable curFwdH = int64 (load32i curProtoAbs) &&& 0xFFL
                        while curFwdH = 7L do
                            let curFwd = int64 (load32i(curProtoAbs + 4L))
                            curProtoAbs <- curFwd + heapBaseP
                            curFwdH <- int64 (load32i curProtoAbs) &&& 0xFFL
                        let curShapeId = int64 (load32i(curProtoAbs + 4L))
                        let curTableIdx = curShapeId >>> 8
                        let curDescAddr = stBaseP + curTableIdx * shapeDescSize
                        let curPropCount = int64 (load32i(curDescAddr + propCountOffset))
                        // Scan this proto's properties
                        let mutable pFound = -1L
                        let mutable pfIsGetter = 0L
                        let mutable pb = curDescAddr
                        let mutable pj = 0L
                        let mutable pi = 0L
                        while pi < curPropCount && pFound < 0L do
                            if pj >= maxPB then
                                pb <- load64i(pb + shapeHeaderSize + maxPB * propDescSize)
                                pj <- 0L
                            let d = pb + shapeHeaderSize + pj * propDescSize
                            if load64i(d + descNameHashOffset) = propHash then
                                let rawSI = int64 (load32i(d + descSlotIndexOffset))
                                let si = rawSI &&& 0xFFFFL
                                let pFlags = (rawSI >>> 16) &&& 0xFFL
                                pFound <- int64 (load32i(curProtoAbs + 8L + si * 4L))
                                if (pFlags &&& 8L) <> 0L then
                                    pfIsGetter <- 1L
                            else
                                pj <- pj + 1L
                                pi <- pi + 1L
                        if pFound >= 0L then
                            if pfIsGetter <> 0L then
                                store64i(ctxAddr + accessorGetterFnOffset) pFound |> ignore
                                store64i(ctxAddr + accessorThisObjOffset) obj |> ignore
                                chainResult <- 0x7L
                            else
                                chainResult <- pFound
                            chainWalking <- 0L
                        else
                            // Check if this proto has __proto__ (HAS_PROTO flag)
                            let curFlags = int64 (load32i(curDescAddr + flagsOffset))
                            if (curFlags &&& 1L) <> 1L then
                                chainWalking <- 0L
                            else
                                let nextProtoRaw = int64 (load32i(curProtoAbs + 8L))
                                let signBit = nextProtoRaw &&& 0x80000000L
                                let nextPVal = if signBit > 0L then nextProtoRaw ||| 0xFFFFFFFF00000000L else nextProtoRaw
                                if (nextPVal &&& 7L) <> 0L || nextPVal = 0L then
                                    chainWalking <- 0L
                                else
                                    curProtoAbs <- nextPVal + heapBaseP
                    chainResult
                else 3L
            elif protoOff = -1L then
                earlyResult
            else

            // Fallthrough: regular object (tag=2 Object, tag=4 Array, etc.) — own property scan
            let mutable ptr = obj + QMarkers.heapBase()
            // Follow forwarding pointers (tag=7) for relocated objects
            let mutable fwdHdr = int64 (load32i ptr) &&& 0xFFL
            while fwdHdr = 7L do
                let fwdAddr = int64 (load32i(ptr + 4L))
                ptr <- fwdAddr + QMarkers.heapBase()
                fwdHdr <- int64 (load32i ptr) &&& 0xFFL
            let shapeIdRaw = int64 (load32i(ptr + 4L))  // shapeId at offset 4 (after uniform header)

            // Shape table lookup
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let tableIndex = shapeIdRaw >>> 8
            let shapeDescAddr = shapeTableBase + tableIndex * shapeDescSize

            // Intercept __proto__ GET: return slot 0 if HAS_PROTO
            let shapeFlags = int64 (load32i(shapeDescAddr + flagsOffset))
            if propHash = protoNameHash && (shapeFlags &&& 1L) = 1L then
                let protoVal = int64 (load32i(ptr + 8L))
                if icAddrOk <> 0L then
                    store64i(icDataAddr + icShapeIdOffset) shapeIdRaw |> ignore
                    store32i(icDataAddr + icByteOffsetOffset) 8 |> ignore
                    store32i(icDataAddr + icProtoValidityOffset) 0 |> ignore
                protoVal
            elif (shapeFlags &&& 2L) <> 0L then
                // PROXY object: dispatch to handler.get trap
                // Proxy slots: [0]=proto, [1]=target, [2]=handler, [3]=getTrap, [4]=setTrap, [5]=hasTrap
                let getTrap = int64 (load32i(ptr + 20L))  // slot 3
                if getTrap <> 3L && getTrap &&& 7L = 0L && getTrap <> 0L then
                    // getTrap is a function: store in context for trampoline
                    let target = int64 (load32i(ptr + 12L))  // slot 1
                    let handler = int64 (load32i(ptr + 16L))  // slot 2
                    // Read property name string from IC data at offset 72
                    let propNameStr = int64 (load32i(icDataAddr + 72L))
                    store64i(ctxAddr + accessorGetterFnOffset) getTrap |> ignore
                    store64i(ctxAddr + accessorThisObjOffset) handler |> ignore
                    store64i(ctxAddr + proxyTargetOffset) target |> ignore
                    store64i(ctxAddr + proxyPropKeyOffset) propNameStr |> ignore
                    store64i(ctxAddr + proxyReceiverOffset) obj |> ignore
                    0x7L  // accessor sentinel → triggers getter trampoline
                else
                    // No get trap: access property on target directly
                    3L  // undefined (simplified — full Reflect.get not implemented)
            else

            // Scan own property descriptors (iterative)
            let ownPropCount = int64 (load32i(shapeDescAddr + propCountOffset))
            let mutable ownFound = -1L
            let mutable ownByteOff = 0L
            let mutable ownIsGetter = 0L
            let mutable oblk = shapeDescAddr
            let mutable oIdx = 0L
            let mutable oJ = 0L
            while oIdx < ownPropCount && ownFound < 0L do
                if oJ >= maxPB then
                    oblk <- load64i(oblk + shapeHeaderSize + maxPB * propDescSize)
                    oJ <- 0L
                let da = oblk + shapeHeaderSize + oJ * propDescSize
                if load64i(da + descNameHashOffset) = propHash then
                    let rawSI = int64 (load32i(da + descSlotIndexOffset))
                    let si = rawSI &&& 0xFFFFL
                    let propFlags = (rawSI >>> 16) &&& 0xFFL
                    ownByteOff <- 8L + si * 4L
                    ownFound <- int64 (load32i(ptr + ownByteOff))
                    if (propFlags &&& 8L) <> 0L then  // bit 3 = GETTER flag
                        ownIsGetter <- 1L
                else
                    oJ <- oJ + 1L
                    oIdx <- oIdx + 1L

            // Check for deleted property sentinel (tag 7 = Reserved2, used by delete operator)
            if ownFound = 7L && ownIsGetter = 0L then
                ownFound <- -1L  // treat deleted property as not found, fall through to prototype chain

            if ownFound >= 0L then
                if ownIsGetter <> 0L then
                    // Getter property: store fn+this in context, return sentinel
                    store64i(ctxAddr + accessorGetterFnOffset) ownFound |> ignore
                    store64i(ctxAddr + accessorThisObjOffset) obj |> ignore
                    // DON'T cache IC for getter properties
                    0x7L  // accessor sentinel (tag 7, Reserved2)
                else
                    // Cache as own-property IC hit
                    if icAddrOk <> 0L then
                        store64i(icDataAddr + icShapeIdOffset) shapeIdRaw |> ignore
                        store32i(icDataAddr + icByteOffsetOffset) (int32 ownByteOff) |> ignore
                        store32i(icDataAddr + icProtoValidityOffset) 0 |> ignore
                    ownFound
            else
                // Walk prototype chain iteratively (N levels deep)
                let mutable protoResult = 3L  // undefined
                let mutable curDA = shapeDescAddr
                let mutable curAbs = ptr
                let mutable walking = 1L
                while walking > 0L do
                    let curFlags = int64 (load32i(curDA + flagsOffset))
                    if (curFlags &&& 1L) <> 1L then
                        walking <- 0L  // no HAS_PROTO
                    else
                        let rawP = int64 (load32i(curAbs + 8L))
                        let signBit = rawP &&& 0x80000000L
                        let pVal = if signBit > 0L then rawP ||| 0xFFFFFFFF00000000L else rawP
                        if (pVal &&& 7L) <> 0L || pVal = 0L then
                            walking <- 0L  // proto is null or not a heap pointer
                        else
                            let hb = load64i(ctxAddr + heapBaseOffset)
                            let mutable nextAbs = pVal + hb
                            // Follow forwarding pointers on prototype objects
                            let mutable prFwdH = int64 (load32i nextAbs) &&& 0xFFL
                            while prFwdH = 7L do
                                let prFwd = int64 (load32i(nextAbs + 4L))
                                nextAbs <- prFwd + hb
                                prFwdH <- int64 (load32i nextAbs) &&& 0xFFL
                            let nextSID = int64 (load32i(nextAbs + 4L))
                            let nextTI = nextSID >>> 8
                            let nextDescA = shapeTableBase + nextTI * shapeDescSize
                            let nextPC = int64 (load32i(nextDescA + propCountOffset))
                            // Scan this proto's properties (inner iterative loop)
                            let mutable pf = -1L
                            let mutable pfIsGetter = 0L
                            let mutable pb = nextDescA
                            let mutable pj = 0L
                            let mutable pi = 0L
                            while pi < nextPC && pf < 0L do
                                if pj >= maxPB then
                                    pb <- load64i(pb + shapeHeaderSize + maxPB * propDescSize)
                                    pj <- 0L
                                let pd = pb + shapeHeaderSize + pj * propDescSize
                                if load64i(pd + descNameHashOffset) = propHash then
                                    let rawSI2 = int64 (load32i(pd + descSlotIndexOffset))
                                    let si = rawSI2 &&& 0xFFFFL
                                    let pFlags = (rawSI2 >>> 16) &&& 0xFFL
                                    pf <- int64 (load32i(nextAbs + 8L + si * 4L))
                                    if (pFlags &&& 8L) <> 0L then  // bit 3 = GETTER flag
                                        pfIsGetter <- 1L
                                else
                                    pj <- pj + 1L
                                    pi <- pi + 1L
                            // Check for deleted property on prototype
                            if pf = 7L && pfIsGetter = 0L then
                                pf <- -1L  // treat as not found on this proto

                            if pf >= 0L then
                                if pfIsGetter <> 0L then
                                    // Getter on prototype: fn=pf, this=original obj
                                    store64i(ctxAddr + accessorGetterFnOffset) pf |> ignore
                                    store64i(ctxAddr + accessorThisObjOffset) obj |> ignore
                                    protoResult <- 0x7L  // accessor sentinel (tag 7, Reserved2)
                                    walking <- 0L
                                else
                                    // Found on this proto — cache with validity cell
                                    let mutable cellIdx = int64 (load32i(nextDescA + validityCellIdxFieldOffset))
                                    let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                                    let cellVal = int64 (load32i(vcBase + cellIdx))
                                    if cellVal <= 0L then
                                        cellIdx <- load64i(ctxAddr + nextValidityCellOffset)
                                        store64i(ctxAddr + nextValidityCellOffset) (cellIdx + 4L) |> ignore
                                        store32i(vcBase + cellIdx) 1 |> ignore
                                        store32i(nextDescA + validityCellIdxFieldOffset) (int32 cellIdx) |> ignore
                                    if icAddrOk <> 0L then
                                        store64i(icDataAddr + icShapeIdOffset) shapeIdRaw |> ignore
                                        store32i(icDataAddr + icByteOffsetOffset) (int32 pf) |> ignore
                                        store32i(icDataAddr + icProtoValidityOffset) (int32 cellIdx) |> ignore
                                    protoResult <- pf
                                    walking <- 0L
                            else
                                // Not found — advance to next proto level
                                curAbs <- nextAbs
                                curDA <- nextDescA
                protoResult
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
    let stringProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("StringProtoAddr"))
    let numberProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NumberProtoAddr"))
    let booleanProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("BooleanProtoAddr"))
    let arrayProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ArrayProtoAddr"))
    let regexpProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RegExpProtoAddr"))
    let lengthHash = hashPropertyName "length"
    let protoNameHash = hashPropertyName "__proto__"
    let prototypeHash2 = hashPropertyName "prototype"
    let objectProtoOffset2 = int64 (Marshal.OffsetOf<RuntimeContext>("ObjectProtoAddr"))
    let allocPtrOffset2 = 0L
    let protoBaseShapeId2 = int64 (Js.Object.Shape.registry.ProtoBaseShape.Id)
    let protoCtorShapeId2 = int64 (Js.Object.Shape.registry.ProtoCtorShape.Id)
    let funcProtoCompShapeId2 = int64 (Js.Object.Shape.registry.FuncProtoCompanionShape.Id)
    let companionSlots2 = int64 Js.Object.JsObject.MAX_SLOTS
    let companionObjSize2 = (8L + companionSlots2 * 4L + 7L) &&& ~~~7L
    let maxPB = int64 MaxPropsPerBlock
    let shapeCountOffset2 = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let objectSizeFieldOffset2 = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let descNameStrOffset2 = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let transitionAreaOffsetL2 = int64 (ShapeDescriptorSize - 16)
    let maxTransitionsL2 = 0L
    let maxPropsForTransCacheL2 = -1L

    let quot = <@
        fun (obj: int64) (propHash: int64) (icDataAddr: int64) ->
            let objTag = obj &&& 7L

            // Phase 1: Determine prototype offset or early result
            let mutable protoOff2 = -2L
            let mutable earlyResult2 = 3L

            if objTag <> 0L then
                if objTag = 1L then protoOff2 <- numberProtoOffset
                elif objTag = 4L || objTag = 5L then protoOff2 <- booleanProtoOffset
                else protoOff2 <- -1L
            else
                let mutable ptr2 = obj + QMarkers.heapBase()
                let mutable headerWord2 = int64 (load32i ptr2)
                let mutable tag2 = headerWord2 &&& 0xFFL
                // Follow forwarding pointers (tag=7) for relocated arrays
                while tag2 = 7L do
                    let fwd2 = int64 (load32i(ptr2 + 4L))
                    ptr2 <- fwd2 + QMarkers.heapBase()
                    headerWord2 <- int64 (load32i ptr2)
                    tag2 <- headerWord2 &&& 0xFFL
                if tag2 = 4L || tag2 = 5L then
                    // Array: .length intrinsic or Array.prototype
                    if propHash = lengthHash then
                        // Array header is packed: [tag:16|length:16] at offset 0.
                        let arrLen = (int64 (load32i ptr2)) >>> 16
                        earlyResult2 <- (arrLen <<< 3) ||| 1L
                        protoOff2 <- -1L
                    elif propHash = protoNameHash then
                        // __proto__ on array → return ArrayProtoAddr
                        earlyResult2 <- load64i(ctxAddr + arrayProtoOffset)
                        protoOff2 <- -1L
                    else
                        // Array expando companion lookup: companion object pointer at +4
                        let companionRaw = int64 (load32i(ptr2 + 4L))
                        let mutable found = 0L
                        if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                            let compAbs = companionRaw + QMarkers.heapBase()
                            let shapeId = int64 (load32i(compAbs + 4L))
                            let tableIdx = shapeId >>> 8
                            let shapeTableBase2 = load64i(ctxAddr + shapeTableOffset)
                            let descAddr = shapeTableBase2 + tableIdx * shapeDescSize
                            let propCount = int64 (load32i(descAddr + propCountOffset))
                            let mutable blk = descAddr
                            let mutable bj = 0L
                            let mutable ci = 0L
                            while ci < propCount && found = 0L do
                                if bj >= maxPB then
                                    blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                    bj <- 0L
                                let d = blk + shapeHeaderSize + bj * propDescSize
                                if load64i(d + descNameHashOffset) = propHash then
                                    let si = (int64 (load32i(d + descSlotIndexOffset))) &&& 0xFFFFL
                                    let v = int64 (load32i(compAbs + 8L + si * 4L))
                                    earlyResult2 <- if v = 7L then 3L else v
                                    found <- 1L
                                else
                                    bj <- bj + 1L
                                    ci <- ci + 1L
                        if found = 1L then protoOff2 <- -1L else protoOff2 <- arrayProtoOffset
                elif tag2 = 3L then
                    // Function: check companion first, then Function.prototype
                    let companionRaw = int64 (load32i(ptr2 + 8L))
                    let mutable hasExistingComp2 = 0L
                    let companionResult =
                        if propHash = lengthHash && (companionRaw &&& 7L) = 1L then
                            companionRaw
                        elif (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                            hasExistingComp2 <- 1L
                            let heapBase0 = load64i(ctxAddr + heapBaseOffset)
                            let compAbs = companionRaw + heapBase0
                            let compShapeId = int64 (load32i(compAbs + 4L))
                            let stBase0 = load64i(ctxAddr + shapeTableOffset)
                            let compTableIdx = compShapeId >>> 8
                            let compDescAddr = stBase0 + compTableIdx * shapeDescSize
                            let compPropCount = int64 (load32i(compDescAddr + propCountOffset))
                            let rec scanComp (blk: int64) (j: int64) (i: int64) : int64 =
                                if i < compPropCount then
                                    if j >= maxPB then
                                        let nextBlk = load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                        scanComp nextBlk 0L i
                                    else
                                        let d = blk + shapeHeaderSize + j * propDescSize
                                        if load64i(d + descNameHashOffset) = propHash then
                                            let si = (int64 (load32i(d + descSlotIndexOffset))) &&& 0xFFFFL
                                            int64 (load32i(compAbs + 8L + si * 4L))
                                        else scanComp blk (j + 1L) (i + 1L)
                                else -1L
                            scanComp compDescAddr 0L 0L
                        else -1L
                    if companionResult >= 0L then
                        earlyResult2 <- companionResult
                        protoOff2 <- -1L
                    elif propHash = prototypeHash2 then
                        // Auto-create function.prototype lazily (with constructor)
                        let protoAllocPtr2 = load64i(ctxAddr + allocPtrOffset2)
                        store32i protoAllocPtr2 (int32 (2L ||| (0x42L <<< 8) ||| (126L <<< 16))) |> ignore
                        store32i (protoAllocPtr2 + 4L) (int32 protoCtorShapeId2) |> ignore
                        let mutable pzi2 = 8L
                        while pzi2 < 512L do
                            store64i (protoAllocPtr2 + pzi2) 0L |> ignore
                            pzi2 <- pzi2 + 8L
                        let objProtoVal2 = load64i(ctxAddr + objectProtoOffset2)
                        if objProtoVal2 <> 0L then
                            store32i (protoAllocPtr2 + 8L) (int32 objProtoVal2) |> ignore
                        else
                            store32i (protoAllocPtr2 + 8L) 2 |> ignore
                        store32i (protoAllocPtr2 + 12L) (int32 obj) |> ignore  // constructor = this function
                        let hb2 = load64i(ctxAddr + heapBaseOffset)
                        let protoObjOff2 = protoAllocPtr2 - hb2
                        if hasExistingComp2 = 0L then
                            // No companion — allocate new companion with {prototype} shape
                            let afterProto2 = protoAllocPtr2 + 512L
                            store32i afterProto2 (int32 (2L ||| (0x42L <<< 8) ||| (companionSlots2 <<< 16))) |> ignore
                            store32i (afterProto2 + 4L) (int32 funcProtoCompShapeId2) |> ignore
                            let mutable czi3 = 8L
                            while czi3 < companionObjSize2 do
                                store64i (afterProto2 + czi3) 0L |> ignore
                                czi3 <- czi3 + 8L
                            store32i (afterProto2 + 8L) (int32 protoObjOff2) |> ignore
                            let compOff2 = afterProto2 - hb2
                            store32i (ptr2 + 8L) (int32 compOff2) |> ignore
                            store64i(ctxAddr + allocPtrOffset2) (afterProto2 + companionObjSize2) |> ignore
                        else
                            // Companion exists — add prototype via shape transition
                            store64i(ctxAddr + allocPtrOffset2) (protoAllocPtr2 + 512L) |> ignore
                            let compAbs3 = companionRaw + hb2
                            let compShapeId3 = int64 (load32i(compAbs3 + 4L))
                            let stBase3 = load64i(ctxAddr + shapeTableOffset)
                            let compTableIdx3 = compShapeId3 >>> 8
                            let compDescAddr3 = stBase3 + compTableIdx3 * shapeDescSize
                            let compPropCount3 = int64 (load32i(compDescAddr3 + propCountOffset))
                            let compFlags3 = int64 (load32i(compDescAddr3 + flagsOffset))
                            let hasProtoSlot3 = compFlags3 &&& 1L
                            let newSlotIdx3 = compPropCount3 + hasProtoSlot3
                            let transArea2 = compDescAddr3 + transitionAreaOffsetL2
                            let transCount2 = int64 (load32i transArea2)
                            let mutable cachedIdx2 = -1L
                            if compPropCount3 <= maxPropsForTransCacheL2 then
                                let mutable ti2 = 0L
                                while ti2 < transCount2 && ti2 < maxTransitionsL2 && cachedIdx2 < 0L do
                                    if load64i(transArea2 + 8L + ti2 * 16L) = prototypeHash2 then
                                        cachedIdx2 <- load64i(transArea2 + 8L + ti2 * 16L + 8L)
                                    ti2 <- ti2 + 1L
                            if cachedIdx2 >= 0L then
                                let childShapeId2 = (cachedIdx2 <<< 8) ||| 2L
                                store32i(compAbs3 + 4L) (int32 childShapeId2) |> ignore
                                store32i(compAbs3 + 8L + newSlotIdx3 * 4L) (int32 protoObjOff2) |> ignore
                            else
                                let newShapeCounter2 = load64i(ctxAddr + shapeCountOffset2)
                                store64i(ctxAddr + shapeCountOffset2) (newShapeCounter2 + 1L) |> ignore
                                let newShapeId2 = (newShapeCounter2 <<< 8) ||| 2L
                                let newDescAddr2 = stBase3 + newShapeCounter2 * shapeDescSize
                                let newPropCount2 = compPropCount3 + 1L
                                store32i(newDescAddr2 + propCountOffset) (int32 newPropCount2) |> ignore
                                let rawSize2 = 8L + (newPropCount2 + hasProtoSlot3) * 4L
                                store32i(newDescAddr2 + objectSizeFieldOffset2) (int32 ((rawSize2 + 7L) &&& ~~~7L)) |> ignore
                                store32i(newDescAddr2 + flagsOffset) (int32 compFlags3) |> ignore
                                store32i(newDescAddr2 + validityCellIdxFieldOffset) 0 |> ignore
                                let mutable cpI2 = 0L
                                while cpI2 < compPropCount3 do
                                    let srcD2 = compDescAddr3 + shapeHeaderSize + cpI2 * propDescSize
                                    let dstD2 = newDescAddr2 + shapeHeaderSize + cpI2 * propDescSize
                                    store64i(dstD2 + descNameHashOffset) (load64i(srcD2 + descNameHashOffset)) |> ignore
                                    store32i(dstD2 + descSlotIndexOffset) (load32i(srcD2 + descSlotIndexOffset)) |> ignore
                                    store32i(dstD2 + descNameStrOffset2) (load32i(srcD2 + descNameStrOffset2)) |> ignore
                                    cpI2 <- cpI2 + 1L
                                let newPropDesc2 = newDescAddr2 + shapeHeaderSize + compPropCount3 * propDescSize
                                store64i(newPropDesc2 + descNameHashOffset) prototypeHash2 |> ignore
                                store32i(newPropDesc2 + descSlotIndexOffset) (int32 newSlotIdx3) |> ignore
                                store32i(newPropDesc2 + descNameStrOffset2) 0 |> ignore
                                store32i(compAbs3 + 4L) (int32 newShapeId2) |> ignore
                                store32i(compAbs3 + 8L + newSlotIdx3 * 4L) (int32 protoObjOff2) |> ignore
                                if transCount2 < maxTransitionsL2 && compPropCount3 <= maxPropsForTransCacheL2 then
                                    store64i(transArea2 + 8L + transCount2 * 16L) prototypeHash2 |> ignore
                                    store64i(transArea2 + 8L + transCount2 * 16L + 8L) newShapeCounter2 |> ignore
                                    store32i transArea2 (int32 (transCount2 + 1L)) |> ignore
                        earlyResult2 <- protoObjOff2
                        protoOff2 <- -1L
                    else
                        protoOff2 <- functionProtoOffset
                elif tag2 = 1L then
                    if propHash = lengthHash then
                        let strLen = headerWord2 >>> 16
                        earlyResult2 <- (strLen <<< 3) ||| 1L
                        protoOff2 <- -1L
                    else
                        protoOff2 <- stringProtoOffset
                elif tag2 = 0L then
                    protoOff2 <- numberProtoOffset
                elif tag2 = 6L then
                    if propHash = protoNameHash then
                        earlyResult2 <- load64i(ctxAddr + regexpProtoOffset)
                        protoOff2 <- -1L
                    else
                        protoOff2 <- regexpProtoOffset  // RegExp

            // Phase 2: Scan prototype chain if needed (walks full chain)
            if protoOff2 >= 0L then
                let protoRaw2 = load64i(ctxAddr + protoOff2)
                if protoRaw2 <> 0L then
                    let heapBaseP2 = load64i(ctxAddr + heapBaseOffset)
                    let stBaseP2 = load64i(ctxAddr + shapeTableOffset)
                    // Walk prototype chain iteratively
                    let mutable chainResult2 = 3L
                    let mutable curProtoAbs2 = protoRaw2 + heapBaseP2
                    let mutable chainWalking2 = 1L
                    while chainWalking2 > 0L do
                        let mutable curFwdH2 = int64 (load32i curProtoAbs2) &&& 0xFFL
                        while curFwdH2 = 7L do
                            let curFwd2 = int64 (load32i(curProtoAbs2 + 4L))
                            curProtoAbs2 <- curFwd2 + heapBaseP2
                            curFwdH2 <- int64 (load32i curProtoAbs2) &&& 0xFFL
                        let curShapeId2 = int64 (load32i(curProtoAbs2 + 4L))
                        let curTableIdx2 = curShapeId2 >>> 8
                        let curDescAddr2 = stBaseP2 + curTableIdx2 * shapeDescSize
                        let curPropCount2 = int64 (load32i(curDescAddr2 + propCountOffset))
                        let mutable pFound2 = -1L
                        let mutable pb2 = curDescAddr2
                        let mutable pj2 = 0L
                        let mutable pi2 = 0L
                        while pi2 < curPropCount2 && pFound2 < 0L do
                            if pj2 >= maxPB then
                                pb2 <- load64i(pb2 + shapeHeaderSize + maxPB * propDescSize)
                                pj2 <- 0L
                            let d = pb2 + shapeHeaderSize + pj2 * propDescSize
                            if load64i(d + descNameHashOffset) = propHash then
                                let si = (int64 (load32i(d + descSlotIndexOffset))) &&& 0xFFFFL
                                pFound2 <- int64 (load32i(curProtoAbs2 + 8L + si * 4L))
                            else
                                pj2 <- pj2 + 1L
                                pi2 <- pi2 + 1L
                        if pFound2 >= 0L then
                            chainResult2 <- pFound2
                            chainWalking2 <- 0L
                        else
                            let curFlags2 = int64 (load32i(curDescAddr2 + flagsOffset))
                            if (curFlags2 &&& 1L) <> 1L then
                                chainWalking2 <- 0L
                            else
                                let nextProtoRaw2 = int64 (load32i(curProtoAbs2 + 8L))
                                let signBit2 = nextProtoRaw2 &&& 0x80000000L
                                let nextPVal2 = if signBit2 > 0L then nextProtoRaw2 ||| 0xFFFFFFFF00000000L else nextProtoRaw2
                                if (nextPVal2 &&& 7L) <> 0L || nextPVal2 = 0L then
                                    chainWalking2 <- 0L
                                else
                                    curProtoAbs2 <- nextPVal2 + heapBaseP2
                    chainResult2
                else 3L
            elif protoOff2 = -1L then
                earlyResult2
            else

            // Fallthrough: regular object — own property scan + IC cache update
            let ptr = obj + QMarkers.heapBase()
            let shapeIdRaw = int64 (load32i(ptr + 4L))
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let tableIndex = shapeIdRaw >>> 8
            let shapeDescAddr = shapeTableBase + tableIndex * shapeDescSize

            // Intercept __proto__ GET: return slot 0 if HAS_PROTO
            let shapeFlags2 = int64 (load32i(shapeDescAddr + flagsOffset))
            if propHash = protoNameHash && (shapeFlags2 &&& 1L) = 1L then
                let protoVal2 = int64 (load32i(ptr + 8L))
                // Inline IC cache for proto access (byte offset = 8, no proto validity)
                let ec = int64 (load32i(icDataAddr + entryCountOffset))
                if ec < 4L then
                    let ea = icDataAddr + entry0Offset + ec * entrySize
                    store64i(ea + entryShapeIdOffset) shapeIdRaw |> ignore
                    store32i(ea + entryByteOffsetOffset) 8 |> ignore
                    store32i(ea + entryProtoOffsetOffset) 0 |> ignore
                    store32i(icDataAddr + entryCountOffset) (int32 (ec + 1L)) |> ignore
                    ()
                protoVal2
            else

            let propCount = int64 (load32i(shapeDescAddr + propCountOffset))

            // Scan descriptors (chain-aware)
            let rec scanDescs (blk: int64) (j: int64) (i: int64) : int64 =
                if i < propCount then
                    if j >= maxPB then
                        let nb = load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                        scanDescs nb 0L i
                    else
                        let descAddr = blk + shapeHeaderSize + j * propDescSize
                        let descHash = load64i(descAddr + descNameHashOffset)
                        if descHash = propHash then
                            (int64 (load32i(descAddr + descSlotIndexOffset))) &&& 0xFFFFL
                        else scanDescs blk (j + 1L) (i + 1L)
                else -1L
            let foundSlot = scanDescs shapeDescAddr 0L 0L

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
                cacheEntry shapeIdRaw (int32 byteOffset) 0
                int64 (load32i(ptr + byteOffset))
            else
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
                        let rec scanProto (blk: int64) (j: int64) (pi: int64) : int64 =
                            if pi < protoPropCount then
                                if j >= maxPB then
                                    let nb = load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                    scanProto nb 0L pi
                                else
                                    let pd = blk + shapeHeaderSize + j * propDescSize
                                    let ph = load64i(pd + descNameHashOffset)
                                    if ph = propHash then
                                        let si = (int64 (load32i(pd + descSlotIndexOffset))) &&& 0xFFFFL
                                        let byteOff = 8L + si * 4L
                                        let cachedVal = load32i(protoAbs + byteOff)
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
                                    else scanProto blk (j + 1L) (pi + 1L)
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
                                        let rec scanProto2 (blk2: int64) (j2: int64) (pi2: int64) : int64 =
                                            if pi2 < proto2PropCount then
                                                if j2 >= maxPB then
                                                    let nb2 = load64i(blk2 + shapeHeaderSize + maxPB * propDescSize)
                                                    scanProto2 nb2 0L pi2
                                                else
                                                    let pd2 = blk2 + shapeHeaderSize + j2 * propDescSize
                                                    let ph2 = load64i(pd2 + descNameHashOffset)
                                                    if ph2 = propHash then
                                                        let si2 = (int64 (load32i(pd2 + descSlotIndexOffset))) &&& 0xFFFFL
                                                        let byteOff2 = 8L + si2 * 4L
                                                        let cachedVal2 = load32i(proto2Abs + byteOff2)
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
                                                    else scanProto2 blk2 (j2 + 1L) (pi2 + 1L)
                                            else 3L
                                        scanProto2 proto2DescAddr 0L 0L
                                    else 3L
                                else 3L
                        scanProto protoDescAddr 0L 0L
                    else 3L
                else 3L
    @>
    defineBuiltin "poly_ic_slow_get" quot.Raw

// ============================================================================
// QuoteLang Builtins for Runtime Context Management
// ============================================================================

/// Exact generational minor collection.
/// Live young objects are promoted into old-gen; the next young from-space starts empty.
/// Parameters: stackTop, stackBottom.
let createGcCollectBuiltin (ctxAddr: int64) : Builtin =
    let allocPtrOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AllocPtr"))
    let allocEndOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AllocEnd"))
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let icDataBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICDataBase"))
    let icSlotCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICSlotCount"))
    let youngFromBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungFromBase"))
    let youngToBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungToBase"))
    let youngSizeOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungSize"))
    let oldGenBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldGenBase"))
    let oldAllocPtrOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldAllocPtr"))
    let oldGenEndOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldGenEnd"))
    let cardTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CardTableBase"))
    let dirtyCardMinOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DirtyCardMin"))
    let dirtyCardMaxOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DirtyCardMax"))
    let gcRootSpillBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GcRootSpillBase"))
    let gcRootSpillCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GcRootSpillCount"))
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let functionProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("FunctionProtoAddr"))
    let stringProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("StringProtoAddr"))
    let numberProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NumberProtoAddr"))
    let booleanProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("BooleanProtoAddr"))
    let arrayProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ArrayProtoAddr"))
    let typeErrorNullOffset = int64 (Marshal.OffsetOf<RuntimeContext>("TypeErrorNullValue"))
    let typeErrorUndefinedOffset = int64 (Marshal.OffsetOf<RuntimeContext>("TypeErrorUndefinedValue"))
    let objectProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ObjectProtoAddr"))
    let accessorGetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorGetterFn"))
    let accessorThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorThisObj"))
    let regexpProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RegExpProtoAddr"))
    let accessorSetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterFn"))
    let accessorSetterThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterThisObj"))
    let accessorSetterValueOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterValue"))
    let nativeRootTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NativeRootTableBase"))
    let nativeRootCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NativeRootCount"))
    let shapeTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descSlotsPerShapeBlock = int64 (MaxPropsPerBlock + 1)
    let shapeDescSize = int64 ShapeDescriptorSize
    let forwardMarker = 0x7FFFFFFFL
    let quot = <@
        fun (_currentRbp: int64) (_currentRsp: int64) ->
            let youngFromBase = load64i (ctxAddr + youngFromBaseOffset)
            let youngToBase = load64i (ctxAddr + youngToBaseOffset)
            let youngSize = load64i (ctxAddr + youngSizeOffset)
            let youngFromEnd = youngFromBase + youngSize
            let youngToEnd = youngToBase + youngSize
            let heapBase = load64i (ctxAddr + heapBaseOffset)
            let oldGenBase = load64i (ctxAddr + oldGenBaseOffset)
            let oldGenEnd = load64i (ctxAddr + oldGenEndOffset)
            let oldAllocPtrAddr = ctxAddr + oldAllocPtrOffset
            let oldAllocStart = load64i oldAllocPtrAddr
            let cardTableBase = load64i (ctxAddr + cardTableBaseOffset)
            let dirtyCardMin = load64i (ctxAddr + dirtyCardMinOffset)
            let dirtyCardMax = load64i (ctxAddr + dirtyCardMaxOffset)
            let freePtrAddr = ctxAddr + allocPtrOffset
            store64i freePtrAddr (youngToBase + 8L) |> ignore

            let rec objectSizeAt (absPtr: int64) : int64 =
                let header = int64 (load32i absPtr)
                let tag = header &&& 0xFFL
                let slotCount = (header >>> 16) &&& 0xFFFFL
                if tag = 6L then
                    let bcLen = int64 (load32i (absPtr + 8L))
                    (16L + bcLen + 7L) &&& ~~~7L
                elif tag = 0L then 16L
                elif tag = 1L then (4L + slotCount * 2L + 7L) &&& ~~~7L
                elif tag = 4L then (8L + slotCount * 4L + 7L) &&& ~~~7L
                elif tag = 5L then 8L
                else (4L + slotCount * 4L + 7L) &&& ~~~7L

            let rec forwardVal (heapBase: int64) (youngFromBase: int64) (youngFromEnd: int64) (freePtrAddr: int64) (youngToEnd: int64) (oldAllocPtrAddr: int64) (oldGenEnd: int64) (oldVal: int64) : int64 =
                if oldVal = 0L || (oldVal &&& 7L) <> 0L || oldVal >= 0x20000000L then oldVal
                else
                    let absPtr = oldVal + heapBase
                    if absPtr < youngFromBase || absPtr >= youngFromEnd then oldVal
                    else
                        let header = int64 (load32i absPtr)
                        let htag = header &&& 0xFFL
                        if htag = forwardMarker then
                            int64 (load32i (absPtr + 4L))
                        else
                            let objSize = objectSizeAt absPtr
                            let oldDest = load64i oldAllocPtrAddr
                            let youngDest = load64i freePtrAddr
                            let canPromote = objSize > 0L && oldDest + objSize <= oldGenEnd
                            let canCopyYoung = objSize > 0L && youngDest + objSize <= youngToEnd
                            let newAbsPtr =
                                if canPromote then oldDest
                                elif canCopyYoung then youngDest
                                else 0L
                            if newAbsPtr = 0L then oldVal
                            else
                                let mutable i = 0L
                                while i < objSize do
                                    store8i (newAbsPtr + i) (load8i (absPtr + i)) |> ignore
                                    i <- i + 1L
                                let newFree = newAbsPtr + objSize
                                if canPromote then store64i oldAllocPtrAddr newFree |> ignore
                                else store64i freePtrAddr newFree |> ignore
                                store32i absPtr (int32 forwardMarker) |> ignore
                                let newCompressed = newAbsPtr - heapBase
                                store32i (absPtr + 4L) (int32 newCompressed) |> ignore
                                newCompressed

            let rec rewriteRoot32 (heapBase: int64) (youngFromBase: int64) (youngFromEnd: int64) (freePtrAddr: int64) (youngToEnd: int64) (oldAllocPtrAddr: int64) (oldGenEnd: int64) (slotAddr: int64) =
                let oldVal = int64 (load32i slotAddr)
                let newVal = forwardVal heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd oldVal
                if newVal <> oldVal then store32i slotAddr (int32 newVal) |> ignore

            let rec rewriteRoot64 (heapBase: int64) (youngFromBase: int64) (youngFromEnd: int64) (freePtrAddr: int64) (youngToEnd: int64) (oldAllocPtrAddr: int64) (oldGenEnd: int64) (slotAddr: int64) =
                let oldVal = load64i slotAddr
                let newVal = forwardVal heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd oldVal
                if newVal <> oldVal then store64i slotAddr newVal |> ignore

            let rec scanObject (heapBase: int64) (youngFromBase: int64) (youngFromEnd: int64) (freePtrAddr: int64) (youngToEnd: int64) (oldAllocPtrAddr: int64) (oldGenEnd: int64) (scanPtr: int64) =
                let header = int64 (load32i scanPtr)
                let tag = header &&& 0xFFL
                let magic = (header >>> 8) &&& 0xFFL
                let slotCount = (header >>> 16) &&& 0xFFFFL
                if tag = 6L then
                    rewriteRoot32 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (scanPtr + 12L)
                elif magic = 0x42L then
                    let mutable startOff = 0L
                    let mutable scanCount = 0L
                    if tag = 2L then
                        startOff <- 8L
                        scanCount <- if slotCount > 0L then slotCount - 1L else 0L
                    elif tag = 3L then
                        startOff <- 8L
                        scanCount <- if slotCount > 0L then slotCount - 1L else 0L
                    elif tag = 4L then
                        startOff <- 4L
                        scanCount <- slotCount + 1L
                    elif tag = 5L then
                        startOff <- 4L
                        scanCount <- 1L
                    let mutable i = 0L
                    while i < scanCount do
                        rewriteRoot32 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (scanPtr + startOff + i * 4L)
                        i <- i + 1L

            let rec cardIndexFor (heapBase: int64) (absPtr: int64) : int64 =
                (absPtr - heapBase) >>> 9

            let rec isCardDirty (cardTableBase: int64) (cardIdx: int64) : bool =
                load8i (cardTableBase + cardIdx) <> 0L

            let rec objectTouchesDirtyCard (heapBase: int64) (cardTableBase: int64) (objPtr: int64) (objSize: int64) : bool =
                let firstCard = cardIndexFor heapBase objPtr
                let lastCard = cardIndexFor heapBase (objPtr + objSize - 1L)
                let mutable ci = firstCard
                let mutable dirty = false
                while ci <= lastCard && not dirty do
                    if isCardDirty cardTableBase ci then dirty <- true
                    ci <- ci + 1L
                dirty

            rewriteRoot32 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (ctxAddr + globalThisOffset)

            let mutable protoIdx = 0L
            while protoIdx < 11L do
                let off =
                    if protoIdx = 0L then functionProtoOffset
                    elif protoIdx = 1L then stringProtoOffset
                    elif protoIdx = 2L then numberProtoOffset
                    elif protoIdx = 3L then booleanProtoOffset
                    elif protoIdx = 4L then arrayProtoOffset
                    elif protoIdx = 5L then typeErrorNullOffset
                    elif protoIdx = 6L then typeErrorUndefinedOffset
                    elif protoIdx = 7L then objectProtoOffset
                    elif protoIdx = 8L then accessorGetterFnOffset
                    elif protoIdx = 9L then accessorThisObjOffset
                    else regexpProtoOffset
                rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (ctxAddr + off)
                protoIdx <- protoIdx + 1L

            let mutable accIdx = 0L
            while accIdx < 3L do
                let off =
                    if accIdx = 0L then accessorSetterFnOffset
                    elif accIdx = 1L then accessorSetterThisObjOffset
                    else accessorSetterValueOffset
                rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (ctxAddr + off)
                accIdx <- accIdx + 1L

            let nativeRootBase = load64i (ctxAddr + nativeRootTableBaseOffset)
            let nativeRootCount = load64i (ctxAddr + nativeRootCountOffset)
            let mutable nri = 0L
            while nri < nativeRootCount do
                rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (nativeRootBase + nri * 8L)
                nri <- nri + 1L

            let mutable rootFrame = load64i (ctxAddr + gcRootSpillBaseOffset)
            while rootFrame <> 0L do
                let prevFrame = load64i rootFrame
                let rootCount = load64i (rootFrame + 8L)
                let mutable gri = 0L
                while gri < rootCount do
                    rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (rootFrame + 16L + gri * 8L)
                    gri <- gri + 1L
                rootFrame <- prevFrame

            let shapeTableBase = load64i (ctxAddr + shapeTableBaseOffset)
            let shapeCount = load64i (ctxAddr + shapeCountOffset)
            let mutable shapeIdx = 0L
            while shapeIdx < shapeCount do
                let blockBase = shapeTableBase + shapeIdx * shapeDescSize
                let mutable descIdx = 0L
                while descIdx < descSlotsPerShapeBlock do
                    rewriteRoot32 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (blockBase + shapeHeaderSize + descIdx * propDescSize + descNameStrOffset)
                    descIdx <- descIdx + 1L
                shapeIdx <- shapeIdx + 1L

            let mutable dirtyScanDone = false
            let mutable youngScanPtr = youngToBase + 8L
            let mutable oldScanPtr = oldAllocStart
            while (not dirtyScanDone) || youngScanPtr < load64i freePtrAddr || oldScanPtr < load64i oldAllocPtrAddr do
                while youngScanPtr < load64i freePtrAddr do
                    let objSize = objectSizeAt youngScanPtr
                    scanObject heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd youngScanPtr
                    youngScanPtr <- youngScanPtr + objSize
                while oldScanPtr < load64i oldAllocPtrAddr do
                    let objSize = objectSizeAt oldScanPtr
                    scanObject heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd oldScanPtr
                    oldScanPtr <- oldScanPtr + objSize
                if not dirtyScanDone then
                    if dirtyCardMin >= 0L && dirtyCardMax >= dirtyCardMin then
                        let dirtyAbsStart = heapBase + (dirtyCardMin <<< 9)
                        let dirtyAbsEnd = heapBase + ((dirtyCardMax + 1L) <<< 9)
                        let mutable oldPtr = oldGenBase
                        while oldPtr < oldAllocStart && oldPtr < dirtyAbsEnd do
                            let objSize = objectSizeAt oldPtr
                            let objEnd = oldPtr + objSize
                            if objSize > 0L && objEnd > dirtyAbsStart && objectTouchesDirtyCard heapBase cardTableBase oldPtr objSize then
                                scanObject heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd oldPtr
                            oldPtr <- objEnd
                    dirtyScanDone <- true

            let icDataBase = load64i (ctxAddr + icDataBaseOffset)
            let icSlotCount = load64i (ctxAddr + icSlotCountOffset)
            let mutable ici = 0L
            while ici < icSlotCount do
                let icAddr = icDataBase + ici * 72L
                store32i icAddr 0 |> ignore
                store32i (icAddr + 4L) 0 |> ignore
                store64i (icAddr + 8L) 0L |> ignore
                store64i (icAddr + 24L) 0L |> ignore
                store64i (icAddr + 40L) 0L |> ignore
                store64i (icAddr + 56L) 0L |> ignore
                ici <- ici + 1L

            let mutable clearCard = 0L
            let clearCardCount = ((oldGenEnd - heapBase) + 511L) >>> 9
            while clearCard < clearCardCount do
                store8i (cardTableBase + clearCard) 0L |> ignore
                clearCard <- clearCard + 1L
            store64i (ctxAddr + dirtyCardMinOffset) -1L |> ignore
            store64i (ctxAddr + dirtyCardMaxOffset) -1L |> ignore

            let freePtr = load64i freePtrAddr
            store64i freePtrAddr freePtr |> ignore
            store64i (ctxAddr + youngFromBaseOffset) youngToBase |> ignore
            store64i (ctxAddr + youngToBaseOffset) youngFromBase |> ignore
            store64i (ctxAddr + allocEndOffset) (youngToBase + youngSize) |> ignore
            freePtr - youngToBase
    @>
    defineBuiltin "gc_collect_minor" quot.Raw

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
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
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
    let heapTagObject = 2L
    let maxPB = int64 MaxPropsPerBlock
    let companionSlots = int64 Js.Object.JsObject.MAX_SLOTS
    let protoNameHash = hashPropertyName "__proto__"
    let protoShadowHash = hashPropertyName "__proto_shadow__"
    let accessorSetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterFn"))
    let accessorSetterThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterThisObj"))
    let accessorSetterValueOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterValue"))
    let proxyTargetOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyTarget"))
    let proxyPropKeyOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyPropKey"))
    let proxyReceiverOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyReceiver"))
    // Shape transition cache: stored in tail of each 32KB shape descriptor
    // Layout at offset 32256: [TransitionCount:i32][pad:i32][Entry0:16B][Entry1:16B]...
    // Each entry: [NameHash:i64][ChildShapeTableIdx:i64]
    let transitionAreaOffsetL = int64 (ShapeDescriptorSize - 16)
    let maxTransitionsL = 0L
    // Max propCount before property descriptors overlap the transition cache area
    // (transitionAreaOffset - headerSize) / propDescSize = (3584 - 16) / 16 = 223
    let maxPropsForTransCacheL = -1L

    let allocPtrOffset = 0L  // ContextOffsets.AllocPtr
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let cardTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CardTableBase"))
    let youngFromBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungFromBase"))
    let youngSizeOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungSize"))
    let oldGenBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldGenBase"))
    let oldGenEndOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldGenEnd"))
    let dirtyCardMinOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DirtyCardMin"))
    let dirtyCardMaxOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DirtyCardMax"))

    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) ->
            // Accessor/proxy dispatch scratch is per-operation state.
            // Start clean so a later sentinel can only observe data written
            // by this exact property set.
            store64i(ctxAddr + accessorSetterFnOffset) 0L |> ignore
            store64i(ctxAddr + accessorSetterThisObjOffset) 0L |> ignore
            store64i(ctxAddr + accessorSetterValueOffset) 0L |> ignore
            store64i(ctxAddr + proxyTargetOffset) 0L |> ignore
            store64i(ctxAddr + proxyPropKeyOffset) 0L |> ignore
            store64i(ctxAddr + proxyReceiverOffset) 0L |> ignore
            // Guard against non-heap receivers (undefined/null/booleans/smis).
            // Avoid crashing on invalid compressed pointers.
            if (obj >>> 32) <> 0L || (obj &&& 7L) <> 0L || obj = 0L || obj >= 0x20000000L then
                value
            else
            // Follow forwarding pointers (tag=7) for relocated arrays/objects
            let mutable rawAbsPtr = obj + QMarkers.heapBase()
            let mutable headerTag = int64 (load32i rawAbsPtr) &&& 0xFFL
            while headerTag = 7L do
                let fwd = int64 (load32i(rawAbsPtr + 4L))
                rawAbsPtr <- fwd + QMarkers.heapBase()
                headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
            let liveObj = rawAbsPtr - QMarkers.heapBase()
            let rec maybeMarkWrite (targetAbsPtr: int64) (storedVal: int64) : int64 =
                if storedVal = 0L || (storedVal &&& 7L) <> 0L then 0L
                else
                    let oldGenBase = load64i(ctxAddr + oldGenBaseOffset)
                    let oldGenEnd = load64i(ctxAddr + oldGenEndOffset)
                    if targetAbsPtr < oldGenBase || targetAbsPtr >= oldGenEnd then 0L
                    else
                        let heapBase2 = load64i(ctxAddr + heapBaseOffset)
                        let childAbs = heapBase2 + storedVal
                        let youngFromBase = load64i(ctxAddr + youngFromBaseOffset)
                        let youngSize = load64i(ctxAddr + youngSizeOffset)
                        if childAbs < youngFromBase || childAbs >= youngFromBase + youngSize then 0L
                        else
                            let cardBase = load64i(ctxAddr + cardTableBaseOffset)
                            let cardIdx = (targetAbsPtr - heapBase2) >>> 9
                            store8i (cardBase + cardIdx) 1 |> ignore
                            let oldMin = load64i(ctxAddr + dirtyCardMinOffset)
                            if oldMin < 0L || cardIdx < oldMin then
                                store64i (ctxAddr + dirtyCardMinOffset) cardIdx |> ignore
                            let oldMax = load64i(ctxAddr + dirtyCardMaxOffset)
                            if oldMax < 0L || cardIdx > oldMax then
                                store64i (ctxAddr + dirtyCardMaxOffset) cardIdx |> ignore
                            0L
            let currentGlobalOff = int64 (load32i(ctxAddr + globalThisOffset))
            let isGlobalThis =
                currentGlobalOff <> 0L &&
                (currentGlobalOff &&& 7L) = 0L &&
                rawAbsPtr = currentGlobalOff + QMarkers.heapBase()
            // Check if target is an array (tag=4) — handle numeric index and length
            if headerTag = 4L then
                let s = Str.open_ (int32 nameStr)
                let strLen = Str.length s
                // Check for "length" assignment
                if strLen = 6L && Str.get s 0L = 108L && Str.get s 1L = 101L && Str.get s 2L = 110L && Str.get s 3L = 103L && Str.get s 4L = 116L && Str.get s 5L = 104L then
                    // Set array length: decode Smi value and update packed header
                    let newLen =
                        if value &&& 7L = 1L then value >>> 3  // Smi
                        else 0L
                    let oldHeader = int64 (load32i rawAbsPtr)
                    let newHeader = (oldHeader &&& 0xFFFFL) ||| (newLen <<< 16)
                    store32i rawAbsPtr (int32 newHeader) |> ignore
                    value
                else
                // Parse numeric index
                let mutable idx = 0L
                let mutable valid = 1L
                let mutable pi = 0L
                if strLen = 0L then valid <- 0L
                while pi < strLen && valid = 1L do
                    let ch = Str.get s pi
                    if ch >= 48L && ch <= 57L then
                        idx <- idx * 10L + (ch - 48L)
                    else valid <- 0L
                    pi <- pi + 1L
                if valid = 1L then
                    // Numeric index: write element
                    let arrLen = (int64 (load32i rawAbsPtr)) >>> 16
                    if idx < arrLen then
                        // In-bounds: write directly
                        maybeMarkWrite rawAbsPtr value |> ignore
                        store32i(rawAbsPtr + 8L + idx * 4L) (int32 value) |> ignore
                    else
                        // Extension write: guard against alloc frontier collisions.
                        // Check if array's current end is at the allocation frontier.
                        // If anything was allocated after the array, we must relocate.
                        let arrEnd = rawAbsPtr + 8L + arrLen * 4L
                        let arrEndAligned = (arrEnd + 7L) &&& ~~~7L
                        let cur = load64i(ctxAddr + allocPtrOffset)
                        if arrEndAligned < cur then
                            // Collision: relocate array to allocation frontier and forward old header.
                            let newLen = idx + 1L
                            let newCap = if newLen < 4L then 8L else newLen * 2L
                            let newArr = Arr.create newCap
                            let mutable ci = 0L
                            while ci < arrLen do
                                Arr.set newArr ci (load32i(rawAbsPtr + 8L + ci * 4L))
                                ci <- ci + 1L
                            // Fill gap between old length and new index with undefined (3)
                            while ci < idx do
                                Arr.set newArr ci 3
                                ci <- ci + 1L
                            // Preserve per-array companion pointer (+4 slot) on relocation.
                            store32i (newArr + 4L) (load32i(rawAbsPtr + 4L)) |> ignore
                            Arr.set newArr idx (int32 value)
                            Arr.setLength newArr newLen
                            let newEnd = newArr + 8L + newCap * 4L
                            let newAligned = (newEnd + 7L) &&& -8L
                            store64i(ctxAddr + allocPtrOffset) newAligned |> ignore
                            store32i rawAbsPtr (int32 7L) |> ignore
                            let newOffset = int32 (newArr - QMarkers.heapBase())
                            store32i (rawAbsPtr + 4L) newOffset |> ignore
                        else
                            // No collision: write in place and grow length.
                            // Fill gap between old length and new index with undefined (3)
                            let mutable fi = arrLen
                            while fi < idx do
                                store32i(rawAbsPtr + 8L + fi * 4L) 3 |> ignore
                                fi <- fi + 1L
                            maybeMarkWrite rawAbsPtr value |> ignore
                            store32i(rawAbsPtr + 8L + idx * 4L) (int32 value) |> ignore
                            let newLen = idx + 1L
                            let oldHeader = int64 (load32i rawAbsPtr)
                            let newHeader = (oldHeader &&& 0xFFFFL) ||| (newLen <<< 16)
                            store32i rawAbsPtr (int32 newHeader) |> ignore
                            let pastEnd = rawAbsPtr + 8L + newLen * 4L
                            let aligned = (pastEnd + 7L) &&& -8L
                            if aligned > cur then
                                store64i(ctxAddr + allocPtrOffset) aligned |> ignore
                    value
                else
                    // Non-numeric key: store on per-array companion object at +4.
                    let companionRaw = int64 (load32i(rawAbsPtr + 4L))
                    let companionOff =
                        if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then companionRaw
                        else
                            let allocPtr = load64i(ctxAddr + allocPtrOffset)
                            let companionSize = (8L + companionSlots * 4L + 7L) &&& ~~~7L
                            let newAllocPtr = allocPtr + companionSize
                            store64i(ctxAddr + allocPtrOffset) newAllocPtr |> ignore
                            let companionHeader = 2L ||| (0x42L <<< 8) ||| (companionSlots <<< 16)
                            store32i(allocPtr) (int32 companionHeader) |> ignore
                            store32i(allocPtr + 4L) 0 |> ignore
                            let mutable czi = 8L
                            while czi < companionSize do
                                store64i (allocPtr + czi) 0L |> ignore
                                czi <- czi + 8L
                            let heapBase = load64i(ctxAddr + heapBaseOffset)
                            let cOff = allocPtr - heapBase
                            store32i(rawAbsPtr + 4L) (int32 cOff) |> ignore
                            cOff
                    // Hash property name
                    let s2 = Str.open_ (int32 nameStr)
                    let strLen2 = Str.length s2
                    let rec hashLoop2 (i2: int64) (h2: int64) : int64 =
                        if i2 < strLen2 then hashLoop2 (i2 + 1L) ((h2 ^^^ (Str.get s2 i2)) * 0x100000001b3L)
                        else h2
                    let hash2 = hashLoop2 0L (~~~0x340d631b7bdddcdaL)
                    let compAbs = companionOff + QMarkers.heapBase()
                    let shapeTableBase2 = load64i(ctxAddr + shapeTableOffset)
                    let compShapeId = int64 (load32i(compAbs + 4L))
                    let compTableIdx = compShapeId >>> 8
                    let compDescAddr = shapeTableBase2 + compTableIdx * shapeDescSize
                    let compPropCount = int64 (load32i(compDescAddr + propCountFieldOffset))
                    let rec scanCompA (blk: int64) (bj: int64) (j: int64) : int64 =
                        if j < compPropCount then
                            if bj >= maxPB then
                                let nextBlk = load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                scanCompA nextBlk 0L j
                            else
                                let desc = blk + shapeHeaderSize + bj * propDescSize
                                if load64i(desc + descNameHashOffset) = hash2 then
                                    let rawSI2 = int64 (load32i(desc + descSlotIndexOffset))
                                    let si = rawSI2 &&& 0xFFFFL
                                    let pFlags2 = (rawSI2 >>> 16) &&& 0xFFL
                                    if (pFlags2 &&& 16L) <> 0L then
                                        let sph2 =
                                            let hh0 = (~~~0x340d631b7bdddcdaL ^^^ 95L) * 0x100000001b3L
                                            let hh1 = (hh0 ^^^ 95L) * 0x100000001b3L
                                            let hh2 = (hh1 ^^^ 115L) * 0x100000001b3L
                                            let hh3 = (hh2 ^^^ 101L) * 0x100000001b3L
                                            let hh4 = (hh3 ^^^ 116L) * 0x100000001b3L
                                            (hh4 ^^^ 95L) * 0x100000001b3L
                                        let s5 = Str.open_ (int32 nameStr)
                                        let sl5 = Str.length s5
                                        let rec shl5 (i5: int64) (h5: int64) : int64 =
                                            if i5 < sl5 then shl5 (i5 + 1L) ((h5 ^^^ (Str.get s5 i5)) * 0x100000001b3L)
                                            else h5
                                        let sHash2 = shl5 0L sph2
                                        let rec findSetterCompA (sb: int64) (sbj: int64) (sj: int64) : int64 =
                                            if sj < compPropCount then
                                                if sbj >= maxPB then
                                                    findSetterCompA (load64i(sb + shapeHeaderSize + maxPB * propDescSize)) 0L sj
                                                else
                                                    let sd2 = sb + shapeHeaderSize + sbj * propDescSize
                                                    if load64i(sd2 + descNameHashOffset) = sHash2 then
                                                        let sSI2 = (int64 (load32i(sd2 + descSlotIndexOffset))) &&& 0xFFFFL
                                                        int64 (load32i(compAbs + 8L + sSI2 * 4L))
                                                    else findSetterCompA sb (sbj + 1L) (sj + 1L)
                                            else int64 (load32i(compAbs + 8L + si * 4L))
                                        let setterFn2 = findSetterCompA compDescAddr 0L 0L
                                        store64i(ctxAddr + accessorSetterFnOffset) setterFn2 |> ignore
                                        store64i(ctxAddr + accessorSetterThisObjOffset) liveObj |> ignore
                                        store64i(ctxAddr + accessorSetterValueOffset) value |> ignore
                                        0x7L
                                    else
                                        maybeMarkWrite compAbs value |> ignore
                                        store32i(compAbs + 8L + si * 4L) (int32 value) |> ignore
                                        value
                                else scanCompA blk (bj + 1L) (j + 1L)
                        else -1L
                    let existingComp = scanCompA compDescAddr 0L 0L
                    if existingComp >= 0L then existingComp
                    else
                        let transAreaBase3 = compDescAddr + transitionAreaOffsetL
                        let transCount3 = int64 (load32i transAreaBase3)
                        let cachedCompIdx =
                            if compPropCount > maxPropsForTransCacheL then -1L
                            else
                            let rec findTransCompA (ti3: int64) : int64 =
                                if ti3 < transCount3 && ti3 < maxTransitionsL then
                                    if load64i(transAreaBase3 + 8L + ti3 * 16L) = hash2 then
                                        load64i(transAreaBase3 + 8L + ti3 * 16L + 8L)
                                    else findTransCompA (ti3 + 1L)
                                else -1L
                            findTransCompA 0L
                        if cachedCompIdx >= 0L then
                            let childShapeId3 = (cachedCompIdx <<< 8) ||| heapTagObject
                            store32i(compAbs + 4L) (int32 childShapeId3) |> ignore
                            let hasProtoSlot3c = int64 (load32i(compDescAddr + flagsFieldOffset)) &&& 1L
                            let slotIdx3c = compPropCount + hasProtoSlot3c
                            maybeMarkWrite compAbs value |> ignore
                            store32i(compAbs + 8L + slotIdx3c * 4L) (int32 value) |> ignore
                            value
                        else
                            let newShapeCounter2 = load64i(ctxAddr + shapeCountOffset)
                            store64i(ctxAddr + shapeCountOffset) (newShapeCounter2 + 1L) |> ignore
                            let newShapeId2 = (newShapeCounter2 <<< 8) ||| heapTagObject
                            let newDescAddr2 = shapeTableBase2 + newShapeCounter2 * shapeDescSize
                            let newPropCount2 = compPropCount + 1L
                            store32i(newDescAddr2 + propCountFieldOffset) (int32 newPropCount2) |> ignore
                            let hasProtoSlot2 = int64 (load32i(compDescAddr + flagsFieldOffset)) &&& 1L
                            let rawSize2 = 8L + (newPropCount2 + hasProtoSlot2) * 4L
                            store32i(newDescAddr2 + objectSizeFieldOffset) (int32 ((rawSize2 + 7L) &&& ~~~7L)) |> ignore
                            let oldFlags2 = int64 (load32i(compDescAddr + flagsFieldOffset))
                            let newFlags2 = oldFlags2
                            store32i(newDescAddr2 + flagsFieldOffset) (int32 newFlags2) |> ignore
                            let oldCellIdx2 = int64 (load32i(compDescAddr + validityCellIdxFieldOffset))
                            if oldCellIdx2 > 0L then
                                store32i(load64i(ctxAddr + validityCellBaseOffset) + oldCellIdx2) 0 |> ignore
                                ()
                            store32i(newDescAddr2 + validityCellIdxFieldOffset) 0 |> ignore
                            let mutable srcBlk2 = compDescAddr
                            let mutable srcJ2 = 0L
                            let mutable dstBlk2 = newDescAddr2
                            let mutable dstJ2 = 0L
                            let mutable ci2 = 0L
                            while ci2 < compPropCount do
                                if srcJ2 >= maxPB then
                                    srcBlk2 <- load64i(srcBlk2 + shapeHeaderSize + maxPB * propDescSize)
                                    srcJ2 <- 0L
                                if dstJ2 >= maxPB then
                                    let ovIdx = load64i(ctxAddr + shapeCountOffset)
                                    store64i(ctxAddr + shapeCountOffset) (ovIdx + 1L) |> ignore
                                    let ovAddr = load64i(ctxAddr + shapeTableOffset) + ovIdx * shapeDescSize
                                    store64i(dstBlk2 + shapeHeaderSize + maxPB * propDescSize) ovAddr |> ignore
                                    store32i(dstBlk2 + shapeHeaderSize + maxPB * propDescSize + descSlotIndexOffset) 0xFFFF |> ignore
                                    dstBlk2 <- ovAddr
                                    dstJ2 <- 0L
                                let srcDesc2 = srcBlk2 + shapeHeaderSize + srcJ2 * propDescSize
                                let dstDesc2 = dstBlk2 + shapeHeaderSize + dstJ2 * propDescSize
                                store64i(dstDesc2 + descNameHashOffset) (load64i(srcDesc2 + descNameHashOffset)) |> ignore
                                store32i(dstDesc2 + descSlotIndexOffset) (load32i(srcDesc2 + descSlotIndexOffset)) |> ignore
                                store32i(dstDesc2 + descNameStrOffset) (load32i(srcDesc2 + descNameStrOffset)) |> ignore
                                srcJ2 <- srcJ2 + 1L
                                dstJ2 <- dstJ2 + 1L
                                ci2 <- ci2 + 1L
                            if dstJ2 >= maxPB then
                                let ovIdx2 = load64i(ctxAddr + shapeCountOffset)
                                store64i(ctxAddr + shapeCountOffset) (ovIdx2 + 1L) |> ignore
                                let ovAddr2 = load64i(ctxAddr + shapeTableOffset) + ovIdx2 * shapeDescSize
                                store64i(dstBlk2 + shapeHeaderSize + maxPB * propDescSize) ovAddr2 |> ignore
                                store32i(dstBlk2 + shapeHeaderSize + maxPB * propDescSize + descSlotIndexOffset) 0xFFFF |> ignore
                                dstBlk2 <- ovAddr2
                                dstJ2 <- 0L
                            let newPropDesc2 = dstBlk2 + shapeHeaderSize + dstJ2 * propDescSize
                            let newSlotIdx2 = compPropCount + hasProtoSlot2
                            store64i(newPropDesc2 + descNameHashOffset) hash2 |> ignore
                            store32i(newPropDesc2 + descSlotIndexOffset) (int32 newSlotIdx2) |> ignore
                            store32i(newPropDesc2 + descNameStrOffset) (int32 nameStr) |> ignore
                            store32i(compAbs + 4L) (int32 newShapeId2) |> ignore
                            maybeMarkWrite compAbs value |> ignore
                            store32i(compAbs + 8L + newSlotIdx2 * 4L) (int32 value) |> ignore
                            if transCount3 < maxTransitionsL && compPropCount <= maxPropsForTransCacheL then
                                store64i(transAreaBase3 + 8L + transCount3 * 16L) hash2 |> ignore
                                store64i(transAreaBase3 + 8L + transCount3 * 16L + 8L) newShapeCounter2 |> ignore
                                store32i transAreaBase3 (int32 (transCount3 + 1L)) |> ignore
                            value

            // Check if target is a function (tag=3) — redirect to companion object
            elif headerTag = 3L then
                // Function: get or create companion object, then set property on it
                let companionRaw = int64 (load32i(rawAbsPtr + 8L))
                let companionOff =
                    if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then companionRaw
                    else
                        // Allocate companion with the runtime default object slot capacity.
                        let allocPtr = load64i(ctxAddr + allocPtrOffset)
                        let companionSize = (8L + companionSlots * 4L + 7L) &&& ~~~7L
                        let newAllocPtr = allocPtr + companionSize
                        store64i(ctxAddr + allocPtrOffset) newAllocPtr |> ignore
                        let companionHeader = 2L ||| (0x42L <<< 8) ||| (companionSlots <<< 16)
                        store32i(allocPtr) (int32 companionHeader) |> ignore
                        store32i(allocPtr + 4L) 0 |> ignore
                        // Zero-initialize all slots so GC doesn't scan garbage
                        let mutable czi = 8L
                        while czi < companionSize do
                            store64i (allocPtr + czi) 0L |> ignore
                            czi <- czi + 8L
                        let heapBase = load64i(ctxAddr + heapBaseOffset)
                        let cOff = allocPtr - heapBase
                        store32i(rawAbsPtr + 8L) (int32 cOff) |> ignore
                        cOff
                // Hash property name
                let s2 = Str.open_ (int32 nameStr)
                let strLen2 = Str.length s2
                let rec hashLoop2 (i2: int64) (h2: int64) : int64 =
                    if i2 < strLen2 then hashLoop2 (i2 + 1L) ((h2 ^^^ (Str.get s2 i2)) * 0x100000001b3L)
                    else h2
                let hash2 = hashLoop2 0L (~~~0x340d631b7bdddcdaL)
                // Set property on companion
                let compAbs = companionOff + QMarkers.heapBase()
                let shapeTableBase2 = load64i(ctxAddr + shapeTableOffset)
                let compShapeId = int64 (load32i(compAbs + 4L))
                let compTableIdx = compShapeId >>> 8
                let compDescAddr = shapeTableBase2 + compTableIdx * shapeDescSize
                let compPropCount = int64 (load32i(compDescAddr + propCountFieldOffset))
                // Check if property exists on companion
                let rec scanComp (blk: int64) (bj: int64) (j: int64) : int64 =
                    if j < compPropCount then
                        if bj >= maxPB then
                            let nextBlk = load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                            scanComp nextBlk 0L j
                        else
                            let desc = blk + shapeHeaderSize + bj * propDescSize
                            if load64i(desc + descNameHashOffset) = hash2 then
                                let rawSI2 = int64 (load32i(desc + descSlotIndexOffset))
                                let si = rawSI2 &&& 0xFFFFL
                                let pFlags2 = (rawSI2 >>> 16) &&& 0xFFL
                                if (pFlags2 &&& 16L) <> 0L then
                                    // Setter on companion: compute __set_ hash and find setter fn
                                    let sph2 =
                                        let hh0 = (~~~0x340d631b7bdddcdaL ^^^ 95L) * 0x100000001b3L
                                        let hh1 = (hh0 ^^^ 95L) * 0x100000001b3L
                                        let hh2 = (hh1 ^^^ 115L) * 0x100000001b3L
                                        let hh3 = (hh2 ^^^ 101L) * 0x100000001b3L
                                        let hh4 = (hh3 ^^^ 116L) * 0x100000001b3L
                                        (hh4 ^^^ 95L) * 0x100000001b3L
                                    let s5 = Str.open_ (int32 nameStr)
                                    let sl5 = Str.length s5
                                    let rec shl5 (i5: int64) (h5: int64) : int64 =
                                        if i5 < sl5 then shl5 (i5 + 1L) ((h5 ^^^ (Str.get s5 i5)) * 0x100000001b3L)
                                        else h5
                                    let sHash2 = shl5 0L sph2
                                    let rec findSetterComp (sb: int64) (sbj: int64) (sj: int64) : int64 =
                                        if sj < compPropCount then
                                            if sbj >= maxPB then
                                                findSetterComp (load64i(sb + shapeHeaderSize + maxPB * propDescSize)) 0L sj
                                            else
                                                let sd2 = sb + shapeHeaderSize + sbj * propDescSize
                                                if load64i(sd2 + descNameHashOffset) = sHash2 then
                                                    let sSI2 = (int64 (load32i(sd2 + descSlotIndexOffset))) &&& 0xFFFFL
                                                    int64 (load32i(compAbs + 8L + sSI2 * 4L))
                                                else findSetterComp sb (sbj + 1L) (sj + 1L)
                                        else int64 (load32i(compAbs + 8L + si * 4L))
                                    let setterFn2 = findSetterComp compDescAddr 0L 0L
                                    store64i(ctxAddr + accessorSetterFnOffset) setterFn2 |> ignore
                                    store64i(ctxAddr + accessorSetterThisObjOffset) obj |> ignore
                                    store64i(ctxAddr + accessorSetterValueOffset) value |> ignore
                                    0x7L
                                else
                                    maybeMarkWrite compAbs value |> ignore
                                    store32i(compAbs + 8L + si * 4L) (int32 value) |> ignore
                                    value
                            else scanComp blk (bj + 1L) (j + 1L)
                    else -1L
                let existingComp = scanComp compDescAddr 0L 0L
                if existingComp >= 0L then existingComp
                else
                    // Check transition cache on companion's parent shape
                    let transAreaBase3 = compDescAddr + transitionAreaOffsetL
                    let transCount3 = int64 (load32i transAreaBase3)
                    let cachedCompIdx =
                        if compPropCount > maxPropsForTransCacheL then -1L
                        else
                        let rec findTransComp (ti3: int64) : int64 =
                            if ti3 < transCount3 && ti3 < maxTransitionsL then
                                if load64i(transAreaBase3 + 8L + ti3 * 16L) = hash2 then
                                    load64i(transAreaBase3 + 8L + ti3 * 16L + 8L)
                                else findTransComp (ti3 + 1L)
                            else -1L
                        findTransComp 0L
                    if cachedCompIdx >= 0L then
                        // Transition cache hit on companion
                        let childShapeId3 = (cachedCompIdx <<< 8) ||| heapTagObject
                        store32i(compAbs + 4L) (int32 childShapeId3) |> ignore
                        let hasProtoSlot3c = int64 (load32i(compDescAddr + flagsFieldOffset)) &&& 1L
                        let slotIdx3c = compPropCount + hasProtoSlot3c
                        maybeMarkWrite compAbs value |> ignore
                        store32i(compAbs + 8L + slotIdx3c * 4L) (int32 value) |> ignore
                        value
                    else
                    // Add new property to companion (cache miss)
                    let newShapeCounter2 = load64i(ctxAddr + shapeCountOffset)
                    store64i(ctxAddr + shapeCountOffset) (newShapeCounter2 + 1L) |> ignore
                    let newShapeId2 = (newShapeCounter2 <<< 8) ||| heapTagObject
                    let newDescAddr2 = shapeTableBase2 + newShapeCounter2 * shapeDescSize
                    let newPropCount2 = compPropCount + 1L
                    store32i(newDescAddr2 + propCountFieldOffset) (int32 newPropCount2) |> ignore
                    let hasProtoSlot2 = int64 (load32i(compDescAddr + flagsFieldOffset)) &&& 1L
                    let rawSize2 = 8L + (newPropCount2 + hasProtoSlot2) * 4L
                    store32i(newDescAddr2 + objectSizeFieldOffset) (int32 ((rawSize2 + 7L) &&& ~~~7L)) |> ignore
                    let oldFlags2 = int64 (load32i(compDescAddr + flagsFieldOffset))
                    let newFlags2 = oldFlags2  // propagate parent flags only
                    store32i(newDescAddr2 + flagsFieldOffset) (int32 newFlags2) |> ignore
                    let oldCellIdx2 = int64 (load32i(compDescAddr + validityCellIdxFieldOffset))
                    if oldCellIdx2 > 0L then
                        store32i(load64i(ctxAddr + validityCellBaseOffset) + oldCellIdx2) 0 |> ignore
                        ()
                    store32i(newDescAddr2 + validityCellIdxFieldOffset) 0 |> ignore
                    // Copy existing descriptors
                    let mutable srcBlk2 = compDescAddr
                    let mutable srcJ2 = 0L
                    let mutable dstBlk2 = newDescAddr2
                    let mutable dstJ2 = 0L
                    let mutable ci2 = 0L
                    while ci2 < compPropCount do
                        if srcJ2 >= maxPB then
                            srcBlk2 <- load64i(srcBlk2 + shapeHeaderSize + maxPB * propDescSize)
                            srcJ2 <- 0L
                        if dstJ2 >= maxPB then
                            let ovIdx = load64i(ctxAddr + shapeCountOffset)
                            store64i(ctxAddr + shapeCountOffset) (ovIdx + 1L) |> ignore
                            let ovAddr = load64i(ctxAddr + shapeTableOffset) + ovIdx * shapeDescSize
                            store64i(dstBlk2 + shapeHeaderSize + maxPB * propDescSize) ovAddr |> ignore
                            store32i(dstBlk2 + shapeHeaderSize + maxPB * propDescSize + descSlotIndexOffset) 0xFFFF |> ignore
                            dstBlk2 <- ovAddr
                            dstJ2 <- 0L
                        let srcDesc2 = srcBlk2 + shapeHeaderSize + srcJ2 * propDescSize
                        let dstDesc2 = dstBlk2 + shapeHeaderSize + dstJ2 * propDescSize
                        store64i(dstDesc2 + descNameHashOffset) (load64i(srcDesc2 + descNameHashOffset)) |> ignore
                        store32i(dstDesc2 + descSlotIndexOffset) (load32i(srcDesc2 + descSlotIndexOffset)) |> ignore
                        store32i(dstDesc2 + descNameStrOffset) (load32i(srcDesc2 + descNameStrOffset)) |> ignore
                        srcJ2 <- srcJ2 + 1L
                        dstJ2 <- dstJ2 + 1L
                        ci2 <- ci2 + 1L
                    // Add new property descriptor
                    if dstJ2 >= maxPB then
                        let ovIdx2 = load64i(ctxAddr + shapeCountOffset)
                        store64i(ctxAddr + shapeCountOffset) (ovIdx2 + 1L) |> ignore
                        let ovAddr2 = load64i(ctxAddr + shapeTableOffset) + ovIdx2 * shapeDescSize
                        store64i(dstBlk2 + shapeHeaderSize + maxPB * propDescSize) ovAddr2 |> ignore
                        store32i(dstBlk2 + shapeHeaderSize + maxPB * propDescSize + descSlotIndexOffset) 0xFFFF |> ignore
                        dstBlk2 <- ovAddr2
                        dstJ2 <- 0L
                    let newPropDesc2 = dstBlk2 + shapeHeaderSize + dstJ2 * propDescSize
                    let newSlotIdx2 = compPropCount + hasProtoSlot2
                    store64i(newPropDesc2 + descNameHashOffset) hash2 |> ignore
                    store32i(newPropDesc2 + descSlotIndexOffset) (int32 newSlotIdx2) |> ignore
                    store32i(newPropDesc2 + descNameStrOffset) (int32 nameStr) |> ignore
                    // Update companion's shape
                    store32i(compAbs + 4L) (int32 newShapeId2) |> ignore
                    // Write value to new slot on companion
                    maybeMarkWrite compAbs value |> ignore
                    store32i(compAbs + 8L + newSlotIdx2 * 4L) (int32 value) |> ignore
                    // Store transition in companion parent's cache
                    if transCount3 < maxTransitionsL && compPropCount <= maxPropsForTransCacheL then
                        store64i(transAreaBase3 + 8L + transCount3 * 16L) hash2 |> ignore
                        store64i(transAreaBase3 + 8L + transCount3 * 16L + 8L) newShapeCounter2 |> ignore
                        store32i transAreaBase3 (int32 (transCount3 + 1L)) |> ignore
                    value
            else

            // Strings (tag=1) and Numbers (tag=0) are immutable primitives — ignore property sets
            if headerTag = 1L || headerTag = 0L then
                value
            else

            // RegExp (tag=6): handle lastIndex directly, ignore other property sets
            if headerTag = 6L then
                let sr = Str.open_ (int32 nameStr)
                let srLen = Str.length sr
                // Check for "lastIndex" (9 chars)
                if srLen = 9L && Str.get sr 0L = 108L && Str.get sr 1L = 97L && Str.get sr 2L = 115L && Str.get sr 3L = 116L && Str.get sr 4L = 73L && Str.get sr 5L = 110L && Str.get sr 6L = 100L && Str.get sr 7L = 101L && Str.get sr 8L = 120L then
                    // Store lastIndex: untag SMI value and write to offset 4
                    let idx = if value &&& 7L = 1L then value >>> 3 else 0L
                    store32i (rawAbsPtr + 4L) (int32 idx) |> ignore
                value
            else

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
            let mutable absPtr = rawAbsPtr  // already followed forwarding pointers
            let curShapeId = int64 (load32i(absPtr + 4L))
            let curTableIdx = curShapeId >>> 8
            let curDescAddr = shapeTableBase + curTableIdx * shapeDescSize
            let curPropCount = int64 (load32i(curDescAddr + propCountFieldOffset))

            // Intercept __proto__ SET: write directly to slot 0 if HAS_PROTO
            let mutable protoWritten = 0L
            if hash = protoNameHash then
                let curFlags = int64 (load32i(curDescAddr + flagsFieldOffset))
                if (curFlags &&& 1L) = 1L then
                    store32i(absPtr + 8L) (int32 value) |> ignore  // slot 0
                    let cellIdx = int64 (load32i(curDescAddr + validityCellIdxFieldOffset))
                    if cellIdx > 0L then
                        let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                        store32i(vcBase + cellIdx) 0 |> ignore
                        ()
                    protoWritten <- 1L
            if protoWritten = 1L then value
            else

            // Check PROXY flag (bit 1 in shape flags)
            let curFlags2 = int64 (load32i(curDescAddr + flagsFieldOffset))
            if (curFlags2 &&& 2L) <> 0L then
                // PROXY SET: dispatch to handler.set trap
                // Proxy slots: [0]=proto, [1]=target, [2]=handler, [3]=getTrap, [4]=setTrap, [5]=hasTrap
                let setTrap = int64 (load32i(absPtr + 24L))  // slot 4
                if setTrap <> 3L && setTrap &&& 7L = 0L && setTrap <> 0L then
                    let target = int64 (load32i(absPtr + 12L))  // slot 1
                    let handler = int64 (load32i(absPtr + 16L))  // slot 2
                    store64i(ctxAddr + accessorSetterFnOffset) setTrap |> ignore
                    store64i(ctxAddr + accessorSetterThisObjOffset) handler |> ignore
                    store64i(ctxAddr + accessorSetterValueOffset) value |> ignore
                    store64i(ctxAddr + proxyTargetOffset) target |> ignore
                    store64i(ctxAddr + proxyPropKeyOffset) nameStr |> ignore
                    store64i(ctxAddr + proxyReceiverOffset) liveObj |> ignore
                    0x7L  // accessor sentinel → triggers setter trampoline
                else
                    3L  // no set trap: undefined
            else

            // Compute hash of "__set_" + property name for setter lookup
            let setterPrefixHash =
                let hc0 = (~~~0x340d631b7bdddcdaL ^^^ 95L) * 0x100000001b3L  // '_'
                let hc1 = (hc0 ^^^ 95L) * 0x100000001b3L  // '_'
                let hc2 = (hc1 ^^^ 115L) * 0x100000001b3L // 's'
                let hc3 = (hc2 ^^^ 101L) * 0x100000001b3L // 'e'
                let hc4 = (hc3 ^^^ 116L) * 0x100000001b3L // 't'
                (hc4 ^^^ 95L) * 0x100000001b3L             // '_'
            // Hash the rest of the original name with the setter prefix
            let s4 = Str.open_ (int32 nameStr)
            let strLen4 = Str.length s4
            let rec setterHashLoop (i4: int64) (h4: int64) : int64 =
                if i4 < strLen4 then
                    setterHashLoop (i4 + 1L) ((h4 ^^^ (Str.get s4 i4)) * 0x100000001b3L)
                else h4
            let setterHash = setterHashLoop 0L setterPrefixHash

            // 3. Check if property already exists (chain-aware scan)
            let rec scanExisting (blk: int64) (bj: int64) (j: int64) : int64 =
                if j < curPropCount then
                    if bj >= maxPB then
                        let nextBlk = load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                        scanExisting nextBlk 0L j
                    else
                        let desc = blk + shapeHeaderSize + bj * propDescSize
                        let h = load64i(desc + descNameHashOffset)
                        if h = hash then
                            let rawSI = int64 (load32i(desc + descSlotIndexOffset))
                            let si = rawSI &&& 0xFFFFL
                            let propFlags = (rawSI >>> 16) &&& 0xFFL
                            if (propFlags &&& 24L) <> 0L then
                                if (propFlags &&& 16L) <> 0L then
                                    // Setter property (bit 4): find setter fn in __set_<name> slot
                                    let rec findSetter (sblk: int64) (sbj: int64) (sj: int64) : int64 =
                                        if sj < curPropCount then
                                            if sbj >= maxPB then
                                                let nextBlk2 = load64i(sblk + shapeHeaderSize + maxPB * propDescSize)
                                                findSetter nextBlk2 0L sj
                                            else
                                                let sd = sblk + shapeHeaderSize + sbj * propDescSize
                                                if load64i(sd + descNameHashOffset) = setterHash then
                                                    let sSI = (int64 (load32i(sd + descSlotIndexOffset))) &&& 0xFFFFL
                                                    int64 (load32i(absPtr + 8L + sSI * 4L))
                                                else findSetter sblk (sbj + 1L) (sj + 1L)
                                        else
                                            // Fallback: if no __set_ slot found, use the main slot value
                                            int64 (load32i(absPtr + 8L + si * 4L))
                                    let setterFn = findSetter curDescAddr 0L 0L
                                    store64i(ctxAddr + accessorSetterFnOffset) setterFn |> ignore
                                    store64i(ctxAddr + accessorSetterThisObjOffset) liveObj |> ignore
                                    store64i(ctxAddr + accessorSetterValueOffset) value |> ignore
                                    0x7L  // accessor sentinel
                                else
                                    // Getter-only property (bit 3): assignment is a no-op in non-strict mode.
                                    value
                            else
                                // Check if property is non-writable (bit 7 = has-flags, bit 0 = writable)
                                if (propFlags &&& 0x80L) <> 0L && (propFlags &&& 1L) = 0L then
                                    value  // non-writable property: silently ignore write
                                else
                                // Normal property: overwrite slot value, invalidate validity cell
                                let slotAddr = absPtr + 8L + si * 4L
                                store32i slotAddr (int32 value) |> ignore
                                let cellIdx = int64 (load32i(curDescAddr + validityCellIdxFieldOffset))
                                if cellIdx > 0L then
                                    let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                                    store32i(vcBase + cellIdx) 0 |> ignore
                                    ()
                                value
                        else scanExisting blk (bj + 1L) (j + 1L)
                else -1L  // not found sentinel
            let existing = scanExisting curDescAddr 0L 0L
            if existing >= 0L then existing
            else
                // 3b. Walk prototype chain looking for setters
                let mutable setterFound = 0L
                let mutable protoDA = curDescAddr
                let mutable protoAbs = absPtr
                let mutable protoWalking = 1L
                while protoWalking > 0L && setterFound = 0L do
                    let protoFlags = int64 (load32i(protoDA + flagsFieldOffset))
                    if (protoFlags &&& 1L) <> 1L then
                        protoWalking <- 0L  // no HAS_PROTO
                    else
                        let protoPC2 = int64 (load32i(protoDA + propCountFieldOffset))
                        let mutable foundProtoProp = 3L
                        let mutable pblk = protoDA
                        let mutable pbj = 0L
                        let mutable ppi = 0L
                        while ppi < protoPC2 && foundProtoProp = 3L do
                            if pbj >= maxPB then
                                pblk <- load64i(pblk + shapeHeaderSize + maxPB * propDescSize)
                                pbj <- 0L
                            let ppd = pblk + shapeHeaderSize + pbj * propDescSize
                            let protoHash = load64i(ppd + descNameHashOffset)
                            if protoHash = protoShadowHash || protoHash = protoNameHash then
                                let rawPSI = int64 (load32i(ppd + descSlotIndexOffset))
                                let psi = rawPSI &&& 0xFFFFL
                                foundProtoProp <- int64 (load32i(protoAbs + 8L + psi * 4L))
                            pbj <- pbj + 1L
                            ppi <- ppi + 1L
                        let rawP =
                            if foundProtoProp <> 3L then foundProtoProp
                            else int64 (load32i(protoAbs + 8L))
                        if (rawP &&& 7L) <> 0L || rawP = 0L then
                            protoWalking <- 0L
                        else
                            let hb = load64i(ctxAddr + heapBaseOffset)
                            let mutable nextAbs = rawP + hb
                            let mutable nextHT = load8i nextAbs
                            while nextHT = 7L do
                                let fwd = int64 (load32i(nextAbs + 4L))
                                nextAbs <- fwd + hb
                                nextHT <- load8i nextAbs
                            if nextHT <> 2L then
                                protoWalking <- 0L
                            else
                                let nextSID = int64 (load32i(nextAbs + 4L))
                                let nextTI = nextSID >>> 8
                                let stBase = load64i(ctxAddr + shapeTableOffset)
                                let nextDescA = stBase + nextTI * shapeDescSize
                                let nextPC = int64 (load32i(nextDescA + propCountFieldOffset))
                                let mutable pb = nextDescA
                                let mutable pj = 0L
                                let mutable pi = 0L
                                while pi < nextPC && setterFound = 0L do
                                    if pj >= maxPB then
                                        pb <- load64i(pb + shapeHeaderSize + maxPB * propDescSize)
                                        pj <- 0L
                                    let pd = pb + shapeHeaderSize + pj * propDescSize
                                    if load64i(pd + descNameHashOffset) = hash then
                                        let rawSI3 = int64 (load32i(pd + descSlotIndexOffset))
                                        let si3 = rawSI3 &&& 0xFFFFL
                                        let pf3 = (rawSI3 >>> 16) &&& 0xFFL
                                        if (pf3 &&& 16L) <> 0L then
                                            // Find setter fn via __set_ hash scan on proto
                                            let rec findSetterProto (spb: int64) (spj: int64) (spi: int64) : int64 =
                                                if spi < nextPC then
                                                    if spj >= maxPB then
                                                        findSetterProto (load64i(spb + shapeHeaderSize + maxPB * propDescSize)) 0L spi
                                                    else
                                                        let spd = spb + shapeHeaderSize + spj * propDescSize
                                                        if load64i(spd + descNameHashOffset) = setterHash then
                                                            let sSI3 = (int64 (load32i(spd + descSlotIndexOffset))) &&& 0xFFFFL
                                                            int64 (load32i(nextAbs + 8L + sSI3 * 4L))
                                                        else findSetterProto spb (spj + 1L) (spi + 1L)
                                                else int64 (load32i(nextAbs + 8L + si3 * 4L))
                                            let setterFn3 = findSetterProto nextDescA 0L 0L
                                            store64i(ctxAddr + accessorSetterFnOffset) setterFn3 |> ignore
                                            store64i(ctxAddr + accessorSetterThisObjOffset) liveObj |> ignore
                                            store64i(ctxAddr + accessorSetterValueOffset) value |> ignore
                                            setterFound <- 0x7L
                                    pj <- pj + 1L
                                    pi <- pi + 1L
                                if setterFound = 0L then
                                    protoAbs <- nextAbs
                                    protoDA <- nextDescA
                if setterFound <> 0L then setterFound
                else
                // Check NON_EXTENSIBLE flag (bit 2 in shape flags) - prevent adding new properties
                let curFlags3 = int64 (load32i(curDescAddr + flagsFieldOffset))
                if (curFlags3 &&& 4L) <> 0L then value  // non-extensible: silently ignore new property
                else
                // 4. Check shape transition cache on parent shape
                // Skip if propCount > maxPropsForTransCacheL (descriptors overlap transition area)
                let transAreaBase = curDescAddr + transitionAreaOffsetL
                let transCount = int64 (load32i transAreaBase)
                let cachedChildIdx =
                    if curPropCount > maxPropsForTransCacheL then -1L
                    else
                    let rec findTransition (ti: int64) : int64 =
                        if ti < transCount && ti < maxTransitionsL then
                            if load64i(transAreaBase + 8L + ti * 16L) = hash then
                                load64i(transAreaBase + 8L + ti * 16L + 8L)
                            else findTransition (ti + 1L)
                        else -1L
                    findTransition 0L
                if cachedChildIdx >= 0L then
                    // Transition cache hit: reuse existing child shape
                    let childShapeId = (cachedChildIdx <<< 8) ||| heapTagObject
                    let oldCellIdxC = int64 (load32i(curDescAddr + validityCellIdxFieldOffset))
                    if oldCellIdxC > 0L then
                        store32i(load64i(ctxAddr + validityCellBaseOffset) + oldCellIdxC) 0 |> ignore
                        ()
                    let hasProtoSlotC = int64 (load32i(curDescAddr + flagsFieldOffset)) &&& 1L
                    let slotIdxC = curPropCount + hasProtoSlotC
                    // Relocate object if slot exceeds allocated capacity
                    let curCapC = (int64 (load32i absPtr)) >>> 16
                    if slotIdxC >= curCapC then
                        let newCapC = if curCapC * 2L > slotIdxC + 1L then curCapC * 2L else slotIdxC + 17L
                        let newObjSizeC = (8L + newCapC * 4L + 7L) &&& ~~~7L
                        let oldObjSizeC = 8L + curCapC * 4L
                        let newAbsPtrC = load64i(ctxAddr + allocPtrOffset)
                        let mutable rci = 0L
                        while rci < oldObjSizeC do
                            store32i(newAbsPtrC + rci) (load32i(absPtr + rci)) |> ignore
                            rci <- rci + 4L
                        while rci < newObjSizeC do
                            store32i(newAbsPtrC + rci) 0 |> ignore
                            rci <- rci + 4L
                        store32i newAbsPtrC (int32 (2L ||| (0x42L <<< 8) ||| (newCapC <<< 16))) |> ignore
                        store32i absPtr 7 |> ignore
                        let newOffC = int32 (newAbsPtrC - load64i(ctxAddr + heapBaseOffset))
                        store32i(absPtr + 4L) newOffC |> ignore
                        if isGlobalThis then
                            store32i(ctxAddr + globalThisOffset) newOffC |> ignore
                        store64i(ctxAddr + allocPtrOffset) (newAbsPtrC + newObjSizeC) |> ignore
                        absPtr <- newAbsPtrC
                    store32i(absPtr + 4L) (int32 childShapeId) |> ignore
                    store32i(absPtr + 8L + slotIdxC * 4L) (int32 value) |> ignore
                    value
                else
                // 5. Transition cache miss: create new shape
                let newShapeCounter = load64i(ctxAddr + shapeCountOffset)
                store64i(ctxAddr + shapeCountOffset) (newShapeCounter + 1L) |> ignore
                let newShapeId = (newShapeCounter <<< 8) ||| heapTagObject

                let newDescAddr = shapeTableBase + newShapeCounter * shapeDescSize
                let newPropCount = curPropCount + 1L
                store32i(newDescAddr + propCountFieldOffset) (int32 newPropCount) |> ignore
                let hasProtoSlot = int64 (load32i(curDescAddr + flagsFieldOffset)) &&& 1L
                let rawSize = 8L + (newPropCount + hasProtoSlot) * 4L
                let objSize = (rawSize + 7L) &&& ~~~7L
                store32i(newDescAddr + objectSizeFieldOffset) (int32 objSize) |> ignore

                // Propagate flags from old shape (HAS_PROTO is set only at shape creation)
                let oldFlags = int64 (load32i(curDescAddr + flagsFieldOffset))
                let newFlags = oldFlags
                store32i(newDescAddr + flagsFieldOffset) (int32 newFlags) |> ignore

                // Invalidate old shape's validity cell
                let oldCellIdx = int64 (load32i(curDescAddr + validityCellIdxFieldOffset))
                if oldCellIdx > 0L then
                    let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                    store32i(vcBase + oldCellIdx) 0 |> ignore
                    ()

                store32i(newDescAddr + validityCellIdxFieldOffset) 0 |> ignore

                // Copy existing descriptors (chain-aware: read from old, write to new)
                // Property flags are embedded in SlotIndex upper bits, copied automatically
                let mutable srcBlk = curDescAddr
                let mutable srcJ = 0L
                let mutable dstBlk = newDescAddr
                let mutable dstJ = 0L
                let mutable ci = 0L
                while ci < curPropCount do
                    if srcJ >= maxPB then
                        srcBlk <- load64i(srcBlk + shapeHeaderSize + maxPB * propDescSize)
                        srcJ <- 0L
                    if dstJ >= maxPB then
                        // Allocate overflow block for new shape
                        let ovIdx = load64i(ctxAddr + shapeCountOffset)
                        store64i(ctxAddr + shapeCountOffset) (ovIdx + 1L) |> ignore
                        let ovAddr = load64i(ctxAddr + shapeTableOffset) + ovIdx * shapeDescSize
                        let linkDesc = dstBlk + shapeHeaderSize + maxPB * propDescSize
                        store64i linkDesc ovAddr |> ignore
                        store32i(linkDesc + descSlotIndexOffset) 0xFFFF |> ignore
                        dstBlk <- ovAddr
                        dstJ <- 0L
                    let srcDesc = srcBlk + shapeHeaderSize + srcJ * propDescSize
                    let dstDesc = dstBlk + shapeHeaderSize + dstJ * propDescSize
                    store64i(dstDesc + descNameHashOffset) (load64i(srcDesc + descNameHashOffset)) |> ignore
                    store32i(dstDesc + descSlotIndexOffset) (load32i(srcDesc + descSlotIndexOffset)) |> ignore
                    store32i(dstDesc + descNameStrOffset) (load32i(srcDesc + descNameStrOffset)) |> ignore
                    srcJ <- srcJ + 1L
                    dstJ <- dstJ + 1L
                    ci <- ci + 1L

                // Add new property descriptor (may need overflow block)
                if dstJ >= maxPB then
                    let ovIdx2 = load64i(ctxAddr + shapeCountOffset)
                    store64i(ctxAddr + shapeCountOffset) (ovIdx2 + 1L) |> ignore
                    let ovAddr2 = load64i(ctxAddr + shapeTableOffset) + ovIdx2 * shapeDescSize
                    let linkDesc2 = dstBlk + shapeHeaderSize + maxPB * propDescSize
                    store64i linkDesc2 ovAddr2 |> ignore
                    store32i(linkDesc2 + descSlotIndexOffset) 0xFFFF |> ignore
                    dstBlk <- ovAddr2
                    dstJ <- 0L

                let newPropDesc = dstBlk + shapeHeaderSize + dstJ * propDescSize
                let newSlotIdx = curPropCount + hasProtoSlot
                store64i(newPropDesc + descNameHashOffset) hash |> ignore
                store32i(newPropDesc + descSlotIndexOffset) (int32 newSlotIdx) |> ignore
                store32i(newPropDesc + descNameStrOffset) (int32 nameStr) |> ignore

                // Relocate object if slot exceeds allocated capacity
                let curCapN = (int64 (load32i absPtr)) >>> 16
                if newSlotIdx >= curCapN then
                    let newCapN = if curCapN * 2L > newSlotIdx + 1L then curCapN * 2L else newSlotIdx + 17L
                    let newObjSizeN = (8L + newCapN * 4L + 7L) &&& ~~~7L
                    let oldObjSizeN = 8L + curCapN * 4L
                    let newAbsPtrN = load64i(ctxAddr + allocPtrOffset)
                    let mutable rci2 = 0L
                    while rci2 < oldObjSizeN do
                        store32i(newAbsPtrN + rci2) (load32i(absPtr + rci2)) |> ignore
                        rci2 <- rci2 + 4L
                    while rci2 < newObjSizeN do
                        store32i(newAbsPtrN + rci2) 0 |> ignore
                        rci2 <- rci2 + 4L
                    store32i newAbsPtrN (int32 (2L ||| (0x42L <<< 8) ||| (newCapN <<< 16))) |> ignore
                    store32i absPtr 7 |> ignore
                    let newOffN = int32 (newAbsPtrN - load64i(ctxAddr + heapBaseOffset))
                    store32i(absPtr + 4L) newOffN |> ignore
                    if isGlobalThis then
                        store32i(ctxAddr + globalThisOffset) newOffN |> ignore
                    store64i(ctxAddr + allocPtrOffset) (newAbsPtrN + newObjSizeN) |> ignore
                    absPtr <- newAbsPtrN

                // Update object's shape
                store32i(absPtr + 4L) (int32 newShapeId) |> ignore

                // Write value to new slot
                let slotAddr = absPtr + 8L + newSlotIdx * 4L
                store32i slotAddr (int32 value) |> ignore

                // Store transition in parent's cache (skip if descriptors overlap transition area)
                if transCount < maxTransitionsL && curPropCount <= maxPropsForTransCacheL then
                    store64i(transAreaBase + 8L + transCount * 16L) hash |> ignore
                    store64i(transAreaBase + 8L + transCount * 16L + 8L) newShapeCounter |> ignore
                    store32i transAreaBase (int32 (transCount + 1L)) |> ignore

                value
    @>
    defineBuiltin "obj_set_prop" quot.Raw

/// Marker for shared object/prototype-chain named lookup.
let objGetShapeChain (startAbs: int64) (nameHash: int64) (receiver: int64) : int64 = failwith "builtin"
let objGetProtoByName (protoObj: int64) (receiver: int64) (nameStr: int64) : int64 = failwith "builtin"
let objGetArrayByName (obj: int64) (nameStr: int64) : int64 = failwith "builtin"
let objGetFunctionByName (obj: int64) (nameStr: int64) : int64 = failwith "builtin"

let registerObjGetByNameMarkers () =
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objGetShapeChain @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objGetProtoByName @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objGetArrayByName @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objGetFunctionByName @>)

let createObjGetShapeChainBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let maxPB = int64 MaxPropsPerBlock
    let accessorGetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorGetterFn"))
    let accessorThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorThisObj"))
    let protoShadowHash = hashPropertyName "__proto_shadow__"
    let protoHash = hashPropertyName "__proto__"

    let quot = <@
        fun (startAbs: int64) (nameHash: int64) (receiver: int64) ->
            let hb = load64i(ctxAddr + heapBaseOffset)
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let mutable curAbs = startAbs
            let mutable result = 3L
            let mutable isGetter = 0L
            let mutable walking = 1L
            while walking > 0L do
                let shapeId = int64 (load32i(curAbs + 4L))
                let descAddr = shapeTableBase + (shapeId >>> 8) * shapeDescSize
                let propCount = int64 (load32i(descAddr + propCountFieldOffset))
                let mutable found = -1L
                let mutable blk = descAddr
                let mutable bj = 0L
                let mutable pi = 0L
                while pi < propCount && found < 0L do
                    if bj >= maxPB then
                        blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                        bj <- 0L
                    let pd = blk + shapeHeaderSize + bj * propDescSize
                    if load64i(pd + descNameHashOffset) = nameHash then
                        let rawSI = int64 (load32i(pd + descSlotIndexOffset))
                        let si = rawSI &&& 0xFFFFL
                        let propFlags = (rawSI >>> 16) &&& 0xFFL
                        let sv = int64 (load32i(curAbs + 8L + si * 4L))
                        if sv = 7L then
                            found <- 3L
                        else
                            found <- sv
                            if (propFlags &&& 8L) <> 0L then
                                isGetter <- 1L
                    else
                        bj <- bj + 1L
                        pi <- pi + 1L
                if found >= 0L then
                    result <- found
                    walking <- 0L
                else
                    let curFlags = int64 (load32i(descAddr + flagsFieldOffset))
                    if (curFlags &&& 1L) <> 1L then
                        walking <- 0L
                    else
                        let mutable foundProtoProp = 3L
                        let mutable pblk = descAddr
                        let mutable pbj = 0L
                        let mutable ppi = 0L
                        while ppi < propCount && foundProtoProp = 3L do
                            if pbj >= maxPB then
                                pblk <- load64i(pblk + shapeHeaderSize + maxPB * propDescSize)
                                pbj <- 0L
                            let ppd = pblk + shapeHeaderSize + pbj * propDescSize
                            let protoNameHash = load64i(ppd + descNameHashOffset)
                            if protoNameHash = protoShadowHash || protoNameHash = protoHash then
                                let rawPSI = int64 (load32i(ppd + descSlotIndexOffset))
                                let psi = rawPSI &&& 0xFFFFL
                                foundProtoProp <- int64 (load32i(curAbs + 8L + psi * 4L))
                            pbj <- pbj + 1L
                            ppi <- ppi + 1L
                        let rawP =
                            if foundProtoProp <> 3L then foundProtoProp
                            else int64 (load32i(curAbs + 8L))
                        let signBit = rawP &&& 0x80000000L
                        let pVal = if signBit > 0L then rawP ||| 0xFFFFFFFF00000000L else rawP
                        if (pVal &&& 7L) <> 0L || pVal = 0L then
                            walking <- 0L
                        else
                            curAbs <- pVal + hb
            if isGetter <> 0L then
                store64i(ctxAddr + accessorGetterFnOffset) result |> ignore
                store64i(ctxAddr + accessorThisObjOffset) receiver |> ignore
                0x7L
            else
                result
    @>
    defineBuiltin "objGetShapeChain" quot.Raw

let createObjGetProtoByNameBuiltin (_ctxAddr: int64) : Builtin =
    let quot = <@
        fun (protoObj: int64) (receiver: int64) (nameStr: int64) ->
            if protoObj <> 0L && (protoObj &&& 7L) = 0L then
                let s = Str.open_ (int32 nameStr)
                let strLen = Str.length s
                let rec hashLoop (i: int64) (h: int64) : int64 =
                    if i < strLen then
                        let ch = Str.get s i
                        let h' = (h ^^^ ch) * 0x100000001b3L
                        hashLoop (i + 1L) h'
                    else h
                let hash = hashLoop 0L (~~~0x340d631b7bdddcdaL)
                objGetShapeChain (protoObj + QMarkers.heapBase()) hash receiver
            else
                3L
    @>
    defineBuiltin "objGetProtoByName" quot.Raw

let createObjGetArrayByNameBuiltin (ctxAddr: int64) : Builtin =
    let arrayProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ArrayProtoAddr"))
    let maxPB = int64 MaxPropsPerBlock
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let quot = <@
        fun (obj: int64) (nameStr: int64) ->
            let absPtr = obj + QMarkers.heapBase()
            let arrObj = Arr.open_ (int32 obj)
            let arrLen = Arr.length arrObj
            let s = Str.open_ (int32 nameStr)
            let strLen = Str.length s
            if strLen = 6L && Str.get s 0L = 108L && Str.get s 1L = 101L && Str.get s 2L = 110L && Str.get s 3L = 103L && Str.get s 4L = 116L && Str.get s 5L = 104L then
                int64 (mkSmi (int32 arrLen))
            else
                let mutable idx = 0L
                let mutable valid = 1L
                let mutable pi = 0L
                if strLen = 0L then valid <- 0L
                while pi < strLen && valid = 1L do
                    let ch = Str.get s pi
                    if ch >= 48L && ch <= 57L then
                        idx <- idx * 10L + (ch - 48L)
                    else valid <- 0L
                    pi <- pi + 1L
                if valid = 1L && idx < arrLen then
                    let elemVal = int64 (Arr.get arrObj idx)
                    if elemVal = 7L then 3L else elemVal
                else
                    let rec hashLoop2 (i: int64) (h: int64) : int64 =
                        if i < strLen then
                            let ch = Str.get s i
                            let h' = (h ^^^ ch) * 0x100000001b3L
                            hashLoop2 (i + 1L) h'
                        else h
                    let hash2 = hashLoop2 0L (~~~0x340d631b7bdddcdaL)
                    let mutable expVal = 3L
                    let companionRaw = int64 (load32i(absPtr + 4L))
                    if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                        let compAbs = companionRaw + QMarkers.heapBase()
                        let shapeIdC = int64 (load32i(compAbs + 4L))
                        let tableIndexC = shapeIdC >>> 8
                        let shapeTableBaseC = load64i(ctxAddr + shapeTableOffset)
                        let descAddrC = shapeTableBaseC + tableIndexC * shapeDescSize
                        let propCountC = int64 (load32i(descAddrC + propCountFieldOffset))
                        let mutable blkC = descAddrC
                        let mutable bjC = 0L
                        let mutable ciC = 0L
                        while ciC < propCountC && expVal = 3L do
                            if bjC >= maxPB then
                                blkC <- load64i(blkC + shapeHeaderSize + maxPB * propDescSize)
                                bjC <- 0L
                            let pdC = blkC + shapeHeaderSize + bjC * propDescSize
                            if load64i(pdC + descNameHashOffset) = hash2 then
                                let siC = (int64 (load32i(pdC + descSlotIndexOffset))) &&& 0xFFFFL
                                let vv = int64 (load32i(compAbs + 8L + siC * 4L))
                                expVal <- if vv = 7L then 3L else vv
                            else
                                bjC <- bjC + 1L
                                ciC <- ciC + 1L
                    if expVal <> 3L then expVal
                    else
                        let arrProtoOff = load64i(ctxAddr + arrayProtoOffset)
                        if arrProtoOff <> 0L && (arrProtoOff &&& 7L) = 0L then
                            objGetShapeChain (arrProtoOff + QMarkers.heapBase()) hash2 obj
                        else 3L
    @>
    defineBuiltin "objGetArrayByName" quot.Raw

let createObjGetFunctionByNameBuiltin (ctxAddr: int64) : Builtin =
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let functionProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("FunctionProtoAddr"))
    let objectProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ObjectProtoAddr"))
    let allocPtrOffset = 0L
    let protoCtorShapeId = int64 (Js.Object.Shape.registry.ProtoCtorShape.Id)
    let funcProtoCompShapeId = int64 (Js.Object.Shape.registry.FuncProtoCompanionShape.Id)
    let companionSlots = int64 Js.Object.JsObject.MAX_SLOTS
    let companionObjSize = (8L + companionSlots * 4L + 7L) &&& ~~~7L
    let prototypeHash = hashPropertyName "prototype"
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let objectSizeFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let validityCellIdxFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let transitionAreaOffsetL = int64 (ShapeDescriptorSize - 16)
    let maxTransitionsL = 0L
    let maxPropsForTransCacheL = -1L
    let quot = <@
        fun (obj: int64) (nameStr: int64) ->
            let absPtr = obj + QMarkers.heapBase()
            let s = Str.open_ (int32 nameStr)
            let strLen = Str.length s
            let rec hashLoop3 (i3: int64) (h3: int64) : int64 =
                if i3 < strLen then hashLoop3 (i3 + 1L) ((h3 ^^^ (Str.get s i3)) * 0x100000001b3L)
                else h3
            let hash3 = hashLoop3 0L (~~~0x340d631b7bdddcdaL)
            let companionRaw = int64 (load32i(absPtr + 8L))
            if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                let hb = load64i(ctxAddr + heapBaseOffset)
                let targetPtr = companionRaw + hb
                let chainResult = objGetShapeChain targetPtr hash3 obj
                if chainResult <> 3L then
                    chainResult
                elif hash3 <> prototypeHash then
                    let fnProtoRaw = load64i(ctxAddr + functionProtoOffset)
                    if fnProtoRaw <> 0L && (fnProtoRaw &&& 7L) = 0L then
                        let fnRes = objGetShapeChain (fnProtoRaw + hb) hash3 obj
                        if fnRes <> 3L then fnRes
                        else
                            let objProtoRaw = load64i(ctxAddr + objectProtoOffset)
                            if objProtoRaw = 0L || (objProtoRaw &&& 7L) <> 0L then 3L
                            else objGetShapeChain (objProtoRaw + hb) hash3 obj
                    else 3L
                else
                    let protoAllocPtr = load64i(ctxAddr + allocPtrOffset)
                    store32i protoAllocPtr (int32 (2L ||| (0x42L <<< 8) ||| (126L <<< 16))) |> ignore
                    store32i (protoAllocPtr + 4L) (int32 protoCtorShapeId) |> ignore
                    let mutable pzi = 8L
                    while pzi < 512L do
                        store64i (protoAllocPtr + pzi) 0L |> ignore
                        pzi <- pzi + 8L
                    let objProtoVal = load64i(ctxAddr + objectProtoOffset)
                    if objProtoVal <> 0L then store32i (protoAllocPtr + 8L) (int32 objProtoVal) |> ignore
                    else store32i (protoAllocPtr + 8L) 2 |> ignore
                    store32i (protoAllocPtr + 12L) (int32 obj) |> ignore
                    let hb = load64i(ctxAddr + heapBaseOffset)
                    let protoObjOff = protoAllocPtr - hb
                    store64i(ctxAddr + allocPtrOffset) (protoAllocPtr + 512L) |> ignore
                    let compShapeId = int64 (load32i(targetPtr + 4L))
                    let stBase = load64i(ctxAddr + shapeTableOffset)
                    let compDescAddr = stBase + (compShapeId >>> 8) * shapeDescSize
                    let compPropCount = int64 (load32i(compDescAddr + propCountFieldOffset))
                    let compFlags = int64 (load32i(compDescAddr + flagsFieldOffset))
                    let hasProtoSlot = compFlags &&& 1L
                    let newSlotIdx = compPropCount + hasProtoSlot
                    let transArea = compDescAddr + transitionAreaOffsetL
                    let transCount = int64 (load32i transArea)
                    let mutable cachedIdx = -1L
                    if compPropCount <= maxPropsForTransCacheL then
                        let mutable ti = 0L
                        while ti < transCount && ti < maxTransitionsL && cachedIdx < 0L do
                            if load64i(transArea + 8L + ti * 16L) = prototypeHash then
                                cachedIdx <- load64i(transArea + 8L + ti * 16L + 8L)
                            ti <- ti + 1L
                    if cachedIdx >= 0L then
                        store32i(targetPtr + 4L) (int32 ((cachedIdx <<< 8) ||| 2L)) |> ignore
                        store32i(targetPtr + 8L + newSlotIdx * 4L) (int32 protoObjOff) |> ignore
                    else
                        let newSC = load64i(ctxAddr + shapeCountOffset)
                        store64i(ctxAddr + shapeCountOffset) (newSC + 1L) |> ignore
                        let newDescAddr = stBase + newSC * shapeDescSize
                        store32i(newDescAddr + propCountFieldOffset) (int32 (compPropCount + 1L)) |> ignore
                        let rawSz = 8L + (compPropCount + 1L + hasProtoSlot) * 4L
                        store32i(newDescAddr + objectSizeFieldOffset) (int32 ((rawSz + 7L) &&& ~~~7L)) |> ignore
                        store32i(newDescAddr + flagsFieldOffset) (int32 compFlags) |> ignore
                        store32i(newDescAddr + validityCellIdxFieldOffset) 0 |> ignore
                        let mutable cpI = 0L
                        while cpI < compPropCount do
                            let srcDE = compDescAddr + shapeHeaderSize + cpI * propDescSize
                            let dstDE = newDescAddr + shapeHeaderSize + cpI * propDescSize
                            store64i(dstDE + descNameHashOffset) (load64i(srcDE + descNameHashOffset)) |> ignore
                            store32i(dstDE + descSlotIndexOffset) (load32i(srcDE + descSlotIndexOffset)) |> ignore
                            store32i(dstDE + descNameStrOffset) (load32i(srcDE + descNameStrOffset)) |> ignore
                            cpI <- cpI + 1L
                        let newPDE = newDescAddr + shapeHeaderSize + compPropCount * propDescSize
                        store64i(newPDE + descNameHashOffset) prototypeHash |> ignore
                        store32i(newPDE + descSlotIndexOffset) (int32 newSlotIdx) |> ignore
                        store32i(newPDE + descNameStrOffset) 0 |> ignore
                        store32i(targetPtr + 4L) (int32 ((newSC <<< 8) ||| 2L)) |> ignore
                        store32i(targetPtr + 8L + newSlotIdx * 4L) (int32 protoObjOff) |> ignore
                    protoObjOff
            elif hash3 = prototypeHash then
                let protoAllocPtr = load64i(ctxAddr + allocPtrOffset)
                store32i protoAllocPtr (int32 (2L ||| (0x42L <<< 8) ||| (126L <<< 16))) |> ignore
                store32i (protoAllocPtr + 4L) (int32 protoCtorShapeId) |> ignore
                let mutable pzi = 8L
                while pzi < 512L do
                    store64i (protoAllocPtr + pzi) 0L |> ignore
                    pzi <- pzi + 8L
                let objProtoVal = load64i(ctxAddr + objectProtoOffset)
                if objProtoVal <> 0L then store32i (protoAllocPtr + 8L) (int32 objProtoVal) |> ignore
                else store32i (protoAllocPtr + 8L) 2 |> ignore
                store32i (protoAllocPtr + 12L) (int32 obj) |> ignore
                let hb = load64i(ctxAddr + heapBaseOffset)
                let protoObjOff = protoAllocPtr - hb
                let afterProto = protoAllocPtr + 512L
                store32i afterProto (int32 (2L ||| (0x42L <<< 8) ||| (companionSlots <<< 16))) |> ignore
                store32i (afterProto + 4L) (int32 funcProtoCompShapeId) |> ignore
                let mutable czi = 8L
                while czi < companionObjSize do
                    store64i (afterProto + czi) 0L |> ignore
                    czi <- czi + 8L
                store32i (afterProto + 8L) (int32 protoObjOff) |> ignore
                let compOff = afterProto - hb
                store32i (absPtr + 8L) (int32 compOff) |> ignore
                store64i(ctxAddr + allocPtrOffset) (afterProto + companionObjSize) |> ignore
                protoObjOff
            else
                let fnProtoRaw = load64i(ctxAddr + functionProtoOffset)
                if fnProtoRaw = 0L || (fnProtoRaw &&& 7L) <> 0L then 3L
                else
                    let hb = load64i(ctxAddr + heapBaseOffset)
                    let fnRes = objGetShapeChain (fnProtoRaw + hb) hash3 obj
                    if fnRes <> 3L then fnRes
                    else
                        let objProtoRaw = load64i(ctxAddr + objectProtoOffset)
                        if objProtoRaw = 0L || (objProtoRaw &&& 7L) <> 0L then 3L
                        else objGetShapeChain (objProtoRaw + hb) hash3 obj
    @>
    defineBuiltin "objGetFunctionByName" quot.Raw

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
    let arrayProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ArrayProtoAddr"))
    let functionProtoOffset3 = int64 (Marshal.OffsetOf<RuntimeContext>("FunctionProtoAddr"))
    let regexpProtoOffset3 = int64 (Marshal.OffsetOf<RuntimeContext>("RegExpProtoAddr"))
    let stringProtoOffset3 = int64 (Marshal.OffsetOf<RuntimeContext>("StringProtoAddr"))
    let numberProtoOffset3 = int64 (Marshal.OffsetOf<RuntimeContext>("NumberProtoAddr"))
    let booleanProtoOffset3 = int64 (Marshal.OffsetOf<RuntimeContext>("BooleanProtoAddr"))
    let prototypeHash3 = hashPropertyName "prototype"
    let protoShadowHash3 = hashPropertyName "__proto_shadow__"
    let protoHash3 = hashPropertyName "__proto__"
    let objectProtoOffset3 = int64 (Marshal.OffsetOf<RuntimeContext>("ObjectProtoAddr"))
    let allocPtrOffset3 = 0L
    let protoBaseShapeId3 = int64 (Js.Object.Shape.registry.ProtoBaseShape.Id)
    let protoCtorShapeId3 = int64 (Js.Object.Shape.registry.ProtoCtorShape.Id)
    let funcProtoCompShapeId3 = int64 (Js.Object.Shape.registry.FuncProtoCompanionShape.Id)
    let companionSlots3 = int64 Js.Object.JsObject.MAX_SLOTS
    let companionObjSize3 = (8L + companionSlots3 * 4L + 7L) &&& ~~~7L
    let maxPB = int64 MaxPropsPerBlock
    let accessorGetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorGetterFn"))
    let accessorThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorThisObj"))
    let proxyTargetOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyTarget"))
    let proxyPropKeyOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyPropKey"))
    let proxyReceiverOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyReceiver"))
    let shapeCountOffset3 = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let objectSizeFieldOffset3 = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let descNameStrOffset3 = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let validityCellIdxFieldOffset3 = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let transitionAreaOffsetL3 = int64 (ShapeDescriptorSize - 16)
    let maxTransitionsL3 = 0L
    let maxPropsForTransCacheL3 = -1L

    let quot = <@
        fun (obj: int64) (nameStr: int64) ->
            // Accessor/proxy dispatch scratch is per-operation state.
            // Start clean so any accessor sentinel returned from this lookup
            // always pairs with live getter/proxy context from this exact get.
            store64i(ctxAddr + accessorGetterFnOffset) 0L |> ignore
            store64i(ctxAddr + accessorThisObjOffset) 0L |> ignore
            store64i(ctxAddr + proxyTargetOffset) 0L |> ignore
            store64i(ctxAddr + proxyPropKeyOffset) 0L |> ignore
            store64i(ctxAddr + proxyReceiverOffset) 0L |> ignore
            let tag = obj &&& 7L
            if tag = 1L then
                let numProtoOff = load64i(ctxAddr + numberProtoOffset3)
                objGetProtoByName numProtoOff obj nameStr
            elif tag = 4L || tag = 5L then
                let boolProtoOff = load64i(ctxAddr + booleanProtoOffset3)
                objGetProtoByName boolProtoOff obj nameStr
            elif tag = 0L && obj <> 0L then
                // Follow forwarding pointers (tag=7) for relocated arrays
                let mutable absPtr = obj + QMarkers.heapBase()
                let mutable heapTag = load8i absPtr
                while heapTag = 7L do
                    let fwd = int64 (load32i(absPtr + 4L))
                    absPtr <- fwd + QMarkers.heapBase()
                    heapTag <- load8i absPtr
                let liveObj = absPtr - QMarkers.heapBase()
                if heapTag = 1L then
                    // String: check for "length" or numeric index
                    let s = Str.open_ (int32 nameStr)
                    let strLen = Str.length s
                    let sLen = (int64 (load32i absPtr)) >>> 16
                    if strLen = 6L && Str.get s 0L = 108L && Str.get s 1L = 101L && Str.get s 2L = 110L && Str.get s 3L = 103L && Str.get s 4L = 116L && Str.get s 5L = 104L then
                        int64 (mkSmi (int32 sLen))
                    else
                        let mutable idx = 0L
                        let mutable valid = 1L
                        let mutable pi = 0L
                        if strLen = 0L then valid <- 0L
                        while pi < strLen && valid = 1L do
                            let ch = Str.get s pi
                            if ch >= 48L && ch <= 57L then
                                idx <- idx * 10L + (ch - 48L)
                            else valid <- 0L
                            pi <- pi + 1L
                        if valid = 1L && idx < sLen then
                            // Return single-char string (UTF-16: 2 bytes per code unit)
                            int64 (Str.char (load16i(absPtr + 4L + idx * 2L)))
                        else
                            let strProtoOff = load64i(ctxAddr + stringProtoOffset3)
                            objGetProtoByName strProtoOff obj nameStr
                elif heapTag = 0L then
                    let numProtoOff = load64i(ctxAddr + numberProtoOffset3)
                    objGetProtoByName numProtoOff obj nameStr
                elif heapTag = 4L then
                    objGetArrayByName obj nameStr
                elif heapTag = 6L then
                    let reProtoOff = load64i(ctxAddr + regexpProtoOffset3)
                    objGetProtoByName reProtoOff obj nameStr
                elif heapTag = 2L then
                    // Plain object / companion object path
                    let sObj = Str.open_ (int32 nameStr)
                    let nObj = Str.length sObj
                    if nObj = 9L && Str.get sObj 0L = 95L && Str.get sObj 1L = 95L && Str.get sObj 2L = 112L && Str.get sObj 3L = 114L && Str.get sObj 4L = 111L && Str.get sObj 5L = 116L && Str.get sObj 6L = 111L && Str.get sObj 7L = 95L && Str.get sObj 8L = 95L then
                        let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                        let shapeId = int64 (load32i(absPtr + 4L))
                        let descAddr = shapeTableBase + (shapeId >>> 8) * shapeDescSize
                        let curFlags = int64 (load32i(descAddr + flagsFieldOffset))
                        if (curFlags &&& 1L) <> 0L then
                            int64 (load32i(absPtr + 8L))
                        else
                            3L
                    else
                        objGetProtoByName liveObj liveObj nameStr
                elif heapTag = 3L then
                    objGetFunctionByName obj nameStr
                else 3L  // not object/function/array
            else 3L  // not heap pointer
    @>
    defineBuiltin "obj_get_by_name" quot.Raw

/// ToPrimitive-string: look up toString on an object and call it.
/// Returns a tagged JS string value, or falls back to "[object Object]".
/// obj must be a tagged heap object (heap tag 2 = Object).
let createToPrimitiveStringBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let maxPB = int64 MaxPropsPerBlock
    let toStringHash = hashPropertyName "toString"
    let arrayProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ArrayProtoAddr"))

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                // Follow forwarding pointers
                let mutable absPtr = obj + QMarkers.heapBase()
                let mutable heapTag = load8i absPtr
                while heapTag = 7L do
                    let fwd = int64 (load32i(absPtr + 4L))
                    absPtr <- fwd + QMarkers.heapBase()
                    heapTag <- load8i absPtr
                if heapTag = 2L || heapTag = 4L then
                    // For arrays, start from ArrayProto (context) to find toString
                    let mutable startAbs = absPtr
                    if heapTag = 4L then
                        // Array: look up toString from __ArrayProto stored in context
                        let arrProtoOff = load64i(ctxAddr + arrayProtoOffset)
                        if arrProtoOff <> 0L && (arrProtoOff &&& 7L) = 0L then
                            startAbs <- arrProtoOff + QMarkers.heapBase()
                        else
                            startAbs <- 0L
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    // Walk prototype chain: search each object's shape for toString
                    let mutable found = 0L
                    let mutable curAbs = startAbs
                    let mutable walking = if startAbs = 0L then 0L else 1L
                    while walking = 1L && found = 0L do
                        let shapeId = int64 (load32i(curAbs + 4L))
                        let tableIndex = shapeId >>> 8
                        let descAddr = shapeTableBase + tableIndex * shapeDescSize
                        let propCount = int64 (load32i(descAddr + propCountFieldOffset))
                        let mutable blk = descAddr
                        let mutable bj = 0L
                        let mutable ci = 0L
                        while ci < propCount && found = 0L do
                            if bj >= maxPB then
                                blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                bj <- 0L
                            let pd = blk + shapeHeaderSize + bj * propDescSize
                            let h = load64i(pd + descNameHashOffset)
                            if h = toStringHash then
                                let si = (int64 (load32i(pd + descSlotIndexOffset))) &&& 0xFFFFL
                                let slotVal = int64 (load32i(curAbs + 8L + si * 4L))
                                // Check if slot value is a function (closure)
                                if slotVal > 0L && (slotVal &&& 7L) = 0L then
                                    let funcAbs = slotVal + QMarkers.heapBase()
                                    let funcHT = load8i funcAbs
                                    if funcHT = 3L then
                                        found <- slotVal  // return closure heap offset
                            bj <- bj + 1L
                            ci <- ci + 1L
                        // If not found, follow prototype chain
                        if found = 0L then
                            let flags = int64 (load32i(descAddr + flagsFieldOffset))
                            if (flags &&& 1L) = 1L then
                                // HAS_PROTO: slot 0 holds prototype heap offset
                                let protoOff = int64 (load32i(curAbs + 8L))
                                if protoOff > 0L && (protoOff &&& 7L) = 0L then
                                    let mutable protoAbs = protoOff + QMarkers.heapBase()
                                    // Follow forwarding pointers on prototype
                                    let mutable protoHT = load8i protoAbs
                                    while protoHT = 7L do
                                        let fwd2 = int64 (load32i(protoAbs + 4L))
                                        protoAbs <- fwd2 + QMarkers.heapBase()
                                        protoHT <- load8i protoAbs
                                    if protoHT = 2L then
                                        curAbs <- protoAbs
                                    else
                                        walking <- 0L
                                else
                                    walking <- 0L
                            else
                                walking <- 0L
                    found
                else
                    0L
            else
                0L
    @>
    defineBuiltin "to_primitive_string" quot.Raw

/// ToPrimitive-number: look up valueOf on an object and return the closure.
/// Returns the valueOf closure heap offset if found, or 0 if not found.
/// obj must be a tagged heap object (heap tag 2 = Object).
let createToPrimitiveNumberBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let maxPB = int64 MaxPropsPerBlock
    let valueOfHash = hashPropertyName "valueOf"

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let mutable absPtr = obj + QMarkers.heapBase()
                let mutable heapTag = load8i absPtr
                while heapTag = 7L do
                    let fwd = int64 (load32i(absPtr + 4L))
                    absPtr <- fwd + QMarkers.heapBase()
                    heapTag <- load8i absPtr
                if heapTag = 2L then
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let mutable found = 0L
                    let mutable curAbs = absPtr
                    let mutable walking = 1L
                    while walking = 1L && found = 0L do
                        let shapeId = int64 (load32i(curAbs + 4L))
                        let tableIndex = shapeId >>> 8
                        let descAddr = shapeTableBase + tableIndex * shapeDescSize
                        let propCount = int64 (load32i(descAddr + propCountFieldOffset))
                        let mutable blk = descAddr
                        let mutable bj = 0L
                        let mutable ci = 0L
                        while ci < propCount && found = 0L do
                            if bj >= maxPB then
                                blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                bj <- 0L
                            let pd = blk + shapeHeaderSize + bj * propDescSize
                            let h = load64i(pd + descNameHashOffset)
                            if h = valueOfHash then
                                let si = (int64 (load32i(pd + descSlotIndexOffset))) &&& 0xFFFFL
                                let slotVal = int64 (load32i(curAbs + 8L + si * 4L))
                                if slotVal > 0L && (slotVal &&& 7L) = 0L then
                                    let funcAbs = slotVal + QMarkers.heapBase()
                                    let funcHT = load8i funcAbs
                                    if funcHT = 3L then
                                        found <- slotVal
                            bj <- bj + 1L
                            ci <- ci + 1L
                        if found = 0L then
                            let flags = int64 (load32i(descAddr + flagsFieldOffset))
                            if (flags &&& 1L) = 1L then
                                let protoOff = int64 (load32i(curAbs + 8L))
                                if protoOff > 0L && (protoOff &&& 7L) = 0L then
                                    let mutable protoAbs = protoOff + QMarkers.heapBase()
                                    let mutable protoHT = load8i protoAbs
                                    while protoHT = 7L do
                                        let fwd2 = int64 (load32i(protoAbs + 4L))
                                        protoAbs <- fwd2 + QMarkers.heapBase()
                                        protoHT <- load8i protoAbs
                                    if protoHT = 2L then
                                        curAbs <- protoAbs
                                    else
                                        walking <- 0L
                                else
                                    walking <- 0L
                            else
                                walking <- 0L
                    found
                else
                    0L
            else
                0L
    @>
    defineBuiltin "to_primitive_number" quot.Raw


/// Object.keys: return array of own property name strings
/// Parameters: obj (heap offset)
/// Returns: array of strings (heap offset)
let createObjKeysBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let maxPB = int64 MaxPropsPerBlock

    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let mutable absPtr = obj + QMarkers.heapBase()
                // Follow forwarding pointers
                let mutable fwdTagK = int64 (load32i absPtr) &&& 0xFFL
                while fwdTagK = 7L do
                    let fwdK = int64 (load32i(absPtr + 4L))
                    absPtr <- fwdK + QMarkers.heapBase()
                    fwdTagK <- int64 (load32i absPtr) &&& 0xFFL
                let heapTag = load8i absPtr
                // For functions (tag=3), redirect to companion object
                let actualObj =
                    if heapTag = 3L then
                        let companionRaw = int64 (load32i(absPtr + 8L))
                        if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then companionRaw
                        else 0L  // no companion, return empty
                    else obj
                if actualObj <> 0L then
                    let mutable actualAbsPtr = actualObj + QMarkers.heapBase()
                    // Follow forwarding pointers on actual object
                    let mutable fwdTagA = int64 (load32i actualAbsPtr) &&& 0xFFL
                    while fwdTagA = 7L do
                        let fwdA = int64 (load32i(actualAbsPtr + 4L))
                        actualAbsPtr <- fwdA + QMarkers.heapBase()
                        fwdTagA <- int64 (load32i actualAbsPtr) &&& 0xFFL
                    let actualHeapTag = load8i actualAbsPtr
                    if actualHeapTag = 2L then
                        let shapeId = int64 (load32i(actualAbsPtr + 4L))
                        let tableIndex = shapeId >>> 8
                        let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                        let descAddr = shapeTableBase + tableIndex * shapeDescSize
                        let propCount = int64 (load32i(descAddr + propCountFieldOffset))
                        // First pass: count non-symbol properties
                        let mutable blk0 = descAddr
                        let mutable j0 = 0L
                        let mutable i0 = 0L
                        let mutable keyCount = 0L
                        while i0 < propCount do
                            if j0 >= maxPB then
                                blk0 <- load64i(blk0 + shapeHeaderSize + maxPB * propDescSize)
                                j0 <- 0L
                            let pd0 = blk0 + shapeHeaderSize + j0 * propDescSize
                            let ns0 = int64 (load32i(pd0 + descNameStrOffset))
                            let nsAbs0 = ns0 + QMarkers.heapBase()
                            let c0a = load16i(nsAbs0 + 4L)
                            if c0a <> 0x40L then
                                keyCount <- keyCount + 1L
                            else
                                let c1a = load16i(nsAbs0 + 6L)
                                if c1a <> 0x40L then keyCount <- keyCount + 1L
                            j0 <- j0 + 1L
                            i0 <- i0 + 1L
                        let arr = Arr.create keyCount
                        // Second pass: collect non-symbol property names
                        let mutable blk = descAddr
                        let mutable j = 0L
                        let mutable i = 0L
                        let mutable ki = 0L
                        while i < propCount do
                            if j >= maxPB then
                                blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                j <- 0L
                            let pd = blk + shapeHeaderSize + j * propDescSize
                            let nameStr = load32i(pd + descNameStrOffset)
                            let nsAbs = int64 nameStr + QMarkers.heapBase()
                            let c0 = load16i(nsAbs + 4L)
                            if c0 <> 0x40L then
                                Arr.set arr ki nameStr
                                ki <- ki + 1L
                            else
                                let c1 = load16i(nsAbs + 6L)
                                if c1 <> 0x40L then
                                    Arr.set arr ki nameStr
                                    ki <- ki + 1L
                            j <- j + 1L
                            i <- i + 1L
                        int64 (Arr.finish arr)
                    else int64 (Arr.finish (Arr.create 0L))
                else int64 (Arr.finish (Arr.create 0L))
            else int64 (Arr.finish (Arr.create 0L))
    @>
    defineBuiltin "obj_keys" quot.Raw

/// Object.getOwnPropertySymbols: return array of symbol property key strings (@@-prefixed) for an object
/// Parameters: obj (heap offset)
/// Returns: array of @@-prefixed key strings (heap offset)
let createObjSymbolKeysBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let maxPB = int64 MaxPropsPerBlock

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let mutable absPtr = obj + QMarkers.heapBase()
                let mutable fwdTag = int64 (load32i absPtr) &&& 0xFFL
                while fwdTag = 7L do
                    let fwdOff = int64 (load32i (absPtr + 4L))
                    absPtr <- fwdOff + QMarkers.heapBase()
                    fwdTag <- int64 (load32i absPtr) &&& 0xFFL
                let actualHeapTag = fwdTag
                if actualHeapTag = 2L then
                    let shapeId = int64 (load32i(absPtr + 4L))
                    let tableIndex = shapeId >>> 8
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let descAddr = shapeTableBase + tableIndex * shapeDescSize
                    let propCount = int64 (load32i(descAddr + propCountFieldOffset))
                    // First pass: count symbol properties (starting with @@)
                    let mutable blk0 = descAddr
                    let mutable j0 = 0L
                    let mutable i0 = 0L
                    let mutable keyCount = 0L
                    while i0 < propCount do
                        if j0 >= maxPB then
                            blk0 <- load64i(blk0 + shapeHeaderSize + maxPB * propDescSize)
                            j0 <- 0L
                        let pd0 = blk0 + shapeHeaderSize + j0 * propDescSize
                        let ns0 = int64 (load32i(pd0 + descNameStrOffset))
                        let nsAbs0 = ns0 + QMarkers.heapBase()
                        let c0a = load16i(nsAbs0 + 4L)
                        if c0a = 0x40L then  // starts with '@'
                            let c1a = load16i(nsAbs0 + 6L)
                            if c1a = 0x40L then keyCount <- keyCount + 1L  // second char is '@' → symbol
                        j0 <- j0 + 1L
                        i0 <- i0 + 1L
                    let arr = Arr.create keyCount
                    // Second pass: collect symbol property key strings
                    let mutable blk = descAddr
                    let mutable j = 0L
                    let mutable i = 0L
                    let mutable ki = 0L
                    while i < propCount do
                        if j >= maxPB then
                            blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                            j <- 0L
                        let pd = blk + shapeHeaderSize + j * propDescSize
                        let nameStr = load32i(pd + descNameStrOffset)
                        let nsAbs = int64 nameStr + QMarkers.heapBase()
                        let c0 = load16i(nsAbs + 4L)
                        if c0 = 0x40L then
                            let c1 = load16i(nsAbs + 6L)
                            if c1 = 0x40L then
                                Arr.set arr ki nameStr
                                ki <- ki + 1L
                        j <- j + 1L
                        i <- i + 1L
                    int64 (Arr.finish arr)
                else int64 (Arr.finish (Arr.create 0L))
            else int64 (Arr.finish (Arr.create 0L))
    @>
    defineBuiltin "obj_symbol_keys" quot.Raw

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
    let maxPB = int64 MaxPropsPerBlock

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let mutable absPtr = obj + QMarkers.heapBase()
                // Follow forwarding pointers
                let mutable fwdTagV = int64 (load32i absPtr) &&& 0xFFL
                while fwdTagV = 7L do
                    let fwdV = int64 (load32i(absPtr + 4L))
                    absPtr <- fwdV + QMarkers.heapBase()
                    fwdTagV <- int64 (load32i absPtr) &&& 0xFFL
                let heapTag = load8i absPtr
                if heapTag = 2L then
                    let shapeId = int64 (load32i(absPtr + 4L))
                    let tableIndex = shapeId >>> 8
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let descAddr = shapeTableBase + tableIndex * shapeDescSize
                    let propCount = int64 (load32i(descAddr + propCountFieldOffset))
                    let arr = Arr.create propCount
                    let mutable blk = descAddr
                    let mutable bj = 0L
                    let mutable i = 0L
                    while i < propCount do
                        if bj >= maxPB then
                            blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                            bj <- 0L
                        let pd = blk + shapeHeaderSize + bj * propDescSize
                        let slotIdx = (int64 (load32i(pd + descSlotIndexOffset))) &&& 0xFFFFL
                        let value = load32i(absPtr + 8L + slotIdx * 4L)
                        Arr.set arr i value
                        bj <- bj + 1L
                        i <- i + 1L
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
    let maxPB = int64 MaxPropsPerBlock

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let mutable absPtr = obj + QMarkers.heapBase()
                // Follow forwarding pointers
                let mutable fwdTagE = int64 (load32i absPtr) &&& 0xFFL
                while fwdTagE = 7L do
                    let fwdE = int64 (load32i(absPtr + 4L))
                    absPtr <- fwdE + QMarkers.heapBase()
                    fwdTagE <- int64 (load32i absPtr) &&& 0xFFL
                let heapTag = load8i absPtr
                if heapTag = 2L then
                    let shapeId = int64 (load32i(absPtr + 4L))
                    let tableIndex = shapeId >>> 8
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let descAddr = shapeTableBase + tableIndex * shapeDescSize
                    let propCount = int64 (load32i(descAddr + propCountFieldOffset))
                    let outerBase = QMarkers.allocPtr()
                    store32i outerBase (4 ||| 0x4200 ||| (int32 propCount <<< 16)) |> ignore
                    let outerSize = 4L + propCount * 4L
                    let outerAligned = (outerSize + 7L) &&& ~~~7L
                    QMarkers.allocPtrSet (outerBase + outerAligned) |> ignore
                    let mutable blk = descAddr
                    let mutable bj = 0L
                    let mutable i = 0L
                    while i < propCount do
                        if bj >= maxPB then
                            blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                            bj <- 0L
                        let pd = blk + shapeHeaderSize + bj * propDescSize
                        let slotIdx = (int64 (load32i(pd + descSlotIndexOffset))) &&& 0xFFFFL
                        let nameStr = load32i(pd + descNameStrOffset)
                        let value = load32i(absPtr + 8L + slotIdx * 4L)
                        let pair = Arr.create 2L
                        Arr.set pair 0L nameStr
                        Arr.set pair 1L value
                        let pairVal = Arr.finish pair
                        store32i (outerBase + 8L + i * 4L) pairVal |> ignore
                        bj <- bj + 1L
                        i <- i + 1L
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
    let maxPB = int64 MaxPropsPerBlock

    let quot = <@
        fun (target: int64) (source: int64) ->
            let tag = source &&& 7L
            if tag = 0L && source <> 0L then
                let mutable absPtr = source + QMarkers.heapBase()
                // Follow forwarding pointers
                let mutable fwdTagAs = int64 (load32i absPtr) &&& 0xFFL
                while fwdTagAs = 7L do
                    let fwdAs = int64 (load32i(absPtr + 4L))
                    absPtr <- fwdAs + QMarkers.heapBase()
                    fwdTagAs <- int64 (load32i absPtr) &&& 0xFFL
                let heapTag = load8i absPtr
                if heapTag = 2L then
                    let shapeId = int64 (load32i(absPtr + 4L))
                    let tableIndex = shapeId >>> 8
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let descAddr = shapeTableBase + tableIndex * shapeDescSize
                    let propCount = int64 (load32i(descAddr + propCountFieldOffset))
                    let mutable blk = descAddr
                    let mutable bj = 0L
                    let mutable i = 0L
                    while i < propCount do
                        if bj >= maxPB then
                            blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                            bj <- 0L
                        let pd = blk + shapeHeaderSize + bj * propDescSize
                        let slotIdx = (int64 (load32i(pd + descSlotIndexOffset))) &&& 0xFFFFL
                        let nameStr = int64 (load32i(pd + descNameStrOffset))
                        let value = int64 (load32i(absPtr + 8L + slotIdx * 4L))
                        callIndirect3 objSetPropAddr target nameStr value |> ignore
                        bj <- bj + 1L
                        i <- i + 1L
                target
            else target
    @>
    defineBuiltin "obj_assign" quot.Raw

/// Set property flags for defineProperty
/// Parameters: obj (heap offset), nameStr (tagged string), flags (Smi-encoded: bit0=writable, bit1=enumerable, bit2=configurable)
/// Returns: 0 (success)
let createObjSetPropFlagsBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let objectSizeFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let validityCellIdxFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let maxPB = int64 MaxPropsPerBlock

    let quot = <@
        fun (obj: int64) (nameStr: int64) (flags: int64) ->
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
            // Follow forwarding pointers (tag=7) for relocated objects
            let mutable rawAbsPtr = obj + QMarkers.heapBase()
            let mutable headerTag0 = int64 (load32i rawAbsPtr) &&& 0xFFL
            while headerTag0 = 7L do
                let fwd0 = int64 (load32i(rawAbsPtr + 4L))
                rawAbsPtr <- fwd0 + QMarkers.heapBase()
                headerTag0 <- int64 (load32i rawAbsPtr) &&& 0xFFL
            // For functions (tag=3), redirect to companion object
            let absPtr =
                if headerTag0 = 3L then
                    let companionRaw = int64 (load32i(rawAbsPtr + 8L))
                    if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                        companionRaw + QMarkers.heapBase()
                    else rawAbsPtr
                else rawAbsPtr
            let curShapeId = int64 (load32i(absPtr + 4L))
            let curTableIdx = curShapeId >>> 8
            let curDescAddr = shapeTableBase + curTableIdx * shapeDescSize
            let curPropCount = int64 (load32i(curDescAddr + propCountFieldOffset))

            // Check if property exists on this shape.
            let mutable found = 0L
            let mutable srcBlk0 = curDescAddr
            let mutable srcJ0 = 0L
            let mutable i0 = 0L
            while i0 < curPropCount && found = 0L do
                if srcJ0 >= maxPB then
                    srcBlk0 <- load64i(srcBlk0 + shapeHeaderSize + maxPB * propDescSize)
                    srcJ0 <- 0L
                let srcDesc0 = srcBlk0 + shapeHeaderSize + srcJ0 * propDescSize
                if load64i(srcDesc0 + descNameHashOffset) = hash then
                    found <- 1L
                srcJ0 <- srcJ0 + 1L
                i0 <- i0 + 1L

            if found = 0L then
                3L
            else
                // Clone the shape and patch only this property's descriptor flags.
                // Flags are shape-level metadata, so mutating in-place contaminates
                // other objects sharing the same shape.
                let newShapeCounter = load64i(ctxAddr + shapeCountOffset)
                store64i(ctxAddr + shapeCountOffset) (newShapeCounter + 1L) |> ignore
                let newShapeId = (newShapeCounter <<< 8) ||| 2L
                let newDescAddr = shapeTableBase + newShapeCounter * shapeDescSize

                store32i(newDescAddr + propCountFieldOffset) (load32i(curDescAddr + propCountFieldOffset)) |> ignore
                store32i(newDescAddr + objectSizeFieldOffset) (load32i(curDescAddr + objectSizeFieldOffset)) |> ignore
                store32i(newDescAddr + flagsFieldOffset) (load32i(curDescAddr + flagsFieldOffset)) |> ignore
                store32i(newDescAddr + validityCellIdxFieldOffset) 0 |> ignore

                let oldCellIdx = int64 (load32i(curDescAddr + validityCellIdxFieldOffset))
                if oldCellIdx > 0L then
                    let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                    store32i(vcBase + oldCellIdx) 0 |> ignore
                    ()

                let mutable srcBlk = curDescAddr
                let mutable srcJ = 0L
                let mutable dstBlk = newDescAddr
                let mutable dstJ = 0L
                let mutable i = 0L
                while i < curPropCount do
                    if srcJ >= maxPB then
                        srcBlk <- load64i(srcBlk + shapeHeaderSize + maxPB * propDescSize)
                        srcJ <- 0L
                    if dstJ >= maxPB then
                        let ovIdx = load64i(ctxAddr + shapeCountOffset)
                        store64i(ctxAddr + shapeCountOffset) (ovIdx + 1L) |> ignore
                        let ovAddr = load64i(ctxAddr + shapeTableOffset) + ovIdx * shapeDescSize
                        let linkDesc = dstBlk + shapeHeaderSize + maxPB * propDescSize
                        store64i linkDesc ovAddr |> ignore
                        store32i(linkDesc + descSlotIndexOffset) 0xFFFF |> ignore
                        dstBlk <- ovAddr
                        dstJ <- 0L
                    let srcDesc = srcBlk + shapeHeaderSize + srcJ * propDescSize
                    let dstDesc = dstBlk + shapeHeaderSize + dstJ * propDescSize
                    let h = load64i(srcDesc + descNameHashOffset)
                    let rawSI = int64 (load32i(srcDesc + descSlotIndexOffset))
                    let newSI =
                        if h = hash then
                            let slotIdx = rawSI &&& 0xFFFFL
                            let rawFlags = (flags &&& 0x7FL) ||| 0x80L
                            slotIdx ||| (rawFlags <<< 16)
                        else rawSI
                    store64i(dstDesc + descNameHashOffset) h |> ignore
                    store32i(dstDesc + descSlotIndexOffset) (int32 newSI) |> ignore
                    store32i(dstDesc + descNameStrOffset) (load32i(srcDesc + descNameStrOffset)) |> ignore
                    srcJ <- srcJ + 1L
                    dstJ <- dstJ + 1L
                    i <- i + 1L

                store32i(absPtr + 4L) (int32 newShapeId) |> ignore
                3L
    @>
    defineBuiltin "obj_set_prop_flags" quot.Raw

/// Get property flags for getOwnPropertyDescriptor
/// Parameters: obj (heap offset), nameStr (tagged string)
/// Returns: Smi-encoded flags (bit0=writable, bit1=enumerable, bit2=configurable)
///          Returns Smi(7) if no explicit flags set (default: all true)
///          Returns Smi(-1) if property not found
let createObjGetPropFlagsBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let maxPB = int64 MaxPropsPerBlock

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
                // Follow forwarding pointers (tag=7) for relocated objects
                let mutable absPtr = obj + QMarkers.heapBase()
                let mutable hdrTag = int64 (load32i absPtr) &&& 0xFFL
                while hdrTag = 7L do
                    let fwd = int64 (load32i(absPtr + 4L))
                    absPtr <- fwd + QMarkers.heapBase()
                    hdrTag <- int64 (load32i absPtr) &&& 0xFFL
                let curShapeId = int64 (load32i(absPtr + 4L))
                let curTableIdx = curShapeId >>> 8
                let curDescAddr = shapeTableBase + curTableIdx * shapeDescSize
                let curPropCount = int64 (load32i(curDescAddr + propCountFieldOffset))

                // Read flags from SlotIndex upper bits (chain-aware)
                // Check slot value for deleted sentinel (tag 7 = 0b111)
                let rec scanProps (blk: int64) (bj: int64) (j: int64) : int64 =
                    if j < curPropCount then
                        if bj >= maxPB then
                            let nb = load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                            scanProps nb 0L j
                        else
                            let desc = blk + shapeHeaderSize + bj * propDescSize
                            let h = load64i(desc + descNameHashOffset)
                            if h = hash then
                                // Check if slot value is deleted sentinel
                                let rawSI = int64 (load32i(desc + descSlotIndexOffset))
                                let si = rawSI &&& 0xFFFFL
                                let slotVal = int64 (load32i(absPtr + 8L + si * 4L))
                                if slotVal = 7L then
                                    // Deleted — treat as not found
                                    int64 (mkSmi (-1))
                                else
                                    let rawFlags = (rawSI >>> 16) &&& 0xFFL
                                    if (rawFlags &&& 0x80L) <> 0L then
                                        int64 (mkSmi (int32 (rawFlags &&& 0x7FL)))
                                    else
                                        int64 (mkSmi 7)
                            else scanProps blk (bj + 1L) (j + 1L)
                    else
                        int64 (mkSmi (-1))
                scanProps curDescAddr 0L 0L
            else
                int64 (mkSmi (-1))
    @>
    defineBuiltin "obj_get_prop_flags" quot.Raw

/// Prevent extensions on an object (clone shape, set NON_EXTENSIBLE bit 2)
/// Parameters: obj (heap offset)
/// Returns: 0 (unused)
let createObjPreventExtensionsBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let objectSizeFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let validityCellIdxFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let maxPB = int64 MaxPropsPerBlock

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                let mutable absPtr = obj + QMarkers.heapBase()
                let mutable hdrTag = int64 (load32i absPtr) &&& 0xFFL
                while hdrTag = 7L do
                    let fwd = int64 (load32i(absPtr + 4L))
                    absPtr <- fwd + QMarkers.heapBase()
                    hdrTag <- int64 (load32i absPtr) &&& 0xFFL
                let curShapeId = int64 (load32i(absPtr + 4L))
                let curTableIdx = curShapeId >>> 8
                let curDescAddr = shapeTableBase + curTableIdx * shapeDescSize
                let curPropCount = int64 (load32i(curDescAddr + propCountFieldOffset))

                // Clone shape and set NON_EXTENSIBLE flag (bit 2)
                let newShapeCounter = load64i(ctxAddr + shapeCountOffset)
                store64i(ctxAddr + shapeCountOffset) (newShapeCounter + 1L) |> ignore
                let newShapeId = (newShapeCounter <<< 8) ||| 2L
                let newDescAddr = shapeTableBase + newShapeCounter * shapeDescSize

                store32i(newDescAddr + propCountFieldOffset) (load32i(curDescAddr + propCountFieldOffset)) |> ignore
                store32i(newDescAddr + objectSizeFieldOffset) (load32i(curDescAddr + objectSizeFieldOffset)) |> ignore
                let oldFlags = int64 (load32i(curDescAddr + flagsFieldOffset))
                store32i(newDescAddr + flagsFieldOffset) (int32 (oldFlags ||| 4L)) |> ignore  // set bit 2
                store32i(newDescAddr + validityCellIdxFieldOffset) 0 |> ignore

                // Invalidate old validity cell
                let oldCellIdx = int64 (load32i(curDescAddr + validityCellIdxFieldOffset))
                if oldCellIdx > 0L then
                    let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                    store32i(vcBase + oldCellIdx) 0 |> ignore
                    ()

                // Copy property descriptors (chain-aware)
                let mutable srcBlk = curDescAddr
                let mutable srcJ = 0L
                let mutable dstBlk = newDescAddr
                let mutable dstJ = 0L
                let mutable i = 0L
                while i < curPropCount do
                    if srcJ >= maxPB then
                        srcBlk <- load64i(srcBlk + shapeHeaderSize + maxPB * propDescSize)
                        srcJ <- 0L
                    if dstJ >= maxPB then
                        let ovIdx = load64i(ctxAddr + shapeCountOffset)
                        store64i(ctxAddr + shapeCountOffset) (ovIdx + 1L) |> ignore
                        let ovAddr = load64i(ctxAddr + shapeTableOffset) + ovIdx * shapeDescSize
                        let linkDesc = dstBlk + shapeHeaderSize + maxPB * propDescSize
                        store64i linkDesc ovAddr |> ignore
                        store32i(linkDesc + descSlotIndexOffset) 0xFFFF |> ignore
                        dstBlk <- ovAddr
                        dstJ <- 0L
                    let srcDesc = srcBlk + shapeHeaderSize + srcJ * propDescSize
                    let dstDesc = dstBlk + shapeHeaderSize + dstJ * propDescSize
                    store64i(dstDesc + descNameHashOffset) (load64i(srcDesc + descNameHashOffset)) |> ignore
                    store32i(dstDesc + descSlotIndexOffset) (load32i(srcDesc + descSlotIndexOffset)) |> ignore
                    store32i(dstDesc + descNameStrOffset) (load32i(srcDesc + descNameStrOffset)) |> ignore
                    srcJ <- srcJ + 1L
                    dstJ <- dstJ + 1L
                    i <- i + 1L

                store32i(absPtr + 4L) (int32 newShapeId) |> ignore
                0L
            else 0L
    @>
    defineBuiltin "obj_prevent_extensions" quot.Raw

/// Check if an object is extensible (NON_EXTENSIBLE bit 2 is NOT set)
/// Parameters: obj (heap offset)
/// Returns: Smi(1) if extensible, Smi(0) if not extensible
let createObjIsExtensibleBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let shapeDescSize = int64 ShapeDescriptorSize

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                let mutable absPtr = obj + QMarkers.heapBase()
                let mutable hdrTag = int64 (load32i absPtr) &&& 0xFFL
                while hdrTag = 7L do
                    let fwd = int64 (load32i(absPtr + 4L))
                    absPtr <- fwd + QMarkers.heapBase()
                    hdrTag <- int64 (load32i absPtr) &&& 0xFFL
                let curShapeId = int64 (load32i(absPtr + 4L))
                let curTableIdx = curShapeId >>> 8
                let curDescAddr = shapeTableBase + curTableIdx * shapeDescSize
                let flags = int64 (load32i(curDescAddr + flagsFieldOffset))
                if (flags &&& 4L) <> 0L then
                    int64 (mkSmi 0)  // non-extensible
                else
                    int64 (mkSmi 1)  // extensible
            else
                int64 (mkSmi 0)  // primitives are not extensible
    @>
    defineBuiltin "obj_is_extensible" quot.Raw

/// Object.keys with enumerable filtering
/// Parameters: obj (heap offset)
/// Returns: array of enumerable property name strings (heap offset)
let createObjKeysEnumBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let maxPB = int64 MaxPropsPerBlock
    eprintfn "[obj_keys_enum] shapeTableOffset=%d propCountOffset=%d flagsOffset=%d shapeDescSize=%d shapeHeaderSize=%d propDescSize=%d nameStrOffset=%d slotIdxOffset=%d maxPB=%d" shapeTableOffset propCountFieldOffset flagsFieldOffset shapeDescSize shapeHeaderSize propDescSize descNameStrOffset descSlotIndexOffset maxPB

    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                // Follow forwarding pointers (tag=7) for relocated arrays
                let mutable absPtr = obj + QMarkers.heapBase()
                let mutable heapTag = load8i absPtr
                while heapTag = 7L do
                    let fwd = int64 (load32i(absPtr + 4L))
                    absPtr <- fwd + QMarkers.heapBase()
                    heapTag <- load8i absPtr
                if heapTag = 4L then
                    // Array: return string keys for non-hole, non-deleted indices
                    let arrLen = (int64 (load32i absPtr)) >>> 16
                    // First pass: count valid (non-gap, non-deleted) elements
                    let mutable countIdx = 0L
                    let mutable validCount = 0L
                    while countIdx < arrLen do
                        let elemVal = int64 (load32i(absPtr + 8L + countIdx * 4L))
                        // Skip undefined (3 = holes) and deleted sentinel (7)
                        if elemVal <> 3L && elemVal <> 7L then
                            validCount <- validCount + 1L
                        countIdx <- countIdx + 1L
                    let arr = Arr.create validCount
                    let arrVal = Arr.finish arr  // reserve element space
                    let mutable idx = 0L
                    let mutable outIdx = 0L
                    while idx < arrLen do
                        let elemVal2 = int64 (load32i(absPtr + 8L + idx * 4L))
                        if elemVal2 <> 3L && elemVal2 <> 7L then
                            // Count digits in idx
                            let mutable temp1 = idx
                            let mutable digs = 1L
                            while temp1 >= 10L do
                                digs <- digs + 1L
                                temp1 <- temp1 / 10L
                            // Create string and write digits
                            let s = Str.create digs
                            if idx = 0L then
                                Str.set s 0L 48L  // '0'
                            else
                                let mutable temp2 = idx
                                let mutable pos = digs - 1L
                                while temp2 > 0L do
                                    Str.set s pos (temp2 % 10L + 48L)
                                    temp2 <- temp2 / 10L
                                    pos <- pos - 1L
                            Arr.set arr outIdx (Str.finish s)
                            outIdx <- outIdx + 1L
                        idx <- idx + 1L
                    int64 arrVal
                else
                // For functions (tag=3), redirect to companion object
                let actualObj =
                    if heapTag = 3L then
                        let companionRaw = int64 (load32i(absPtr + 8L))
                        if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then companionRaw
                        else 0L
                    else obj
                let actualAbsPtr = if actualObj <> obj then actualObj + QMarkers.heapBase() else absPtr
                let actualHeapTag = if actualObj <> obj then load8i actualAbsPtr else heapTag
                if actualHeapTag = 2L then
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let curShapeId = int64 (load32i(actualAbsPtr + 4L))
                    let curTableIdx = curShapeId >>> 8
                    let descAddr = shapeTableBase + curTableIdx * shapeDescSize
                    let propCount = int64 (load32i(descAddr + propCountFieldOffset))
                    // First pass: count enumerable, non-deleted, non-symbol properties
                    let mutable blk1 = descAddr
                    let mutable bj1 = 0L
                    let mutable i1 = 0L
                    let mutable enumCount = 0L
                    while i1 < propCount do
                        if bj1 >= maxPB then
                            blk1 <- load64i(blk1 + shapeHeaderSize + maxPB * propDescSize)
                            bj1 <- 0L
                        let pd = blk1 + shapeHeaderSize + bj1 * propDescSize
                        let rawSI = int64 (load32i(pd + descSlotIndexOffset))
                        let si = rawSI &&& 0xFFFFL
                        let slotVal = int64 (load32i(actualAbsPtr + 8L + si * 4L))
                        if slotVal <> 7L then  // skip deleted (sentinel = 7 = Reserved2 tag)
                            let rawFlags = (rawSI >>> 16) &&& 0xFFL
                            let isEnum =
                                if (rawFlags &&& 0x80L) <> 0L then
                                    (rawFlags &&& 0x2L) <> 0L  // bit 1 = enumerable
                                else true  // default: enumerable
                            if isEnum then
                                // Skip symbol properties (name starts with "@@")
                                let ns = int64 (load32i(pd + descNameStrOffset))
                                let nsAbs = ns + QMarkers.heapBase()
                                let c0 = load16i(nsAbs + 4L)
                                if c0 <> 0x40L then
                                    enumCount <- enumCount + 1L
                                else
                                    let c1 = load16i(nsAbs + 6L)
                                    if c1 <> 0x40L then enumCount <- enumCount + 1L
                        bj1 <- bj1 + 1L
                        i1 <- i1 + 1L
                    let arr = Arr.create enumCount
                    // Second pass: collect enumerable, non-deleted, non-symbol keys
                    let mutable blk2 = descAddr
                    let mutable bj2 = 0L
                    let mutable i2 = 0L
                    let mutable arrIdx = 0L
                    while i2 < propCount do
                        if bj2 >= maxPB then
                            blk2 <- load64i(blk2 + shapeHeaderSize + maxPB * propDescSize)
                            bj2 <- 0L
                        let pd = blk2 + shapeHeaderSize + bj2 * propDescSize
                        let rawSI = int64 (load32i(pd + descSlotIndexOffset))
                        let si2 = rawSI &&& 0xFFFFL
                        let slotVal2 = int64 (load32i(actualAbsPtr + 8L + si2 * 4L))
                        if slotVal2 <> 7L then  // skip deleted
                            let rawFlags = (rawSI >>> 16) &&& 0xFFL
                            let isEnum =
                                if (rawFlags &&& 0x80L) <> 0L then
                                    (rawFlags &&& 0x2L) <> 0L
                                else true
                            if isEnum then
                                let nameStr = load32i(pd + descNameStrOffset)
                                // Skip symbol properties (name starts with "@@")
                                let nsAbs2 = int64 nameStr + QMarkers.heapBase()
                                let c0b = load16i(nsAbs2 + 4L)
                                if c0b <> 0x40L then
                                    Arr.set arr arrIdx nameStr
                                    arrIdx <- arrIdx + 1L
                                else
                                    let c1b = load16i(nsAbs2 + 6L)
                                    if c1b <> 0x40L then
                                        Arr.set arr arrIdx nameStr
                                        arrIdx <- arrIdx + 1L
                        bj2 <- bj2 + 1L
                        i2 <- i2 + 1L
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
// Prototype Chain Support - Direct Property Lookup
// ============================================================================

/// Create direct property lookup builtin
/// Used by getPropertyWithProto for prototype chain walking
/// Does NOT update IC (we're already in slow path)
/// Parameters: obj (tagged), propHash
/// Returns: property value if found, undefined (0) otherwise
/// ctxAddr is baked in as a constant
let createLookupPropertyDirectBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let maxPB = int64 MaxPropsPerBlock

    let quot = <@
        fun (obj: int64) (propHash: int64) ->
            let ptr = obj
            let shapeIdRaw = int64 (load32i ptr)
            let shapeSignBit = shapeIdRaw &&& 0x80000000L
            let shapeId = if shapeSignBit > 0L then shapeIdRaw ||| 0xFFFFFFFF00000000L else shapeIdRaw

            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let shapeDescAddr = shapeTableBase + shapeId * shapeDescSize
            let propCount = int64 (load32i(shapeDescAddr + propCountOffset))

            // Chain-aware scan
            let rec scanDescs (blk: int64) (bj: int64) (i: int64) : int64 =
                if i < propCount then
                    if bj >= maxPB then
                        let nb = load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                        scanDescs nb 0L i
                    else
                        let descAddr = blk + shapeHeaderSize + bj * propDescSize
                        let descHash = load64i(descAddr + descNameHashOffset)
                        if descHash = propHash then
                            (int64 (load32i(descAddr + descSlotIndexOffset))) &&& 0xFFFFL
                        else scanDescs blk (bj + 1L) (i + 1L)
                else -1L
            let foundSlot = scanDescs shapeDescAddr 0L 0L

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
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())

    let maxPB = int64 MaxPropsPerBlock
    let quot = <@
        fun (obj: int64) (propHash: int64) ->
            if obj <> 0L && (obj &&& 7L) = 0L then
                let heapBase = load64i(ctxAddr + heapBaseOffset)
                let mutable absPtr = obj + heapBase
                let mutable hdrTag = int64 (load32i absPtr) &&& 0xFFL
                while hdrTag = 7L do
                    let fwd = int64 (load32i(absPtr + 4L))
                    absPtr <- fwd + heapBase
                    hdrTag <- int64 (load32i absPtr) &&& 0xFFL
                let shapeId = int64 (load32i(absPtr + 4L))
                let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                let shapeDescAddr = shapeTableBase + (shapeId >>> 8) * shapeDescSize
                let propCount = int64 (load32i(shapeDescAddr + propCountOffset))

                let rec scanDescs (blk: int64) (bj: int64) (i: int64) : int64 =
                    if i < propCount then
                        if bj >= maxPB then
                            let nb = load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                            scanDescs nb 0L i
                        else
                            let descAddr = blk + shapeHeaderSize + bj * propDescSize
                            let descHash = load64i(descAddr + descNameHashOffset)
                            if descHash = propHash then
                                (int64 (load32i(descAddr + descSlotIndexOffset))) &&& 0xFFFFL
                            else scanDescs blk (bj + 1L) (i + 1L)
                    else -1L
                scanDescs shapeDescAddr 0L 0L
            else
                -1L
    @>
    defineBuiltin "has_own_property_lookup" quot.Raw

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
            // Use buf+0 as scratch depth counter (header written at end)
            store32i buf 0 |> ignore
            let finalPos = jsonWrite buf 0L value
            if finalPos < 0L then
                int64 3  // undefined (or error from circular ref)
            else
                let header = (finalPos <<< 16) ||| 0x4201L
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
                // Follow forwarding pointers (heapTag=7) for relocated arrays/objects
                let mutable absPtr = v + QMarkers.heapBase()
                let mutable heapTag = load8i absPtr
                let mutable resolved = v
                while heapTag = 7L do
                    resolved <- int64 (load32i(absPtr + 4L))
                    absPtr <- resolved + QMarkers.heapBase()
                    heapTag <- load8i absPtr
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
                        elif ch = 9L then
                            store16i (buf + 4L + wp * 2L) 92L |> ignore
                            wp <- wp + 1L
                            store16i (buf + 4L + wp * 2L) 116L |> ignore
                            wp <- wp + 1L
                        elif ch = 13L then
                            store16i (buf + 4L + wp * 2L) 92L |> ignore
                            wp <- wp + 1L
                            store16i (buf + 4L + wp * 2L) 114L |> ignore
                            wp <- wp + 1L
                        else
                            store16i (buf + 4L + wp * 2L) ch |> ignore
                            wp <- wp + 1L
                        si <- si + 1L
                    store16i (buf + 4L + wp * 2L) 34L |> ignore
                    wp + 1L
                elif heapTag = 4L then jsonWriteArr buf pos resolved
                elif heapTag = 2L then jsonWriteObj buf pos resolved
                elif heapTag = 0L then
                    // HeapNumber: convert to decimal
                    let bits = Num.bits absPtr
                    let signBit = (bits >>> 63) &&& 1L
                    let expField = (bits >>> 52) &&& 0x7FFL
                    let manField = bits &&& 0x000FFFFFFFFFFFFFL
                    if expField = 0x7FFL then
                        // NaN/Infinity → JSON null
                        store16i (buf + 4L + pos * 2L) 110L |> ignore
                        store16i (buf + 4L + (pos+1L) * 2L) 117L |> ignore
                        store16i (buf + 4L + (pos+2L) * 2L) 108L |> ignore
                        store16i (buf + 4L + (pos+3L) * 2L) 108L |> ignore
                        pos + 4L
                    elif expField = 0L && manField = 0L then
                        // Zero
                        store16i (buf + 4L + pos * 2L) 48L |> ignore  // '0'
                        pos + 1L
                    else
                        let mutable wp = pos
                        if signBit = 1L then
                            store16i (buf + 4L + wp * 2L) 45L |> ignore  // '-'
                            wp <- wp + 1L
                        let e = expField - 1023L
                        let fullMan = (1L <<< 52) ||| manField
                        if e >= 52L then
                            // Large integer
                            let mutable intVal = fullMan <<< int (e - 52L)
                            let mutable dc = 0L
                            let mutable tmp = intVal
                            while tmp > 0L do dc <- dc + 1L; tmp <- tmp / 10L
                            let mutable p = wp + dc - 1L
                            while intVal > 0L do
                                store16i (buf + 4L + p * 2L) (intVal % 10L + 48L) |> ignore
                                intVal <- intVal / 10L
                                p <- p - 1L
                            wp + dc
                        elif e >= 0L then
                            let fracBits = 52L - e
                            let fracMask = (1L <<< int fracBits) - 1L
                            let intPart = fullMan >>> int fracBits
                            let fracPart = fullMan &&& fracMask
                            // Write integer part
                            let mutable n = intPart
                            let mutable dc = 0L
                            let mutable tmp = n
                            if tmp = 0L then dc <- 1L
                            else while tmp > 0L do dc <- dc + 1L; tmp <- tmp / 10L
                            if n = 0L then
                                store16i (buf + 4L + wp * 2L) 48L |> ignore
                            else
                                let mutable p = wp + dc - 1L
                                while n > 0L do
                                    store16i (buf + 4L + p * 2L) (n % 10L + 48L) |> ignore
                                    n <- n / 10L; p <- p - 1L
                            wp <- wp + dc
                            if fracPart <> 0L then
                                store16i (buf + 4L + wp * 2L) 46L |> ignore  // '.'
                                wp <- wp + 1L
                                let mutable fv = fracPart
                                let mutable fd = 0L
                                while fd < 15L && fv > 0L do
                                    fv <- fv * 10L
                                    let digit = fv >>> int fracBits
                                    store16i (buf + 4L + wp * 2L) (digit + 48L) |> ignore
                                    fv <- fv &&& fracMask
                                    wp <- wp + 1L; fd <- fd + 1L
                                // Trim trailing zeros
                                while wp > pos + 1L && (load16i(buf + 4L + (wp - 1L) * 2L)) = 48L do
                                    wp <- wp - 1L
                            wp
                        else
                            // |value| < 1
                            store16i (buf + 4L + wp * 2L) 48L |> ignore  // '0'
                            store16i (buf + 4L + (wp+1L) * 2L) 46L |> ignore  // '.'
                            wp <- wp + 2L
                            let totalShift = 52L - e
                            let mutable fv = fullMan
                            let mutable fd = 0L
                            while fd < 17L && fv > 0L do
                                fv <- fv * 10L
                                let digit = fv >>> int totalShift
                                store16i (buf + 4L + wp * 2L) (digit + 48L) |> ignore
                                fv <- fv &&& ((1L <<< int totalShift) - 1L)
                                wp <- wp + 1L; fd <- fd + 1L
                            while wp > pos + 1L && (load16i(buf + 4L + (wp - 1L) * 2L)) = 48L do
                                wp <- wp - 1L
                            wp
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
            // Depth check to prevent circular reference infinite recursion
            let depth = int64 (load32i buf)
            if depth > 100L then -1L
            else
            store32i buf (int32 (depth + 1L)) |> ignore
            // Follow forwarding pointers for relocated arrays
            let mutable absPtr = arrVal + QMarkers.heapBase()
            let mutable ht = load8i absPtr
            while ht = 7L do
                let fwd = int64 (load32i(absPtr + 4L))
                absPtr <- fwd + QMarkers.heapBase()
                ht <- load8i absPtr
            store16i (buf + 4L + pos * 2L) 91L |> ignore  // '['
            let mutable wp = pos + 1L
            let arrLen = (int64 (load32i absPtr)) >>> 16
            let mutable i = 0L
            while i < arrLen && wp >= 0L do
                if i > 0L then
                    store16i (buf + 4L + wp * 2L) 44L |> ignore
                    wp <- wp + 1L
                let elem = int64 (load32i (absPtr + 8L + i * 4L))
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
            store32i buf (int32 depth) |> ignore  // restore depth
            if wp < 0L then -1L
            else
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
    let maxPB = int64 MaxPropsPerBlock

    let quot = <@
        fun (buf: int64) (pos: int64) (objVal: int64) ->
            // Depth check to prevent circular reference infinite recursion
            let depth = int64 (load32i buf)
            if depth > 100L then -1L
            else
            store32i buf (int32 (depth + 1L)) |> ignore
            let absPtr = objVal + QMarkers.heapBase()
            store16i (buf + 4L + pos * 2L) 123L |> ignore  // '{'
            let mutable wp = pos + 1L
            let shapeId = int64 (load32i(absPtr + 4L))
            let tableIndex = shapeId >>> 8
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let descAddr = shapeTableBase + tableIndex * shapeDescSize
            let propCount = int64 (load32i(descAddr + propCountFieldOffset))
            let mutable blk = descAddr
            let mutable bj = 0L
            let mutable i = 0L
            let mutable first = 1L
            while i < propCount && wp >= 0L do
                if bj >= maxPB then
                    blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                    bj <- 0L
                let pd = blk + shapeHeaderSize + bj * propDescSize
                let slotIdx = (int64 (load32i(pd + descSlotIndexOffset))) &&& 0xFFFFL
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
                bj <- bj + 1L
                i <- i + 1L
            store32i buf (int32 depth) |> ignore  // restore depth
            if wp < 0L then -1L
            else
            store16i (buf + 4L + wp * 2L) 125L |> ignore  // '}'
            wp + 1L
    @>
    defineBuiltin "jsonWriteObj" quot.Raw

/// Register all JSON marker functions (must be called before compilation)
let registerJsonMarkers () =
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ jsonWrite @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ jsonWriteArr @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ jsonWriteObj @>)
