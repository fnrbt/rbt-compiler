/// Two-space copying garbage collector
/// Uses new 3-bit tagging and JsVal/HeapVal discriminated unions
module Js.Runtime.Gc

open System
open System.Runtime.InteropServices
open Js.Asm.StructuredV2
open Js.Asm.Encoding
open Js.Asm.Jit
open Js.Value.Tagged
open Js.Value.JsTypes
open Js.Object.JsObject
open Js.Runtime.Heap

// ============================================================================
// Heap Object Layout Constants
// ============================================================================

/// Header size in bytes (8-byte header: tag, flags, reserved, payload)
let HEADER_BYTES = 8

/// Slot size in bytes (4-byte compressed pointers)
let SLOT_BYTES = 4

/// Maximum slots per object (for copy sizing)
let MAX_OBJECT_SLOTS = 32

/// Maximum copy size (header + max slots)
let COPY_SIZE = HEADER_BYTES + SLOT_BYTES * MAX_OBJECT_SLOTS

// ============================================================================
// Value Classification (using 3-bit tagging)
// ============================================================================

/// Check if a raw value is a heap pointer in the given region
/// Uses 3-bit tagging: tag=000 means heap pointer (8-byte aligned)
let isHeapPointerInRegion (value: int64) (regionBase: nativeint) (regionLimit: nativeint) : bool =
    // Check tag=000 (heap pointer) and non-zero
    if getTag value <> Tag.Heap || value = 0L then
        false
    else
        // With 3-bit tagging, heap pointers are the raw address (already 8-byte aligned)
        let ptr = nativeint value
        ptr >= regionBase && ptr < regionLimit

/// Read the heap object tag byte from a pointer
let readHeapTag (ptr: nativeint) : byte =
    Marshal.ReadByte(ptr)

/// Read the payload (upper 32 bits of header) - used for length/shapeId
let readHeaderPayload (ptr: nativeint) : int32 =
    Marshal.ReadInt32(ptr + nativeint 4)

// ============================================================================
// Object Copying
// ============================================================================

/// Copy an object from from-space to to-space
/// Returns the new location
let copyObject (fromPtr: nativeint) (toPtr: nativeint) : nativeint =
    // Copy fixed size (simple but wasteful - could optimize by object type)
    for i = 0 to COPY_SIZE - 1 do
        Marshal.WriteByte(toPtr + nativeint i, Marshal.ReadByte(fromPtr + nativeint i))

    // Write forwarding pointer in old location (negative value = forwarded)
    Marshal.WriteInt64(fromPtr, -(int64 toPtr))

    toPtr

/// Check if object has been forwarded (negative header value)
let tryGetForwardingPtr (objPtr: nativeint) : nativeint option =
    let header = Marshal.ReadInt64(objPtr)
    if header < 0L then
        Some (nativeint -header)
    else
        None

// ============================================================================
// Slot Scanning (by heap object type)
// ============================================================================

/// Scan and update a single compressed slot if it contains a heap pointer
let scanAndUpdateSlot
    (slotAddr: nativeint)
    (fromBase: nativeint)
    (fromLimit: nativeint)
    (toFree: nativeint ref)
    : unit =
    // Read compressed 32-bit slot value
    let compressedSlot = Marshal.ReadInt32(slotAddr)

    // Decompress to full 64-bit value (sign-extend)
    let slotValue =
        let signBit = (compressedSlot >>> 31) &&& 1
        int64 compressedSlot ||| (int64 signBit * 0xFFFFFFFF00000000L)

    // Check if it's a heap pointer in from-space
    if isHeapPointerInRegion slotValue fromBase fromLimit then
        let oldObjPtr = nativeint slotValue

        match tryGetForwardingPtr oldObjPtr with
        | Some newPtr ->
            // Already copied, update slot with compressed new pointer
            Marshal.WriteInt32(slotAddr, int32 (int64 newPtr))
        | None ->
            // Not copied yet, copy now
            let newPtr = !toFree
            copyObject oldObjPtr newPtr |> ignore
            toFree := newPtr + nativeint COPY_SIZE

            // Update slot with compressed new pointer
            Marshal.WriteInt32(slotAddr, int32 (int64 newPtr))

/// Scan an object's slots and update any heap pointers
/// Uses HeapObjTag constants for type discrimination
let scanObject
    (objPtr: nativeint)
    (fromBase: nativeint)
    (fromLimit: nativeint)
    (toFree: nativeint ref)
    : unit =
    let heapTag = readHeapTag objPtr

    match heapTag with
    | tag when tag = HeapObjTag.Number ->
        // Number - no slots to scan (just float64 data at offset 8)
        ()

    | tag when tag = HeapObjTag.String ->
        // String - no slots to scan (just UTF-8 bytes at offset 8)
        ()

    | tag when tag = HeapObjTag.Object ->
        // Object - scan property slots based on shape
        let shapeId = readHeaderPayload objPtr
        let shape = Js.Object.Shape.registry.GetShape(int64 shapeId)

        match shape with
        | Some s ->
            let maxSlot =
                if s.PropertyMap.Count = 0 then -1
                else s.PropertyMap.Values |> Seq.max

            // Scan each slot
            for i = 0 to maxSlot do
                let slotAddr = objPtr + nativeint (HEADER_BYTES + i * SLOT_BYTES)
                scanAndUpdateSlot slotAddr fromBase fromLimit toFree
        | None -> ()

    | tag when tag = HeapObjTag.Function ->
        // Function - may have closure slots
        // TODO: Scan closure captures if stored as slots
        ()

    | tag when tag = HeapObjTag.Array ->
        // Array - scan element slots
        let length = readHeaderPayload objPtr

        for i = 0 to length - 1 do
            let slotAddr = objPtr + nativeint (HEADER_BYTES + i * SLOT_BYTES)
            scanAndUpdateSlot slotAddr fromBase fromLimit toFree

    | _ ->
        // Unknown heap type - skip
        ()

// ============================================================================
// Main GC Entry Point
// ============================================================================

/// Garbage collect: copy live objects from from-space to to-space
/// Uses Cheney's algorithm (breadth-first copying)
let collect (heap: Heap) (stackBase: nativeint) (stackTop: nativeint) : unit =
    let fromBase = heap.FromSpaceBase()
    let fromLimit = heap.FromSpaceLimit()
    let toBase = heap.ToSpaceBase()

    let mutable toFree = toBase     // Next free location in to-space
    let mutable scanPtr = toBase    // Next object to scan in to-space

    // =========================================================================
    // Phase 1: Scan stack for roots
    // =========================================================================
    let mutable stackPtr = stackBase
    while stackPtr < stackTop do
        let value = Marshal.ReadInt64(stackPtr)

        // Check if this stack slot contains a heap pointer
        if isHeapPointerInRegion value fromBase fromLimit then
            let objPtr = nativeint value  // With 3-bit tagging, heap ptr is raw address

            match tryGetForwardingPtr objPtr with
            | Some newPtr ->
                // Already copied, update stack slot
                Marshal.WriteInt64(stackPtr, int64 newPtr)
            | None ->
                // Copy object to to-space
                let newPtr = toFree
                copyObject objPtr newPtr |> ignore
                toFree <- toFree + nativeint COPY_SIZE

                // Update stack slot with new location
                Marshal.WriteInt64(stackPtr, int64 newPtr)

        stackPtr <- stackPtr + nativeint 8

    // =========================================================================
    // Phase 2: Cheney scan - process copied objects
    // =========================================================================
    let toFreeRef = ref toFree
    while scanPtr < !toFreeRef do
        scanObject scanPtr fromBase fromLimit toFreeRef
        scanPtr <- scanPtr + nativeint COPY_SIZE

    let toFree = !toFreeRef

    // =========================================================================
    // Phase 3: Flip spaces
    // =========================================================================
    let bytesUsed = int (toFree - toBase)
    heap.FlipSpaces(bytesUsed)

// ============================================================================
// GC Delegate and Entry Point
// ============================================================================

/// Delegate type for GC routine (called from native code)
type GcFunc = delegate of stackBase: nativeint * stackTop: nativeint -> unit

/// Compile GC entry point (calls F# collect function)
let compileGcEntry (jit: JitCompiler) (heap: Heap) : nativeint =
    let collectFunc = Marshal.GetFunctionPointerForDelegate(GcFunc(fun stackBase stackTop ->
        collect heap stackBase stackTop
    ))

    // Simple wrapper that calls F# collect
    let code = asm (
        S.seq [
            // Args already in RDI, RSI (stack base, top) on SysV ABI
            // On Windows: RCX, RDX
            S.sub Reg.RSP 8        // Align stack
            S.movi64 Reg.RAX (uint64 collectFunc)
            S.raw [| 0xFFuy; 0xD0uy |]  // call rax
            S.addi Reg.RSP 8
            S.ret
        ]
    )

    jit.WriteCode(code)
