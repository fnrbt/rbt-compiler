/// Two-space copying garbage collector
/// Uses uniform 4-byte headers: [tag:8][gc:8][slotCount:16]
module Js.Runtime.Gc

open System.Runtime.InteropServices
open Js.Value.Tagged
open Js.Value.JsTypes
open Js.Object.JsObject
open Js.Runtime.Heap

// ============================================================================
// Heap Object Layout
// ============================================================================

/// Uniform header: [tag:8][gc:8][slotCount:16] = 4 bytes
/// Tags: 0=Number, 1=String, 2=Object, 3=Closure, 4=Array, 6=RegExp
/// Scannable types (contain JS value slots): Object(2), Closure(3), Array(4)
/// Raw types (opaque bytes after header): Number(0), String(1), RegExp(6)

/// Compute the allocated size of a heap object from its 4-byte header
let objectSize (objPtr: nativeint) : int =
    let tag = int (Marshal.ReadByte(objPtr))
    let slotCount = int (Marshal.ReadInt16(objPtr + 2n))
    match tag with
    | 0 -> 16                                     // Number: 4 header + 8 float = 12, pad to 16
    | 1 | 6 -> (4 + slotCount + 7) &&& ~~~7       // String/RegExp: 4 header + bytes, align to 8
    | _ -> (4 + slotCount * 4 + 7) &&& ~~~7        // Object/Closure/Array: 4 header + slots*4, align to 8

// ============================================================================
// Value Classification (using 3-bit tagging)
// ============================================================================

/// Check if a raw value is a heap pointer in the given region
/// Uses 3-bit tagging: tag=000 means heap pointer (8-byte aligned)
let isHeapPointerInRegion (value: int64) (regionBase: nativeint) (regionLimit: nativeint) : bool =
    if getTag value <> Tag.Heap || value = 0L then
        false
    else
        let ptr = nativeint value
        ptr >= regionBase && ptr < regionLimit

// ============================================================================
// Object Copying
// ============================================================================

/// Copy an object from from-space to to-space (variable size)
/// Returns the new location
let copyObject (fromPtr: nativeint) (toPtr: nativeint) (size: int) : nativeint =
    for i = 0 to size - 1 do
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
// Slot Scanning (generic, driven by uniform header)
// ============================================================================

/// Scan and update a single compressed slot if it contains a heap pointer
let scanAndUpdateSlot
    (slotAddr: nativeint)
    (fromBase: nativeint)
    (fromLimit: nativeint)
    (toFree: nativeint ref)
    : unit =
    // Read 32-bit slot value (offset from heapBase, zero-extended)
    let slotOffset = int64 (Marshal.ReadInt32(slotAddr)) &&& 0xFFFFFFFFL

    // Convert offset to absolute address for heap pointer check
    let slotValue =
        let tag = slotOffset &&& 0b111L
        if tag = 0L && slotOffset <> 0L then
            int64 heapBase + slotOffset
        else
            slotOffset

    // Check if it's a heap pointer in from-space
    if isHeapPointerInRegion slotValue fromBase fromLimit then
        let oldObjPtr = nativeint slotValue

        match tryGetForwardingPtr oldObjPtr with
        | Some newPtr ->
            Marshal.WriteInt32(slotAddr, int32 (int64 newPtr - int64 heapBase))
        | None ->
            let newPtr = !toFree
            let size = objectSize oldObjPtr
            copyObject oldObjPtr newPtr size |> ignore
            toFree := newPtr + nativeint size

            Marshal.WriteInt32(slotAddr, int32 (int64 newPtr - int64 heapBase))

/// Scan an object's slots generically using the uniform header
/// Scannable types (tag >= 2 and tag != 6): scan slotCount 32-bit slots at offset 4
let scanObject
    (objPtr: nativeint)
    (fromBase: nativeint)
    (fromLimit: nativeint)
    (toFree: nativeint ref)
    : unit =
    let tag = int (Marshal.ReadByte(objPtr))
    // Scannable types: Object(2), Closure(3), Array(4)
    // Non-scannable: Number(0), String(1), RegExp(6)
    if tag >= 2 && tag <> 6 then
        let slotCount = int (Marshal.ReadInt16(objPtr + 2n))
        for i = 0 to slotCount - 1 do
            let slotAddr = objPtr + nativeint (4 + i * 4)
            scanAndUpdateSlot slotAddr fromBase fromLimit toFree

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
        let rawValue = Marshal.ReadInt64(stackPtr)

        // Stack values are 32-bit offsets (upper bits zero)
        let tag = rawValue &&& 0b111L
        let absValue =
            if tag = 0L && rawValue <> 0L then
                int64 heapBase + rawValue
            else
                rawValue

        if isHeapPointerInRegion absValue fromBase fromLimit then
            let objPtr = nativeint absValue

            match tryGetForwardingPtr objPtr with
            | Some newPtr ->
                Marshal.WriteInt64(stackPtr, int64 newPtr - int64 heapBase)
            | None ->
                let size = objectSize objPtr
                let newPtr = toFree
                copyObject objPtr newPtr size |> ignore
                toFree <- toFree + nativeint size

                Marshal.WriteInt64(stackPtr, int64 newPtr - int64 heapBase)

        stackPtr <- stackPtr + nativeint 8

    // =========================================================================
    // Phase 2: Cheney scan - process copied objects (variable-size advance)
    // =========================================================================
    let toFreeRef = ref toFree
    while scanPtr < !toFreeRef do
        let size = objectSize scanPtr
        scanObject scanPtr fromBase fromLimit toFreeRef
        scanPtr <- scanPtr + nativeint size

    let toFree = !toFreeRef

    // =========================================================================
    // Phase 3: Flip spaces
    // =========================================================================
    let bytesUsed = int (toFree - toBase)
    heap.FlipSpaces(bytesUsed)
