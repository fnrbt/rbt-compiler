/// Generational garbage collector for JavaScript heap objects
/// Implements Cheney's copying collection for young generation
module Js.Runtime.Gc

open System.Runtime.InteropServices
open Js.Runtime.Context

// ============================================================================
// GC TypedPtr structs for safe heap object access
// ============================================================================

/// Uniform heap object header: [tag:8][gc:8][slotCount:16]
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type GcHeader =
    val mutable Bits: int32

/// Single 32-bit slot in a heap object (tagged JsVal or raw data)
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type GcSlot =
    val mutable Value: int32

/// Forwarding pointer marker — stored in GcHeader.Bits after object is copied
/// New compressed pointer stored in first slot (offset 4)
[<Literal>]
let ForwardingMarker = 0x7FFFFFFF

// ============================================================================
// Heap object layout constants (ground truth from JsToIR.fs)
// ============================================================================

/// Compute object size in bytes from uniform header (inline in QuoteLang)
/// tag = header & 0xFF, slotCount = (header >>> 16) & 0xFFFF
/// tag 0 → 16; tag 1 → align8(4 + slotCount*2); tag 2/3/4 → align8(4 + slotCount*4)
let objectSizeFromHeader (header: int64) : int64 =
    let tag = header &&& 0xFFL
    let slotCount = (header >>> 16) &&& 0xFFFFL
    if tag = 0L then 16L
    elif tag = 1L then (4L + slotCount * 2L + 7L) &&& ~~~7L
    else (4L + slotCount * 4L + 7L) &&& ~~~7L

// ============================================================================
// Card table for old→young write barrier
// ============================================================================

let mutable cardTableSize = 0
let mutable cardTableBase = 0n

let initCardTable (heapSize: int) =
    let numCards = (heapSize + 511) / 512
    cardTableSize <- numCards
    if cardTableBase <> 0n then Marshal.FreeHGlobal(cardTableBase)
    cardTableBase <- Marshal.AllocHGlobal(numCards)
    for i in 0..numCards-1 do Marshal.WriteByte(cardTableBase + nativeint i, 0uy)

// ============================================================================
// GC state initialization
// ============================================================================

/// Initialize GC context fields after heap is set up
let initGcFields (heapBase: nativeint) (spaceSize: int) =
    let fromBase = heapBase
    let toBase = heapBase + nativeint spaceSize
    writeCtx64 (int ContextOffsets.YoungFromBase) (int64 fromBase)
    writeCtx64 (int ContextOffsets.YoungToBase) (int64 toBase)
    writeCtx64 (int ContextOffsets.YoungSize) (int64 spaceSize)
    writeCtx64 (int ContextOffsets.AllocEnd) (int64 fromBase + int64 spaceSize)
    initCardTable (spaceSize * 2)
    writeCtx64 (int ContextOffsets.CardTableBase) (int64 cardTableBase)
    writeCtx64 (int ContextOffsets.OldGenBase) 0L
    writeCtx64 (int ContextOffsets.OldAllocPtr) 0L
    writeCtx64 (int ContextOffsets.OldGenEnd) 0L

/// GC generation counter — incremented on each collection
/// Used by managed code to detect when cached heap pointers may be stale
let mutable gcGeneration : int = 0

// ============================================================================
// Additional managed roots (for F# caches holding heap pointers)
// ============================================================================

/// Callback to get additional GC roots from managed code.
/// Returns array of (name, compressedPtr) pairs. GC will forward these and
/// pass updated values to the setter callback.
let mutable private getRootsCallback : (unit -> (string * int64) array) option = None
let mutable private setRootsCallback : ((string * int64) array -> unit) option = None

/// Register callbacks for managed code to provide additional GC roots
let registerManagedRoots (getter: unit -> (string * int64) array) (setter: (string * int64) array -> unit) =
    getRootsCallback <- Some getter
    setRootsCallback <- Some setter

// ============================================================================
// Managed GC implementation (called from .NET, not JIT)
// ============================================================================

/// Managed Cheney collect — called from .NET when JIT triggers GC
/// stackTop: entry RBP (top of JIT stack), stackBottom: current RSP
/// Returns bytes survived
let managedCheneyCollect (stackTop: int64) (stackBottom: int64) : int64 =
    let ctx = contextPtr
    let youngFromBase = readCtx64 (int ContextOffsets.YoungFromBase)
    let youngToBase = readCtx64 (int ContextOffsets.YoungToBase)
    let youngSize = readCtx64 (int ContextOffsets.YoungSize)
    let youngFromEnd = youngFromBase + youngSize
    let heapBase = readCtx64 (int ContextOffsets.HeapBase)
    let rawAllocPtr = readCtx64 (int ContextOffsets.AllocPtr)
    // Cap allocPtr at youngFromEnd — if a large allocation overflowed into to-space,
    // we must not scan past the from-space boundary
    let allocPtr = min rawAllocPtr youngFromEnd

    let mutable freePtr = youngToBase

    // --- Helper: copy/forward a single object ---
    // Returns the new tagged value (forwarded or original)
    let copyOrForward (taggedVal: int64) : int64 =
        let tag = taggedVal &&& 7L
        // Only heap pointers (tag=000, non-zero) need processing
        if tag <> 0L || taggedVal = 0L then taggedVal
        else
            // taggedVal is a compressed pointer (offset from heapBase)
            let absPtr = heapBase + taggedVal
            // Check if in young from-space AND within allocated region
            // (anything between allocPtr and youngFromEnd is stale garbage)
            if absPtr < youngFromBase || absPtr >= allocPtr then taggedVal
            else
                // Read uniform header
                let header = Marshal.ReadInt32(nativeint absPtr)
                if header = ForwardingMarker then
                    // Already forwarded — read new compressed ptr from offset 4
                    int64 (Marshal.ReadInt32(nativeint absPtr + 4n))
                else
                    // Validate header: tag must be 0-4
                    let htag = header &&& 0xFF
                    if htag > 4 then taggedVal  // Not a valid object header
                    else
                        // Compute object size
                        let objSize = objectSizeFromHeader (int64 header)
                        // Validate: object must fit within allocated region
                        if absPtr + objSize > allocPtr then taggedVal
                        else
                            let newAbsPtr = freePtr
                            // Copy object bytes
                            for i in 0..int objSize-1 do
                                Marshal.WriteByte(nativeint newAbsPtr + nativeint i,
                                    Marshal.ReadByte(nativeint absPtr + nativeint i))
                            freePtr <- freePtr + objSize
                            // Install forwarding pointer
                            Marshal.WriteInt32(nativeint absPtr, ForwardingMarker)
                            let newCompressed = newAbsPtr - heapBase
                            Marshal.WriteInt32(nativeint absPtr + 4n, int32 newCompressed)
                            newCompressed

    // --- Phase 1: Scan stack roots ---
    // Walk from stackTop down to stackBottom, 8 bytes at a time
    let mutable addr = stackTop - 8L  // start below entry RBP
    let mutable stackRootsFound = 0
    while addr >= stackBottom do
        let slot = Marshal.ReadInt64(nativeint addr)
        // Check if this looks like a heap pointer: upper 32 = 0, tag = 000, non-zero
        let upper = slot >>> 32
        let lower = slot &&& 0xFFFFFFFFL
        let tag = lower &&& 7L
        if upper = 0L && tag = 0L && lower <> 0L then
            stackRootsFound <- stackRootsFound + 1
            let newVal = copyOrForward lower
            if newVal <> lower then
                // Write back the 64-bit slot with updated lower 32 bits
                Marshal.WriteInt64(nativeint addr, newVal &&& 0xFFFFFFFFL)
        addr <- addr - 8L

    // --- Phase 2: Scan context roots ---
    // globalThis (32-bit tagged Val at offset 136)
    let globalThis = int64 (Marshal.ReadInt32(ctx + nativeint (int ContextOffsets.GlobalThis)))
    let globalThisTag = globalThis &&& 7L
    if globalThisTag = 0L && globalThis <> 0L then
        let newGT = copyOrForward globalThis
        if newGT <> globalThis then
            Marshal.WriteInt32(ctx + nativeint (int ContextOffsets.GlobalThis), int32 newGT)

    // FunctionProtoAddr (64-bit, compressed pointer at offset 160)
    let funcProto = readCtx64 (int ContextOffsets.FunctionProtoAddr)
    if funcProto <> 0L then
        let funcProtoTag = funcProto &&& 7L
        if funcProtoTag = 0L then
            let newFP = copyOrForward funcProto
            if newFP <> funcProto then
                writeCtx64 (int ContextOffsets.FunctionProtoAddr) newFP

    // Primitive prototype addresses (64-bit compressed pointers)
    for protoOffset in [ContextOffsets.StringProtoAddr; ContextOffsets.NumberProtoAddr; ContextOffsets.BooleanProtoAddr; ContextOffsets.ArrayProtoAddr] do
        let protoVal = readCtx64 (int protoOffset)
        if protoVal <> 0L && (protoVal &&& 7L) = 0L then
            let newVal = copyOrForward protoVal
            if newVal <> protoVal then
                writeCtx64 (int protoOffset) newVal

    // --- Phase 2b: Scan managed roots (F# caches holding heap pointers) ---
    let mutable managedRootsCount = 0
    match getRootsCallback with
    | Some getR ->
        let roots = getR()
        managedRootsCount <- roots.Length
        let updatedRoots =
            roots |> Array.map (fun (name, oldVal) ->
                let tag = oldVal &&& 7L
                if tag = 0L && oldVal <> 0L then
                    (name, copyOrForward oldVal)
                else
                    (name, oldVal))
        match setRootsCallback with
        | Some setR -> setR updatedRoots
        | None -> ()
    | None -> ()

    // --- Phase 3: Cheney scan (process to-space) ---
    let mutable scanPtr = youngToBase
    while scanPtr < freePtr do
        let header = Marshal.ReadInt32(nativeint scanPtr)
        let tag = header &&& 0xFF
        let slotCount = (header >>> 16) &&& 0xFFFF
        let objSize = objectSizeFromHeader (int64 header)

        // Determine scannable slots
        let struct(startOff, scanCount) =
            match tag with
            | 2 -> struct(8, max 0 (slotCount - 1))  // Object: skip shapeId at +4
            | 3 -> struct(8, max 0 (slotCount - 1))  // Function: skip funcTable SMI at +4
            | 4 -> struct(4, slotCount)               // Array: all slots
            | _ -> struct(0, 0)                       // Number/String: no scan

        for i in 0..scanCount-1 do
            let slotAddr = nativeint (scanPtr + int64 startOff + int64 (i * 4))
            let slotVal = int64 (Marshal.ReadInt32(slotAddr))
            let slotTag = slotVal &&& 7L
            if slotTag = 0L && slotVal <> 0L then
                let newVal = copyOrForward slotVal
                if newVal <> slotVal then
                    Marshal.WriteInt32(slotAddr, int32 newVal)

        scanPtr <- scanPtr + objSize

    // --- Phase 4: Invalidate all ICs ---
    let icDataBase = readCtx64 (int ContextOffsets.ICDataBase)
    let icSlotCount = readCtx64 (int ContextOffsets.ICSlotCount)
    if icDataBase <> 0L && icSlotCount > 0L then
        // Each PolyICData is 72 bytes. Reset State to 0 (uninit) and EntryCount to 0
        for i in 0L..icSlotCount-1L do
            let icAddr = nativeint (icDataBase + i * 72L)
            Marshal.WriteInt32(icAddr, 0)       // EntryCount = 0
            Marshal.WriteInt32(icAddr + 4n, 0)  // State = 0

    // --- Phase 5: Flip semispaces ---
    writeCtx64 (int ContextOffsets.YoungFromBase) youngToBase
    writeCtx64 (int ContextOffsets.YoungToBase) youngFromBase
    writeCtx64 (int ContextOffsets.AllocPtr) freePtr
    writeCtx64 (int ContextOffsets.AllocEnd) (youngToBase + youngSize)

    let survived = freePtr - youngToBase
    gcGeneration <- gcGeneration + 1
    eprintfn "[GC] collected: %d stack roots, %d managed roots, survived=%d freed=%d (gen=%d)"
        stackRootsFound managedRootsCount survived (youngSize - survived) gcGeneration

    survived

/// Forward a compressed pointer using forwarding pointers in old from-space (now to-space).
/// After GC flip, old from-space becomes to-space; forwarding pointers are still there.
/// Returns the forwarded compressed pointer, or the original if not forwarded.
let forwardCompressedPtr (compressed: int64) : int64 =
    if compressed = 0L || (compressed &&& 7L) <> 0L then compressed  // null or non-heap
    else
        let heapBase = readCtx64 (int ContextOffsets.HeapBase)
        let absPtr = heapBase + compressed
        // Check if this object is in the current to-space (= old from-space where forwarding ptrs live)
        let toBase = readCtx64 (int ContextOffsets.YoungToBase)
        let toSize = readCtx64 (int ContextOffsets.YoungSize)
        if absPtr >= toBase && absPtr < toBase + toSize then
            // Read header — if it's a forwarding marker, read the new compressed pointer
            let header = Marshal.ReadInt32(nativeint absPtr)
            if header = ForwardingMarker then
                int64 (Marshal.ReadInt32(nativeint absPtr + 4n))
            else
                compressed  // Not forwarded
        else
            compressed  // Not in old from-space, no forwarding needed

/// Address of the managed GC entry point (set during init)
let mutable gcEntryPointAddr : int64 = 0L

/// The actual GC trampoline called from JIT code
/// This is a .NET delegate that the JIT calls via absolute address
/// Signature: (stackTop: int64, stackBottom: int64) -> int64
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type GcDelegate = delegate of int64 * int64 -> int64

/// Prevent the delegate from being collected
let mutable private gcDelegateHandle : GcDelegate = null

/// Initialize GC trampoline — creates a .NET delegate callable from JIT
let initGcTrampoline () =
    gcDelegateHandle <- GcDelegate(fun stackTop stackBottom ->
        try
            managedCheneyCollect stackTop stackBottom
        with ex ->
            eprintfn "[GC] EXCEPTION: %s\n%s" ex.Message ex.StackTrace
            0L
    )
    let gcPtr = Marshal.GetFunctionPointerForDelegate(gcDelegateHandle)
    gcEntryPointAddr <- int64 gcPtr
