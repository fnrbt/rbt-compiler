/// Generational garbage collector for JavaScript heap objects
/// Implements Cheney's copying collection for young generation
module Js.Runtime.Gc

open System.Runtime.InteropServices
open Js.Runtime.Context

let private traceGc = false
let private gcLog fmt = Printf.kprintf (fun s -> if traceGc then eprintfn "%s" s) fmt

let private shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
let private propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
let private descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
let private descSlotsPerShapeBlock = MaxPropsPerBlock + 1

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
/// tag 0 → 16; tag 1 → align8(4 + slotCount*2); tag 2/3 → align8(4 + slotCount*4)
/// tag 4 (array) reserves +4 for expando companion pointer: align8(8 + slotCount*4)
let objectSizeFromHeader (header: int64) : int64 =
    let tag = header &&& 0xFFL
    let slotCount = (header >>> 16) &&& 0xFFFFL
    if tag = 0L then 16L
    elif tag = 1L then (4L + slotCount * 2L + 7L) &&& ~~~7L
    elif tag = 4L then (8L + slotCount * 4L + 7L) &&& ~~~7L
    elif tag = 5L then 8L  // Box: [header:4][value:4] = 8 bytes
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
let mutable gcCount = 0

let managedCheneyCollect (stackTop: int64) (stackBottom: int64) : int64 =
    gcCount <- gcCount + 1
    gcLog "[GC #%d] collecting..." gcCount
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

    // Offset 0 is reserved so compressed pointer 0 remains null.
    // Keep the same invariant as the bump allocator (starts at +8).
    let mutable freePtr = youngToBase + 8L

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
            if absPtr < youngFromBase || absPtr >= allocPtr then
                taggedVal
            else
                // Read uniform header
                let header = Marshal.ReadInt32(nativeint absPtr)
                if header = ForwardingMarker then
                    // Already forwarded — read new compressed ptr from offset 4
                    int64 (Marshal.ReadInt32(nativeint absPtr + 4n))
                else
                let htag = header &&& 0xFF
                // Most heap objects use the uniform header with magic=0x42.
                // RegExp (tag=6) uses a packed custom header:
                // [tag:1][flags:1][numGroups:2][lastIndex:4][bytecodeLen:4][sourceOff:4]
                let objSizeOpt =
                    if htag = 6 then
                        let bcLen = int64 (Marshal.ReadInt32(nativeint absPtr + 8n))
                        if bcLen < 0L || bcLen > youngSize then None
                        else Some ((16L + bcLen + 7L) &&& ~~~7L)
                    else
                        // Validate header magic byte (bits 8-15 must be 0x42)
                        // This rejects false-positive pointers from stack data.
                        let magic = (header >>> 8) &&& 0xFF
                        if magic <> 0x42 then None
                        elif htag > 5 then None
                        else Some (objectSizeFromHeader (int64 header))
                match objSizeOpt with
                | None -> taggedVal
                | Some objSize ->
                    // Validate: object must fit within allocated region
                    if objSize <= 0L || absPtr + objSize > allocPtr then taggedVal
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
    // Two kinds of heap references can be on the stack:
    // 1. Compressed pointers (upper 32 = 0, tag = 000): from normal JS value slots
    // 2. Absolute addresses (64-bit, in from-space range): from QuoteLang builtins that
    //    compute heapBase + compressed for direct memory access
    let mutable addr = stackTop - 8L  // start below entry RBP
    let mutable stackForwardCount = 0
    let mutable stackAbsCount = 0
    let stackSlotCount = int ((stackTop - stackBottom) / 8L)
    while addr >= stackBottom do
        let slot = Marshal.ReadInt64(nativeint addr)
        let upper = slot >>> 32
        let lower = slot &&& 0xFFFFFFFFL
        let tag = lower &&& 7L
        if upper = 0L && tag = 0L && lower <> 0L then
            // Case 1: Compressed pointer (upper 32 = 0, tag = 000, non-zero)
            let newVal = copyOrForward lower
            if newVal <> lower then
                Marshal.WriteInt64(nativeint addr, newVal &&& 0xFFFFFFFFL)
                stackForwardCount <- stackForwardCount + 1
        elif upper <> 0L && slot >= youngFromBase && slot < allocPtr then
            // Case 2: Absolute heap address (from QuoteLang builtins that
            // compute heapBase + compressed for direct memory access)
            let offset = slot - heapBase
            // Find the object base by scanning backwards for ForwardingMarker
            // or a valid heap header (magic=0x42). Objects are 8-byte aligned.
            let mutable probeOffset = offset &&& ~~~7L
            let mutable foundBase = -1L
            let mutable probeCount = 0
            while foundBase < 0L && probeCount < 64 && probeOffset >= 0L do
                let probeAbs = heapBase + probeOffset
                let probeHeader = Marshal.ReadInt32(nativeint probeAbs)
                if probeHeader = ForwardingMarker then
                    foundBase <- probeOffset
                elif ((probeHeader >>> 8) &&& 0xFF) = 0x42 then
                    // Valid header — check that original addr is within this object
                    let objSize = objectSizeFromHeader (int64 probeHeader)
                    if offset - probeOffset < objSize then
                        foundBase <- probeOffset
                probeOffset <- probeOffset - 8L
                probeCount <- probeCount + 1
            if foundBase >= 0L then
                let fieldOffset = offset - foundBase
                let newCompressed = copyOrForward foundBase
                if newCompressed <> foundBase then
                    let newAbsAddr = heapBase + newCompressed + fieldOffset
                    Marshal.WriteInt64(nativeint addr, newAbsAddr)
                    stackAbsCount <- stackAbsCount + 1
        addr <- addr - 8L
    gcLog "[GC] Phase1: scanned %d stack slots, forwarded %d compressed + %d absolute" stackSlotCount stackForwardCount stackAbsCount

    // --- Phase 1b: Log stale pointers on stack (diagnostic only) ---
    // NOTE: We do NOT sanitize (overwrite) stale-looking values. Conservative stack
    // scanning cannot distinguish real pointers from integers that happen to look like
    // heap offsets. Overwriting them corrupts non-pointer locals (e.g. loop counters,
    // return values) and causes incorrect program behavior. The forwarding pointers
    // installed in Phase 1 are sufficient — any real pointer that Phase 1 missed is
    // likely a false positive (header validation rejected it).
    let mutable staleStackCount = 0
    let mutable checkAddr = stackTop - 8L
    while checkAddr >= stackBottom do
        let slot = Marshal.ReadInt64(nativeint checkAddr)
        let upper = slot >>> 32
        let lower = slot &&& 0xFFFFFFFFL
        let tag = lower &&& 7L
        if upper = 0L && tag = 0L && lower <> 0L then
            let absPtr = heapBase + lower
            if absPtr >= youngFromBase && absPtr < allocPtr then
                let hdr = Marshal.ReadInt32(nativeint absPtr)
                let magic = (hdr >>> 8) &&& 0xFF
                if magic = 0x42 || hdr = ForwardingMarker then
                    staleStackCount <- staleStackCount + 1
                    if staleStackCount <= 10 then
                        let stackOff = stackTop - checkAddr
                        gcLog "[GC] STALE STACK at offset %d (addr=0x%X): val=0x%X (hdr=0x%08X)" stackOff checkAddr lower hdr
        checkAddr <- checkAddr - 8L
    if staleStackCount > 0 then
        gcLog "[GC] Phase1b: %d stale compressed pointers on stack (not sanitized)" staleStackCount

    // --- Phase 2: Scan context roots ---
    // globalThis (32-bit tagged Val at offset 136)
    let globalThis = int64 (Marshal.ReadInt32(ctx + nativeint (int ContextOffsets.GlobalThis)))
    let globalThisTag = globalThis &&& 7L
    if globalThisTag = 0L && globalThis <> 0L then
        let newGT = copyOrForward globalThis
        gcLog "[GC] Phase2: globalThis 0x%X -> 0x%X (tag=%d)" globalThis newGT globalThisTag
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

    // Prototype addresses and TypeError objects (64-bit compressed pointers)
    for protoOffset in [ContextOffsets.StringProtoAddr; ContextOffsets.NumberProtoAddr;
                        ContextOffsets.BooleanProtoAddr; ContextOffsets.ArrayProtoAddr;
                        ContextOffsets.ObjectProtoAddr; ContextOffsets.RegExpProtoAddr;
                        ContextOffsets.TypeErrorNullValue; ContextOffsets.TypeErrorUndefinedValue] do
        let protoVal = readCtx64 (int protoOffset)
        if protoVal <> 0L && (protoVal &&& 7L) = 0L then
            let newVal = copyOrForward protoVal
            if newVal <> protoVal then
                writeCtx64 (int protoOffset) newVal

    // Accessor communication fields can hold live heap pointers across GC safepoints.
    // If not forwarded, accessor get/set may call stale closures or stale receivers.
    for accessorOffset in [ContextOffsets.AccessorGetterFn; ContextOffsets.AccessorThisObj;
                           ContextOffsets.AccessorSetterFn; ContextOffsets.AccessorSetterThisObj;
                           ContextOffsets.AccessorSetterValue] do
        let accVal = readCtx64 (int accessorOffset)
        if accVal <> 0L && (accVal &&& 7L) = 0L then
            let newVal = copyOrForward accVal
            if newVal <> accVal then
                writeCtx64 (int accessorOffset) newVal

    // Shape descriptors store NameStr pointers for property enumeration/debugging.
    // These can point at young heap strings created at runtime, so they must be
    // forwarded just like normal heap slots or long-lived objects (notably
    // globalThis/window) will retain stale property-name pointers after GC.
    let shapeTableBase = readCtx64 (int ContextOffsets.ShapeTableBase)
    let shapeCount = readCtx64 (int ContextOffsets.ShapeCount)
    let mutable shapeNameRootCount = 0
    if shapeTableBase <> 0L && shapeCount > 0L then
        let mutable shapeIdx = 0L
        while shapeIdx < shapeCount do
            let blockBase = shapeTableBase + shapeIdx * int64 ShapeDescriptorSize
            let mutable descIdx = 0
            while descIdx < descSlotsPerShapeBlock do
                let descAddr = nativeint (blockBase + shapeHeaderSize + int64 descIdx * propDescSize)
                let nameVal = int64 (Marshal.ReadInt32(descAddr + nativeint descNameStrOffset))
                if nameVal <> 0L && (nameVal &&& 7L) = 0L then
                    let newVal = copyOrForward nameVal
                    if newVal <> nameVal then
                        Marshal.WriteInt32(descAddr + nativeint descNameStrOffset, int32 newVal)
                        shapeNameRootCount <- shapeNameRootCount + 1
                descIdx <- descIdx + 1
            shapeIdx <- shapeIdx + 1L
    gcLog "[GC] Phase2b: forwarded %d shape descriptor NameStr roots" shapeNameRootCount

    // --- Phase 2c: Scan managed roots (F# caches holding heap pointers) ---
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
    let mutable scanPtr = youngToBase + 8L
    let mutable scanObjCount = 0
    let mutable scanForwardCount = 0
    while scanPtr < freePtr do
        let header = Marshal.ReadInt32(nativeint scanPtr)
        let tag = header &&& 0xFF
        let magic = (header >>> 8) &&& 0xFF
        let slotCount = (header >>> 16) &&& 0xFFFF
        let regexObj = (tag = 6 && magic <> 0x42)
        let objSize =
            if regexObj then
                let bcLen = int64 (Marshal.ReadInt32(nativeint scanPtr + 8n))
                if bcLen < 0L then 0L else ((16L + bcLen + 7L) &&& ~~~7L)
            else
                objectSizeFromHeader (int64 header)
        scanObjCount <- scanObjCount + 1

        if regexObj then
            if objSize <= 0L then
                gcLog "[GC-SCAN] ERROR: invalid regex size at scanPtr=0x%X (obj #%d)" scanPtr scanObjCount
                scanPtr <- freePtr
            else
                // RegExp custom layout: only sourceOff at +12 is a heap pointer slot.
                let slotAddr = nativeint (scanPtr + 12L)
                let slotVal = int64 (Marshal.ReadInt32(slotAddr))
                let slotTag = slotVal &&& 7L
                if slotTag = 0L && slotVal <> 0L then
                    let newVal = copyOrForward slotVal
                    if newVal <> slotVal then
                        Marshal.WriteInt32(slotAddr, int32 newVal)
                        scanForwardCount <- scanForwardCount + 1
                scanPtr <- scanPtr + objSize
        elif magic <> 0x42 then
            gcLog "[GC-SCAN] ERROR: bad magic 0x%02X at scanPtr=0x%X (obj #%d, tag=%d, slotCount=%d, objSize=%d)" magic scanPtr scanObjCount tag slotCount objSize
            scanPtr <- freePtr  // stop scanning
        else

        // Determine scannable slots
        let struct(startOff, scanCount) =
            match tag with
            | 2 -> struct(8, max 0 (slotCount - 1))  // Object: skip shapeId at +4
            | 3 -> struct(8, max 0 (slotCount - 1))  // Function: skip funcTable SMI at +4
            | 4 -> struct(4, slotCount + 1)           // Array: expando slot + elements
            | 5 -> struct(4, 1)                       // Box: one slot at offset 4
            | _ -> struct(0, 0)                       // Number/String: no scan

        for i in 0..scanCount-1 do
            let slotAddr = nativeint (scanPtr + int64 startOff + int64 (i * 4))
            let slotVal = int64 (Marshal.ReadInt32(slotAddr))
            let slotTag = slotVal &&& 7L
            if slotTag = 0L && slotVal <> 0L then
                let newVal = copyOrForward slotVal
                if newVal <> slotVal then
                    Marshal.WriteInt32(slotAddr, int32 newVal)
                    scanForwardCount <- scanForwardCount + 1

        scanPtr <- scanPtr + objSize
    gcLog "[GC] Phase3: scanned %d objects, forwarded %d slots" scanObjCount scanForwardCount

    // --- Phase 3b: Validate globalThis slots (diagnostic) ---
    let gtVal = int64 (Marshal.ReadInt32(ctx + nativeint (int ContextOffsets.GlobalThis)))
    if (gtVal &&& 7L) = 0L && gtVal <> 0L then
        let gtAbs = heapBase + gtVal
        let gtHeader = Marshal.ReadInt32(nativeint gtAbs)
        let gtMagic = (gtHeader >>> 8) &&& 0xFF
        let gtSlotCount = (gtHeader >>> 16) &&& 0xFFFF
        gcLog "[GC] globalThis validation: abs=0x%X header=0x%08X magic=0x%02X slotCount=%d" gtAbs gtHeader gtMagic gtSlotCount
        if gtMagic = 0x42 then
            let mutable staleCount = 0
            let mutable heapPtrCount = 0
            let mutable badHeaderCount = 0
            for i in 0..gtSlotCount-2 do  // skip shapeId at offset 4, scan property slots from offset 8
                let slotAddr = nativeint (gtAbs + 8L + int64 (i * 4))
                let slotVal = int64 (Marshal.ReadInt32(slotAddr))
                if (slotVal &&& 7L) = 0L && slotVal <> 0L then
                    heapPtrCount <- heapPtrCount + 1
                    let absSlot = heapBase + slotVal
                    if absSlot >= youngFromBase && absSlot < allocPtr then
                        staleCount <- staleCount + 1
                        if staleCount <= 5 then
                            gcLog "[GC] STALE globalThis slot %d: val=0x%X abs=0x%X (still in old from-space!)" i slotVal absSlot
                    else
                        // Validate the forwarded object's header
                        let childHeader = Marshal.ReadInt32(nativeint absSlot)
                        let childMagic = (childHeader >>> 8) &&& 0xFF
                        let childTag = childHeader &&& 0xFF
                        if childMagic <> 0x42 then
                            badHeaderCount <- badHeaderCount + 1
                            if badHeaderCount <= 10 then
                                gcLog "[GC] BAD HEADER in globalThis slot %d: childAbs=0x%X header=0x%08X (magic=0x%02X tag=%d)" i absSlot childHeader childMagic childTag
                        elif heapPtrCount <= 10 then
                            let childSlotCount = (childHeader >>> 16) &&& 0xFFFF
                            gcLog "[GC] globalThis slot %d: val=0x%X abs=0x%X tag=%d slotCount=%d" i slotVal absSlot childTag childSlotCount
            gcLog "[GC] globalThis: %d heap ptrs, %d STALE, %d BAD headers" heapPtrCount staleCount badHeaderCount

    // --- Phase 4: Invalidate all ICs ---
    let icDataBase = readCtx64 (int ContextOffsets.ICDataBase)
    let icSlotCount = readCtx64 (int ContextOffsets.ICSlotCount)
    if icDataBase <> 0L && icSlotCount > 0L then
        // Each PolyICData is 72 bytes. Reset State/EntryCount AND clear entry shapes.
        // Clearing shapes is critical: the IC fast path checks entry 0's shape BEFORE
        // checking EntryCount. If a stale entry's shape matches the object's shape,
        // it would use the stale cached value (which points to old from-space after GC).
        for i in 0L..icSlotCount-1L do
            let icAddr = nativeint (icDataBase + i * 72L)
            Marshal.WriteInt32(icAddr, 0)       // EntryCount = 0
            Marshal.WriteInt32(icAddr + 4n, 0)  // State = 0
            // Clear all 4 entry ShapeIds so stale shapes can't match
            Marshal.WriteInt64(icAddr + 8n, 0L)   // Entry0.ShapeId
            Marshal.WriteInt64(icAddr + 24n, 0L)  // Entry1.ShapeId
            Marshal.WriteInt64(icAddr + 40n, 0L)  // Entry2.ShapeId
            Marshal.WriteInt64(icAddr + 56n, 0L)  // Entry3.ShapeId

    // --- Phase 5: Flip semispaces ---
    writeCtx64 (int ContextOffsets.YoungFromBase) youngToBase
    writeCtx64 (int ContextOffsets.YoungToBase) youngFromBase
    writeCtx64 (int ContextOffsets.AllocPtr) freePtr
    writeCtx64 (int ContextOffsets.AllocEnd) (youngToBase + youngSize)

    let survived = freePtr - youngToBase
    gcGeneration <- gcGeneration + 1
    gcLog "[GC #%d] done: survived=%d bytes" gcCount survived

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
