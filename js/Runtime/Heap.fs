/// The JavaScript heap: two nursery spaces and two old spaces, all copied by the collector
module Js.Runtime.Heap

open System
open System.Runtime.InteropServices
open Js.Value.Tagged
open Js.Object.Shape
open Js.Object.JsObject

module Tagged = Js.Value.Tagged

/// Default heap size: address space, touched as used. A reference is a signed 32-bit offset,
/// so heap and permanent space together stay under 2 GiB plus the context.
[<Literal>]
let DEFAULT_HEAP_SIZE = 1960 * 1024 * 1024

/// Size of RuntimeContext struct (must match Context.fs)
/// Context is allocated immediately before heap memory so R14 can serve
/// as both heap base and context base (via negative offsets).
[<Literal>]
let CONTEXT_SIZE = Js.Runtime.Context.ContextSize

/// Context prefix: context is allocated at the start of the memory block,
/// heap memory starts at offset CONTEXT_SIZE from the allocation base.
/// This lets JIT code access context fields at [R14 - CONTEXT_SIZE + fieldOffset]
/// while R14 points to heap base.

/// Memory layout: [Context][Nursery 0][Nursery 1][Old 0][Old 1][Permanent]. Everything live
/// in the nursery is promoted at a nursery collection; a full collection copies the old
/// space in use to the other one. A nursery space is in use at a time, its twin is only
/// there for poisoning and the trap mode.
// Snapshot reload requires the heap's absolute base address to be stable
// across processes — compiled-builtin closures capture
// `ctxAddr` (= rawMemory) as an int64 immediate inside their JIT bytes.
// We bypass the StableAlloc pool (only 4 MiB) and mmap the heap directly
// at a fixed canonical VA.
[<DllImport("libc", EntryPoint = "mmap", SetLastError = true)>]
extern nativeint private mmapHeap(nativeint addr, unativeint length, int prot, int flags, int fd, int64 offset)

[<DllImport("libc", EntryPoint = "mprotect", SetLastError = true)>]
extern int private mprotectHeap(nativeint addr, unativeint length, int prot)

[<DllImport("libc", EntryPoint = "madvise", SetLastError = true)>]
extern int private madviseHeap(nativeint addr, unativeint length, int advice)

let private allocFixedHeap (preferredBase: nativeint) (size: int) : nativeint =
    let pageSize = max 4096 Environment.SystemPageSize
    let padded = ((size + pageSize - 1) / pageSize) * pageSize
    let PROT_RW = 1 ||| 2
    let p =
        if Js.Asm.Memory.isLinux then
            let MAP_PRIVATE_ANON_FIXED_NR = 0x02 ||| 0x20 ||| 0x100000
            mmapHeap(preferredBase, unativeint padded, PROT_RW, MAP_PRIVATE_ANON_FIXED_NR, -1, 0L)
        else
            Js.Asm.Memory.Unix.mmapAtNoReplace preferredBase (unativeint padded) PROT_RW (0x02 ||| Js.Asm.Memory.Unix.MAP_ANON_FLAG) -1 0L
    if p = nativeint -1 || p <> preferredBase then
        // Compiled code (snapshot code too) embeds heap addresses (the heap's
        // control words at its base): a heap anywhere else would be corrupted.
        failwithf "FATAL: the JS heap (%d bytes) cannot be mapped at its fixed address 0x%X (mmap returned 0x%X, errno %d)"
            padded (int64 preferredBase) (int64 p) (Marshal.GetLastWin32Error())
    else
        // Transparent huge pages for the heap: a promotion touches old space for the first time, and a
        // 4 KiB fault per page is a large part of its cost. (MADV_HUGEPAGE = 14; JS_HEAP_THP=0 turns it off.)
        if Js.Asm.Memory.isLinux && Environment.GetEnvironmentVariable "JS_HEAP_THP" <> "0" then ignore (madviseHeap(p, unativeint padded, 14))
        p

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private GcFaultInstall = delegate of uint64 * uint64 * uint64 * uint64 -> int

/// JS_GC_FAULT_LIB=<path to libgcfault.so> (tools/gcfault): report a fault inside
/// the JS heap - under JS_GC_POISON=2, an access through a pointer the collector
/// did not update - with its instruction pointer and frame chain before the
/// process dies. Development aid; nothing is loaded when the variable is unset.
let private installGcFaultReporter (ctx: nativeint) (heapLo: nativeint) (heapHi: nativeint) =
    match Environment.GetEnvironmentVariable "JS_GC_FAULT_LIB" with
    | null | "" -> ()
    | path ->
        try
            let lib = NativeLibrary.Load path
            let install = Marshal.GetDelegateForFunctionPointer<GcFaultInstall>(NativeLibrary.GetExport(lib, "gcfault_install"))
            if install.Invoke(uint64 heapLo, uint64 heapHi, uint64 ctx, 0UL) <> 0 then eprintfn "[gcfault] sigaction failed"
        with ex -> eprintfn "[gcfault] cannot load %s: %s" path ex.Message

type Heap(size: int) =
    // Permanent space for property name strings (never collected)
    let permSize = max 32768 (min (size / 10) (80 * 1024 * 1024))
    // Allocate extra space for context prefix + permanent space
    let totalAlloc = CONTEXT_SIZE + size + permSize
    let rawMemory = allocFixedHeap (nativeint 0x500000000000L) totalAlloc
    // Zero the context prefix
    do for i in 0..CONTEXT_SIZE-1 do Marshal.WriteByte(rawMemory + nativeint i, 0uy)
    // Heap memory starts after context
    let memory = rawMemory + nativeint CONTEXT_SIZE
    do installGcFaultReporter rawMemory memory (memory + nativeint size)
    // JS_GC_NURSERY_KB sets the size of a nursery space. The default is 64 MiB, or a
    // sixteenth of a small heap. Whole pages, for the trap mode.
    let youngSpaceSize =
        let requested =
            match Environment.GetEnvironmentVariable "JS_GC_NURSERY_KB" with
            | null | "" -> min (64 * 1024 * 1024) (size / 16)
            | raw -> int raw * 1024
        (max 8192 (min requested (size / 4))) &&& ~~~4095
    // Both old spaces, same size. The second is untouched memory until a full collection.
    let oldGenSize = ((size - (youngSpaceSize * 2)) / 2 &&& ~~~4095) * 2

    // Permanent space starts after both semispaces
    let permLock = obj()
    let permBase = memory + nativeint size
    let mutable permFree = 0
    let permNumberCache = System.Collections.Generic.Dictionary<int64, JsValue>()

    // Current semispace (0 or 1)
    let mutable currentSpace = 0
    // Start at offset 8 - reserve offset 0 for pointer compression
    // With compressed pointers, offset 0 would compress to 0 which looks like null
    // Starting at 8 ensures all valid objects have non-zero compressed offsets
    let mutable nextFree = 8

    /// Raw allocation base (context prefix + heap)
    member _.MemoryBase = rawMemory

    /// JS_GC_POISON=2 (trap mode): the collector leaves the evacuated semispace
    /// inaccessible. Managed code that rewrites the heap wholesale (restoring the
    /// runtime image on an engine reset) must make it writable again first.
    member _.MakeAccessibleForTrapMode() =
        if Environment.GetEnvironmentVariable "JS_GC_POISON" = "2" then
            let first = (int64 memory + 4095L) &&& ~~~4095L
            let last = (int64 memory + int64 size) &&& ~~~4095L
            mprotectHeap (nativeint first, unativeint (last - first), 3) |> ignore

    /// Context address (start of context prefix, immediately before heap)
    member _.ContextBase = rawMemory

    /// Fixed base used for compressed heap pointers and context-relative JIT access.
    member _.HeapBase = memory

    /// Get base of current from-space
    member _.FromSpaceBase() =
        memory + nativeint (currentSpace * youngSpaceSize)

    /// Get limit of current from-space
    member _.FromSpaceLimit() =
        memory + nativeint ((currentSpace + 1) * youngSpaceSize)

    /// Bytes reserved for one old space.
    member _.OldSpaceSize = oldGenSize / 2

    /// Get base of to-space
    member _.ToSpaceBase() =
        memory + nativeint ((1 - currentSpace) * youngSpaceSize)

    /// Get base of old generation reservation
    member _.OldGenBase() =
        memory + nativeint (youngSpaceSize * 2)

    /// Get end of old generation reservation
    member _.OldGenEnd() =
        memory + nativeint (youngSpaceSize * 2 + oldGenSize)

    member _.PermanentBase = permBase
    member _.PermanentUsed = permFree

    member _.SyncPermanentUsed(used: int) =
        if used < 0 || used > permSize then
            failwithf "Invalid permanent-space usage: %d (capacity %d)" used permSize
        // Entries may refer to allocations made after the restored image.
        permNumberCache.Clear()
        permFree <- used

    /// Get current free pointer
    member _.FreePtr() =
        memory + nativeint (currentSpace * youngSpaceSize + nextFree)

    /// Get space size
    member _.SpaceSize = youngSpaceSize
    member _.OldGenSize = oldGenSize

    /// Managed code cannot collect: an allocation the nursery has no room for goes to old
    /// space, with the object maps updated (gc_old_alloc is the same for JIT code).
    member private _.AllocOld(aligned: int) : nativeint =
        let ctx = rawMemory
        let read (off: int64) = Marshal.ReadInt64(ctx + nativeint off)
        let write (off: int64) (v: int64) = Marshal.WriteInt64(ctx + nativeint off, v)
        let at = read Js.Runtime.Context.ContextOffsets.OldAllocPtr
        let oldEnd = read Js.IR.RuntimeContextLayout.GcOldCurBase + read Js.IR.RuntimeContextLayout.GcOldSpaceSize
        if at + int64 aligned > oldEnd then failwith "Heap overflow: old space is full"
        write Js.Runtime.Context.ContextOffsets.OldAllocPtr (at + int64 aligned)
        let off = at - read Js.Runtime.Context.ContextOffsets.OldGenBase
        let bits = nativeint (read Js.IR.RuntimeContextLayout.GcObjectBitsBase) + nativeint (off >>> 6)
        Marshal.WriteByte(bits, Marshal.ReadByte bits ||| (1uy <<< int ((off >>> 3) &&& 7L)))
        let cover = nativeint (read Js.IR.RuntimeContextLayout.GcObjectCoverBase)
        let shift = Js.IR.RuntimeContextLayout.CardShift
        let firstCard = off >>> shift
        let reference = int32 (at - int64 memory)
        if (off &&& ((1L <<< shift) - 1L)) = 0L then
            Marshal.WriteInt32(cover + nativeint (firstCard * 4L), reference)
        for c in firstCard + 1L .. (off + int64 aligned - 1L) >>> shift do
            Marshal.WriteInt32(cover + nativeint (c * 4L), reference)
        nativeint at

    /// Allocate raw bytes, returns pointer
    member this.AllocRaw(bytes: int) : nativeint =
        // Align to 8 bytes
        let aligned = (bytes + 7) &&& ~~~7
        if nextFree + aligned > youngSpaceSize then this.AllocOld aligned else
        let ptr = this.FromSpaceBase() + nativeint nextFree
        nextFree <- nextFree + aligned
        ptr

    /// Sync nextFree with JIT's allocation pointer
    /// jitAllocPtr is the absolute pointer; convert to offset from fromSpace
    /// Handles GC semispace flips: if pointer is in the other space, flip first
    member this.SyncWithJitAllocPtr(jitAllocPtr: nativeint) =
        let fromBase = this.FromSpaceBase()
        let offset = int (jitAllocPtr - fromBase)
        if offset >= 8 && offset <= youngSpaceSize then
            // Valid pointer in current from-space; only advance (never go backwards)
            if offset >= nextFree then
                nextFree <- offset
        else
            // Check if GC flipped the semispaces
            let otherBase = this.ToSpaceBase()
            let otherOffset = int (jitAllocPtr - otherBase)
            if otherOffset >= 8 && otherOffset <= youngSpaceSize then
                currentSpace <- 1 - currentSpace
                nextFree <- otherOffset
            elif offset <> 0 then
                eprintfn "WARNING: Invalid JIT allocPtr 0x%X (fromBase=0x%X, offset=%d)" jitAllocPtr fromBase offset

    /// Sync managed semispace state from the native GC context.
    member this.SyncWithNativeYoungState(youngFromBase: nativeint, jitAllocPtr: nativeint) =
        let space0 = memory
        let space1 = memory + nativeint youngSpaceSize
        if youngFromBase = space0 then
            currentSpace <- 0
        elif youngFromBase = space1 then
            currentSpace <- 1
        else
            eprintfn "WARNING: Invalid native youngFromBase 0x%X (space0=0x%X, space1=0x%X)" youngFromBase space0 space1
        let fromBase = this.FromSpaceBase()
        let offset = int (jitAllocPtr - fromBase)
        if offset >= 8 && offset <= youngSpaceSize then
            nextFree <- offset
        elif offset <> 0 then
            eprintfn "WARNING: Invalid native allocPtr 0x%X (youngFromBase=0x%X, offset=%d)" jitAllocPtr fromBase offset

    /// Flip spaces (called after GC)
    member this.FlipSpaces(newFree: int) =
        currentSpace <- 1 - currentSpace
        nextFree <- newFree

    /// Allocate a JavaScript object (fixed 20-byte struct) plus an out-of-line props
    /// array of the given initial capacity; links object.Props to it.
    member this.AllocObject(initialSlots: int) : nativeint =
        let cap = max 8 initialSlots
        let ptr = this.AllocRaw(OBJECT_FIXED_SIZE)
        initObject ptr 0
        let propsPtr = this.AllocRaw(alignedPropsArrayBytes cap)
        initPropsArray propsPtr cap
        writePropsRef ptr (Js.Value.Tagged.heapOffsetOfAbsolute propsPtr)
        ptr

    /// Allocate a JavaScript object and return as JsValue
    member this.AllocObjectValue(initialSlots: int) : JsValue =
        let ptr = this.AllocObject(initialSlots)
        ofObject ptr

    /// Allocate a string (stores [tag:4][cu0:2][cu1:2]...)
    /// Layout matches JsStringHeader: tag=1 (HeapTag.String), then UTF-16 code units
    member this.AllocString(s: string) : nativeint =
        let numCodeUnits = s.Length
        // The header's length field has 24 bits: a longer string would wrap it.
        if numCodeUnits > int Js.QuoteLang.TypedPtr.PrebuiltRangeError.MaxStringLength then
            raise (ArgumentOutOfRangeException("s", numCodeUnits, "Invalid string length: a JS string holds at most 2^24 - 1 code units"))
        let ptr = this.AllocRaw(4 + numCodeUnits * 2)  // 4 (uniform header) + code units * 2
        // Write string header: [tag:8=1][length:24=numCodeUnits]
        let header = int32 Js.QuoteLang.TypedPtr.HeapTags.String ||| (numCodeUnits <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift)
        Marshal.WriteInt32(ptr, header)
        // Write UTF-16 code units at offset 4
        for i = 0 to numCodeUnits - 1 do
            Marshal.WriteInt16(ptr + nativeint (4 + i * 2), int16 s.[i])
        ptr

    /// Allocate a string and return as JsValue
    member this.AllocStringValue(s: string) : JsValue =
        let ptr = this.AllocString(s)
        ofString ptr

    /// Allocate raw bytes in permanent space (never collected by GC)
    /// Returns absolute pointer. Compressed pointer = ptr - memory (heapBase).
    member _.AllocPermanent(bytes: int) : nativeint =
        lock permLock (fun () ->
            let aligned = (bytes + 7) &&& ~~~7
            if permFree + aligned > permSize then
                failwith "Permanent space overflow"
            let ptr = permBase + nativeint permFree
            permFree <- permFree + aligned
            ptr)

    /// Allocate a string in permanent space (never collected by GC)
    member this.AllocPermanentString(s: string) : nativeint =
        let numCodeUnits = s.Length
        if numCodeUnits > int Js.QuoteLang.TypedPtr.PrebuiltRangeError.MaxStringLength then
            raise (ArgumentOutOfRangeException("s", numCodeUnits, "Invalid string length: a JS string holds at most 2^24 - 1 code units"))
        let ptr = this.AllocPermanent(4 + numCodeUnits * 2)
        let header = int32 Js.QuoteLang.TypedPtr.HeapTags.String ||| (numCodeUnits <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift)
        Marshal.WriteInt32(ptr, header)
        for i = 0 to numCodeUnits - 1 do
            Marshal.WriteInt16(ptr + nativeint (4 + i * 2), int16 s.[i])
        ptr

    /// Allocate a permanent string and return as JsValue
    member this.AllocPermanentStringValue(s: string) : JsValue =
        let ptr = this.AllocPermanentString(s)
        ofString ptr

    /// Allocate a heap number in permanent space (never collected by GC).
    member this.AllocPermanentNumberBits(bits: int64) : nativeint =
        let ptr = this.AllocPermanent(16)
        Marshal.WriteInt32(ptr, int32 Js.QuoteLang.TypedPtr.HeapHeader.numberHeader)
        Marshal.WriteInt64(ptr + nativeint Js.QuoteLang.TypedPtr.Offsets.NumberBits, bits)
        ptr

    /// Allocate or reuse a permanent heap number and return it as JsValue.
    member this.AllocPermanentNumberValueBits(bits: int64) : JsValue =
        lock permLock (fun () ->
            match permNumberCache.TryGetValue(bits) with
            | true, value -> value
            | false, _ ->
                let value = ofPointer (this.AllocPermanentNumberBits(bits))
                permNumberCache.[bits] <- value
                value)

    /// Allocate or reuse a permanent heap number and return it as JsValue.
    member this.AllocPermanentNumberValue(d: float) : JsValue =
        this.AllocPermanentNumberValueBits(System.BitConverter.DoubleToInt64Bits(d))

    /// Read a string from a string pointer
    /// Layout: [tag:4][cu0:2][cu1:2]...
    member _.ReadString(ptr: nativeint) : string =
        // Read length from string header (bits 8-31 at offset 0)
        let header = Marshal.ReadInt32(ptr)
        let numCodeUnits = header >>> 8
        let chars = Array.zeroCreate<char> numCodeUnits
        // Read UTF-16 code units starting at offset 4
        for i = 0 to numCodeUnits - 1 do
            chars.[i] <- char (uint16 (Marshal.ReadInt16(ptr + nativeint (4 + i * 2))))
        new string(chars)

    /// Get used memory
    member _.Used = nextFree

    /// Get total size
    member _.Size = size

    /// Reset heap allocator state for a fresh test world.
    member this.Reset() =
        this.MakeAccessibleForTrapMode()
        currentSpace <- 0
        // Keep offset 0 reserved so compressed heap pointers never alias null.
        nextFree <- 8
        lock permLock (fun () ->
            permFree <- 0
            permNumberCache.Clear())

    interface IDisposable with
        member _.Dispose() =
            Marshal.FreeHGlobal(rawMemory)

/// Global heap instance
let mutable globalHeap : Heap option = None

/// Initialize global heap
let init (size: int) =
    match globalHeap with
    | Some h -> (h :> IDisposable).Dispose()
    | None -> ()
    let heap = new Heap(size)
    globalHeap <- Some heap

    // Set heap base for pointer compression
    // Note: With 3-bit tagging, special values (null, undefined, true, false)
    // are immediate tagged values, not heap addresses
    Tagged.initHeapBase heap.HeapBase

/// Initialize with default size
let initDefault() =
    // JS_HEAP_SIZE_MB applies to every way the heap comes into being (the engine
    // start-up path and the test-reset path both end here or pass the same value).
    match System.Environment.GetEnvironmentVariable "JS_HEAP_SIZE_MB" with
    | null | "" -> init DEFAULT_HEAP_SIZE
    | raw ->
        match System.Int32.TryParse raw with
        | true, mb when mb > 0 -> init (mb * 1024 * 1024)
        | _ -> failwithf "Invalid JS_HEAP_SIZE_MB value: %s" raw

/// Get global heap
let get() =
    match globalHeap with
    | Some h -> h
    | None ->
        initDefault()
        globalHeap.Value

/// Sync heap's nextFree with JIT's allocation pointer
/// Call this after running JIT code that allocates, before F# allocations
let syncWithJitAllocPtr (jitAllocPtr: nativeint) =
    get().SyncWithJitAllocPtr(jitAllocPtr)

/// Allocate a string as JsValue
let allocStringValue (s: string) =
    get().AllocStringValue(s)

/// Allocate a HeapNumber: [tag:4][padding:4][float64:8] = 16 bytes
let allocNumber (d: float) : Js.Value.Tagged.JsValue =
    let heap = get()
    let ptr = heap.AllocRaw(16)
    Marshal.WriteInt32(ptr, int32 Js.QuoteLang.TypedPtr.HeapHeader.numberHeader)
    let bits = System.BitConverter.DoubleToInt64Bits(d)
    Marshal.WriteInt64(ptr + nativeint Js.QuoteLang.TypedPtr.Offsets.NumberBits, bits)
    Js.Value.Tagged.ofPointer ptr  // heap offset (tag=000, converted from absolute)

/// Read a string from pointer
let readString (ptr: nativeint) =
    get().ReadString(ptr)
