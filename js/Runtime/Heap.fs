/// Two-space copying collector heap for JavaScript objects
module Js.Runtime.Heap

open System
open System.Runtime.InteropServices
open Js.Value.Tagged
open Js.Object.Shape
open Js.Object.JsObject

module Tagged = Js.Value.Tagged

/// Default heap size (1 GB total).
[<Literal>]
let DEFAULT_HEAP_SIZE = 1024 * 1024 * 1024

/// Size of RuntimeContext struct (must match Context.fs)
/// Context is allocated immediately before heap memory so R14 can serve
/// as both heap base and context base (via negative offsets).
[<Literal>]
let CONTEXT_SIZE = Js.Runtime.Context.ContextSize

/// Context prefix: context is allocated at the start of the memory block,
/// heap memory starts at offset CONTEXT_SIZE from the allocation base.
/// This lets JIT code access context fields at [R14 - CONTEXT_SIZE + fieldOffset]
/// while R14 points to heap base.

/// Heap allocator with two young semispaces plus a reserved old generation.
/// Memory layout: [Context][Young space 0][Young space 1][Old generation][Permanent]
// Snapshot reload requires the heap's absolute base address to be stable
// across processes — compiled-builtin closures capture
// `ctxAddr` (= rawMemory) as an int64 immediate inside their JIT bytes.
// We bypass the StableAlloc pool (only 4 MiB) and mmap the heap directly
// at a fixed canonical VA.
[<DllImport("libc", EntryPoint = "mmap", SetLastError = true)>]
extern nativeint private mmapHeap(nativeint addr, unativeint length, int prot, int flags, int fd, int64 offset)

[<DllImport("libc", EntryPoint = "mprotect", SetLastError = true)>]
extern int private mprotectHeap(nativeint addr, unativeint length, int prot)

let private allocFixedHeap (preferredBase: nativeint) (size: int) : nativeint =
    let pageSize = 4096
    let padded = ((size + pageSize - 1) / pageSize) * pageSize
    let PROT_RW = 1 ||| 2
    let MAP_PRIVATE_ANON_FIXED_NR = 0x02 ||| 0x20 ||| 0x100000
    let p = mmapHeap(preferredBase, unativeint padded, PROT_RW, MAP_PRIVATE_ANON_FIXED_NR, -1, 0L)
    if p = nativeint -1 || p <> preferredBase then
        if p <> nativeint -1 && p <> preferredBase then
            ignore (mmapHeap(p, unativeint padded, 0, 0, -1, 0L))
        Marshal.AllocHGlobal(size)
    else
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
    let permSize = max 32768 (size / 10)
    // Allocate extra space for context prefix + permanent space
    let totalAlloc = CONTEXT_SIZE + size + permSize
    let rawMemory = allocFixedHeap (nativeint 0x500000000000L) totalAlloc
    // Zero the context prefix
    do for i in 0..CONTEXT_SIZE-1 do Marshal.WriteByte(rawMemory + nativeint i, 0uy)
    // Heap memory starts after context
    let memory = rawMemory + nativeint CONTEXT_SIZE
    do installGcFaultReporter rawMemory memory (memory + nativeint size)
    // Baseline YouTube bring-up still runs mostly collection-free. Use the
    // configured heap as two large semispaces instead of reserving old-gen
    // space that is not useful until GC promotion is fully hardened.
    // JS_GC_PAUSE_LOG=<file>,young=<MB> (measurement only, docs/GC-RENDERING-MEASUREMENT.md):
    // semispaces of that size, the rest of the heap is old generation, so the collector's
    // dormant promotion path runs: every survivor moves to the old generation, which is
    // never collected. Needs JS_SNAPSHOT_AUTO=0 (a snapshot holds the default layout).
    let youngSpaceSize =
        let pauseLog = Environment.GetEnvironmentVariable "JS_GC_PAUSE_LOG"
        let marker = ",young="
        let at = if String.IsNullOrEmpty pauseLog then -1 else pauseLog.IndexOf marker
        if at >= 0 then min (size / 2) (int (pauseLog.Substring(at + marker.Length)) * 1024 * 1024)
        else max 4096 (size / 2)
    let oldGenSize = size - (youngSpaceSize * 2)

    // Permanent space starts after both semispaces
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
        permFree <- used

    /// Get current free pointer
    member _.FreePtr() =
        memory + nativeint (currentSpace * youngSpaceSize + nextFree)

    /// Get space size
    member _.SpaceSize = youngSpaceSize
    member _.OldGenSize = oldGenSize

    /// Allocate raw bytes, returns pointer
    member this.AllocRaw(bytes: int) : nativeint =
        // Align to 8 bytes
        let aligned = (bytes + 7) &&& ~~~7
        if nextFree + aligned > youngSpaceSize then
            failwith "Heap overflow - need GC"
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
        let ptr = this.AllocRaw(4 + numCodeUnits * 2)  // 4 (uniform header) + code units * 2
        // Write string header: [tag:8=1][length:24=numCodeUnits]
        let header = 1 ||| (numCodeUnits <<< 8)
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
        let aligned = (bytes + 7) &&& ~~~7
        if permFree + aligned > permSize then
            failwith "Permanent space overflow"
        let ptr = permBase + nativeint permFree
        permFree <- permFree + aligned
        ptr

    /// Allocate a string in permanent space (never collected by GC)
    member this.AllocPermanentString(s: string) : nativeint =
        let numCodeUnits = s.Length
        let ptr = this.AllocPermanent(4 + numCodeUnits * 2)
        let header = 1 ||| (numCodeUnits <<< 8)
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
        Marshal.WriteInt32(ptr, 0x4200)  // uniform header: tag=0, magic=0x42, slotCount=0
        Marshal.WriteInt64(ptr + 4n, bits)
        ptr

    /// Allocate or reuse a permanent heap number and return it as JsValue.
    member this.AllocPermanentNumberValueBits(bits: int64) : JsValue =
        match permNumberCache.TryGetValue(bits) with
        | true, value -> value
        | false, _ ->
            let value = ofPointer (this.AllocPermanentNumberBits(bits))
            permNumberCache.[bits] <- value
            value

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
    member _.Reset() =
        currentSpace <- 0
        // Keep offset 0 reserved so compressed heap pointers never alias null.
        nextFree <- 8
        permFree <- 0
        permNumberCache.Clear()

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
    Marshal.WriteInt32(ptr, 0x4200)  // uniform header: tag=0, magic=0x42, slotCount=0
    let bits = System.BitConverter.DoubleToInt64Bits(d)
    Marshal.WriteInt64(ptr + 4n, bits)  // float at offset 4
    Js.Value.Tagged.ofPointer ptr  // heap offset (tag=000, converted from absolute)

/// Read a string from pointer
let readString (ptr: nativeint) =
    get().ReadString(ptr)
