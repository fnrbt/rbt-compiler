/// Main JS compiler using unified IR pipeline
/// JS → Expr → CPS → Linear → LowIR → x64
module Js.Compile.Compile

open System
open System.Runtime.InteropServices
open System.Security.Cryptography
open Microsoft.FSharp.NativeInterop
open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.Asm.Jit
open Js.Lang.Parser
open Js.Runtime.Builtins
open Js.Runtime.Context
open Js.Runtime.BuiltinRegistry
open Js.Compile.JsToHL
module HL = Js.IR.HighLang
module Cfg = Js.IR.CfgIR
module CpsConvert = Js.IR.CpsConvert
module Linearity = Js.IR.Linearity
module LowerToLowIR = Js.IR.LowerToLowIR
module Low = Js.IR.LowIR
module Pipeline = Js.IR.Pipeline
module JIR = Js.Compile.JsIR
open Js.IR.LowCodeGen
open Js.IR.Types
open Js.Asm.Encoding
open Js.Asm.X64Codec
open Js.IR.Ident
module Id = Js.IR.Ident

let private allocInternedStringLiteral (value: string) =
    let symbol = Js.Runtime.NameSymbols.internName value
    int64 (Js.Runtime.NameSymbols.stringBits symbol)

let private allocPermanentNumberLiteral (value: float) =
    int64 (Js.Runtime.Heap.get().AllocPermanentNumberValue(value).Bits)

// ============================================================================
// Baseline JIT Mode Flag
// ============================================================================

/// When true, use baseline JIT for initial compilation (fast compile, slower code)
let mutable useBaselineJIT = false

let private directOptimizingEntryEnabled () =
    System.Environment.GetEnvironmentVariable("JS_DIRECT_OPTIMIZING") = "1"

let private builtinRegistrationTraceEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_TRACE_BUILTIN_REGISTRATION") with
    | "1" | "true" | "True" | "TRUE" -> true
    | _ -> false

let private baselineV4Enabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V4") = "1"

let private baselineCompilerEnabled () =
    useBaselineJIT || baselineV4Enabled()

let private baselineV4DeferBodiesForSourceLength (sourceLength: int) =
    let defaultThreshold = 64 * 1024
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_DEFER_BODIES") with
    | "1" -> true
    | "0" -> false
    | _ ->
        match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_DEFER_BODY_THRESHOLD") with
        | null
        | "" -> sourceLength >= defaultThreshold
        | raw ->
            match Int32.TryParse raw with
            | true, threshold when threshold >= 0 -> sourceLength >= threshold
            | _ -> sourceLength >= defaultThreshold

let private baselineV4PreparseEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_PREPARSE") with
    | "0" | "false" | "False" | "FALSE" -> false
    | _ -> true

let private baselineV4PreparseTraceEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_PREPARSE_TRACE") with
    | "1" | "true" | "True" | "TRUE" -> true
    | _ -> false

let private baselineV4PreparseMinLength () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_PREPARSE_MIN_LENGTH") with
    | null | "" -> 500_000
    | raw ->
        match Int32.TryParse raw with
        | true, value when value >= 0 -> value
        | _ -> 500_000

let private preparsedPageScripts =
    System.Collections.Concurrent.ConcurrentDictionary<string, System.Threading.Tasks.Task<Result<Js.Lang.Ast.Program, exn>>>()

let clearPreparsedPageScripts () =
    preparsedPageScripts.Clear()

let preparsePageScripts (sources: seq<string>) =
    if baselineV4PreparseEnabled() then
        let minLength = baselineV4PreparseMinLength()
        let trace = baselineV4PreparseTraceEnabled()
        let mutable scheduled = 0
        for source in sources do
            if not (String.IsNullOrEmpty source) && source.Length >= minLength then
                let task =
                    preparsedPageScripts.GetOrAdd(
                        source,
                        fun src ->
                            scheduled <- scheduled + 1
                            if trace then
                                eprintfn "[b4-preparse] schedule len=%d" src.Length
                            System.Threading.Tasks.Task.Run(
                                System.Func<Result<Js.Lang.Ast.Program, exn>>(fun () ->
                                    let sw = System.Diagnostics.Stopwatch.StartNew()
                                    try
                                        let ast = parse src
                                        if trace then
                                            eprintfn "[b4-preparse] done len=%d elapsed=%dms" src.Length sw.ElapsedMilliseconds
                                        Ok ast
                                    with ex ->
                                        if trace then
                                            eprintfn "[b4-preparse] failed len=%d elapsed=%dms error=%s" src.Length sw.ElapsedMilliseconds ex.Message
                                        Error ex)))
                task |> ignore
        if trace && scheduled > 0 then
            eprintfn "[b4-preparse] scheduled=%d minLength=%d" scheduled minLength

let private measurePreparseTicks enabled (work: unit -> 'T) =
    if enabled then
        let start = System.Diagnostics.Stopwatch.GetTimestamp()
        let result = work()
        result, System.Diagnostics.Stopwatch.GetTimestamp() - start
    else
        work(), 0L

let private parseWithPreparseCache (profileEnabled: bool) (source: string) =
    if baselineV4PreparseEnabled() then
        match preparsedPageScripts.TryRemove source with
        | true, task ->
            measurePreparseTicks profileEnabled (fun () ->
                let trace = baselineV4PreparseTraceEnabled()
                let sw =
                    if trace then Some(System.Diagnostics.Stopwatch.StartNew())
                    else None
                let result = task.Result
                match sw with
                | Some sw -> eprintfn "[b4-preparse] consume len=%d wait=%dms completed=%b" source.Length sw.ElapsedMilliseconds task.IsCompleted
                | None -> ()
                match result with
                | Ok ast -> ast
                | Error ex -> raise ex)
        | false, _ ->
            measurePreparseTicks profileEnabled (fun () -> parse source)
    else
        measurePreparseTicks profileEnabled (fun () -> parse source)

let private baselineCompileTimerMs () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_COMPILE_TIMER_MS") with
    | null
    | "" -> 0L
    | raw ->
        match Int64.TryParse raw with
        | true, value when value > 0L -> value
        | _ -> 0L

let private baselineCompileTraceEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_COMPILE_TRACE") = "1"

let mutable private baselineCompileTimerDepth = 0

let private withBaselineCompileTimer (label: string) (work: unit -> 'T) : 'T =
    let thresholdMs = baselineCompileTimerMs ()
    let trace = baselineCompileTraceEnabled ()
    if baselineCompileTimerDepth > 0 || (thresholdMs <= 0L && not trace) then
        work ()
    else
        let sw = System.Diagnostics.Stopwatch.StartNew()
        baselineCompileTimerDepth <- baselineCompileTimerDepth + 1
        use timeoutTimer =
            if thresholdMs > 0L then
                new System.Threading.Timer(
                    (fun _ ->
                        eprintfn "[baseline-compile-timeout] label=%s threshold=%dms elapsed=%dms" label thresholdMs sw.ElapsedMilliseconds),
                    null,
                    int thresholdMs,
                    System.Threading.Timeout.Infinite)
            else
                null
        try
            try
                let result = work ()
                if trace || (thresholdMs > 0L && sw.ElapsedMilliseconds >= thresholdMs) then
                    eprintfn "[baseline-compile-done] label=%s elapsed=%dms" label sw.ElapsedMilliseconds
                result
            with ex ->
                eprintfn "[baseline-compile-failed] label=%s elapsed=%dms error=%s" label sw.ElapsedMilliseconds ex.Message
                reraise ()
        finally
            baselineCompileTimerDepth <- baselineCompileTimerDepth - 1

// ============================================================================
// Builtin Registry Bridge
// ============================================================================

/// Get a BuiltinRegistry from the js BuiltinRegistry
let getBuiltinRegistry () : Js.IR.Types.BuiltinRegistry =
    { TryGetAddress = fun name ->
        if Js.Runtime.BuiltinRegistry.isBuiltin name then
            Some (Js.Runtime.BuiltinRegistry.getAddress name)
        else
            None
      TryGetEffect = fun name ->
        Js.Runtime.BuiltinRegistry.tryGet name
        |> Option.map (fun b ->
            match b.Mode with
            | Some Js.QuoteLang.Compile.LowLevelNoGc -> Js.IR.Types.BuiltinCallEffect.NoSafepoint
            | _ -> Js.IR.Types.BuiltinCallEffect.MaySafepoint) }

// ============================================================================
// Context Buffer Accessors
// ============================================================================

/// Get heap base from context (for diagnostics)
let getHeapStateBase () = readCtx(int ContextOffsets.HeapBase)

/// Get allocation pointer from context (JIT's current allocPtr)
let getHeapStateAllocPtr () = readCtx(int ContextOffsets.AllocPtr)

/// Shape table for IC slow path (native memory, mmap-backed)
/// Each shape entry is ShapeBlockSize bytes.
/// Overflow blocks for shapes with >30 properties are allocated from the same table.
///
/// Uses mmap with a large virtual reservation (1GB = 262144 entries) so the base address
/// is stable and runtime shape creation never overflows. Only touched pages use physical memory.
[<DllImport("libc", EntryPoint = "mmap", SetLastError = true)>]
extern nativeint private shapeTableMmap(nativeint addr, unativeint length, int prot, int flags, int fd, int64 offset)

[<DllImport("libc", EntryPoint = "munmap", SetLastError = true)>]
extern int private shapeTableMunmap(nativeint addr, unativeint length)

// Large pages like YouTube can legitimately allocate beyond 1M shape-table entries once
// compile-time overflow blocks and runtime-created shapes accumulate. Reserve substantially
// more virtual address space up front; mmap-backed reservation is cheap until pages are touched.
let private shapeTableReservationSize = 16L * 1024L * 1024L * 1024L  // 16GB
let private shapeTableMaxEntries = int (shapeTableReservationSize / int64 ShapeDescriptorSize)

let mutable private shapeCapacity = shapeTableMaxEntries
let mutable private shapeTableBase =
    let preferredBase = nativeint 0x540000000000L
    let flags = 0x02 ||| 0x20 // MAP_PRIVATE|MAP_ANONYMOUS
    let fixedNoReplace = 0x100000
    let fixedPtr =
        shapeTableMmap(preferredBase, unativeint shapeTableReservationSize, 1 ||| 2, flags ||| fixedNoReplace, -1, 0L)
    let ptr =
        if fixedPtr <> nativeint -1 && fixedPtr = preferredBase then
            fixedPtr
        else
            if fixedPtr <> nativeint -1 && fixedPtr <> preferredBase then
                shapeTableMunmap(fixedPtr, unativeint shapeTableReservationSize) |> ignore
            shapeTableMmap(nativeint 0, unativeint shapeTableReservationSize, 1 ||| 2, flags, -1, 0L)
    if ptr = nativeint -1 then
        failwithf "Shape table mmap failed: %d" (Marshal.GetLastWin32Error())
    int64 ptr

/// Ensure shape table has capacity for at least `needed` entries.
/// With mmap backing, this is effectively a no-op (virtual reservation is 1GB).
let ensureShapeCapacity (needed: int) =
    if needed > shapeCapacity then
        failwithf "Shape table exhausted: %d entries needed (max %d)" needed shapeCapacity

/// Cache of property name → heap string tagged value (avoids re-allocating)
/// These are allocated early on the heap and treated as permanent (never collected).
let mutable private propNameStringCache = System.Collections.Generic.Dictionary<string, int32>()

/// Accessors for per-tab state swapping
let getShapeTableBase () = shapeTableBase
let getShapeCapacity () = shapeCapacity
let setShapeTable (baseAddr: int64) (cap: int) =
    shapeTableBase <- baseAddr
    shapeCapacity <- cap
let getPropNameStringCache () = propNameStringCache
let setPropNameStringCache (cache: System.Collections.Generic.Dictionary<string, int32>) =
    propNameStringCache <- cache
let clearPropNameStringCache () =
    propNameStringCache.Clear()

/// Clear a suffix of the active native shape table before rewinding ShapeCount.
/// This prevents runtime-created shapes from reusing stale descriptor blocks.
let clearShapeTableRange (startIndex: int64) (endIndexExclusive: int64) =
    if endIndexExclusive > startIndex then
        let blockBytes = int64 ShapeDescriptorSize
        for tableIndex in startIndex .. endIndexExclusive - 1L do
            let blockAddr = nativeint (shapeTableBase + tableIndex * blockBytes)
            for offset = 0 to (ShapeDescriptorSize / 8) - 1 do
                Marshal.WriteInt64(blockAddr + nativeint (offset * 8), 0L)

let private shapeStatsEnabled () =
    match Environment.GetEnvironmentVariable("JS_SHAPE_STATS") with
    | null
    | ""
    | "0"
    | "false"
    | "False"
    | "FALSE" -> false
    | _ -> true

let private mib (bytes: int64) =
    float bytes / 1048576.0

let dumpShapeTableSnapshot (label: string) =
    if shapeStatsEnabled() then
        let currentCount = readCtx64 (int ContextOffsets.ShapeCount)
        let touchedBytes = currentCount * int64 ShapeDescriptorSize
        let capacityBytes = int64 shapeCapacity * int64 ShapeDescriptorSize
        printfn
            "[shape-stats] snapshot=%s currentCount=%d touchedMiB=%.1f capacityMiB=%.1f entrySize=%d maxPropsPerBlock=%d"
            label
            currentCount
            (mib touchedBytes)
            (mib capacityBytes)
            ShapeDescriptorSize
            MaxPropsPerBlock

let private logShapeSyncStats
    (shapeRegistry: Js.Object.Shape.ShapeRegistry)
    (currentCount: int)
    (baseEntries: int)
    (totalEntries: int)
    =
    if shapeStatsEnabled() then
        let allShapes = shapeRegistry.AllShapes()
        let shapeCount = allShapes.Length
        let nextCounter = int shapeRegistry.NextCounter
        let headerSize = int64 (Marshal.SizeOf<ShapeHeader>())
        let descSize = int64 (Marshal.SizeOf<PropDescriptor>())
        let mutable totalProps = 0
        let mutable protoShapes = 0
        let mutable proxyShapes = 0
        let mutable overflowShapes = 0
        let mutable overflowEntries = 0
        let mutable approxUsedBytes = 0L
        let buckets = Array.zeroCreate<int> 8
        let bucketFor propCount =
            if propCount = 0 then 0
            elif propCount = 1 then 1
            elif propCount <= 4 then 2
            elif propCount <= 8 then 3
            elif propCount <= 16 then 4
            elif propCount <= 32 then 5
            elif propCount <= 64 then 6
            else 7
        for shape in allShapes do
            let propCount = shape.PropertyMap.Count
            let blocks = max 1 ((propCount + MaxPropsPerBlock - 1) / MaxPropsPerBlock)
            let extraBlocks = blocks - 1
            totalProps <- totalProps + propCount
            if shape.HasProto then protoShapes <- protoShapes + 1
            if shape.IsProxy then proxyShapes <- proxyShapes + 1
            if extraBlocks > 0 then
                overflowShapes <- overflowShapes + 1
                overflowEntries <- overflowEntries + extraBlocks
            // Approximate payload: one header per block, one descriptor per property,
            // plus one link descriptor for each overflow edge in the chain.
            approxUsedBytes <-
                approxUsedBytes
                + int64 blocks * headerSize
                + int64 propCount * descSize
                + int64 extraBlocks * descSize
            buckets.[bucketFor propCount] <- buckets.[bucketFor propCount] + 1
        let reservedBytes = int64 totalEntries * int64 ShapeDescriptorSize
        let managedReservedBytes = int64 (shapeCount + overflowEntries) * int64 ShapeDescriptorSize
        let retainedRuntimeEntries = max 0 (currentCount - nextCounter)
        let reservedWasteBytes = max 0L (reservedBytes - approxUsedBytes)
        printfn
            "[shape-stats] sync shapes=%d props=%d nextCounter=%d currentCount=%d baseEntries=%d totalEntries=%d retainedRuntimeEntries=%d protoShapes=%d proxyShapes=%d overflowShapes=%d overflowEntries=%d approxUsedMiB=%.1f reservedMiB=%.1f managedReservedMiB=%.1f approxWasteMiB=%.1f buckets=[0:%d 1:%d 2-4:%d 5-8:%d 9-16:%d 17-32:%d 33-64:%d 65+:%d]"
            shapeCount
            totalProps
            nextCounter
            currentCount
            baseEntries
            totalEntries
            retainedRuntimeEntries
            protoShapes
            proxyShapes
            overflowShapes
            overflowEntries
            (mib approxUsedBytes)
            (mib reservedBytes)
            (mib managedReservedBytes)
            (mib reservedWasteBytes)
            buckets.[0]
            buckets.[1]
            buckets.[2]
            buckets.[3]
            buckets.[4]
            buckets.[5]
            buckets.[6]
            buckets.[7]

/// Sync all registered shapes to the shape table
/// Must be called after compilation (when all shapes are known) and before JIT execution
/// Handles linked blocks for shapes with >30 properties.
let syncShapeTable (shapeRegistry: Js.Object.Shape.ShapeRegistry) =
    let allShapes = shapeRegistry.AllShapes()
    let heap = Js.Runtime.Heap.get()
    let nextCounter = int shapeRegistry.NextCounter
    let currentCount = int (readCtx64 (int ContextOffsets.ShapeCount))
    let shapesToSync =
        allShapes
        |> List.filter (fun shape -> int (shape.Id >>> 8) >= currentCount)
    // Shape descriptors are indexed by shapeId >>> 8, not by registry cardinality.
    // Reserve shape-table space above the highest allocated/reserved shape index, then
    // place compile-time overflow blocks after that reserved prefix.
    let baseEntries = max nextCounter currentCount
    // First pass: count total entries needed (reserved shape slots + overflow
    // blocks). Overflow blocks are native descriptor-table entries, not shape
    // IDs, so they must be assigned once per shape and then reused on later
    // syncs of the same registry.
    let mutable totalEntries = baseEntries
    for shape in shapesToSync do
        let propCount = shape.PropertyMap |> Seq.length
        if propCount > MaxPropsPerBlock then
            let overflowCount = (propCount - 1) / MaxPropsPerBlock
            match shapeRegistry.TryGetOverflowBlocks(shape.Id) with
            | Some(struct (startIndex, blockCount)) when blockCount = overflowCount ->
                totalEntries <- max totalEntries (int startIndex + blockCount)
            | _ ->
                let startIndex = totalEntries
                shapeRegistry.SetOverflowBlocks(shape.Id, int64 startIndex, overflowCount)
                totalEntries <- totalEntries + overflowCount
    ensureShapeCapacity totalEntries
    for shape in shapesToSync do
        let tableIndex = shape.Id >>> 8
        // New managed shapes are allocated at or above the runtime ShapeCount
        // captured when this sync starts. Older registry-owned shapes were
        // already materialized by an earlier sync; rewriting them on every lazy
        // callback makes shape sync O(total managed shapes) instead of O(new shapes).
        if tableIndex >= 0L then
            let propsWithHash =
                shape.PropertyMap
                |> Seq.map (fun kv ->
                    let nameHash = Js.Runtime.Builtins.hashPropertyName kv.Key
                    let nameStr =
                        match propNameStringCache.TryGetValue(kv.Key) with
                        | true, cached -> cached
                        | false, _ ->
                            let v = heap.AllocPermanentStringValue(kv.Key).Bits
                            propNameStringCache.[kv.Key] <- v
                            v
                    let nameSymbol = Js.Runtime.NameSymbols.internName kv.Key
                    (nameHash, kv.Value, nameStr, nameSymbol))
                |> Seq.toList
            let flags = (if shape.HasProto then 1 else 0) ||| (if shape.IsProxy then 2 else 0)
            let propCount = List.length propsWithHash
            if propCount <= MaxPropsPerBlock then
                // Single block: write all descriptors
                Js.Runtime.Builtins.writeShapeDescriptor shapeTableBase shape.Id propsWithHash flags shape.SlotCount
            else
                // Multi-block: write linked chain
                let mainAddr = nativeint (shapeTableBase + tableIndex * int64 ShapeDescriptorSize)
                let mutable overflowIdx =
                    match shapeRegistry.TryGetOverflowBlocks(shape.Id) with
                    | Some(struct (startIndex, _)) -> int startIndex
                    | None -> failwithf "missing overflow block assignment for shape 0x%X" shape.Id
                // Write header on main block
                Marshal.WriteInt32(mainAddr, propCount)
                let rawSize = Js.Object.JsObject.objectSize shape.SlotCount
                let objSize = (rawSize + 7) &&& ~~~7
                Marshal.WriteInt32(mainAddr + 4n, objSize)
                Marshal.WriteInt32(mainAddr + 8n, flags)
                Marshal.WriteInt32(mainAddr + 12n, 0) // ValidityCellIdx
                // Write descriptors across blocks
                let mutable curBlockAddr = mainAddr
                let mutable slotInBlock = 0
                for i in 0 .. propCount - 1 do
                    if slotInBlock >= MaxPropsPerBlock then
                        // Allocate overflow block and write link
                        let ovAddr = nativeint (shapeTableBase + int64 overflowIdx * int64 ShapeDescriptorSize)
                        overflowIdx <- overflowIdx + 1
                        // Write link descriptor in slot 30 of current block
                        let descSize = Marshal.SizeOf<PropDescriptor>()
                        let linkDescAddr = curBlockAddr + nativeint (Marshal.SizeOf<ShapeHeader>()) + nativeint (MaxPropsPerBlock * descSize)
                        Marshal.WriteInt64(linkDescAddr, int64 ovAddr)          // NameHash = next block ptr
                        Marshal.WriteInt32(linkDescAddr + 8n, 0xFFFF)           // SlotIndex = link sentinel
                        Marshal.WriteInt32(linkDescAddr + 12n, 0)               // NameStr = unused
                        Marshal.WriteInt32(linkDescAddr + 16n, 0)               // NameSymbol = unused
                        // Zero overflow block header
                        Marshal.WriteInt32(ovAddr, 0)
                        Marshal.WriteInt32(ovAddr + 4n, 0)
                        Marshal.WriteInt32(ovAddr + 8n, 0)
                        Marshal.WriteInt32(ovAddr + 12n, 0)
                        curBlockAddr <- ovAddr
                        slotInBlock <- 0
                    let (nameHash, slotIndex, nameStr, nameSymbol) = propsWithHash.[i]
                    let descSize = Marshal.SizeOf<PropDescriptor>()
                    let descAddr = curBlockAddr + nativeint (Marshal.SizeOf<ShapeHeader>()) + nativeint (slotInBlock * descSize)
                    Marshal.WriteInt64(descAddr, nameHash)
                    Marshal.WriteInt32(descAddr + 8n, slotIndex)  // SlotIndex in low 16 bits, flags=0 in upper
                    Marshal.WriteInt32(descAddr + 12n, nameStr)
                    Marshal.WriteInt32(descAddr + 16n, nameSymbol)
                    slotInBlock <- slotInBlock + 1
    // Patch ProtoCtorShape: make 'constructor' property non-enumerable
    // (writable=1, enumerable=0, configurable=1 → flags=5, raw=5|0x80=0x85)
    let protoCtorId = shapeRegistry.ProtoCtorShape.Id
    let protoCtorTableIndex = protoCtorId >>> 8
    if protoCtorTableIndex >= int64 currentCount then
        let protoCtorDescAddr = nativeint (shapeTableBase + protoCtorTableIndex * int64 ShapeDescriptorSize)
        // constructor is the only property (index 0); SlotIndex at header(16) + NameHash(8) = offset 24
        let ctorSlotAddr = protoCtorDescAddr + 24n
        let ctorSlotIdx = 1  // slot index (slot 0 = __proto__, slot 1 = constructor)
        let ctorFlags = 0x85  // 0x80 (flags-present) | 5 (writable+configurable, not enumerable)
        Marshal.WriteInt32(ctorSlotAddr, ctorSlotIdx ||| (ctorFlags <<< 16))

    // Update ShapeTableBase and ShapeCount in context buffer.
    // ShapeCount must be at least nextCounter (highest managed index + 1) so JIT
    // builtins allocate new shapes beyond all managed shapes.
    writeCtx(int ContextOffsets.ShapeTableBase) (nativeint shapeTableBase)
    let newCount = max nextCounter (max totalEntries currentCount)
    writeCtx(int ContextOffsets.ShapeCount) (nativeint newCount)
    logShapeSyncStats shapeRegistry currentCount baseEntries totalEntries
    dumpShapeTableSnapshot "post-sync"

// ============================================================================
// Compiled Function
// ============================================================================

/// Compiled function signature: contextPtr -> result
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type CompiledFuncWithHeap = delegate of nativeint -> int64

/// Compatibility signature for callers that do not pass heap state.
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type CompiledFunc = delegate of unit -> int64

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type GcTrampolineFunc = delegate of int64 * int64 -> int64

// ============================================================================
// Full Compilation Pipeline
// ============================================================================

/// Run compilation on a dedicated large-stack thread.
/// This keeps deep CPS/linearity passes from overflowing the default stack.
let private runWithLargeStack (f: unit -> 'T) : 'T =
    let mutable result = Unchecked.defaultof<'T>
    let mutable exn: System.Exception = null
    let t =
        System.Threading.Thread(
            (fun () ->
                try result <- f()
                with e -> exn <- e),
            1024 * 1024 * 1024)
    t.IsBackground <- true
    t.Start()
    t.Join()
    if exn <> null then
        eprintfn "Inner stack trace: %s" exn.StackTrace
        raise exn
    result

/// JIT-executed browser scripts can generate multi-megabyte frames in large real-world bundles.
/// Give those worker threads more headroom than the old 64 MB default.
let private jitExecutionThreadStackSize = 256 * 1024 * 1024

/// Compile HL.Module through pipeline to CpsProgram
let private compileModuleToCpsWithFrameMetadata (seedFrameMetadata: unit -> unit) (prog: HL.Module) : CpsConvert.CpsProgram =
    Js.IR.FrameState.clear()
    Js.IR.FrameState.clearSeededMetadata()
    seedFrameMetadata()
    Pipeline.compile prog

let private compileModuleToCps (prog: HL.Module) : CpsConvert.CpsProgram =
    compileModuleToCpsWithFrameMetadata (fun () -> ()) prog

/// Accumulated timing stats for compilation phases (milliseconds)
let mutable private timeCps = 0L
let mutable private timeLinearity = 0L
let mutable private timeLower = 0L
let mutable private timeCodegen = 0L
let mutable private timeTotal = 0L
let mutable private compileCount = 0

let dumpTimingStats () =
    if compileCount > 0 then
        eprintfn "[compile-stats] %d compilations: cps=%dms linearity=%dms lower=%dms codegen=%dms total=%dms"
            compileCount timeCps timeLinearity timeLower timeCodegen timeTotal
    if Js.IR.LowCodeGen.gcCheckCount > 0 then
        eprintfn "[gc] %d allocation checks (trampoline=0x%X)" Js.IR.LowCodeGen.gcCheckCount (Js.IR.LowCodeGen.getGcTrampoline ())

/// Accumulated lazy compilation metrics
let mutable private lazyTotalIRFunctions = 0
let mutable private lazyEagerCount = 0
let mutable private lazyDeferrableCount = 0
let mutable private lazyEagerBytes = 0
let mutable private lazyDeferredBytes = 0
let mutable private lazyDeferredModules = 0
let mutable private lazyCompilations = 0
let mutable private lastMainModuleCodeSize = 0
let mutable private lastAwaitResumeDescriptorOriginalNodeCount = 0
let mutable private lastAwaitResumeDescriptorMaterializedNodeCount = 0
let mutable private lastAwaitResumeDescriptorCpsFunctionCount = 0
let mutable private lastAwaitResumeDescriptorLoweredFunctionCount = 0
let mutable private lastAwaitResumeDescriptorHlMs = 0L
let mutable private lastAwaitResumeDescriptorCpsMs = 0L
let mutable private lastAwaitResumeDescriptorLinearityMs = 0L
let mutable private lastAwaitResumeDescriptorLowerMs = 0L
let mutable private lastAwaitResumeDescriptorCodegenMs = 0L
let mutable private lastAwaitResumeDescriptorTotalMs = 0L
let mutable private lastAwaitResumeDescriptorCodeSize = 0
let mutable lastCodeBase : int64 = 0L
let mutable lastLabelOffsets : Map<string, int> = Map.empty
let private codeBlocksLock = obj()
let allCodeBlocks = System.Collections.Generic.List<int64 * int * Map<string,int>>()
let private externalPerfMapCodeBlocks = System.Collections.Generic.List<int64 * int * Map<string,int>>()

let private codeBlockSnapshot () =
    lock codeBlocksLock (fun () -> allCodeBlocks.ToArray())

let private externalPerfMapCodeBlockSnapshot () =
    lock codeBlocksLock (fun () -> externalPerfMapCodeBlocks.ToArray())

let awaitResumeDescriptorNodeCountsForTesting () =
    lastAwaitResumeDescriptorOriginalNodeCount, lastAwaitResumeDescriptorMaterializedNodeCount

let awaitResumeDescriptorCpsFunctionCountForTesting () =
    lastAwaitResumeDescriptorCpsFunctionCount

let awaitResumeDescriptorLoweredFunctionCountForTesting () =
    lastAwaitResumeDescriptorLoweredFunctionCount

let awaitResumeDescriptorTimingForTesting () =
    lastAwaitResumeDescriptorHlMs,
    lastAwaitResumeDescriptorCpsMs,
    lastAwaitResumeDescriptorLinearityMs,
    lastAwaitResumeDescriptorLowerMs,
    lastAwaitResumeDescriptorCodegenMs,
    lastAwaitResumeDescriptorTotalMs

let awaitResumeDescriptorCodeSizeForTesting () =
    lastAwaitResumeDescriptorCodeSize

let private lazyDebugTraceTargetLocalOffset () =
    match System.Environment.GetEnvironmentVariable("JS_LAZY_DEBUG_TRACE_LOCAL") with
    | null
    | "" -> None
    | s ->
        match System.Int32.TryParse(s) with
        | true, v when v >= 0 -> Some v
        | _ -> None

let private baselineDebugTraceFtIdx () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_DEBUG_TRACE_FTIDX") with
    | null
    | "" -> None
    | s ->
        match System.Int32.TryParse(s) with
        | true, v when v >= 0 -> Some v
        | _ -> None

let private baselineDebugTraceTargetLocalOffset () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_DEBUG_TRACE_LOCAL") with
    | null
    | "" -> None
    | s ->
        match System.Int32.TryParse(s) with
        | true, v when v >= 0 -> Some v
        | _ -> None

let private lazyDebugDumpPrefix () =
    match System.Environment.GetEnvironmentVariable("JS_LAZY_DEBUG_DUMP_PREFIX") with
    | null
    | "" -> None
    | s -> Some s

let private lazyDebugDumpBodyPrefix () =
    match System.Environment.GetEnvironmentVariable("JS_LAZY_DEBUG_BODY_PREFIX") with
    | null
    | "" -> None
    | s -> Some s

let private getBaselineLazyCallbackDiscoveredPrefix () =
    match System.Environment.GetEnvironmentVariable("JS_LAZY_BASELINE_CALLBACK_DISCOVERED_PREFIX") with
    | null
    | "" -> 32
    | s ->
        match System.Int32.TryParse(s) with
        | true, v when v >= 0 -> v
        | _ -> 32

let private registerCodeBlock (codeBase: int64) (codeSize: int) (labelOffsets: Map<string, int>) =
    lock codeBlocksLock (fun () ->
        lastCodeBase <- codeBase
        lastLabelOffsets <- labelOffsets
        allCodeBlocks.Add(codeBase, codeSize, labelOffsets))
    match System.Environment.GetEnvironmentVariable("JS_DEBUG_ADDR") with
    | null
    | "" -> ()
    | raw ->
        match System.Int64.TryParse(raw, System.Globalization.NumberStyles.HexNumber, null) with
        | true, addr when addr >= codeBase && addr < codeBase + int64 codeSize ->
            let rel = int (addr - codeBase)
            let sortedLabels = labelOffsets |> Map.toList |> List.sortBy snd
            let labelsBefore = sortedLabels |> List.takeWhile (fun (_, off) -> off <= rel)
            match List.tryLast labelsBefore with
            | Some (name, off) ->
                eprintfn "[debug-addr] addr=0x%X blockBase=0x%X rel=0x%X label=%s @ +0x%X (+%d) size=0x%X"
                    addr codeBase rel name off (rel - off) codeSize
            | None ->
                eprintfn "[debug-addr] addr=0x%X blockBase=0x%X rel=0x%X <no-label> size=0x%X"
                    addr codeBase rel codeSize
        | _ -> ()

let recordExternalCodeBlock (codeBase: int64) (codeSize: int) (labelOffsets: Map<string, int>) =
    registerCodeBlock codeBase codeSize labelOffsets
    lock codeBlocksLock (fun () ->
        externalPerfMapCodeBlocks.Add(codeBase, codeSize, labelOffsets))

let private registerExternalPerfMapCodeBlock (codeBase: int64) (codeSize: int) (labelOffsets: Map<string, int>) =
    lock codeBlocksLock (fun () ->
        externalPerfMapCodeBlocks.Add(codeBase, codeSize, labelOffsets))

let private describeCodeAddressInBlock (codeBase: int64) (codeSize: int) (labelOffsets: Map<string, int>) (addr: int64) =
    if addr < codeBase || addr >= codeBase + int64 codeSize then
        None
    else
        let rel = int (addr - codeBase)
        let sortedLabels = labelOffsets |> Map.toList |> List.sortBy snd
        match sortedLabels |> List.takeWhile (fun (_, off) -> off <= rel) |> List.tryLast with
        | Some (name, off) -> Some(sprintf "%s+0x%X" name (rel - off))
        | None -> Some(sprintf "block@0x%X+0x%X" codeBase rel)

let tryDescribeCodeAddress (addr: int64) : string option =
    lock codeBlocksLock (fun () ->
        allCodeBlocks
        |> Seq.append externalPerfMapCodeBlocks
        |> Seq.tryPick (fun (codeBase, codeSize, labels) ->
            describeCodeAddressInBlock codeBase codeSize labels addr))

let private addrPatchesOfBuffer (buf: CodeBuffer) : Js.Asm.StructuredAsm.AddrPatch list =
    let relPatches =
        buf.AddressPatches
        |> List.map (fun (offset, target) ->
            ({ Offset = offset
               Target = target
               Kind = Js.Asm.StructuredAsm.Rel32Operand } : Js.Asm.StructuredAsm.AddrPatch))
    let movPatches =
        buf.MovAddressPatches
        |> List.map (fun (offset, target, reg) ->
            ({ Offset = offset
               Target = target
               Kind = Js.Asm.StructuredAsm.MovRegSlot reg } : Js.Asm.StructuredAsm.AddrPatch))
    relPatches @ movPatches

let private writeCodeBuffer (jit: JitCompiler) (buf: CodeBuffer) =
    let code = buf.ToArray()
    let patches = addrPatchesOfBuffer buf
    let addr =
        match patches with
        | [] -> jit.WriteCode code
        | _ -> jit.WriteCodeWithPatches(code, patches)
    addr, code

let private writeCodeWithAddrPatches (jit: JitCompiler) (code: byte[]) (patches: Js.Asm.StructuredAsm.AddrPatch list) =
    match patches with
    | [] -> jit.WriteCode code
    | _ -> jit.WriteCodeWithPatches(code, patches)

let private writeExternalPerfMappedBuffer (jit: JitCompiler) label (buf: CodeBuffer) =
    let addrNative, code = writeCodeBuffer jit buf
    let addr = int64 addrNative
    registerExternalPerfMapCodeBlock addr code.Length (Map.ofList [ label, 0 ])
    addr

/// JS_PERFMAP support: flatten every registered code block into (symbolName,
/// absoluteAddress, byteSize) ranges for page/BaselineV4 code. Compiler-internal
/// CPS/QuoteLang labels can be enormous during runtime-extension rebuilds, so
/// they stay out of this browser-facing perf map.
let perfMapSymbols () : (string * int64 * int64) list =
    [ for (codeBase, codeSize, labels) in externalPerfMapCodeBlockSnapshot () do
        let sorted =
            labels
            |> Map.toArray
            |> Array.sortBy snd
        for i in 0 .. sorted.Length - 1 do
            let label, off = sorted.[i]
            if off >= 0 && off < codeSize then
                let nextOff =
                    if i + 1 < sorted.Length then
                        let _, n = sorted.[i + 1]
                        min codeSize n
                    else
                        codeSize
                let size = max 1 (nextOff - off)
                yield ("JS_" + label, codeBase + int64 off, int64 size) ]

let private dumpLinearityAwaitResumeMap (phase: string) (linearProg: Linearity.LProgram) =
    let infos = Linearity.collectAwaitResumeInfos linearProg
    if not infos.IsEmpty then
        let line (info: Linearity.AwaitResumeInfo) =
            let fmtOpt = function Some id -> Id.toLabel id | None -> "-"
            let fmtList xs = xs |> List.map Id.toLabel |> String.concat ","
            let fmtInts xs = xs |> List.map string |> String.concat ","
            let fmtEnv xs = xs |> List.map (fun (id, slot) -> sprintf "%s:%d" (Id.toLabel id) slot) |> String.concat ","
            let fmtOrigin = Js.Compile.JsIRFrameState.formatOrigin
            let fmtOrigins xs = xs |> List.map fmtOrigin |> String.concat ","
            let fmtOriginOpt = function Some o -> fmtOrigin o | None -> "-"
            sprintf "phase=%s enclosing=%s cont=%s params=[%s] result=%s resultUsed=%b promise=%s pendingOrigin=%s resumeOrigin=%s evalOrigins=[%s] controlOrigins=[%s] rejectedCont=%s asyncPromise=%s resumeCont=%s env=%b envBindings=[%s] resumeEnvSlots=[%s] captures=[%s] captureOrigins=[%s] free=[%s] resumeFree=[%s]"
                phase
                (fmtOpt info.EnclosingFunction)
                (Id.toLabel info.ContName)
                (fmtList info.ContParams)
                (fmtOpt info.AwaitResultVar)
                info.AwaitResultUsed
                (fmtOpt info.AwaitPromiseVar)
                (fmtOriginOpt info.AwaitPendingOrigin)
                (fmtOriginOpt info.AwaitResumeOrigin)
                (fmtOrigins info.AwaitEvalStack)
                (fmtOrigins info.AwaitControlStack)
                (fmtOpt info.RejectedContName)
                (fmtOpt info.AsyncPromise)
                (fmtOpt info.ResumeCont)
                info.HasEnvParam
                (fmtEnv info.EnvBindings)
                (fmtInts info.ResumeEnvSlots)
                (fmtList info.ClosureCaptures)
                (fmtOrigins info.ClosureCaptureOrigins)
                (fmtList info.FreeVars)
                (fmtList info.ResumeBodyFreeVars)
        match System.Environment.GetEnvironmentVariable("JS_BASELINE_OSR_DUMP_AWAIT_MAP") with
        | null | "" ->
            if System.Environment.GetEnvironmentVariable("JS_BASELINE_TRACE_OSR") = "1" then
                for info in infos do eprintfn "[osr-await-map] %s" (line info)
        | path ->
            try
                System.IO.File.AppendAllLines(path, infos |> List.map line)
            with ex ->
                eprintfn "[osr-await-map] failed to write %s: %s" path ex.Message

/// Find the function label that contains a given absolute address
let findLabelForAddress (addr: int64) =
    let mutable bestLabel = ""
    let mutable bestBlockBase = 0L
    let mutable bestOffset = -1
    let mutable bestDelta = 0
    for (codeBase, codeSize, labels) in codeBlockSnapshot () do
        let offset = int (addr - codeBase)
        if offset >= 0 && offset < codeSize then
            for KeyValue(label, labelOff) in labels do
                if labelOff <= offset && labelOff > bestOffset then
                    bestLabel <- label
                    bestOffset <- labelOff
                    bestBlockBase <- codeBase
                    bestDelta <- offset - labelOff
    if bestLabel <> "" then Some (bestLabel, bestBlockBase, bestOffset, bestDelta)
    else None

/// Find the nearest non-IC/non-join function label at a given address
let findFuncLabelForAddress (addr: int64) =
    let mutable bestLabel = ""
    let mutable bestBlockBase = 0L
    let mutable bestOffset = -1
    let mutable bestDelta = 0
    for (codeBase, codeSize, labels) in codeBlockSnapshot () do
        let offset = int (addr - codeBase)
        if offset >= 0 && offset < codeSize then
            for KeyValue(label, labelOff) in labels do
                if labelOff <= offset && labelOff > bestOffset
                   && not (label.StartsWith("ic_"))
                   && not (label.StartsWith("join_"))
                   && not (label.StartsWith("__body_")) then
                    bestLabel <- label
                    bestOffset <- labelOff
                    bestBlockBase <- codeBase
                    bestDelta <- offset - labelOff
    if bestLabel <> "" then Some (bestLabel, bestBlockBase, bestOffset, bestDelta)
    else None

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type IndirectCallValidatorDelegate = delegate of int64 -> int64

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type FnApplyBadTraceDelegate = delegate of int64 * int64 * int64 * int64 -> int64

let mutable private indirectCallValidatorDelegate: IndirectCallValidatorDelegate = null
let mutable private indirectCallGCHandle: System.Runtime.InteropServices.GCHandle = Unchecked.defaultof<_>
let mutable private fnApplyBadTraceDelegate: FnApplyBadTraceDelegate = null
let mutable private fnApplyBadTraceGCHandle: System.Runtime.InteropServices.GCHandle = Unchecked.defaultof<_>

let mutable private nullTargetCount = 0
let private indirectCallValidatorImpl (target: int64) : int64 =
    // Reject NULL (0) targets to prevent SIGSEGV from calling address 0.
    // The caller's badLbl now throws TypeError (matching V8 behavior).
    if target = 0L then
        nullTargetCount <- nullTargetCount + 1
        if nullTargetCount <= 3 then
            eprintfn "[validator] REJECTED null target #%d" nullTargetCount
        elif nullTargetCount % 1000 = 0 then
            eprintfn "[validator] null target count: %d" nullTargetCount
        0L
    else 1L

let private configureIndirectCallSafety (jit: JitCompiler) =
    configureIndirectCallGuard (int64 jit.ExecBase) (int64 jit.ExecBase + int64 jit.RegionSize)
    if obj.ReferenceEquals(indirectCallValidatorDelegate, null) then
        indirectCallValidatorDelegate <- IndirectCallValidatorDelegate(indirectCallValidatorImpl)
        indirectCallGCHandle <- System.Runtime.InteropServices.GCHandle.Alloc(indirectCallValidatorDelegate)
    let validatorPtr = Marshal.GetFunctionPointerForDelegate(indirectCallValidatorDelegate)
    configureIndirectCallValidator (int64 validatorPtr)

let private fnApplyBadTraceImpl (fnValue: int64) (thisArg: int64) (argsArray: int64) (envArgCount: int64) : int64 =
    match Environment.GetEnvironmentVariable("JS_TRACE_FN_APPLY_BAD") with
    | "1"
    | "true"
    | "True"
    | "TRUE" ->
        let heapBase =
            try Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.HeapBase)
            with _ -> 0L
        let describe bits =
            try
                if bits = int64 Js.Value.Tagged.jsUndefined then
                    "undefined"
                elif bits = int64 Js.Value.Tagged.jsNull then
                    "null"
                elif bits = 0L || (bits &&& 7L) <> 0L then
                    sprintf "imm(0x%X,tag=%d)" (uint64 bits) (bits &&& 7L)
                else
                    let abs = nativeint (heapBase + bits)
                    let header = int64 (Marshal.ReadInt32 abs)
                    let slot4 = int64 (Marshal.ReadInt32(abs + nativeint 4))
                    let slot8 =
                        try int64 (Marshal.ReadInt32(abs + nativeint 8))
                        with _ -> 0L
                    let slot12 =
                        try int64 (Marshal.ReadInt32(abs + nativeint 12))
                        with _ -> 0L
                    let slot16 =
                        try int64 (Marshal.ReadInt32(abs + nativeint 16))
                        with _ -> 0L
                    sprintf
                        "heap(0x%X,tag=%d,header=0x%X,len=%d,slot4=0x%X,slot8=0x%X,slot12=0x%X,slot16=0x%X)"
                        (uint64 bits)
                        (header &&& 0xFFL)
                        (uint64 header)
                        (if (header &&& 0xFFL) = 1L then header >>> 8 else header >>> 16)
                        (uint64 slot4)
                        (uint64 slot8)
                        (uint64 slot12)
                        (uint64 slot16)
            with ex ->
                sprintf "read-error(0x%X,%s)" (uint64 bits) ex.Message
        let callSite =
            try Js.IR.LowCodeGen.getTypeErrorCallSite()
            with _ -> 0L
        let activeScopeId, activeStmtIdx, activeStmtKind =
            Js.Runtime.ExecutionDiagnostics.getActiveBaselineExecPosition ()
        eprintfn
            "[fn-apply-bad] fn=%s this=%s args=%s env=%d callSite=%d activeScope=%d activeStmt=%d activeKind=%s"
            (describe fnValue)
            (describe thisArg)
            (describe argsArray)
            envArgCount
            callSite
            activeScopeId
            activeStmtIdx
            activeStmtKind
    | _ -> ()
    0L

let private getFnApplyBadTraceCallbackPtr () =
    if obj.ReferenceEquals(fnApplyBadTraceDelegate, null) then
        fnApplyBadTraceDelegate <- FnApplyBadTraceDelegate(fnApplyBadTraceImpl)
        fnApplyBadTraceGCHandle <- System.Runtime.InteropServices.GCHandle.Alloc(fnApplyBadTraceDelegate)
    int64 (Marshal.GetFunctionPointerForDelegate(fnApplyBadTraceDelegate))

let private fnApplyBadTraceSnapshotKey = "compile:fn_apply_bad_trace"

let snapshotExternalCallTargets () : (string * int64)[] =
    [| (fnApplyBadTraceSnapshotKey, getFnApplyBadTraceCallbackPtr ()) |]

let tryResolveSnapshotExternalCallTarget (key: string) : int64 option =
    if key = fnApplyBadTraceSnapshotKey then
        Some(getFnApplyBadTraceCallbackPtr ())
    else
        None

let dumpLazyCompileStats () =
    if lazyCompilations > 0 then
        eprintfn "[lazy-compile] %d compilation(s): %d total IR functions, %d eager, %d deferrable"
            lazyCompilations lazyTotalIRFunctions lazyEagerCount lazyDeferrableCount
        eprintfn "[lazy-compile] eager=%d bytes, deferred=%d bytes (%d mini-modules), total=%d bytes"
            lazyEagerBytes lazyDeferredBytes lazyDeferredModules (lazyEagerBytes + lazyDeferredBytes)

let private validateFuncTableState (phase: string) (entries: (string * int) list) : unit =
    let duplicateIdx =
        entries
        |> Seq.groupBy snd
        |> Seq.choose (fun (idx, pairs) ->
            let names = pairs |> Seq.map fst |> Seq.distinct |> Seq.toList
            if List.length names > 1 then Some(idx, names) else None)
        |> Seq.toList
    if not (List.isEmpty duplicateIdx) then
        failwithf "[%s] duplicate FuncTable index ownership: %A" phase (duplicateIdx |> List.truncate 8)

    let missing =
        entries
        |> List.choose (fun (name, idx) ->
            let addr = Js.Runtime.FuncTable.lookup idx
            if addr = 0L then Some(name, idx) else None)
    if not (List.isEmpty missing) then
        failwithf "[%s] unpatched FuncTable entries (%d): %A" phase missing.Length (missing |> List.truncate 12)

/// Compile HL.Expr through full pipeline to machine code using the supplied
/// optimization contract. Default callers should use the open-world wrapper.
let compileIRToMachineCodeWithOptimizationContractAndConvention
    (optimizationContract: ProgramOptimizationContract)
    (backend: IBackend)
    (jit: JitCompiler)
    (jsCallConvention: bool)
    (ir: HL.Expr)
    : nativeint =
    runWithLargeStack (fun () ->
        configureIndirectCallSafety jit
        LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
        LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
        LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
        LowerToLowIR.heapBaseAddr <- readCtx64 (int ContextOffsets.HeapBase)
        let allocPermString = allocInternedStringLiteral
        LowerToLowIR.allocPermanentString <- allocPermString
        Js.IR.CpsEmit.allocPermanentString <- allocPermString
        Js.IR.CpsEmit.allocPermanentNumber <- allocPermanentNumberLiteral
        LowerToLowIR.lookupFuncExprJsName <- Js.Compile.JsToHL.getFuncExprJsName
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let prog: HL.Module = { Main = ir }
        eprintfn "[compile-ir] stage=cps"
        let cpsProg = compileModuleToCps prog
        let t1 = sw.ElapsedMilliseconds
        eprintfn "[compile-ir] stage=linearity"
        let linearProg = Linearity.linearizeProgramWithOptimizationContract optimizationContract cpsProg
        let t2 = sw.ElapsedMilliseconds
        match System.Environment.GetEnvironmentVariable("JS_DUMP_IR_LINEARITY_PRETTY") with
        | null | "" -> ()
        | path ->
            try
                let text =
                    [
                        yield "=== Functions ==="
                        for f in linearProg.Functions do
                            yield sprintf "fun %s(%s) this=%b env=%b =" (Js.IR.Ident.toLabel f.Name) (f.Params |> List.map Js.IR.Ident.toLabel |> String.concat ", ") f.HasThisParam f.HasEnvParam
                            yield Js.IR.Linearity.prettyExpr "  " f.Body
                            yield ""
                        yield "=== Main ==="
                        yield Js.IR.Linearity.prettyExpr "" linearProg.Main
                    ]
                    |> String.concat "\n"
                System.IO.File.WriteAllText(path, text)
            with ex ->
                eprintfn "[dump-ir-linearity-pretty] failed: %s" ex.Message
        eprintfn "[compile-ir] stage=lower"
        let lowProg = LowerToLowIR.lowerProgramWithOptimizationContract optimizationContract linearProg jsCallConvention false
        let t3 = sw.ElapsedMilliseconds
        match System.Environment.GetEnvironmentVariable("JS_DUMP_IR_LOWIR") with
        | null | "" -> ()
        | path ->
            try
                System.IO.File.WriteAllText(path, sprintf "%A" lowProg)
            with ex ->
                eprintfn "[dump-ir-lowir] failed: %s" ex.Message
        eprintfn "[compile-ir] stage=codegen"
        let (code, addrPatches, labelOffsets) = compileProgramToBytesWithLabels backend (getBuiltinRegistry()) lowProg jsCallConvention
        match System.Environment.GetEnvironmentVariable("JS_DUMP_IR_CODE_PREFIX") with
        | null | "" -> ()
        | prefix ->
            try
                System.IO.File.WriteAllBytes(prefix + ".bin", code)
                let lines =
                    labelOffsets
                    |> Map.toList
                    |> List.sortBy snd
                    |> List.map (fun (name, off) -> sprintf "%08X %s" off name)
                System.IO.File.WriteAllLines(prefix + ".labels", lines)
            with ex ->
                eprintfn "[dump-ir-code] failed: %s" ex.Message
        let t4 = sw.ElapsedMilliseconds
        (match System.Environment.GetEnvironmentVariable("JS_TRACE_BUILTIN") with
         | "*" -> eprintfn "[trace-main] %d bytes (main-pipeline module compile, %d labels)" code.Length labelOffsets.Count
         | _ -> ())
        if t4 > 500L || System.Environment.GetEnvironmentVariable("JS_COMPILE_IR_TIMING") = "1" then
            eprintfn
                "[compile-ir] timing: cps=%dms linearity=%dms lower=%dms codegen=%dms total=%dms code=%d labels=%d"
                t1
                (t2 - t1)
                (t3 - t2)
                (t4 - t3)
                t4
                code.Length
                labelOffsets.Count
        compileCount <- compileCount + 1
        timeCps <- timeCps + t1; timeLinearity <- timeLinearity + (t2-t1)
        timeLower <- timeLower + (t3-t2); timeCodegen <- timeCodegen + (t4-t3)
        timeTotal <- timeTotal + t4
        let codeBase = writeCodeWithAddrPatches jit code addrPatches
        registerCodeBlock (int64 codeBase) code.Length labelOffsets
        for KeyValue(funcName, ftIdx) in LowerToLowIR.getLinearityFuncTableIndices() do
            match Map.tryFind funcName labelOffsets with
            | Some byteOffset ->
                Js.Runtime.FuncTable.patch ftIdx (int64 codeBase + int64 byteOffset)
            | None ->
                eprintfn "WARNING: Linearity funcTable entry '%s' (idx=%d) not found in compileIRToMachineCode labels" funcName ftIdx
        codeBase
    )

let compileIRToMachineCodeWithOptimizationContract
    (optimizationContract: ProgramOptimizationContract)
    (backend: IBackend)
    (jit: JitCompiler)
    (ir: HL.Expr)
    : nativeint =
    compileIRToMachineCodeWithOptimizationContractAndConvention optimizationContract backend jit true ir

/// Compile HL.Expr through full pipeline to machine code
let compileIRToMachineCode (backend: IBackend) (jit: JitCompiler) (ir: HL.Expr) : nativeint =
    compileIRToMachineCodeWithOptimizationContract ProgramOptimizationContract.openWorld backend jit ir

/// Debug flag: when true, dump LowIR for the next compilation
let mutable dumpLowIR = false

/// Compile Module (with functions) through full pipeline to machine code
let compileProgramToMachineCodeWithOptimizationContract
    (optimizationContract: ProgramOptimizationContract)
    (backend: IBackend)
    (jit: JitCompiler)
    (prog: HL.Module)
    : nativeint =
    runWithLargeStack (fun () ->
        configureIndirectCallSafety jit
        // Set up funcTable callbacks and heap base for Linearity closure format
        LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
        LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
        LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
        LowerToLowIR.heapBaseAddr <- readCtx64 (int ContextOffsets.HeapBase)
        let allocPermString = allocInternedStringLiteral
        LowerToLowIR.allocPermanentString <- allocPermString
        Js.IR.CpsEmit.allocPermanentString <- allocPermString
        Js.IR.CpsEmit.allocPermanentNumber <- allocPermanentNumberLiteral
        LowerToLowIR.lookupFuncExprJsName <- Js.Compile.JsToHL.getFuncExprJsName
        let gc0b = System.GC.CollectionCount(0)
        let gc1b = System.GC.CollectionCount(1)
        let gc2b = System.GC.CollectionCount(2)
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let cpsCountBefore = Js.IR.CpsEmit.getCpsCounter()
        eprintfn "[compile-main] stage=cps (counter=%d)" cpsCountBefore
        let cpsProg = compileModuleToCps prog
        let cpsCountAfter = Js.IR.CpsEmit.getCpsCounter()
        let t1 = sw.ElapsedMilliseconds
        eprintfn "[compile-main] cps done (counter=%d, delta=%d)" cpsCountAfter (cpsCountAfter - cpsCountBefore)
        eprintfn "[compile-main] stage=linearity"
        let linearProg = Linearity.linearizeProgramWithOptimizationContract optimizationContract cpsProg
        dumpLinearityAwaitResumeMap "main" linearProg
        let t2 = sw.ElapsedMilliseconds
        match System.Environment.GetEnvironmentVariable("JS_DUMP_MAIN_LINEARITY") with
        | null | "" -> ()
        | path ->
            try
                System.IO.File.WriteAllText(path, sprintf "%A" linearProg)
            with ex ->
                eprintfn "[dump-main-linearity] failed: %s" ex.Message
        match System.Environment.GetEnvironmentVariable("JS_DUMP_MAIN_LINEARITY_PRETTY") with
        | null | "" -> ()
        | path ->
            try
                let text =
                    [
                        yield "=== Functions ==="
                        for f in linearProg.Functions do
                            yield sprintf "fun %s(%s) this=%b env=%b =" (Js.IR.Ident.toLabel f.Name) (f.Params |> List.map Js.IR.Ident.toLabel |> String.concat ", ") f.HasThisParam f.HasEnvParam
                            yield Js.IR.Linearity.prettyExpr "  " f.Body
                            yield ""
                        yield "=== Main ==="
                        yield Js.IR.Linearity.prettyExpr "" linearProg.Main
                    ]
                    |> String.concat "\n"
                System.IO.File.WriteAllText(path, text)
            with ex ->
                eprintfn "[dump-main-linearity-pretty] failed: %s" ex.Message
        eprintfn "[compile-main] stage=lower"
        let lowProg = LowerToLowIR.lowerProgramWithOptimizationContract optimizationContract linearProg true false
        let t3 = sw.ElapsedMilliseconds
        match System.Environment.GetEnvironmentVariable("JS_DUMP_MAIN_LOWIR") with
        | null | "" -> ()
        | path ->
            try
                System.IO.File.WriteAllText(path, sprintf "%A" lowProg)
            with ex ->
                eprintfn "[dump-main-lowir] failed: %s" ex.Message
        dumpLowIR <- false
        eprintfn "[compile-main] stage=codegen"
        let (code, addrPatches, labelOffsets) = compileProgramToBytesWithLabels backend (getBuiltinRegistry()) lowProg true
        match System.Environment.GetEnvironmentVariable("JS_DUMP_MAIN_CODE_PREFIX") with
        | null | "" -> ()
        | prefix ->
            try
                System.IO.File.WriteAllBytes(prefix + ".bin", code)
                let lines =
                    labelOffsets
                    |> Map.toList
                    |> List.sortBy snd
                    |> List.map (fun (name, off) -> sprintf "%08X %s" off name)
                System.IO.File.WriteAllLines(prefix + ".labels", lines)
            with ex ->
                eprintfn "[dump-main-code] failed: %s" ex.Message
        lastMainModuleCodeSize <- code.Length
        let codeHash =
            let bytes = SHA256.HashData(code)
            BitConverter.ToString(bytes).Replace("-", "").Substring(0, 16)
        eprintfn "[code-hash] bytes=%d labels=%d hash=%s" code.Length labelOffsets.Count codeHash
        // Check for label offsets of 0 (potential null function pointers)
        let t4 = sw.ElapsedMilliseconds
        let gc0 = System.GC.CollectionCount(0) - gc0b
        let gc1 = System.GC.CollectionCount(1) - gc1b
        let gc2 = System.GC.CollectionCount(2) - gc2b
        eprintfn "[compile-main] timing: cps=%dms linearity=%dms lower=%dms codegen=%dms total=%dms gc0=%d gc1=%d gc2=%d" t1 (t2-t1) (t3-t2) (t4-t3) t4 gc0 gc1 gc2
        compileCount <- compileCount + 1
        timeCps <- timeCps + t1; timeLinearity <- timeLinearity + (t2-t1)
        timeLower <- timeLower + (t3-t2); timeCodegen <- timeCodegen + (t4-t3)
        timeTotal <- timeTotal + t4
        let codeBase = writeCodeWithAddrPatches jit code addrPatches
        registerCodeBlock (int64 codeBase) code.Length labelOffsets
        eprintfn "[code-base] 0x%X (size=%d)" (int64 codeBase) code.Length
        // Patch FuncTable entries with absolute function addresses
        // JsToHL closure funcTable entries
        let funcTableIndices = Js.Compile.JsToHL.getLastFuncTableIndices()
        for KeyValue(funcName, ftIdx) in funcTableIndices do
            match Map.tryFind funcName labelOffsets with
            | Some byteOffset ->
                let absAddr = int64 codeBase + int64 byteOffset
                Js.Runtime.FuncTable.patch ftIdx absAddr
            | None ->
                eprintfn "WARNING: JsToHL funcTable entry '%s' (idx=%d) not found in labels!" funcName ftIdx
        // Linearity continuation funcTable entries
        let linearityFtIndices = LowerToLowIR.getLinearityFuncTableIndices()
        for KeyValue(funcName, ftIdx) in linearityFtIndices do
            match Map.tryFind funcName labelOffsets with
            | Some byteOffset ->
                let absAddr = int64 codeBase + int64 byteOffset
                Js.Runtime.FuncTable.patch ftIdx absAddr
            | None ->
                eprintfn "WARNING: Linearity funcTable entry '%s' (idx=%d) not found in labels" funcName ftIdx
        codeBase
    )

/// Compile Module (with functions) through full pipeline to machine code
let compileProgramToMachineCode (backend: IBackend) (jit: JitCompiler) (prog: HL.Module) : nativeint =
    compileProgramToMachineCodeWithOptimizationContract ProgramOptimizationContract.openWorld backend jit prog

// ============================================================================
// Separate Compilation for Escaping Functions
// ============================================================================

/// Maps function name -> FuncTable index (for escaping functions)
let private funcNameToFtIdx = System.Collections.Generic.Dictionary<string, int>()

/// Reverse mapping for the current compilation: FuncTable index -> function name.
let private ftIdxToName = System.Collections.Generic.Dictionary<int, string>()

type private FuncTableDebugInfo = {
    Name: string
    Detail: string
}

let private ftIdxToDebugInfo = System.Collections.Generic.Dictionary<int, FuncTableDebugInfo>()

/// Diagnostic FuncTable descriptions span page-script compilations. Runtime
/// callbacks from an earlier script can still be active after later snippets
/// compile, so event-loop samplers must not depend on current-source maps.
let private persistentFtIdxToName = System.Collections.Generic.Dictionary<int, string>()
let private persistentFtIdxToDebugInfo = System.Collections.Generic.Dictionary<int, FuncTableDebugInfo>()

/// Last patched absolute address for each FuncTable slot.
let private ftIdxToPatchedAddr = System.Collections.Generic.Dictionary<int, int64>()
let private lazyStubAddrByFtIdx = System.Collections.Generic.Dictionary<int, int64>()
let mutable private activeLazyJit : JitCompiler option = None

let private sanitizeDebugText (text: string) =
    text.Replace("\r", " ").Replace("\n", " ").Replace("\t", " ")

let private truncateDebugText maxLength (text: string) =
    if text.Length <= maxLength then text else text.Substring(0, maxLength) + "..."

let private baselineV4FunctionBodyTraceTargets =
    lazy
        (match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_FUNC_BODY_FT") with
         | null | "" -> Set.empty
         | spec ->
            spec.Split(',', StringSplitOptions.RemoveEmptyEntries ||| StringSplitOptions.TrimEntries)
            |> Array.fold
                (fun targets entry ->
                    match entry.Split('-', StringSplitOptions.RemoveEmptyEntries ||| StringSplitOptions.TrimEntries) with
                    | [| one |] ->
                        match Int32.TryParse one with
                        | true, value -> Set.add value targets
                        | false, _ -> targets
                    | [| first; last |] ->
                        match Int32.TryParse first, Int32.TryParse last with
                        | (true, lo), (true, hi) ->
                            let lo, hi = min lo hi, max lo hi
                            [lo .. hi] |> List.fold (fun acc value -> Set.add value acc) targets
                        | _ -> targets
                    | _ -> targets)
                Set.empty)

let private traceBaselineV4FunctionBodyForFt (ftIdx: int) =
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_FUNC_BODY") = "1" then
        true
    else
        baselineV4FunctionBodyTraceTargets.Value |> Set.contains ftIdx

let private baselineV4FunctionBodyDumpDir () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_FUNC_BODY_DUMP_DIR") with
    | null | "" -> None
    | dir -> Some dir

let private baselineV4FunctionDebugInfoEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_JIT_EXEC") = "1"
    || System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_FUNC_MAP") = "1"
    || System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_FUNC_BODY") = "1"
    || not (String.IsNullOrWhiteSpace(System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_FUNC_BODY_IDS")))
    || Option.isSome (baselineV4FunctionBodyDumpDir ())

let private dumpBaselineV4FunctionBodyIfRequested (ftIdx: int) (fn: Js.Compile.JsIR.FuncDef) (detail: string) =
    match baselineV4FunctionBodyDumpDir () with
    | None -> ()
    | Some dir when traceBaselineV4FunctionBodyForFt ftIdx ->
        try
            System.IO.Directory.CreateDirectory(dir) |> ignore
            let path = System.IO.Path.Combine(dir, sprintf "ft-%d.txt" ftIdx)
            let body = fn.Body |> sprintf "%A"
            System.IO.File.WriteAllText(path, sprintf "%s\n\n%s\n" detail body)
            eprintfn "[b4-ft-body-dump] ft=%d path=%s" ftIdx path
        with ex ->
            eprintfn "[b4-ft-body-dump] failed ft=%d: %s" ftIdx ex.Message
    | Some _ -> ()

let private formatBaselineV4FunctionDebug (ftIdx: int) (fn: Js.Compile.JsIR.FuncDef) (needsEnv: bool) =
    let baseName = fn.Name |> Option.defaultValue (sprintf "<anonymous@ft%d>" ftIdx)
    let paramPreview =
        (match fn.RestParameter with
         | Some rest -> fn.Parameters @ [ "..." + rest ]
         | None -> fn.Parameters)
        |> String.concat ","
    let detail =
        sprintf
            "%s params=[%s] body=%d kind=%A strict=%b env=%b"
            baseName
            paramPreview
            fn.Body.Length
            fn.Kind
            fn.IsStrict
            needsEnv
    let detail =
        if traceBaselineV4FunctionBodyForFt ftIdx then
            let firstStmt =
                match fn.Body with
                | first :: _ -> first |> sprintf "%A" |> sanitizeDebugText |> truncateDebugText 260
                | [] -> "<empty>"
            sprintf "%s first=%s" detail firstStmt
        else
            detail
    baseName, detail

let private recordFuncTableName (ftIdx: int) (name: string) =
    ftIdxToName.[ftIdx] <- name
    persistentFtIdxToName.[ftIdx] <- name

let private recordFuncTableDebugInfo (ftIdx: int) (name: string) (detail: string) =
    let info = { Name = name; Detail = detail }
    recordFuncTableName ftIdx name
    ftIdxToDebugInfo.[ftIdx] <- info
    persistentFtIdxToDebugInfo.[ftIdx] <- info
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_TRACE_FUNC_MAP") = "1" then
        eprintfn "[b4-ft-map] ft=%d %s" ftIdx detail

let private recordBaselineV4FuncTableDebugInfo (ftIdx: int) (fn: Js.Compile.JsIR.FuncDef) (needsEnv: bool) =
    let name, detail = formatBaselineV4FunctionDebug ftIdx fn needsEnv
    dumpBaselineV4FunctionBodyIfRequested ftIdx fn detail
    recordFuncTableDebugInfo ftIdx name detail

let private describeFuncTableSlot (ftIdx: int64) =
    if ftIdx < 0L || ftIdx > int64 System.Int32.MaxValue then "<main/unknown>"
    else
        let idx = int ftIdx
        match ftIdxToDebugInfo.TryGetValue idx with
        | true, info -> info.Detail
        | _ ->
            match persistentFtIdxToDebugInfo.TryGetValue idx with
            | true, info -> info.Detail
            | _ ->
                match ftIdxToName.TryGetValue idx with
                | true, name -> name
                | _ ->
                    match persistentFtIdxToName.TryGetValue idx with
                    | true, name -> name
                    | _ -> "<unmapped>"

let private describeTypeErrorPropertyHash (propHash: int64) =
    if propHash = 0L then
        "<none>"
    else
        match Js.Runtime.StructuredClone.tryGetPropertyName propHash with
        | Some name -> name
        | None -> sprintf "hash=0x%X" (uint64 propHash)

let private patchLazyStubTarget (ftIdx: int) (absAddr: int64) =
    match lazyStubAddrByFtIdx.TryGetValue(ftIdx) with
    | true, stubAddr when stubAddr <> absAddr ->
        let rel = absAddr - (stubAddr + 5L)
        if rel >= int64 System.Int32.MinValue && rel <= int64 System.Int32.MaxValue then
            let patch =
                [|
                    0xE9uy
                    yield! BitConverter.GetBytes(int rel)
                    for _ in 5 .. 9 do
                        0x90uy
                |]
            match activeLazyJit with
            | Some jit ->
                if not (jit.TryPatchExecAddress(stubAddr, patch)) then
                    failwithf "Could not patch lazy stub ftIdx=%d at 0x%X" ftIdx stubAddr
            | None ->
                failwithf "No active JIT available to patch lazy stub ftIdx=%d" ftIdx
    | _ -> ()

let private patchFuncTable (ftIdx: int) (absAddr: int64) =
    Js.Runtime.FuncTable.patch ftIdx absAddr
    ftIdxToPatchedAddr.[ftIdx] <- absAddr
    patchLazyStubTarget ftIdx absAddr

/// Tracks which functions have already been compiled via compileMiniModule
let private compiledFunctions = System.Collections.Generic.HashSet<string>()
/// Tracks compiled deferred FuncTable slots (name-independent).
let private compiledFtIndices = System.Collections.Generic.HashSet<int>()

/// Saved deferred function bodies for lazy compilation
/// Key = function name, Value = (name, params, rest, body) binding tuple
let private savedDeferredBodies = System.Collections.Generic.Dictionary<string, Ident * Ident list * Ident option * HL.Expr>()

/// Saved non-escaping LetRec bindings (needed in mini-module for direct calls from deferred functions)
let private savedNonEscapingBindings = ResizeArray<Ident * Ident list * Ident option * HL.Expr>()
/// All top-level LetRec bindings by name for the current module.
let private savedAllBindingsByName = System.Collections.Generic.Dictionary<string, Ident * Ident list * Ident option * HL.Expr>()

/// Snapshot of lowered LowIR program captured before lazy stubbing.
/// Lazy callback compiles from this snapshot to preserve closure/capture decisions.
let mutable private savedDeferredLowProgram: Low.Program option = None
/// CFG snapshot captured before lazy lowering for giant wrapper/IIFE modules.
let mutable private savedDeferredCfgProgram: Cfg.CoreModule option = None

/// Name-indexed view of deferred snapshot functions (for on-demand subset compilation).
let mutable private savedDeferredFunctionsByName: Map<string, Low.FunDef> = Map.empty
/// Name-indexed view of deferred CFG snapshot functions.
let mutable private savedDeferredCfgFunctionsByName: Map<string, Cfg.CoreFunDef> = Map.empty
/// FuncTable index -> lowered function name (when available).
let private savedDeferredLowNameByFtIdx = System.Collections.Generic.Dictionary<int, string>()
/// FuncTable index -> CFG snapshot function name (when available).
let private savedDeferredCfgNameByFtIdx = System.Collections.Generic.Dictionary<int, string>()
/// FuncTable-indexed view of deferred snapshot functions.
let mutable private savedDeferredFunctionsByFtIdx: Map<int, Low.FunDef> = Map.empty
/// FuncTable-indexed view of deferred CFG snapshot functions.
let mutable private savedDeferredCfgFunctionsByFtIdx: Map<int, Cfg.CoreFunDef> = Map.empty

/// Direct static-call graph for functions in savedDeferredLowProgram.
let mutable private savedDeferredDirectCallees: Map<string, Set<string>> = Map.empty
/// Direct static-call graph for functions in savedDeferredCfgProgram.
let mutable private savedDeferredCfgDirectCallees: Map<string, Set<string>> = Map.empty
/// FuncTable-indexed direct static-call graph for deferred snapshot functions.
let mutable private savedDeferredDirectCalleesByFtIdx: Map<int, Set<int>> = Map.empty
/// FuncTable-indexed direct static-call graph for deferred CFG snapshot functions.
let mutable private savedDeferredCfgDirectCalleesByFtIdx: Map<int, Set<int>> = Map.empty
/// Fallback HL-level direct-call graph for deferred functions (used when no Low snapshot is available).
let mutable private savedDeferredHlDirectCallees: Map<string, Set<string>> = Map.empty
/// HL-level direct-call graph for all top-level LetRec bindings.
let mutable private savedAllHlDirectCallees: Map<string, Set<string>> = Map.empty
/// HL-level dependency graph for all top-level LetRec bindings (calls + function-value refs).
let mutable private savedAllHlDeps: Map<string, Set<string>> = Map.empty

/// Linearity FuncTable indices corresponding to savedDeferredLowProgram.
let private savedDeferredLinearityFtIndices = System.Collections.Generic.Dictionary<string, int>()
/// Preassigned FuncTable indices corresponding to savedDeferredCfgProgram.
let private savedDeferredCfgFtIndices = System.Collections.Generic.Dictionary<string, int>()
let private deferredFunctionNames = System.Collections.Generic.HashSet<string>()

// ============================================================================
// Lazy Compilation Infrastructure
// ============================================================================

/// Delegate type for the lazy compile callback from JIT stubs
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type LazyCompileDelegate = delegate of int32 * nativeint -> unit

/// JIT reference for lazy compilation callback
let mutable private lazyJit: JitCompiler option = None

/// Native int64 counter of lazily compiled functions (read by __compiledCount builtin)
let mutable private lazyCompileCounterAddr: nativeint = 0n

/// Prevent GC from collecting the delegate
let mutable private lazyCallbackDelegate: LazyCompileDelegate = null

/// Whether lazy trampoline has been initialized
let mutable private lazyTrampolineInitialized = false
/// Debug helper address: tiny function returning JS undefined.
let mutable private lazyDebugReturnUndefinedAddr = 0L

let private lazyDebugSkipFtIdxSet () : Set<int> =
    let raw = System.Environment.GetEnvironmentVariable("JS_LAZY_DEBUG_RETURN_UNDEFINED_FTIDX")
    if System.String.IsNullOrWhiteSpace(raw) then
        Set.empty
    else
        raw.Split([|','; ' '; '\t'; '\n'; '\r'|], System.StringSplitOptions.RemoveEmptyEntries)
        |> Array.choose (fun part ->
            match System.Int32.TryParse(part.Trim()) with
            | true, v -> Some v
            | _ -> None)
        |> Set.ofArray

let private lazyDebugTraceFtIdx () : int option =
    let raw = System.Environment.GetEnvironmentVariable("JS_LAZY_DEBUG_TRACE_FTIDX")
    match System.Int32.TryParse(raw) with
    | true, v -> Some v
    | _ -> None

/// Build a full lowered LowIR snapshot from the original HL module.
/// This captures closure layout and direct-call structure once, up front.
let private buildDeferredLowSnapshot (jit: JitCompiler) (prog: HL.Module) (preseed: (string * int) list) =
    runWithLargeStack (fun () ->
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let mark label =
            eprintfn "[lazy-snapshot] %s (%dms)" label sw.ElapsedMilliseconds
        configureIndirectCallSafety jit
        LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
        LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
        LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
        LowerToLowIR.heapBaseAddr <- readCtx64 (int ContextOffsets.HeapBase)
        let allocPermString = allocInternedStringLiteral
        LowerToLowIR.allocPermanentString <- allocPermString
        Js.IR.CpsEmit.allocPermanentString <- allocPermString
        Js.IR.CpsEmit.allocPermanentNumber <- allocPermanentNumberLiteral
        LowerToLowIR.preseedIndices <- preseed
        mark "start-cps"
        let cpsProg = compileModuleToCps prog
        mark "done-cps/start-linearity"
        let linearProg = Linearity.linearizeProgram cpsProg
        mark "done-linearity/start-lower"
        let lowProg = LowerToLowIR.lowerProgram linearProg true true
        mark "done-lower"
        let linearityFtIndices =
            LowerToLowIR.getLinearityFuncTableIndices()
            |> Seq.map (fun kv -> (kv.Key, kv.Value))
            |> Seq.toList
        mark "done-indices"
        (lowProg, linearityFtIndices)
    )

let private buildDeferredCfgSnapshot (prog: HL.Module) (preseed: (string * int) list) =
    runWithLargeStack (fun () ->
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let mark label =
            eprintfn "[lazy-cfg-snapshot] %s (%dms)" label sw.ElapsedMilliseconds
        mark "start-cfg"
        let cfgProg = Pipeline.compileToCfg prog
        mark "done-cfg"
        let ft = System.Collections.Generic.Dictionary<string, int>()
        for (name, idx) in preseed do
            ft.[name] <- idx
        for f in cfgProg.Functions do
            let name = Id.toLabel f.Name
            if not (ft.ContainsKey(name)) then
                ft.[name] <- Js.Runtime.FuncTable.register 0L
        let ftList =
            ft
            |> Seq.map (fun kv -> (kv.Key, kv.Value))
            |> Seq.toList
        mark "done-ft"
        (cfgProg, ftList)
    )

let private lowerCfgModuleToLow (jit: JitCompiler) (cfgProg: Cfg.CoreModule) (preseed: (string * int) list) =
    runWithLargeStack (fun () ->
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let mark label =
            eprintfn "[lazy-cfg-lower] %s (%dms)" label sw.ElapsedMilliseconds
        if cfgProg.Functions.Length <= 32 then
            let largest =
                cfgProg.Functions
                |> List.sortByDescending (fun f -> List.sumBy (fun (b: Cfg.CoreBlock) -> 1 + b.Stmts.Length) f.Blocks)
                |> List.truncate 8
                |> List.map (fun f ->
                    sprintf "%s(blocks=%d,nodes=%d)"
                        (Id.toLabel f.Name)
                        f.Blocks.Length
                        (f.Blocks |> List.sumBy (fun b -> 1 + b.Stmts.Length)))
            eprintfn "[lazy-cfg-lower] subset funcs=%d top=%A" cfgProg.Functions.Length largest
        configureIndirectCallSafety jit
        LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
        LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
        LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
        LowerToLowIR.heapBaseAddr <- readCtx64 (int ContextOffsets.HeapBase)
        let allocPermString = allocInternedStringLiteral
        LowerToLowIR.allocPermanentString <- allocPermString
        Js.IR.CpsEmit.allocPermanentString <- allocPermString
        Js.IR.CpsEmit.allocPermanentNumber <- allocPermanentNumberLiteral
        LowerToLowIR.preseedIndices <- preseed
        mark "start-cfg->cps"
        let cpsProg = Pipeline.compileCfg cfgProg
        mark "done-cfg->cps/start-linearity"
        let linearProg = Linearity.linearizeProgram cpsProg
        mark "done-linearity/start-lower"
        let lowProg = LowerToLowIR.lowerProgram linearProg true true
        mark "done-lower"
        let linearityFtIndices =
            LowerToLowIR.getLinearityFuncTableIndices()
            |> Seq.map (fun kv -> (kv.Key, kv.Value))
            |> Seq.toList
        mark "done-indices"
        (lowProg, linearityFtIndices)
    )

let private collectDirectCalleesInLowExpr (expr: Low.Expr) : Set<string> =
    let calls = System.Collections.Generic.HashSet<string>()
    let work = System.Collections.Generic.Stack<Low.Expr>()
    work.Push(expr)
    while work.Count > 0 do
        let mutable cur = work.Pop()
        let mutable linear = true
        while linear do
            match cur with
            | Low.LetAtom(_, _, b) | Low.LetPrim(_, _, _, b) | Low.LetLoad(_, _, _, b) | Low.Store(_, _, _, b)
            | Low.LetPtrAdd(_, _, _, b) | Low.LetHeapLoad(_, _, _, _, b) | Low.HeapStore(_, _, _, _, b) | Low.LetAllocPtr(_, b) | Low.SetAllocPtr(_, b)
            | Low.LetJsArgCount(_, b) | Low.LetJsArgsBase(_, b)
            | Low.LetJsPropGet(_, _, _, b) | Low.LetJsPropGetDyn(_, _, _, b)
            | Low.JsPropSet(_, _, _, b) | Low.JsPropSetDyn(_, _, _, b)
            | Low.LetJsArrayGet(_, _, _, b) | Low.JsArraySet(_, _, _, b)
            | Low.LetJsNewArray(_, _, b) | Low.LetFSharpPackedAggregate(_, _, _, b)
            | Low.LetJsNewObject(_, _, b)
            | Low.LetICGet(_, _, _, _, b) | Low.CallIndirect(_, _, _, b)
            | Low.CallDirect(_, _, _, b) | Low.JsCallIndirect(_, _, _, _, b)
            | Low.PushCatch(_, b) | Low.PopCatch(b) | Low.Label(_, b) ->
                cur <- b
            | Low.Call(_, fn, _, b) | Low.JsCall(_, fn, _, _, b) ->
                calls.Add(fn) |> ignore
                cur <- b
            | Low.LetFuncAddr(_, fn, b) ->
                calls.Add(fn) |> ignore
                cur <- b
            | Low.CaseJsBool(_, thn, els)
            | Low.CaseRawBool(_, thn, els) ->
                work.Push(els)
                cur <- thn
            | Low.MultiLabel blocks ->
                for (_, _, b) in blocks do work.Push(b)
                linear <- false
            | Low.Loop(_, _, _, body, after) ->
                work.Push(after)
                cur <- body
            | Low.PushCatchFrame(_, _, body, afterBody) ->
                work.Push(afterBody)
                cur <- body
            | Low.Return _ | Low.Goto _ | Low.GotoArgs _ | Low.Throw _ | Low.ThrowWithUnwind _ ->
                linear <- false
    calls |> Seq.toList |> Set.ofList

let private collectActuallyCalledLowExpr (expr: Low.Expr) : Set<string> =
    let calls = System.Collections.Generic.HashSet<string>()
    let work = System.Collections.Generic.Stack<Low.Expr>()
    work.Push(expr)
    while work.Count > 0 do
        let mutable cur = work.Pop()
        let mutable linear = true
        while linear do
            match cur with
            | Low.LetAtom(_, _, b) | Low.LetPrim(_, _, _, b) | Low.LetLoad(_, _, _, b) | Low.Store(_, _, _, b)
            | Low.LetPtrAdd(_, _, _, b) | Low.LetHeapLoad(_, _, _, _, b) | Low.HeapStore(_, _, _, _, b) | Low.LetAllocPtr(_, b) | Low.SetAllocPtr(_, b)
            | Low.LetJsArgCount(_, b) | Low.LetJsArgsBase(_, b)
            | Low.LetJsPropGet(_, _, _, b) | Low.LetJsPropGetDyn(_, _, _, b)
            | Low.JsPropSet(_, _, _, b) | Low.JsPropSetDyn(_, _, _, b)
            | Low.LetJsArrayGet(_, _, _, b) | Low.JsArraySet(_, _, _, b)
            | Low.LetJsNewArray(_, _, b) | Low.LetFSharpPackedAggregate(_, _, _, b)
            | Low.LetJsNewObject(_, _, b)
            | Low.LetICGet(_, _, _, _, b) | Low.CallIndirect(_, _, _, b)
            | Low.CallDirect(_, _, _, b) | Low.JsCallIndirect(_, _, _, _, b)
            | Low.PushCatch(_, b) | Low.PopCatch(b) | Low.Label(_, b) | Low.LetFuncAddr(_, _, b) ->
                cur <- b
            | Low.Call(_, fn, _, b) | Low.JsCall(_, fn, _, _, b) ->
                calls.Add(fn) |> ignore
                cur <- b
            | Low.CaseJsBool(_, thn, els)
            | Low.CaseRawBool(_, thn, els) ->
                work.Push(els)
                cur <- thn
            | Low.MultiLabel blocks ->
                for (_, _, b) in blocks do work.Push(b)
                linear <- false
            | Low.Loop(_, _, _, body, after) ->
                work.Push(after)
                cur <- body
            | Low.PushCatchFrame(_, _, body, afterBody) ->
                work.Push(afterBody)
                cur <- body
            | Low.Return _ | Low.Goto _ | Low.GotoArgs _ | Low.Throw _ | Low.ThrowWithUnwind _ ->
                linear <- false
    calls |> Seq.toList |> Set.ofList

let private lowExprNodeCount (expr: Low.Expr) : int =
    let work = System.Collections.Generic.Stack<Low.Expr>()
    let mutable count = 0
    work.Push(expr)
    while work.Count > 0 do
        let mutable cur = work.Pop()
        let mutable linear = true
        while linear do
            count <- count + 1
            match cur with
            | Low.LetAtom(_, _, b) | Low.LetPrim(_, _, _, b) | Low.LetLoad(_, _, _, b) | Low.Store(_, _, _, b)
            | Low.LetPtrAdd(_, _, _, b) | Low.LetHeapLoad(_, _, _, _, b) | Low.HeapStore(_, _, _, _, b) | Low.LetAllocPtr(_, b) | Low.SetAllocPtr(_, b)
            | Low.LetJsArgCount(_, b) | Low.LetJsArgsBase(_, b)
            | Low.LetJsPropGet(_, _, _, b) | Low.LetJsPropGetDyn(_, _, _, b)
            | Low.JsPropSet(_, _, _, b) | Low.JsPropSetDyn(_, _, _, b)
            | Low.LetJsArrayGet(_, _, _, b) | Low.JsArraySet(_, _, _, b)
            | Low.LetJsNewArray(_, _, b) | Low.LetFSharpPackedAggregate(_, _, _, b)
            | Low.LetJsNewObject(_, _, b)
            | Low.LetICGet(_, _, _, _, b) | Low.CallIndirect(_, _, _, b)
            | Low.CallDirect(_, _, _, b) | Low.JsCallIndirect(_, _, _, _, b)
            | Low.Call(_, _, _, b) | Low.JsCall(_, _, _, _, b)
            | Low.PushCatch(_, b) | Low.PopCatch(b) | Low.Label(_, b) | Low.LetFuncAddr(_, _, b) ->
                cur <- b
            | Low.CaseJsBool(_, thn, els)
            | Low.CaseRawBool(_, thn, els) ->
                work.Push(els)
                cur <- thn
            | Low.MultiLabel blocks ->
                for (_, _, b) in blocks do work.Push(b)
                linear <- false
            | Low.Loop(_, _, _, body, after) ->
                work.Push(after)
                cur <- body
            | Low.PushCatchFrame(_, _, body, afterBody) ->
                work.Push(afterBody)
                cur <- body
            | Low.Return _ | Low.Goto _ | Low.GotoArgs _ | Low.Throw _ | Low.ThrowWithUnwind _ ->
                linear <- false
    count

let private lowExprIndirectCallCounts (expr: Low.Expr) : int * int =
    let work = System.Collections.Generic.Stack<Low.Expr>()
    let mutable calli = 0
    let mutable jscalli = 0
    work.Push(expr)
    while work.Count > 0 do
        let mutable cur = work.Pop()
        let mutable linear = true
        while linear do
            match cur with
            | Low.CallIndirect(_, _, _, b) ->
                calli <- calli + 1
                cur <- b
            | Low.JsCallIndirect(_, _, _, _, b) ->
                jscalli <- jscalli + 1
                cur <- b
            | Low.LetAtom(_, _, b) | Low.LetPrim(_, _, _, b) | Low.LetLoad(_, _, _, b) | Low.Store(_, _, _, b)
            | Low.LetPtrAdd(_, _, _, b) | Low.LetHeapLoad(_, _, _, _, b) | Low.HeapStore(_, _, _, _, b) | Low.LetAllocPtr(_, b) | Low.SetAllocPtr(_, b)
            | Low.LetJsArgCount(_, b) | Low.LetJsArgsBase(_, b)
            | Low.LetJsPropGet(_, _, _, b) | Low.LetJsPropGetDyn(_, _, _, b)
            | Low.JsPropSet(_, _, _, b) | Low.JsPropSetDyn(_, _, _, b)
            | Low.LetJsArrayGet(_, _, _, b) | Low.JsArraySet(_, _, _, b)
            | Low.LetJsNewArray(_, _, b) | Low.LetFSharpPackedAggregate(_, _, _, b)
            | Low.LetJsNewObject(_, _, b)
            | Low.LetICGet(_, _, _, _, b)
            | Low.CallDirect(_, _, _, b) | Low.Call(_, _, _, b) | Low.JsCall(_, _, _, _, b)
            | Low.PushCatch(_, b) | Low.PopCatch(b) | Low.Label(_, b) | Low.LetFuncAddr(_, _, b) ->
                cur <- b
            | Low.CaseJsBool(_, thn, els)
            | Low.CaseRawBool(_, thn, els) ->
                work.Push(els)
                cur <- thn
            | Low.MultiLabel blocks ->
                for (_, _, b) in blocks do work.Push(b)
                linear <- false
            | Low.Loop(_, _, _, body, after) ->
                work.Push(after)
                cur <- body
            | Low.PushCatchFrame(_, _, body, afterBody) ->
                work.Push(afterBody)
                cur <- body
            | Low.Return _ | Low.Goto _ | Low.GotoArgs _ | Low.Throw _ | Low.ThrowWithUnwind _ ->
                linear <- false
    (calli, jscalli)

let private lowExprJsCalliSamples (expr: Low.Expr) : string list =
    let samples = ResizeArray<string>()
    let work = System.Collections.Generic.Stack<Low.Expr>()
    work.Push(expr)
    while work.Count > 0 do
        let mutable cur = work.Pop()
        let mutable linear = true
        while linear do
            match cur with
            | Low.JsCallIndirect(_, addr, thisArg, args, b) ->
                if samples.Count < 12 then
                    samples.Add(sprintf "addr=%A this=%A argc=%d" addr thisArg args.Length)
                cur <- b
            | Low.LetAtom(_, _, b) | Low.LetPrim(_, _, _, b) | Low.LetLoad(_, _, _, b) | Low.Store(_, _, _, b)
            | Low.LetPtrAdd(_, _, _, b) | Low.LetHeapLoad(_, _, _, _, b) | Low.HeapStore(_, _, _, _, b) | Low.LetAllocPtr(_, b) | Low.SetAllocPtr(_, b)
            | Low.LetJsArgCount(_, b) | Low.LetJsArgsBase(_, b)
            | Low.LetJsPropGet(_, _, _, b) | Low.LetJsPropGetDyn(_, _, _, b)
            | Low.JsPropSet(_, _, _, b) | Low.JsPropSetDyn(_, _, _, b)
            | Low.LetJsArrayGet(_, _, _, b) | Low.JsArraySet(_, _, _, b)
            | Low.LetJsNewArray(_, _, b) | Low.LetFSharpPackedAggregate(_, _, _, b)
            | Low.LetJsNewObject(_, _, b)
            | Low.LetICGet(_, _, _, _, b) | Low.CallIndirect(_, _, _, b)
            | Low.CallDirect(_, _, _, b) | Low.Call(_, _, _, b) | Low.JsCall(_, _, _, _, b)
            | Low.PushCatch(_, b) | Low.PopCatch(b) | Low.Label(_, b) | Low.LetFuncAddr(_, _, b) ->
                cur <- b
            | Low.CaseJsBool(_, thn, els)
            | Low.CaseRawBool(_, thn, els) ->
                work.Push(els)
                cur <- thn
            | Low.MultiLabel blocks ->
                for (_, _, b) in blocks do work.Push(b)
                linear <- false
            | Low.Loop(_, _, _, body, after) ->
                work.Push(after)
                cur <- body
            | Low.PushCatchFrame(_, _, body, afterBody) ->
                work.Push(afterBody)
                cur <- body
            | Low.Return _ | Low.Goto _ | Low.GotoArgs _ | Low.Throw _ | Low.ThrowWithUnwind _ ->
                linear <- false
    samples |> Seq.toList

let private collectDirectCallReachableFromMain (prog: Low.Program) : Set<string> =
    let funcBodies = prog.Functions |> List.map (fun f -> (f.Name, f.Body)) |> Map.ofList
    let visited = System.Collections.Generic.HashSet<string>()
    let queue = System.Collections.Generic.Queue<string>()
    for name in collectActuallyCalledLowExpr prog.Main do
        queue.Enqueue(name)
    while queue.Count > 0 do
        let name = queue.Dequeue()
        if visited.Add(name) then
            match Map.tryFind name funcBodies with
            | Some body ->
                for callee in collectActuallyCalledLowExpr body do
                    if not (visited.Contains(callee)) then
                        queue.Enqueue(callee)
            | None -> ()
    visited |> Seq.toList |> Set.ofList

let private buildDeferredCallGraph (prog: Low.Program) =
    let funcsByName = prog.Functions |> List.map (fun f -> (f.Name, f)) |> Map.ofList
    let calleesByName =
        prog.Functions
        |> List.map (fun f -> (f.Name, collectDirectCalleesInLowExpr f.Body))
        |> Map.ofList
    (funcsByName, calleesByName)

let private collectDeferredCompileClosure (roots: string list) : Set<string> =
    let visited = System.Collections.Generic.HashSet<string>()
    let q = System.Collections.Generic.Queue<string>()
    for r in roots do
        if Map.containsKey r savedDeferredFunctionsByName then
            q.Enqueue(r)
    while q.Count > 0 do
        let name = q.Dequeue()
        if visited.Add(name) then
            match Map.tryFind name savedDeferredDirectCallees with
            | Some callees ->
                for callee in callees do
                    if Map.containsKey callee savedDeferredFunctionsByName && not (visited.Contains(callee)) then
                        q.Enqueue(callee)
            | None -> ()
    visited |> Seq.toList |> Set.ofList

let private collectDirectCalleesInCfgBlocks (blocks: Cfg.CoreBlock list) : Set<string> =
    let calls = System.Collections.Generic.HashSet<string>()
    for block in blocks do
        for stmt in block.Stmts do
            match stmt with
            | Cfg.SCall(_, callee, _) ->
                calls.Add(Id.toLabel callee) |> ignore
            | _ -> ()
    calls |> Seq.toList |> Set.ofList

let private collectActuallyCalledCfgBlocks (blocks: Cfg.CoreBlock list) : Set<string> =
    let calls = System.Collections.Generic.HashSet<string>()
    for block in blocks do
        let aliases = System.Collections.Generic.Dictionary<Ident, string>()
        let clearTargets (vars: Ident list) =
            for v in vars do
                aliases.Remove(v) |> ignore
        for stmt in block.Stmts do
            match stmt with
            | Cfg.SLet([dst], Cfg.EMakeClosure(fn, _))
            | Cfg.SLet([dst], Cfg.EFuncAddr fn) ->
                aliases.[dst] <- Id.toLabel fn
            | Cfg.SLet([dst], Cfg.EAtom(Cfg.AVar src)) ->
                match aliases.TryGetValue(src) with
                | true, fn -> aliases.[dst] <- fn
                | _ -> aliases.Remove(dst) |> ignore
            | Cfg.SCall(_, callee, _) ->
                calls.Add(Id.toLabel callee) |> ignore
            | Cfg.SJsClosureCall(_, Cfg.AVar fnVar, _)
            | Cfg.SInternalClosureCall(_, Cfg.AVar fnVar, _)
            | Cfg.SFSharpClosureCall(_, Cfg.AVar fnVar, _)
            | Cfg.SCallIndirect(_, Cfg.AVar fnVar, _) ->
                match aliases.TryGetValue(fnVar) with
                | true, fn -> calls.Add(fn) |> ignore
                | _ -> ()
            | Cfg.SLet(vars, _) ->
                clearTargets vars
            | Cfg.SSet(v, _) ->
                aliases.Remove(v) |> ignore
            | _ -> ()
    calls |> Seq.toList |> Set.ofList

let private collectActuallyCalledCfgFromMain (prog: Cfg.CoreModule) : Set<string> =
    let funcBlocks =
        prog.Functions
        |> List.map (fun f -> (Id.toLabel f.Name, f.Blocks))
        |> Map.ofList
    let visited = System.Collections.Generic.HashSet<string>()
    let queue = System.Collections.Generic.Queue<string>()
    for name in collectActuallyCalledCfgBlocks prog.MainBlocks do
        queue.Enqueue(name)
    while queue.Count > 0 do
        let name = queue.Dequeue()
        if visited.Add(name) then
            match Map.tryFind name funcBlocks with
            | Some blocks ->
                for callee in collectActuallyCalledCfgBlocks blocks do
                    if not (visited.Contains(callee)) then
                        queue.Enqueue(callee)
            | None -> ()
    visited |> Seq.toList |> Set.ofList

let private buildDeferredCfgCallGraph (prog: Cfg.CoreModule) =
    let funcsByName =
        prog.Functions
        |> List.map (fun f -> (Id.toLabel f.Name, f))
        |> Map.ofList
    let calleesByName =
        prog.Functions
        |> List.map (fun f -> (Id.toLabel f.Name, collectActuallyCalledCfgBlocks f.Blocks))
        |> Map.ofList
    (funcsByName, calleesByName)

let private collectDeferredCfgCompileClosure (roots: string list) : Set<string> =
    let visited = System.Collections.Generic.HashSet<string>()
    let q = System.Collections.Generic.Queue<string>()
    for r in roots do
        if Map.containsKey r savedDeferredCfgFunctionsByName then
            q.Enqueue(r)
    while q.Count > 0 do
        let name = q.Dequeue()
        if visited.Add(name) then
            match Map.tryFind name savedDeferredCfgDirectCallees with
            | Some callees ->
                for callee in callees do
                    if Map.containsKey callee savedDeferredCfgFunctionsByName && not (visited.Contains(callee)) then
                        q.Enqueue(callee)
            | None -> ()
    visited |> Seq.toList |> Set.ofList

let private collectDeferredHlCompileClosure (roots: string list) : Set<string> =
    let visited = System.Collections.Generic.HashSet<string>()
    let q = System.Collections.Generic.Queue<string>()
    for r in roots do
        if savedAllBindingsByName.ContainsKey(r) then
            q.Enqueue(r)
    while q.Count > 0 do
        let name = q.Dequeue()
        if visited.Add(name) then
            match Map.tryFind name savedAllHlDeps with
            | Some deps ->
                for dep in deps do
                    if savedAllBindingsByName.ContainsKey(dep) && not (visited.Contains(dep)) then
                        q.Enqueue(dep)
            | None -> ()
    visited |> Seq.toList |> Set.ofList

let private collectDirectCalleesInHLExpr (expr: HL.Expr) : Set<string> =
    let calls = System.Collections.Generic.HashSet<string>()
    let work = System.Collections.Generic.Stack<HL.Expr>()
    work.Push(expr)
    while work.Count > 0 do
        match work.Pop() with
        | HL.RuntimeCall(HL.Var fn, args)
        | HL.JsCall(HL.Var fn, args)
        | HL.FSharpCall(HL.Var fn, args)
        | HL.WasmCall(HL.Var fn, args) ->
            calls.Add(Id.toLabel fn) |> ignore
            for a in args do work.Push(a)
        | HL.RuntimeCall(fnExpr, args)
        | HL.JsCall(fnExpr, args)
        | HL.FSharpCall(fnExpr, args)
        | HL.WasmCall(fnExpr, args) ->
            work.Push(fnExpr)
            for a in args do work.Push(a)
        | HL.Let(_, v, b) ->
            work.Push(b)
            work.Push(v)
        | HL.Set(_, v) ->
            work.Push(v)
        | HL.LetRec(bindings, body) ->
            work.Push(body)
            for (_, _, _, b) in bindings do work.Push(b)
        | HL.Lambda(_, _, body) ->
            work.Push(body)
        | HL.Seq(a, b) ->
            work.Push(b); work.Push(a)
        | HL.IfJsBool(c, t, e)
        | HL.IfFSharpBool(c, t, e)
        | HL.IfRawBool(c, t, e)
        | HL.IfJsTruthy(c, t, e) ->
            work.Push(e); work.Push(t); work.Push(c)
        | HL.Block(b) | HL.Loop(b) ->
            work.Push(b)
        | HL.Break(_, vs) | HL.Return vs ->
            for v in vs do work.Push(v)
        | HL.Op(_, args) | HL.FSharpOp(_, args) | HL.JsOp(_, args) | HL.SemanticBuiltin(_, args) | HL.Intrinsic(_, args) ->
            for a in args do work.Push(a)
        | HL.FSharpFieldGet(_, receiver, slot) ->
            work.Push(slot); work.Push(receiver)
        | HL.FSharpFieldSet(_, receiver, slot, value) ->
            work.Push(value); work.Push(slot); work.Push(receiver)
        | HL.Load(_, p) ->
            work.Push(p)
        | HL.Store(_, p, v) ->
            work.Push(v); work.Push(p)
        | HL.JsPropGet(obj, _) ->
            work.Push(obj)
        | HL.JsPropSet(obj, _, v) ->
            work.Push(v); work.Push(obj)
        | HL.JsPropGetDyn(obj, key) ->
            work.Push(key); work.Push(obj)
        | HL.JsPropSetDyn(obj, key, v) ->
            work.Push(v); work.Push(key); work.Push(obj)
        | HL.JsArrayGet(arr, idx) ->
            work.Push(idx); work.Push(arr)
        | HL.JsArraySet(arr, idx, v) ->
            work.Push(v); work.Push(idx); work.Push(arr)
        | HL.JsNewArray elems ->
            for e in elems do work.Push(e)
        | HL.JsNewObject props ->
            for (_, v) in props do work.Push(v)
        | HL.Throw(_, payload) ->
            for p in payload do work.Push(p)
        | HL.Try(body, catches, catchAll) ->
            work.Push(body)
            for (_, _, h) in catches do work.Push(h)
            match catchAll with Some h -> work.Push(h) | None -> ()
        | HL.ICGet(obj, _, _) ->
            work.Push(obj)
        | HL.Await(promise, _) ->
            work.Push(promise)
        | HL.Yield(v, _) ->
            work.Push(v)
        | HL.Var _ | HL.Lit _ | HL.Continue _ | HL.Rethrow _ ->
            ()
    calls |> Seq.toList |> Set.ofList

let private collectVarRefsInHLExpr (expr: HL.Expr) : Set<string> =
    let refs = System.Collections.Generic.HashSet<string>()
    let work = System.Collections.Generic.Stack<HL.Expr>()
    work.Push(expr)
    while work.Count > 0 do
        match work.Pop() with
        | HL.Var v ->
            refs.Add(Id.toLabel v) |> ignore
        | HL.RuntimeCall(fnExpr, args)
        | HL.JsCall(fnExpr, args)
        | HL.FSharpCall(fnExpr, args)
        | HL.WasmCall(fnExpr, args) ->
            work.Push(fnExpr)
            for a in args do work.Push(a)
        | HL.Let(_, v, b) ->
            work.Push(b); work.Push(v)
        | HL.Set(_, v) ->
            work.Push(v)
        | HL.LetRec(bindings, body) ->
            work.Push(body)
            for (_, _, _, b) in bindings do work.Push(b)
        | HL.Lambda(_, _, body) ->
            work.Push(body)
        | HL.Seq(a, b) ->
            work.Push(b); work.Push(a)
        | HL.IfJsBool(c, t, e)
        | HL.IfFSharpBool(c, t, e)
        | HL.IfRawBool(c, t, e)
        | HL.IfJsTruthy(c, t, e) ->
            work.Push(e); work.Push(t); work.Push(c)
        | HL.Block(b) | HL.Loop(b) ->
            work.Push(b)
        | HL.Break(_, vs) | HL.Return vs ->
            for v in vs do work.Push(v)
        | HL.Op(_, args) | HL.FSharpOp(_, args) | HL.JsOp(_, args) | HL.SemanticBuiltin(_, args) | HL.Intrinsic(_, args) ->
            for a in args do work.Push(a)
        | HL.FSharpFieldGet(_, receiver, slot) ->
            work.Push(slot); work.Push(receiver)
        | HL.FSharpFieldSet(_, receiver, slot, value) ->
            work.Push(value); work.Push(slot); work.Push(receiver)
        | HL.Load(_, p) ->
            work.Push(p)
        | HL.Store(_, p, v) ->
            work.Push(v); work.Push(p)
        | HL.JsPropGet(obj, _) ->
            work.Push(obj)
        | HL.JsPropSet(obj, _, v) ->
            work.Push(v); work.Push(obj)
        | HL.JsPropGetDyn(obj, key) ->
            work.Push(key); work.Push(obj)
        | HL.JsPropSetDyn(obj, key, v) ->
            work.Push(v); work.Push(key); work.Push(obj)
        | HL.JsArrayGet(arr, idx) ->
            work.Push(idx); work.Push(arr)
        | HL.JsArraySet(arr, idx, v) ->
            work.Push(v); work.Push(idx); work.Push(arr)
        | HL.JsNewArray elems ->
            for e in elems do work.Push(e)
        | HL.JsNewObject props ->
            for (_, v) in props do work.Push(v)
        | HL.Throw(_, payload) ->
            for p in payload do work.Push(p)
        | HL.Try(body, catches, catchAll) ->
            work.Push(body)
            for (_, _, h) in catches do work.Push(h)
            match catchAll with Some h -> work.Push(h) | None -> ()
        | HL.ICGet(obj, _, _) ->
            work.Push(obj)
        | HL.Await(promise, _) ->
            work.Push(promise)
        | HL.Yield(v, _) ->
            work.Push(v)
        | HL.Lit _ | HL.Continue _ | HL.Rethrow _ ->
            ()
    refs |> Seq.toList |> Set.ofList

let private hlExprShape (expr: HL.Expr) : string =
    let rec go depth (e: HL.Expr) =
        if depth <= 0 then "..."
        else
            match e with
            | HL.Var v -> sprintf "Var(%s)" (Id.toLabel v)
            | HL.Lit _ -> "Lit"
            | HL.RuntimeCall(HL.Var fn, args) -> sprintf "RuntimeCall(%s,%d)" (Id.toLabel fn) args.Length
            | HL.RuntimeCall(_, args) -> sprintf "RuntimeCall(<expr>,%d)" args.Length
            | HL.JsCall(HL.Var fn, args) -> sprintf "JsCall(%s,%d)" (Id.toLabel fn) args.Length
            | HL.JsCall(_, args) -> sprintf "JsCall(<expr>,%d)" args.Length
            | HL.FSharpCall(HL.Var fn, args) -> sprintf "FSharpCall(%s,%d)" (Id.toLabel fn) args.Length
            | HL.FSharpCall(_, args) -> sprintf "FSharpCall(<expr>,%d)" args.Length
            | HL.WasmCall(HL.Var fn, args) -> sprintf "WasmCall(%s,%d)" (Id.toLabel fn) args.Length
            | HL.WasmCall(_, args) -> sprintf "WasmCall(<expr>,%d)" args.Length
            | HL.Let(vs, _, body) -> sprintf "Let(%d,%s)" vs.Length (go (depth - 1) body)
            | HL.Set(v, _) -> sprintf "Set(%s)" (Id.toLabel v)
            | HL.LetRec(bindings, body) -> sprintf "LetRec(%d,%s)" bindings.Length (go (depth - 1) body)
            | HL.Lambda(ps, rest, body) -> sprintf "Lambda(%d,%b,%s)" ps.Length rest.IsSome (go (depth - 1) body)
            | HL.Seq(_, b) -> sprintf "Seq(%s)" (go (depth - 1) b)
            | HL.IfJsBool(_, t, e2) -> sprintf "If(%s,%s)" (go (depth - 1) t) (go (depth - 1) e2)
            | HL.IfFSharpBool(_, t, e2) -> sprintf "If(%s,%s)" (go (depth - 1) t) (go (depth - 1) e2)
            | HL.IfRawBool(_, t, e2) -> sprintf "IfRawBool(%s,%s)" (go (depth - 1) t) (go (depth - 1) e2)
            | HL.IfJsTruthy(_, t, e2) -> sprintf "IfJsTruthy(%s,%s)" (go (depth - 1) t) (go (depth - 1) e2)
            | HL.Block b -> sprintf "Block(%s)" (go (depth - 1) b)
            | HL.Loop b -> sprintf "Loop(%s)" (go (depth - 1) b)
            | HL.Break(depth, vs) -> sprintf "Break(%d,%d)" depth vs.Length
            | HL.Continue depth -> sprintf "Continue(%d)" depth
            | HL.Return vs -> sprintf "Return(%d)" vs.Length
            | HL.Op(_, args) -> sprintf "Op(%d)" args.Length
            | HL.FSharpOp(_, args) -> sprintf "FSharpOp(%d)" args.Length
            | HL.FSharpFieldGet(op, _, _) -> sprintf "FSharpFieldGet(%s)" (HL.fsharpFieldGetBuiltinName op)
            | HL.FSharpFieldSet(op, _, _, _) -> sprintf "FSharpFieldSet(%s)" (HL.fsharpFieldSetBuiltinName op)
            | HL.JsOp(_, args) -> sprintf "JsOp(%d)" args.Length
            | HL.SemanticBuiltin(builtin, args) -> sprintf "SemanticBuiltin(%s,%s,%d)" (HL.semanticDomainName builtin.Domain) builtin.Name args.Length
            | HL.Intrinsic(_, args) -> sprintf "Intrinsic(%d)" args.Length
            | HL.Load(_, _) -> "Load"
            | HL.Store(_, _, _) -> "Store"
            | HL.JsPropGet(_, p) -> sprintf "JsPropGet(%s)" p
            | HL.JsPropSet(_, p, _) -> sprintf "JsPropSet(%s)" p
            | HL.JsPropGetDyn(_, _) -> "JsPropGetDyn"
            | HL.JsPropSetDyn(_, _, _) -> "JsPropSetDyn"
            | HL.JsArrayGet(_, _) -> "JsArrayGet"
            | HL.JsArraySet(_, _, _) -> "JsArraySet"
            | HL.JsNewArray elems -> sprintf "JsNewArray(%d)" elems.Length
            | HL.JsNewObject props -> sprintf "JsNewObject(%d)" props.Length
            | HL.Throw(_, _) -> "Throw"
            | HL.Try(body, catches, catchAll) -> sprintf "Try(%s,catches=%d,catchAll=%b)" (go (depth - 1) body) catches.Length catchAll.IsSome
            | HL.ICGet(_, p, _) -> sprintf "ICGet(0x%X)" p
            | HL.Await(_, _) -> "Await"
            | HL.Yield(_, _) -> "Yield"
            | HL.Rethrow _ -> "Rethrow"
    go 4 expr

let private hlExprLeadStats (expr: HL.Expr) : string =
    let mutable cur = expr
    let mutable letNodes = 0
    let mutable boundNames = 0
    let mutable undefLets = 0
    let mutable keepGoing = true
    while keepGoing do
        match cur with
        | HL.Let(vs, HL.Lit(HL.LInt bits), body) when bits = int64 Js.Value.Tagged.jsUndefined ->
            letNodes <- letNodes + 1
            boundNames <- boundNames + vs.Length
            undefLets <- undefLets + 1
            cur <- body
        | HL.Let(vs, _, body) ->
            letNodes <- letNodes + 1
            boundNames <- boundNames + vs.Length
            cur <- body
        | _ ->
            keepGoing <- false
    sprintf "letNodes=%d boundNames=%d undefLets=%d tail=%s" letNodes boundNames undefLets (hlExprShape cur)

let private hlExprSeqPreview (expr: HL.Expr) : string =
    let rec peelLets e =
        match e with
        | HL.Let(_, _, body) -> peelLets body
        | other -> other
    let tail = peelLets expr
    let items = ResizeArray<string>()
    let mutable cur = tail
    let mutable steps = 0
    let mutable doneFlag = false
    while not doneFlag && steps < 8 do
        match cur with
        | HL.Seq(a, b) ->
            items.Add(sprintf "seq[%d]=%s" steps (hlExprShape a))
            cur <- b
            steps <- steps + 1
        | other ->
            items.Add(sprintf "tail=%s" (hlExprShape other))
            doneFlag <- true
    if not doneFlag then
        items.Add(sprintf "tail=%s" (hlExprShape cur))
    String.concat "; " items

let private hlExprNodeCount (expr: HL.Expr) : int =
    let work = System.Collections.Generic.Stack<HL.Expr>()
    work.Push(expr)
    let mutable count = 0
    while work.Count > 0 do
        let e = work.Pop()
        count <- count + 1
        match e with
        | HL.Var _
        | HL.Lit _
        | HL.Continue _
        | HL.Rethrow _ -> ()
        | HL.Let(_, value, body) ->
            work.Push(body)
            work.Push(value)
        | HL.Set(_, value) ->
            work.Push(value)
        | HL.LetRec(bindings, body) ->
            work.Push(body)
            for (_, _, _, b) in bindings do work.Push(b)
        | HL.Lambda(_, _, body)
        | HL.Block body
        | HL.Loop body
        | HL.Load(_, body)
        | HL.Await(body, _)
        | HL.Yield(body, _)
        | HL.JsPropGet(body, _)
        | HL.ICGet(body, _, _) ->
            work.Push(body)
        | HL.Seq(a, b)
        | HL.Store(_, a, b)
        | HL.JsPropSet(a, _, b)
        | HL.JsPropGetDyn(a, b)
        | HL.JsArrayGet(a, b) ->
            work.Push(b)
            work.Push(a)
        | HL.FSharpFieldGet(_, a, b) ->
            work.Push(b)
            work.Push(a)
        | HL.IfJsBool(a, b, c)
        | HL.IfFSharpBool(a, b, c)
        | HL.IfRawBool(a, b, c)
        | HL.IfJsTruthy(a, b, c) ->
            work.Push(c)
            work.Push(b)
            work.Push(a)
        | HL.Break(_, values)
        | HL.Return values
        | HL.Op(_, values)
        | HL.FSharpOp(_, values)
        | HL.JsOp(_, values)
        | HL.RuntimeCall(_, values)
        | HL.JsCall(_, values)
        | HL.FSharpCall(_, values)
        | HL.WasmCall(_, values)
                | HL.SemanticBuiltin(_, values)
        | HL.Intrinsic(_, values)
        | HL.Throw(_, values) ->
            for v in values do work.Push(v)
        | HL.FSharpFieldSet(_, a, b, c) ->
            work.Push(c)
            work.Push(b)
            work.Push(a)
        | HL.Try(body, catches, catchAll) ->
            work.Push(body)
            for (_, _, handler) in catches do work.Push(handler)
            Option.iter work.Push catchAll
        | HL.JsPropSetDyn(a, b, c)
        | HL.JsArraySet(a, b, c) ->
            work.Push(c)
            work.Push(b)
            work.Push(a)
        | HL.JsNewArray elems ->
            for e in elems do work.Push(e)
        | HL.JsNewObject props ->
            for (_, e) in props do work.Push(e)
    count

let private hlExprSeqDeepPreview (expr: HL.Expr) : string =
    let rec peelLets e =
        match e with
        | HL.Let(_, _, body) -> peelLets body
        | other -> other
    let peelSeqPrefix limit e =
        let items = ResizeArray<string>()
        let mutable cur = peelLets e
        let mutable steps = 0
        let mutable doneFlag = false
        while not doneFlag && steps < limit do
            match cur with
            | HL.Seq(a, b) ->
                items.Add(sprintf "s%d=%s/%d" steps (hlExprShape a) (hlExprNodeCount a))
                cur <- b
                steps <- steps + 1
            | other ->
                items.Add(sprintf "tail=%s/%d" (hlExprShape other) (hlExprNodeCount other))
                doneFlag <- true
        let tailExpr =
            if doneFlag then None
            else Some cur
        items, tailExpr
    let exprKind e =
        match e with
        | HL.Lit _ -> "Lit"
        | HL.Var _ -> "Var"
        | HL.Set _ -> "Set"
        | HL.Let _ -> "Let"
        | HL.Seq _ -> "Seq"
        | HL.IfJsBool _ -> "If"
        | HL.IfFSharpBool _ -> "IfFSharpBool"
        | HL.IfRawBool _ -> "IfRawBool"
        | HL.IfJsTruthy _ -> "IfJsTruthy"
        | HL.Block _ -> "Block"
        | HL.Loop _ -> "Loop"
        | HL.Return _ -> "Return"
        | HL.Op _ -> "Op"
        | HL.FSharpOp _ -> "FSharpOp"
        | HL.JsOp _ -> "JsOp"
        | HL.Load _ -> "Load"
        | HL.Store _ -> "Store"
        | HL.JsPropGet _ -> "JsPropGet"
        | HL.JsPropSet _ -> "JsPropSet"
        | HL.JsPropGetDyn _ -> "JsPropGetDyn"
        | HL.JsPropSetDyn _ -> "JsPropSetDyn"
        | HL.JsArrayGet _ -> "JsArrayGet"
        | HL.JsArraySet _ -> "JsArraySet"
        | HL.JsNewArray _ -> "JsNewArray"
        | HL.JsNewObject _ -> "JsNewObject"
        | HL.RuntimeCall _ -> "RuntimeCall"
        | HL.JsCall _ -> "JsCall"
        | HL.FSharpCall _ -> "FSharpCall"
        | HL.WasmCall _ -> "WasmCall"
        | HL.SemanticBuiltin _ -> "SemanticBuiltin"
        | HL.FSharpFieldGet _ -> "FSharpFieldGet"
        | HL.FSharpFieldSet _ -> "FSharpFieldSet"
        | HL.Intrinsic _ -> "Intrinsic"
        | HL.Throw _ -> "Throw"
        | HL.Try _ -> "Try"
        | HL.Rethrow _ -> "Rethrow"
        | HL.Await _ -> "Await"
        | HL.Yield _ -> "Yield"
        | HL.LetRec _ -> "LetRec"
        | HL.Lambda _ -> "Lambda"
        | HL.Break _ -> "Break"
        | HL.Continue _ -> "Continue"
        | HL.ICGet _ -> "ICGet"
    let kindSummary e =
        let counts = System.Collections.Generic.Dictionary<string, int>(System.StringComparer.Ordinal)
        let inline bump kind =
            match counts.TryGetValue(kind) with
            | true, n -> counts.[kind] <- n + 1
            | _ -> counts.[kind] <- 1
        let work = System.Collections.Generic.Stack<HL.Expr>()
        work.Push(e)
        while work.Count > 0 do
            let x = work.Pop()
            bump (exprKind x)
            match x with
            | HL.Var _
            | HL.Lit _
            | HL.Continue _
            | HL.Rethrow _ -> ()
            | HL.Let(_, value, body) ->
                work.Push(body)
                work.Push(value)
            | HL.Set(_, value) ->
                work.Push(value)
            | HL.LetRec(bindings, body) ->
                work.Push(body)
                for (_, _, _, b) in bindings do work.Push(b)
            | HL.Lambda(_, _, body)
            | HL.Block body
            | HL.Loop body
            | HL.Load(_, body)
            | HL.Await(body, _)
            | HL.Yield(body, _)
            | HL.JsPropGet(body, _)
            | HL.ICGet(body, _, _) ->
                work.Push(body)
            | HL.Seq(a, b)
            | HL.Store(_, a, b)
            | HL.JsPropSet(a, _, b)
            | HL.JsPropGetDyn(a, b)
            | HL.JsArrayGet(a, b) ->
                work.Push(b)
                work.Push(a)
            | HL.FSharpFieldGet(_, a, b) ->
                work.Push(b)
                work.Push(a)
            | HL.IfJsBool(a, b, c)
            | HL.IfFSharpBool(a, b, c)
            | HL.IfRawBool(a, b, c)
            | HL.IfJsTruthy(a, b, c) ->
                work.Push(c)
                work.Push(b)
                work.Push(a)
            | HL.Break(_, values)
            | HL.Return values
            | HL.Op(_, values)
            | HL.FSharpOp(_, values)
            | HL.JsOp(_, values)
            | HL.RuntimeCall(_, values)
            | HL.JsCall(_, values)
            | HL.FSharpCall(_, values)
            | HL.WasmCall(_, values)
                    | HL.SemanticBuiltin(_, values)
            | HL.Intrinsic(_, values)
            | HL.Throw(_, values) ->
                for v in values do work.Push(v)
            | HL.FSharpFieldSet(_, a, b, c) ->
                work.Push(c)
                work.Push(b)
                work.Push(a)
            | HL.Try(body, catches, catchAll) ->
                work.Push(body)
                for (_, _, handler) in catches do work.Push(handler)
                Option.iter work.Push catchAll
            | HL.JsPropSetDyn(a, b, c)
            | HL.JsArraySet(a, b, c) ->
                work.Push(c)
                work.Push(b)
                work.Push(a)
            | HL.JsNewArray elems ->
                for v in elems do work.Push(v)
            | HL.JsNewObject props ->
                for (_, v) in props do work.Push(v)
        counts
        |> Seq.filter (fun kv -> kv.Value > 0)
        |> Seq.sortByDescending (fun kv -> kv.Value)
        |> Seq.truncate 8
        |> Seq.map (fun kv -> sprintf "%s=%d" kv.Key kv.Value)
        |> String.concat ","
    let innerSeqPreview e =
        let items, tailExpr = peelSeqPrefix 4 e
        match tailExpr with
        | Some tail when hlExprNodeCount tail > 100000 ->
            let tailItems, tailTailExpr = peelSeqPrefix 4 tail
            let tailSummary =
                match tailTailExpr with
                | Some remaining ->
                    sprintf "rem=%s/%d" (hlExprShape remaining) (hlExprNodeCount remaining)
                | None -> "rem=<done>"
            items.Add(sprintf "tail4=[%s,%s]" (String.concat "," tailItems) tailSummary)
        | Some tail ->
            items.Add(sprintf "tail=%s/%d" (hlExprShape tail) (hlExprNodeCount tail))
        | None -> ()
        String.concat "," items
    let summarize idx e =
        match e with
        | HL.Try(body, catches, catchAll) ->
            let directCallees = collectDirectCalleesInHLExpr body |> Seq.truncate 12 |> Seq.toList
            sprintf
                "seq[%d]=Try nodes=%d body=%s catches=%d catchAll=%b kinds=[%s] inner=[%s] direct=%A"
                idx
                (hlExprNodeCount body)
                (hlExprShape body)
                catches.Length
                catchAll.IsSome
                (kindSummary body)
                (innerSeqPreview body)
                directCallees
        | other ->
            let directCallees = collectDirectCalleesInHLExpr other |> Seq.truncate 12 |> Seq.toList
            sprintf
                "seq[%d]=%s nodes=%d kinds=[%s] direct=%A"
                idx
                (hlExprShape other)
                (hlExprNodeCount other)
                (kindSummary other)
                directCallees
    let items = ResizeArray<string>()
    let mutable cur = peelLets expr
    let mutable steps = 0
    let mutable doneFlag = false
    while not doneFlag && steps < 6 do
        match cur with
        | HL.Seq(a, b) ->
            items.Add(summarize steps a)
            cur <- b
            steps <- steps + 1
        | other ->
            items.Add(sprintf "tail=%s nodes=%d" (hlExprShape other) (hlExprNodeCount other))
            doneFlag <- true
    if not doneFlag then
        items.Add(sprintf "tail=%s nodes=%d" (hlExprShape cur) (hlExprNodeCount cur))
    String.concat " || " items

let private hlExprTopLevelSeqNth (expr: HL.Expr) (targetIdx: int) : HL.Expr option =
    let rec peelLets e =
        match e with
        | HL.Let(_, _, body) -> peelLets body
        | other -> other
    let mutable cur = peelLets expr
    let mutable idx = 0
    let mutable result = None
    let mutable doneFlag = false
    while not doneFlag do
        match cur with
        | HL.Seq(a, b) ->
            if idx = targetIdx then
                result <- Some a
                doneFlag <- true
            else
                idx <- idx + 1
                cur <- b
        | _ ->
            doneFlag <- true
    result

let private hlExprFocusedTryTailPreview (expr: HL.Expr) : string option =
    match hlExprTopLevelSeqNth expr 1 with
    | Some (HL.Try(body, _, _)) ->
        let rec peelLets e =
            match e with
            | HL.Let(_, _, inner) -> peelLets inner
            | other -> other
        let mutable cur = peelLets body
        let mutable skipped = 0
        while skipped < 4 do
            match cur with
            | HL.Seq(_, b) ->
                cur <- b
                skipped <- skipped + 1
            | _ ->
                skipped <- 4
        Some (hlExprSeqDeepPreview cur)
    | _ -> None

let private hlExprContentSummary (expr: HL.Expr) : string =
    let semanticBuiltins = System.Collections.Generic.Dictionary<string, int>(System.StringComparer.Ordinal)
    let directRuntimeCalls = System.Collections.Generic.Dictionary<string, int>(System.StringComparer.Ordinal)
    let directJsCalls = System.Collections.Generic.Dictionary<string, int>(System.StringComparer.Ordinal)
    let directFSharpCalls = System.Collections.Generic.Dictionary<string, int>(System.StringComparer.Ordinal)
    let directWasmCalls = System.Collections.Generic.Dictionary<string, int>(System.StringComparer.Ordinal)
    let inline bump (dict: System.Collections.Generic.Dictionary<string, int>) key =
        match dict.TryGetValue(key) with
        | true, n -> dict.[key] <- n + 1
        | _ -> dict.[key] <- 1
    let work = System.Collections.Generic.Stack<HL.Expr>()
    work.Push(expr)
    while work.Count > 0 do
        let e = work.Pop()
        match e with
        | HL.SemanticBuiltin(builtin, values) ->
            bump semanticBuiltins (sprintf "%s:%s" (HL.semanticDomainName builtin.Domain) builtin.Name)
            for v in values do work.Push(v)
        | HL.RuntimeCall(HL.Var fn, values) ->
            bump directRuntimeCalls (Id.toLabel fn)
            for v in values do work.Push(v)
        | HL.RuntimeCall(fn, values) ->
            work.Push(fn)
            for v in values do work.Push(v)
        | HL.JsCall(HL.Var fn, values) ->
            bump directJsCalls (Id.toLabel fn)
            for v in values do work.Push(v)
        | HL.JsCall(fn, values) ->
            work.Push(fn)
            for v in values do work.Push(v)
        | HL.FSharpCall(HL.Var fn, values) ->
            bump directFSharpCalls (Id.toLabel fn)
            for v in values do work.Push(v)
        | HL.FSharpCall(fn, values) ->
            work.Push(fn)
            for v in values do work.Push(v)
        | HL.WasmCall(HL.Var fn, values) ->
            bump directWasmCalls (Id.toLabel fn)
            for v in values do work.Push(v)
        | HL.WasmCall(fn, values) ->
            work.Push(fn)
            for v in values do work.Push(v)
        | HL.Var _
        | HL.Lit _
        | HL.Continue _
        | HL.Rethrow _ -> ()
        | HL.Let(_, value, body) ->
            work.Push(body)
            work.Push(value)
        | HL.Set(_, value) ->
            work.Push(value)
        | HL.LetRec(bindings, body) ->
            work.Push(body)
            for (_, _, _, b) in bindings do work.Push(b)
        | HL.Lambda(_, _, body)
        | HL.Block body
        | HL.Loop body
        | HL.Load(_, body)
        | HL.Await(body, _)
        | HL.Yield(body, _)
        | HL.JsPropGet(body, _)
        | HL.ICGet(body, _, _) ->
            work.Push(body)
        | HL.FSharpFieldGet(_, receiver, slot) ->
            work.Push(slot)
            work.Push(receiver)
        | HL.Seq(a, b)
        | HL.Store(_, a, b)
        | HL.JsPropSet(a, _, b)
        | HL.JsPropGetDyn(a, b)
        | HL.JsArrayGet(a, b) ->
            work.Push(b)
            work.Push(a)
        | HL.IfJsBool(a, b, c)
        | HL.IfFSharpBool(a, b, c)
        | HL.IfRawBool(a, b, c)
        | HL.IfJsTruthy(a, b, c) ->
            work.Push(c)
            work.Push(b)
            work.Push(a)
        | HL.Break(_, values)
        | HL.Return values
        | HL.Op(_, values)
        | HL.FSharpOp(_, values)
        | HL.JsOp(_, values)
        | HL.Intrinsic(_, values)
        | HL.Throw(_, values) ->
            for v in values do work.Push(v)
        | HL.FSharpFieldSet(_, a, b, c) ->
            work.Push(c)
            work.Push(b)
            work.Push(a)
        | HL.Try(body, catches, catchAll) ->
            work.Push(body)
            for (_, _, handler) in catches do work.Push(handler)
            Option.iter work.Push catchAll
        | HL.JsPropSetDyn(a, b, c)
        | HL.JsArraySet(a, b, c) ->
            work.Push(c)
            work.Push(b)
            work.Push(a)
        | HL.JsNewArray elems ->
            for v in elems do work.Push(v)
        | HL.JsNewObject props ->
            for (_, v) in props do work.Push(v)
    let top (dict: System.Collections.Generic.Dictionary<string, int>) =
        dict
        |> Seq.sortByDescending (fun kv -> kv.Value)
        |> Seq.truncate 8
        |> Seq.map (fun kv -> sprintf "%s=%d" kv.Key kv.Value)
        |> String.concat ","
    sprintf
        "semanticBuiltins=[%s] directRuntimeCalls=[%s] directJsCalls=[%s] directFSharpCalls=[%s] directWasmCalls=[%s]"
        (top semanticBuiltins)
        (top directRuntimeCalls)
        (top directJsCalls)
        (top directFSharpCalls)
        (top directWasmCalls)

let private collectHLReachableFromMain (mainExpr: HL.Expr) (bindingDeps: Map<string, Set<string>>) (allBindingNames: Set<string>) : Set<string> =
    let visited = System.Collections.Generic.HashSet<string>()
    let q = System.Collections.Generic.Queue<string>()
    let mainDeps =
        Set.union (collectDirectCalleesInHLExpr mainExpr) (collectVarRefsInHLExpr mainExpr)
        |> Set.filter (fun n -> Set.contains n allBindingNames)
    for dep in mainDeps do
        q.Enqueue(dep)
    while q.Count > 0 do
        let name = q.Dequeue()
        if visited.Add(name) then
            match Map.tryFind name bindingDeps with
            | Some deps ->
                for dep in deps do
                    if not (visited.Contains(dep)) then
                        q.Enqueue(dep)
            | None -> ()
    visited |> Seq.toList |> Set.ofList

/// Compile a mini-module (subset of functions) through the full pipeline
let private compileMiniModule (jit: JitCompiler) (prog: HL.Module) =
    runWithLargeStack (fun () ->
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let mark () =
            let t = sw.ElapsedMilliseconds
            sw.Restart()
            t
        configureIndirectCallSafety jit
        LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
        LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
        LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
        LowerToLowIR.preseedIndices <- funcNameToFtIdx |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Seq.toList
        LowerToLowIR.heapBaseAddr <- readCtx64 (int ContextOffsets.HeapBase)
        let allocPermString = allocInternedStringLiteral
        LowerToLowIR.allocPermanentString <- allocPermString
        Js.IR.CpsEmit.allocPermanentString <- allocPermString
        Js.IR.CpsEmit.allocPermanentNumber <- allocPermanentNumberLiteral
        let backend = X64Backend() :> IBackend
        let cpsProg = compileModuleToCps prog
        let tCps = mark()
        let linearProg = Linearity.linearizeProgram cpsProg
        dumpLinearityAwaitResumeMap "mini" linearProg
        let tLin = mark()
        let lowProg = LowerToLowIR.lowerProgram linearProg true false
        let tLow = mark()
        let (code, addrPatches, labelOffsets) = compileProgramToBytesWithLabels backend (getBuiltinRegistry()) lowProg true
        let tCode = mark()
        let codeBase = writeCodeWithAddrPatches jit code addrPatches
        let tWrite = mark()
        let linearityFtIndices = LowerToLowIR.getLinearityFuncTableIndices()
        for KeyValue(funcName, ftIdx) in linearityFtIndices do
            match Map.tryFind funcName labelOffsets with
            | Some byteOffset ->
                patchFuncTable ftIdx (int64 codeBase + int64 byteOffset)
            | None -> ()
        let linearityEntries = linearityFtIndices |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Seq.toList
        validateFuncTableState "compileMiniModule:linearity" linearityEntries
        eprintfn "[lazy-mini] cps=%dms lin=%dms low=%dms codegen=%dms write=%dms funcs=%d"
            tCps tLin tLow tCode tWrite lowProg.Functions.Length
        (codeBase, labelOffsets, code.Length)
    )

let private tryParseMissingLabel (msg: string) : string option =
    let key = "Undefined label '"
    let i = msg.IndexOf(key, System.StringComparison.Ordinal)
    if i < 0 then None else
    let s = i + key.Length
    let e = msg.IndexOf("'", s, System.StringComparison.Ordinal)
    if e <= s then None else Some(msg.Substring(s, e - s))

/// Compile an already-lowered LowIR program as a standalone module.
let private compileLowProgramModule (jit: JitCompiler) (prog: Low.Program) =
    runWithLargeStack (fun () ->
        configureIndirectCallSafety jit
        let backend = X64Backend() :> IBackend
        let (code, addrPatches, labelOffsets) = compileProgramToBytesWithLabels backend (getBuiltinRegistry()) prog true
        let codeBase = writeCodeWithAddrPatches jit code addrPatches
        registerCodeBlock (int64 codeBase) code.Length labelOffsets
        (codeBase, labelOffsets, code.Length)
    )

let compileLowProgramForTesting (jit: JitCompiler) (prog: Low.Program) : CompiledFuncWithHeap * int =
    let (codeBase, _, codeLength) = compileLowProgramModule jit prog
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(codeBase), codeLength

/// Lazy compilation callback — called from JIT stub when a deferred function is first invoked
let mutable private lazyCallCount = 0

let private refreshJsCallFrameHeapPointers (framePtr: nativeint) =
    let heapBase = nativeint (readCtx64 (int ContextOffsets.HeapBase))
    let refreshSlot (slotPtr: nativeint) =
        let mutable v = Marshal.ReadInt64(slotPtr)
        if v <> 0L && (v &&& 7L) = 0L then
            let mutable abs = heapBase + nativeint v
            let mutable keepGoing = true
            while keepGoing do
                let tag = Marshal.ReadByte(abs)
                if tag = 7uy then
                    let moved = int64 (Marshal.ReadInt32(abs + 4n))
                    Marshal.WriteInt64(slotPtr, moved)
                    v <- moved
                    abs <- heapBase + nativeint moved
                else
                    keepGoing <- false
    // JsCall frame layout at framePtr:
    // [0] retaddr, [8] thisArg, [16] argCount, [24] env, [32] arg0 ...
    refreshSlot (framePtr + 8n)
    let argCount = Marshal.ReadInt64(framePtr + 16n)
    for i in 0L .. argCount - 1L do
        refreshSlot (framePtr + 24n + nativeint (i * 8L))

let private compileLazyFunction (ftIdx: int32) (framePtr: nativeint) =
    try
        lazyCallCount <- lazyCallCount + 1
        let idx = int ftIdx
        let skipSet = lazyDebugSkipFtIdxSet ()
        let debugSkip =
            if skipSet.Contains(idx) && lazyDebugReturnUndefinedAddr <> 0L then
                patchFuncTable idx lazyDebugReturnUndefinedAddr
                eprintfn "[lazy-callback] debug-skip ftIdx=%d -> returnUndefined@0x%X" idx lazyDebugReturnUndefinedAddr
                true
            else
                false
        if debugSkip then
            Marshal.WriteInt64(lazyCompileCounterAddr, int64 (max compiledFunctions.Count compiledFtIndices.Count))
        else
            let nameHint =
                match ftIdxToName.TryGetValue(idx) with
                | true, n -> n
                | _ ->
                    match savedDeferredLowNameByFtIdx.TryGetValue(idx) with
                    | true, n -> n
                    | _ ->
                        match savedDeferredCfgNameByFtIdx.TryGetValue(idx) with
                        | true, n -> n
                        | _ -> "<unknown>"
            eprintfn "[lazy-callback] call=%d ftIdx=%d name=%s" lazyCallCount idx nameHint
            let rootName =
                match savedDeferredLowNameByFtIdx.TryGetValue(idx) with
                | true, lowName when deferredFunctionNames.Contains(lowName) && not (compiledFtIndices.Contains(idx)) -> Some lowName
                | _ ->
                    match savedDeferredCfgNameByFtIdx.TryGetValue(idx) with
                    | true, cfgName when deferredFunctionNames.Contains(cfgName) && not (compiledFtIndices.Contains(idx)) -> Some cfgName
                    | _ ->
                        match ftIdxToName.TryGetValue(idx) with
                        | true, name when deferredFunctionNames.Contains(name) && not (compiledFtIndices.Contains(idx)) -> Some name
                        | _ -> None
            match rootName with
            | None ->
                // Avoid trampoline spin when FT entry is not owned by deferred compilation.
                if compiledFtIndices.Contains(idx) then
                    match ftIdxToPatchedAddr.TryGetValue(idx) with
                    | true, absAddr ->
                        patchFuncTable idx absAddr
                        eprintfn "[lazy-callback] remapped compiled ftIdx=%d name=%s -> 0x%X" idx nameHint absAddr
                    | _ ->
                        eprintfn "[lazy-callback] compiled but missing addr ftIdx=%d name=%s" idx nameHint
                else
                    // Avoid trampoline spin when FT entry is not owned by deferred compilation.
                    if lazyDebugReturnUndefinedAddr <> 0L then
                        patchFuncTable idx lazyDebugReturnUndefinedAddr
                    eprintfn "[lazy-callback] unmapped ftIdx=%d name=%s -> patched undefined" idx nameHint
            | Some root ->
                match lazyJit with
                | None -> eprintfn "[lazy] ERROR: no JIT available"
                | Some jit ->
                    let rootLowName =
                        match savedDeferredLowNameByFtIdx.TryGetValue(idx) with
                        | true, lowName -> lowName
                        | _ ->
                            match savedDeferredCfgNameByFtIdx.TryGetValue(idx) with
                            | true, cfgName -> cfgName
                            | _ -> root
                    let rootNodes =
                        match Map.tryFind rootLowName savedDeferredFunctionsByName with
                        | Some f -> lowExprNodeCount f.Body
                        | None ->
                            match Map.tryFind rootLowName savedDeferredCfgFunctionsByName with
                            | Some f -> f.Blocks |> List.sumBy (fun b -> 1 + b.Stmts.Length)
                            | None -> 0
                    let rootCallees =
                        match Map.tryFind rootLowName savedDeferredDirectCallees with
                        | Some s -> s |> Seq.truncate 12 |> Seq.toList
                        | None ->
                            match Map.tryFind rootLowName savedDeferredCfgDirectCallees with
                            | Some s -> s |> Seq.truncate 12 |> Seq.toList
                            | None -> []
                    let rootJsCalliSamples =
                        match Map.tryFind rootLowName savedDeferredFunctionsByName with
                        | Some f -> lowExprJsCalliSamples f.Body
                        | None -> []
                    eprintfn "[lazy-callback] shape root=%s nodes=%d directCallees=%A jsCalli=%A"
                        root rootNodes rootCallees rootJsCalliSamples
                    // Sync heap state (JS code may have allocated since startup)
                    Js.Runtime.Heap.syncWithJitAllocPtr(readCtx(int ContextOffsets.AllocPtr))

                    let compileHlByNameSet (targetNames: string list) =
                        let toCompile =
                            targetNames
                            |> List.filter (fun name -> not (compiledFunctions.Contains(name)))
                            |> List.distinct
                        if not (List.isEmpty toCompile) then
                            let bindingList =
                                toCompile
                                |> List.choose (fun name ->
                                    match savedAllBindingsByName.TryGetValue(name) with
                                    | true, b -> Some b
                                    | _ -> None)
                            if not (List.isEmpty bindingList) then
                                let miniProg = { HL.Main = HL.LetRec(bindingList, HL.Lit(HL.LUndefined)) }
                                let (_, _, codeSize) = compileMiniModule jit miniProg
                                lazyDeferredBytes <- lazyDeferredBytes + codeSize
                                lazyDeferredModules <- lazyDeferredModules + 1
                                for name in toCompile do
                                    compiledFunctions.Add(name) |> ignore
                                    match funcNameToFtIdx.TryGetValue(name) with
                                    | true, ftIdx -> compiledFtIndices.Add(ftIdx) |> ignore
                                    | _ -> ()
                                eprintfn "[lazy-callback] hl-fallback compiled=%d codeSize=%d" toCompile.Length codeSize

                    let compileAllRemainingHl () =
                        let toCompile =
                            savedAllBindingsByName.Keys
                            |> Seq.filter (fun name -> not (compiledFunctions.Contains(name)))
                            |> Seq.toList
                        compileHlByNameSet toCompile

                    match savedDeferredLowProgram, savedDeferredCfgProgram with
                    | Some _, _ ->
                        match Map.tryFind rootLowName savedDeferredFunctionsByName with
                        | Some f ->
                            let (calli, jscalli) = lowExprIndirectCallCounts f.Body
                            eprintfn "[lazy-callback] root=%s this=%b params=%d calli=%d jscalli=%d"
                                root f.ThisParam f.Params calli jscalli
                        | None -> ()
                        let closure = collectDeferredCompileClosure [rootLowName]
                        if not (Set.isEmpty closure) then
                            // Compile only the requested function and its static closure (direct calls + function-label refs).
                            let moduleFunctions =
                                savedDeferredFunctionsByName
                                |> Map.toList
                                |> List.choose (fun (name, f) -> if Set.contains name closure then Some f else None)
                            let lowModule: Low.Program =
                                { Functions = moduleFunctions
                                  Main = Low.Return(Low.Lit(int64 Js.Value.Tagged.jsUndefined)) }
                            let (codeBase, labelOffsets, codeSize) = compileLowProgramModule jit lowModule
                            lazyDeferredBytes <- lazyDeferredBytes + codeSize
                            lazyDeferredModules <- lazyDeferredModules + 1

                            // Patch only newly requested deferred functions from the compiled closure.
                            let mutable patchCount = 0
                            let mutable missCount = 0
                            let misses = ResizeArray<string>()
                            let toPatchNames =
                                closure
                                |> Seq.filter (fun name ->
                                    let ftFromLow = savedDeferredLinearityFtIndices.TryGetValue(name)
                                    let ftFromJs = funcNameToFtIdx.TryGetValue(name)
                                    let hasFt, ftIdx =
                                        match ftFromLow, ftFromJs with
                                        | (true, x), _ -> (true, x)
                                        | _, (true, x) -> (true, x)
                                        | _ -> (false, -1)
                                    hasFt && not (compiledFtIndices.Contains(ftIdx)))
                                |> Seq.toList
                            for name in toPatchNames do
                                let ftInfo =
                                    match savedDeferredLinearityFtIndices.TryGetValue(name) with
                                    | true, ft -> Some ft
                                    | _ ->
                                        match funcNameToFtIdx.TryGetValue(name) with
                                        | true, ft -> Some ft
                                        | _ -> None
                                match ftInfo, Map.tryFind name labelOffsets with
                                | Some ftIdx, Some byteOffset ->
                                    let absAddr = int64 codeBase + int64 byteOffset
                                    patchFuncTable ftIdx absAddr
                                    patchCount <- patchCount + 1
                                | Some ftIdx, None ->
                                    missCount <- missCount + 1
                                    if misses.Count < 20 then
                                        misses.Add(sprintf "%s#%d" name ftIdx)
                                | None, _ -> ()
                            eprintfn "[lazy-callback] compiled=%d patched=%d misses=%d codeSize=%d"
                                toPatchNames.Length patchCount missCount codeSize
                            if missCount > 0 then
                                eprintfn "[lazy-callback] missing labels (sample): %A" (misses |> Seq.toList)

                            for name in toPatchNames do
                                let ftInfo =
                                    match savedDeferredLinearityFtIndices.TryGetValue(name) with
                                    | true, ft -> Some ft
                                    | _ ->
                                        match funcNameToFtIdx.TryGetValue(name) with
                                        | true, ft -> Some ft
                                        | _ -> None
                                match ftInfo with
                                | Some ftIdx ->
                                    compiledFtIndices.Add(ftIdx) |> ignore
                                    match ftIdxToName.TryGetValue(ftIdx) with
                                    | true, canonical -> compiledFunctions.Add(canonical) |> ignore
                                    | _ ->
                                        match Map.tryFind ftIdx savedDeferredFunctionsByFtIdx with
                                        | Some f -> compiledFunctions.Add(f.Name) |> ignore
                                        | None -> ()
                                | None -> ()
                    | None, Some _ ->
                        let closure = collectDeferredCfgCompileClosure [rootLowName]
                        if not (Set.isEmpty closure) then
                            let moduleFunctions =
                                savedDeferredCfgFunctionsByName
                                |> Map.toList
                                |> List.choose (fun (name, f) -> if Set.contains name closure then Some f else None)
                            let cfgMain : Cfg.CoreBlock list =
                                [{ Id = 0
                                   Stmts = []
                                   Term = Cfg.TReturn Cfg.AUndefined }]
                            let cfgModule : Cfg.CoreModule =
                                { Functions = moduleFunctions
                                  MainBlocks = cfgMain
                                  MainEntry = 0 }
                            let preseed =
                                savedDeferredCfgFtIndices
                                |> Seq.map (fun kv -> (kv.Key, kv.Value))
                                |> Seq.toList
                            let (lowModule, loweredFt) = lowerCfgModuleToLow jit cfgModule preseed
                            let (codeBase, labelOffsets, codeSize) = compileLowProgramModule jit lowModule
                            lazyDeferredBytes <- lazyDeferredBytes + codeSize
                            lazyDeferredModules <- lazyDeferredModules + 1
                            let loweredFtMap = loweredFt |> Map.ofList

                            let mutable patchCount = 0
                            let mutable missCount = 0
                            let misses = ResizeArray<string>()
                            let toPatchNames =
                                closure
                                |> Seq.filter (fun name ->
                                    match savedDeferredCfgFtIndices.TryGetValue(name) with
                                    | true, ftIdx -> not (compiledFtIndices.Contains(ftIdx))
                                    | _ -> false)
                                |> Seq.toList
                            for name in toPatchNames do
                                let ftInfo =
                                    match Map.tryFind name loweredFtMap with
                                    | Some ftIdx -> Some ftIdx
                                    | None ->
                                        match savedDeferredCfgFtIndices.TryGetValue(name) with
                                        | true, ftIdx -> Some ftIdx
                                        | _ -> None
                                match ftInfo, Map.tryFind name labelOffsets with
                                | Some ftIdx, Some byteOffset ->
                                    let absAddr = int64 codeBase + int64 byteOffset
                                    patchFuncTable ftIdx absAddr
                                    patchCount <- patchCount + 1
                                | Some ftIdx, None ->
                                    missCount <- missCount + 1
                                    if misses.Count < 20 then
                                        misses.Add(sprintf "%s#%d" name ftIdx)
                                | None, _ -> ()
                            eprintfn "[lazy-callback] cfg-compiled=%d patched=%d misses=%d codeSize=%d"
                                toPatchNames.Length patchCount missCount codeSize
                            if missCount > 0 then
                                eprintfn "[lazy-callback] cfg missing labels (sample): %A" (misses |> Seq.toList)

                            for name in toPatchNames do
                                match savedDeferredCfgFtIndices.TryGetValue(name) with
                                | true, ftIdx ->
                                    compiledFtIndices.Add(ftIdx) |> ignore
                                    compiledFunctions.Add(name) |> ignore
                                | _ -> ()
                    | None, None ->
                        // Fallback path for small modules or explicitly disabled low snapshots.
                        compileAllRemainingHl ()

                    // Sync heap back (compilation may have allocated)
                    let newAllocPtr = Js.Runtime.Heap.get().FreePtr()
                    writeCtx (int ContextOffsets.AllocPtr) newAllocPtr

                    refreshJsCallFrameHeapPointers framePtr

                    // Update native counter
                    Marshal.WriteInt64(lazyCompileCounterAddr, int64 (max compiledFunctions.Count compiledFtIndices.Count))
    with ex ->
        eprintfn "[lazy] EXCEPTION in callback: %s" ex.Message

/// Assemble per-function lazy stubs + shared trampoline body
/// Each deferrable function gets a 10-byte stub: mov edi, <ftIdx>; jmp shared_body
/// The shared body calls the .NET callback to compile-on-demand, then tail-calls the real code.
let private compileLazyStubs (jit: JitCompiler) (deferrableIndices: (string * int) list) =
    let deferrableIndices = deferrableIndices |> List.sortBy snd
    let buf = CodeBuffer()

    // --- Emit per-function stubs first ---
    // Each stub is exactly 10 bytes: mov edi, imm32 (5B) + jmp rel32 (5B)
    let stubCount = List.length deferrableIndices

    let stubPositions = System.Collections.Generic.Dictionary<int, int>()  // ftIdx -> stub offset

    for (_, ftIdx) in deferrableIndices do
        let stubPos = buf.Position
        stubPositions.[ftIdx] <- stubPos
        // mov edi, <ftIdx> — 5 bytes (B8+7=BF for EDI, + imm32)
        buf.Emit([| 0xBFuy |])
        buf.Emit(System.BitConverter.GetBytes(int32 ftIdx))
        // jmp rel32 — placeholder, patched after shared body is emitted
        buf.Emit(X64.jmpRel32 0)

    // --- Emit shared trampoline body ---
    let sharedBodyPos = buf.Position

    // Patch all stubs to jump to shared body
    for (_, ftIdx) in deferrableIndices do
        let stubJmpPos = stubPositions.[ftIdx] + 5  // offset of the jmp instruction
        let rel = sharedBodyPos - (stubJmpPos + 5)  // rel32 from end of jmp
        buf.PatchInt32(stubJmpPos + 1, int32 rel)

    // Shared body:
    // Save all callee-saved registers from the engine's fixed internal calling contract.
    // Important: this JIT uses one internal convention across platforms (no OS ABI split).
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)
    // mov rbx, rsp             — save stack pointer
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    // mov r15d, edi            — save FT index (callee-saved, 32-bit mov zero-extends)
    // Encoding: MOV r32, r32 (no REX.W, but needs REX.B for R15)
    buf.Emit([| 0x41uy; 0x89uy; modrm 0b11 (Reg.low3 Reg.RDI) (Reg.low3 Reg.R15) |])
    // Dynamically align stack for callback call regardless of caller alignment.
    // Keep RSP 16-byte aligned at the call site.
    buf.Emit(X64.movRegReg Reg.RAX Reg.RSP)
    buf.Emit(andImm32 Reg.RAX 15)
    buf.Emit(subRegReg Reg.RSP Reg.RAX)
    // Pass original JsCall frame pointer as second arg in RSI.
    // RBX holds RSP after six pushes, so the original call frame starts at RBX + 48.
    buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)
    buf.Emit(X64.addImm32 Reg.RSI 48)
    // movabs rax, <callback_addr>
    let callbackPtr = Marshal.GetFunctionPointerForDelegate(lazyCallbackDelegate)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
    // call rax                 — compileLazyFunction(ftIdx in edi, framePtr in rsi)
    buf.Emit(X64.callReg Reg.RAX)
    // mov rsp, rbx             — restore stack
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    // Extract ftIdx from R15 BEFORE restoring it
    // mov eax, r15d            — FT index (must read before pop r15 clobbers it)
    buf.Emit([| 0x44uy; 0x89uy; modrm 0b11 (Reg.low3 Reg.R15) (Reg.low3 Reg.RAX) |])
    // Restore callee-saved registers from the engine's fixed internal calling contract.
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.pop Reg.RBX)
    // shl rax, 3               — byte offset (idx * 8)
    buf.Emit(X64.shlImm Reg.RAX 3)
    // movabs rcx, <funcTableBase>
    let funcTableBase = uint64 (Js.Runtime.FuncTable.baseAddress())
    buf.Emit(X64.movImm64 Reg.RCX funcTableBase)
    // add rax, rcx             — entry address
    buf.Emit(X64.addRegReg Reg.RAX Reg.RCX)
    // mov rax, [rax]           — load real code address
    buf.Emit(movRegMem Reg.RAX Reg.RAX)
    // jmp rax                  — tail call to real function
    buf.Emit(jmpReg Reg.RAX)

    let code = buf.ToArray()
    let codeBase = jit.WriteCode(code)

    // Patch FuncTable entries with stub addresses
    for (_, ftIdx) in deferrableIndices do
        let stubOffset = stubPositions.[ftIdx]
        let stubAddr = int64 codeBase + int64 stubOffset
        lazyStubAddrByFtIdx.[ftIdx] <- stubAddr
        patchFuncTable ftIdx stubAddr

    eprintfn "[lazy] installed %d stubs + shared trampoline (%d bytes total) at base 0x%X" stubCount code.Length codeBase
    let sample = deferrableIndices |> List.truncate 24
    for (name, ftIdx) in sample do
        let stubOffset = stubPositions.[ftIdx]
        let stubAddr = int64 codeBase + int64 stubOffset
        let ftEntry = Js.Runtime.FuncTable.lookup ftIdx
        eprintfn "[lazy]   FT#%d (%s): stub=0x%X, FT entry=0x%X, match=%b" ftIdx name stubAddr ftEntry (stubAddr = ftEntry)
    if stubCount > sample.Length then
        eprintfn "[lazy]   ... %d more stubs omitted" (stubCount - sample.Length)
    codeBase

/// Initialize lazy compilation infrastructure
/// Creates the callback delegate, allocates native counter, builds __compiledCount builtin
let initLazyCompilation (jit: JitCompiler) =
    if lazyTrampolineInitialized then () else
    lazyTrampolineInitialized <- true

    // Allocate native int64 counter for compiled count
    lazyCompileCounterAddr <- Marshal.AllocHGlobal(8)
    Marshal.WriteInt64(lazyCompileCounterAddr, 0L)

    // Create the callback delegate (prevent GC collection)
    lazyCallbackDelegate <- LazyCompileDelegate(compileLazyFunction)

    // Build __compiledCount builtin: hand-assembled 0-param function
    // Returns the counter value as SMI: (value << 3) | 1
    let buf = CodeBuffer()
    // movabs rax, <counterAddr>   — 10 bytes
    buf.Emit(X64.movImm64 Reg.RAX (uint64 lazyCompileCounterAddr))
    // mov rax, [rax]              — load counter value
    buf.Emit(movRegMem Reg.RAX Reg.RAX)
    // Include activation stubs. Those stubs patch an already-emitted direct
    // function-table slot on first call, matching the lazy reachability event
    // observed by this test builtin.
    buf.Emit(X64.movImm64 Reg.RDX (uint64 (Js.Runtime.FuncTable.activationCountAddress())))
    buf.Emit(movRegMem Reg.RDX Reg.RDX)
    buf.Emit(X64.addRegReg Reg.RAX Reg.RDX)
    // shl rax, 3                  — SMI shift
    buf.Emit(X64.shlImm Reg.RAX 3)
    // or rax, 1                   — SMI tag
    buf.Emit(X64.orImm32 Reg.RAX 1)
    // ret
    buf.Emit(X64.ret ())
    let addr, code = writeCodeBuffer jit buf
    let funcAddr = int64 addr
    Js.Runtime.BuiltinRegistry.registerByAddress "lazy_compiled_count" funcAddr 0
    eprintfn "[lazy] initialized: counter at 0x%X, __compiledCount builtin at 0x%X (%d bytes)"
        lazyCompileCounterAddr funcAddr code.Length

    // Debug helper for isolating lazy-call crashes: return JS undefined.
    let ubuf = CodeBuffer()
    ubuf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    ubuf.Emit(X64.ret ())
    lazyDebugReturnUndefinedAddr <- int64 (jit.WriteCode(ubuf.ToArray()))

// ============================================================================
// Dynamic Compilation (new Function("...") support)
// ============================================================================

// Runtime dynamic source compilation must not read source text out of the JIT
// heap. The modern Function constructor installs a JIT-owned inert function;
// this builtin remains an explicit undefined stub until source text can cross
// through primitive buffers/handles.

// ============================================================================
// DOM Bridge Builtins ($bridge_*)
// ============================================================================

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type DomNullaryDelegate = delegate of unit -> int64
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type DomUnaryDelegate = delegate of int64 -> int64
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type DomBinaryDelegate = delegate of int64 * int64 -> int64
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type DomTernaryDelegate = delegate of int64 * int64 * int64 -> int64

let mutable domNullaryDelegates: DomNullaryDelegate list = []
let mutable domUnaryDelegates: DomUnaryDelegate list = []
let mutable domBinaryDelegates: DomBinaryDelegate list = []
let mutable domTernaryDelegates: DomTernaryDelegate list = []

let private domDebugEnabled = lazy (System.Environment.GetEnvironmentVariable("JS_BRIDGE_DEBUG") = "1")
let private domDebug (msg: string) =
    if domDebugEnabled.Value then eprintfn "[js-bridge] %s" msg
let private microtaskDebugEnabled = lazy (System.Environment.GetEnvironmentVariable("JS_MICROTASK_DEBUG") = "1")

let private patchPriorManagedCallbackStub (jit: JitCompiler) (name: string) (funcAddr: int64) =
    match Js.Runtime.BuiltinRegistry.tryGet name with
    | Some b when b.IsManaged && b.Address <> funcAddr ->
        // Snapshot-loaded callback stubs embed a process-local delegate address.
        // Fresh registration emits a current-process stub; patch the saved entry
        // point so old direct call sites in cached QuoteLang thunks land there.
        let oldAddr = b.Address
        let patch = Array.zeroCreate<byte> 12
        patch.[0] <- 0x48uy
        patch.[1] <- 0xB8uy
        let addrBytes = System.BitConverter.GetBytes(uint64 funcAddr)
        System.Array.Copy(addrBytes, 0, patch, 2, 8)
        patch.[10] <- 0xFFuy
        patch.[11] <- 0xE0uy
        if not (jit.TryPatchExecAddress(oldAddr, patch)) then
            eprintfn "[snapshot] failed to patch managed callback stub %s old=0x%X new=0x%X" name oldAddr funcAddr
    | _ -> ()

let private registerManagedCallbackBuiltin
    (kind: Js.Runtime.ManagedBoundary.ManagedCallbackKind)
    (jit: JitCompiler)
    (name: string)
    (arity: int)
    (callbackPtr: nativeint)
    : int64 =
    Js.Runtime.ManagedBoundary.registerManagedCallbackSurface
        name
        kind
        arity
    |> ignore
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    // After this stub's own `push rbx`, stack layout is:
    //   [rsp+8]  = return address
    //   [rsp+16] = arg0
    //   [rsp+24] = arg1
    //   [rsp+32] = arg2
    // Any caller-inserted alignment padding is above the pushed args, not before arg0.
    let argBase = 16
    if arity >= 1 then buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBX (sbyte argBase))
    if arity >= 2 then buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBX (sbyte (argBase + 8)))
    if arity >= 3 then buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBX (sbyte (argBase + 16)))
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(andImm32 Reg.RSP -16)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    let addr = jit.WriteCode(buf.ToArray())
    let funcAddr = int64 addr
    patchPriorManagedCallbackStub jit name funcAddr
    Js.Runtime.BuiltinRegistry.registerManagedCallbackByAddress name funcAddr arity
    if builtinRegistrationTraceEnabled() then
        eprintfn "  registered %s(%d params) @ 0x%X" name arity funcAddr
    funcAddr

let private registerManagedPrimitiveBuiltin (jit: JitCompiler) (name: string) (arity: int) (callbackPtr: nativeint) : int64 =
    registerManagedCallbackBuiltin Js.Runtime.ManagedBoundary.PrimitiveCallback jit name arity callbackPtr

let private registerPrimitiveGeneratedBuiltin (jit: JitCompiler) (name: string) (arity: int) (code: byte[]) : int64 =
    Js.Runtime.ManagedBoundary.registerManagedCallbackSurface
        name
        Js.Runtime.ManagedBoundary.PrimitiveCallback
        arity
    |> ignore
    let funcAddr = int64 (jit.WriteCode(code))
    patchPriorManagedCallbackStub jit name funcAddr
    Js.Runtime.BuiltinRegistry.registerManagedCallbackByAddress name funcAddr arity
    if builtinRegistrationTraceEnabled() then
        eprintfn "  registered primitive %s(%d params) @ 0x%X" name arity funcAddr
    funcAddr

let private registerNativeUndefinedBuiltin (jit: JitCompiler) (name: string) (arity: int) : int64 =
    let buf = CodeBuffer()
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    buf.Emit(X64.ret ())
    let funcAddr = int64 (jit.WriteCode(buf.ToArray()))
    Js.Runtime.BuiltinRegistry.registerByAddress name funcAddr arity
    if builtinRegistrationTraceEnabled() then
        eprintfn "  registered native undefined %s(%d params) @ 0x%X" name arity funcAddr
    funcAddr

/// Register a JS-callable builtin whose managed callback returns an untagged
/// int64. The generated stub tags that primitive as an Smi before returning to JS.
let private registerManagedPrimitiveSmiResultBuiltin0 (jit: JitCompiler) (name: string) (callback: DomNullaryDelegate) =
    domNullaryDelegates <- callback :: domNullaryDelegates
    let callbackPtr = Marshal.GetFunctionPointerForDelegate(callback)
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(andImm32 Reg.RSP -16)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.shlImm Reg.RAX 3)
    buf.Emit(X64.orImm32 Reg.RAX 1)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    registerPrimitiveGeneratedBuiltin jit name 0 (buf.ToArray()) |> ignore

/// Register a JS-callable builtin that accepts one Smi, decodes it in generated
/// code, and passes the untagged primitive integer to managed. Managed's return
/// value is ignored and JS receives undefined.
let private registerManagedPrimitiveSmiArgUnitBuiltin1 (jit: JitCompiler) (name: string) (callback: DomUnaryDelegate) =
    domUnaryDelegates <- callback :: domUnaryDelegates
    let callbackPtr = Marshal.GetFunctionPointerForDelegate(callback)
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBX 16y)
    buf.Emit(X64.sarImm Reg.RDI 3)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(andImm32 Reg.RSP -16)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    registerPrimitiveGeneratedBuiltin jit name 1 (buf.ToArray()) |> ignore

/// Register a JS-callable builtin that accepts two Smis, decodes them in generated
/// code, and passes untagged primitive integers to managed. Managed's return
/// value is ignored and JS receives undefined.
let private registerManagedPrimitiveSmiArgUnitBuiltin2 (jit: JitCompiler) (name: string) (callback: DomBinaryDelegate) =
    domBinaryDelegates <- callback :: domBinaryDelegates
    let callbackPtr = Marshal.GetFunctionPointerForDelegate(callback)
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBX 16y)
    buf.Emit(X64.sarImm Reg.RDI 3)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBX 24y)
    buf.Emit(X64.sarImm Reg.RSI 3)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(andImm32 Reg.RSP -16)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    registerPrimitiveGeneratedBuiltin jit name 2 (buf.ToArray()) |> ignore

/// Register a JS-callable builtin that accepts one Smi and returns one Smi,
/// with both tag operations handled in generated code.
let private registerManagedPrimitiveSmiArgSmiResultBuiltin1 (jit: JitCompiler) (name: string) (callback: DomUnaryDelegate) =
    domUnaryDelegates <- callback :: domUnaryDelegates
    let callbackPtr = Marshal.GetFunctionPointerForDelegate(callback)
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBX 16y)
    buf.Emit(X64.sarImm Reg.RDI 3)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(andImm32 Reg.RSP -16)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.shlImm Reg.RAX 3)
    buf.Emit(X64.orImm32 Reg.RAX 1)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    registerPrimitiveGeneratedBuiltin jit name 1 (buf.ToArray()) |> ignore

/// Register a JS-callable builtin that accepts two Smis and returns one Smi,
/// with all tag operations handled in generated code.
let private registerManagedPrimitiveSmiArgSmiResultBuiltin2 (jit: JitCompiler) (name: string) (callback: DomBinaryDelegate) =
    domBinaryDelegates <- callback :: domBinaryDelegates
    let callbackPtr = Marshal.GetFunctionPointerForDelegate(callback)
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBX 16y)
    buf.Emit(X64.sarImm Reg.RDI 3)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBX 24y)
    buf.Emit(X64.sarImm Reg.RSI 3)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(andImm32 Reg.RSP -16)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.shlImm Reg.RAX 3)
    buf.Emit(X64.orImm32 Reg.RAX 1)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    registerPrimitiveGeneratedBuiltin jit name 2 (buf.ToArray()) |> ignore

/// Register a JS-callable builtin that accepts three Smis and returns one Smi,
/// with all tag operations handled in generated code.
let private registerManagedPrimitiveSmiArgSmiResultBuiltin3 (jit: JitCompiler) (name: string) (callback: DomTernaryDelegate) =
    domTernaryDelegates <- callback :: domTernaryDelegates
    let callbackPtr = Marshal.GetFunctionPointerForDelegate(callback)
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBX 16y)
    buf.Emit(X64.sarImm Reg.RDI 3)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBX 24y)
    buf.Emit(X64.sarImm Reg.RSI 3)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBX 32y)
    buf.Emit(X64.sarImm Reg.RDX 3)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(andImm32 Reg.RSP -16)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.shlImm Reg.RAX 3)
    buf.Emit(X64.orImm32 Reg.RAX 1)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    registerPrimitiveGeneratedBuiltin jit name 3 (buf.ToArray()) |> ignore

/// Register an explicit primitive-int32 boundary. The JIT call ABI still carries
/// these values as JS immediates, but the generated adapter owns the tag
/// conversion; managed callbacks only see primitive integer payloads.
let registerManagedPrimitiveI32ResultBuiltin0 (jit: JitCompiler) (name: string) (callback: DomNullaryDelegate) =
    registerManagedPrimitiveSmiResultBuiltin0 jit name callback

let registerManagedPrimitiveI32ArgUnitBuiltin1 (jit: JitCompiler) (name: string) (callback: DomUnaryDelegate) =
    registerManagedPrimitiveSmiArgUnitBuiltin1 jit name callback

let registerManagedPrimitiveI32ArgUnitBuiltin2 (jit: JitCompiler) (name: string) (callback: DomBinaryDelegate) =
    registerManagedPrimitiveSmiArgUnitBuiltin2 jit name callback

let registerManagedPrimitiveI32ArgI32ResultBuiltin1 (jit: JitCompiler) (name: string) (callback: DomUnaryDelegate) =
    registerManagedPrimitiveSmiArgSmiResultBuiltin1 jit name callback

let registerManagedPrimitiveI32ArgI32ResultBuiltin2 (jit: JitCompiler) (name: string) (callback: DomBinaryDelegate) =
    registerManagedPrimitiveSmiArgSmiResultBuiltin2 jit name callback

let registerManagedPrimitiveI32ArgI32ResultBuiltin3 (jit: JitCompiler) (name: string) (callback: DomTernaryDelegate) =
    registerManagedPrimitiveSmiArgSmiResultBuiltin3 jit name callback

let registerDefaultSharedBufferPrimitiveBuiltins (jit: JitCompiler) =
    registerManagedPrimitiveI32ArgI32ResultBuiltin1 jit "browser_buffer_length"
        (DomUnaryDelegate(fun _chainId -> 0L))
    registerManagedPrimitiveI32ArgI32ResultBuiltin2 jit "browser_buffer_u8"
        (DomBinaryDelegate(fun _chainId _offset -> 0L))
    registerManagedPrimitiveI32ArgI32ResultBuiltin1 jit "browser_buffer_retain"
        (DomUnaryDelegate(fun _chainId -> 0L))
    registerManagedPrimitiveI32ArgI32ResultBuiltin3 jit "browser_buffer_slice"
        (DomTernaryDelegate(fun _chainId _offset _length -> 0L))
    registerManagedPrimitiveI32ArgI32ResultBuiltin2 jit "browser_buffer_append"
        (DomBinaryDelegate(fun _leftChainId _rightChainId -> 0L))
    registerManagedPrimitiveI32ArgI32ResultBuiltin1 jit "browser_buffer_release"
        (DomUnaryDelegate(fun _chainId -> 0L))
    registerManagedPrimitiveI32ResultBuiltin0 jit "browser_buffer_builder_begin"
        (DomNullaryDelegate(fun () -> 0L))
    registerManagedPrimitiveI32ArgI32ResultBuiltin2 jit "browser_buffer_builder_code_unit"
        (DomBinaryDelegate(fun _builderId _codeUnit -> 0L))
    registerManagedPrimitiveI32ArgI32ResultBuiltin2 jit "browser_buffer_builder_byte"
        (DomBinaryDelegate(fun _builderId _value -> 0L))
    registerManagedPrimitiveI32ArgI32ResultBuiltin1 jit "browser_buffer_builder_commit"
        (DomUnaryDelegate(fun _builderId -> 0L))
    registerManagedPrimitiveI32ArgI32ResultBuiltin1 jit "browser_buffer_builder_abort"
        (DomUnaryDelegate(fun _builderId -> 0L))

let private registerManagedPrimitiveBuiltin0 (jit: JitCompiler) (name: string) (callback: DomNullaryDelegate) =
    domNullaryDelegates <- callback :: domNullaryDelegates
    registerManagedPrimitiveBuiltin jit name 0 (Marshal.GetFunctionPointerForDelegate(callback)) |> ignore
let private registerManagedPrimitiveBuiltin1 (jit: JitCompiler) (name: string) (callback: DomUnaryDelegate) =
    domUnaryDelegates <- callback :: domUnaryDelegates
    registerManagedPrimitiveBuiltin jit name 1 (Marshal.GetFunctionPointerForDelegate(callback)) |> ignore
let private registerManagedPrimitiveBuiltin2 (jit: JitCompiler) (name: string) (callback: DomBinaryDelegate) =
    domBinaryDelegates <- callback :: domBinaryDelegates
    registerManagedPrimitiveBuiltin jit name 2 (Marshal.GetFunctionPointerForDelegate(callback)) |> ignore
let private registerManagedPrimitiveBuiltin3 (jit: JitCompiler) (name: string) (callback: DomTernaryDelegate) =
    domTernaryDelegates <- callback :: domTernaryDelegates
    registerManagedPrimitiveBuiltin jit name 3 (Marshal.GetFunctionPointerForDelegate(callback)) |> ignore

/// Register an explicit primitive-int64 boundary. Arguments and return values
/// are untagged payloads such as handles, ids, timestamps, or IEEE754 bit
/// patterns; they are not JS tagged values.
let registerManagedPrimitiveI64ResultBuiltin0 (jit: JitCompiler) (name: string) (callback: DomNullaryDelegate) =
    registerManagedPrimitiveBuiltin0 jit name callback

let registerManagedPrimitiveI64ArgI64ResultBuiltin1 (jit: JitCompiler) (name: string) (callback: DomUnaryDelegate) =
    registerManagedPrimitiveBuiltin1 jit name callback

let registerManagedPrimitiveI64ArgI64ResultBuiltin2 (jit: JitCompiler) (name: string) (callback: DomBinaryDelegate) =
    registerManagedPrimitiveBuiltin2 jit name callback

let registerManagedPrimitiveI64ArgI64ResultBuiltin3 (jit: JitCompiler) (name: string) (callback: DomTernaryDelegate) =
    registerManagedPrimitiveBuiltin3 jit name callback

let private formatBuiltinHotName (bits: int64) (count: int64) =
    if bits = 0L || count = 0L then
        "<empty>"
    else
        match Js.Runtime.Builtins.tryDecodeTaggedString bits with
        | Some name ->
            let shown =
                if name.Length <= 48 then name
                else name.Substring(0, 45) + "..."
            sprintf "%s(0x%X):%d" shown bits count
        | None ->
            sprintf "0x%X:%d" bits count

let registerArrayAccessBuiltins (_jit: JitCompiler) =
    // Native arr_get/arr_set are compiled builtins. Do not override them with
    // managed callbacks; array element semantics must not cross the barrier.
    ()

/// Compile Main + direct-call-reachable functions eagerly (deferred functions compiled separately)
let private compileMainOnlyModule (backend: IBackend) (jit: JitCompiler) (prog: HL.Module) : nativeint =
    runWithLargeStack (fun () ->
        configureIndirectCallSafety jit
        LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
        LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
        LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
        LowerToLowIR.heapBaseAddr <- readCtx64 (int ContextOffsets.HeapBase)
        let allocPermString = allocInternedStringLiteral
        LowerToLowIR.allocPermanentString <- allocPermString
        Js.IR.CpsEmit.allocPermanentString <- allocPermString
        Js.IR.CpsEmit.allocPermanentNumber <- allocPermanentNumberLiteral
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let cpsProg = compileModuleToCps prog
        let t1 = sw.ElapsedMilliseconds
        let linearProg = Linearity.linearizeProgram cpsProg
        let t2 = sw.ElapsedMilliseconds
        let lowProg = LowerToLowIR.lowerProgram linearProg true false
        let t3 = sw.ElapsedMilliseconds
        let (code, addrPatches, labelOffsets) = compileProgramToBytesWithLabels backend (getBuiltinRegistry()) lowProg true
        let t4 = sw.ElapsedMilliseconds
        compileCount <- compileCount + 1
        timeCps <- timeCps + t1; timeLinearity <- timeLinearity + (t2-t1)
        timeLower <- timeLower + (t3-t2); timeCodegen <- timeCodegen + (t4-t3)
        timeTotal <- timeTotal + t4
        lastMainModuleCodeSize <- code.Length
        let codeBase = writeCodeWithAddrPatches jit code addrPatches
        // Patch Linearity funcTable entries (escaping function entries handled separately)
        let linearityFtIndices = LowerToLowIR.getLinearityFuncTableIndices()
        for KeyValue(funcName, ftIdx) in linearityFtIndices do
            match Map.tryFind funcName labelOffsets with
            | Some byteOffset ->
                patchFuncTable ftIdx (int64 codeBase + int64 byteOffset)
            | None -> ()
        let linearityEntries = linearityFtIndices |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Seq.toList
        validateFuncTableState "compileMainOnlyModule:linearity" linearityEntries
        codeBase
    )

/// Compile JS source to executable function (with heap state)
let compileWithHeap (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    let backend = X64Backend() :> IBackend

    // Parse JS → Js.Lang.Ast.Program (which is Stmt list)
    let ast = parse source

    // JS AST → Expr
    let ir = compileProgram ast

    // Expr → machine code
    let addr = compileIRToMachineCode backend jit ir

    // Create callable delegate
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

/// Compile JS source to executable function without heap state.
let compile (jit: JitCompiler) (source: string) : CompiledFunc =
    let backend = X64Backend() :> IBackend
    let ast = parse source
    let ir = compileProgram ast
    let addr = compileIRToMachineCode backend jit ir
    Marshal.GetDelegateForFunctionPointer<CompiledFunc>(addr)

/// Default minimum number of deferrable functions to trigger lazy compilation.
/// Can be overridden with JS_LAZY_THRESHOLD.
let [<Literal>] private DefaultLazyThreshold = 1000000

let private getLazyThreshold () =
    let raw = System.Environment.GetEnvironmentVariable("JS_LAZY_THRESHOLD")
    match System.Int32.TryParse(raw) with
    | true, v when v >= 0 -> v
    | _ -> DefaultLazyThreshold

let private useLowSnapshotLazy () =
    let raw = System.Environment.GetEnvironmentVariable("JS_LAZY_USE_LOW_SNAPSHOT")
    match System.Int32.TryParse(raw) with
    | true, v -> v <> 0
    | _ -> true

let private useStrictInitReachable () =
    let raw = System.Environment.GetEnvironmentVariable("JS_LAZY_STRICT_INIT_REACHABLE")
    match System.Int32.TryParse(raw) with
    | true, v -> v <> 0
    | _ -> true

let private getBaselineStartupPendingPrefix () =
    match System.Environment.GetEnvironmentVariable("JS_LAZY_BASELINE_STARTUP_PENDING_PREFIX") with
    | null
    | "" -> 0
    | s ->
        match System.Int32.TryParse(s) with
        | true, v when v >= 0 -> v
        | _ -> 0

let private getBaselineStartupDiscoveredPrefix () =
    match System.Environment.GetEnvironmentVariable("JS_LAZY_BASELINE_STARTUP_DISCOVERED_PREFIX") with
    | null
    | "" -> 0
    | s ->
        match System.Int32.TryParse(s) with
        | true, v when v >= 0 -> v
        | _ -> 0

/// Each compilation gets its own scratch shape registry. Runtime shape evolution
/// lives in the native shape table for the active context; compile-time shape
/// collection should not share mutable registry state with it.
let private createCompileShapeRegistry () =
    let shapeRegistry = Js.Object.Shape.ShapeRegistry()
    let jitShapeCount = readCtx64 (int ContextOffsets.ShapeCount)
    shapeRegistry.SyncCounter(jitShapeCount)
    shapeRegistry

let private seedFrontendInlineCaches (shapeRegistry: Js.Object.Shape.ShapeRegistry) (prog: HL.Module) : HL.Module =
    match System.Environment.GetEnvironmentVariable("JS_HL_IC_SEED") with
    | "0" -> prog
    | _ -> Js.Compile.HlIcSeed.seedModule shapeRegistry prog

let private jsIrHlFrontendEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_FORCE_JSTOHL") with
    | "1" -> false
    | _ ->
        // Compatibility: JS_BASELINE_USE_JSIR used to opt into this path. The
        // HL/CPS tier now defaults to JsIR, so the old variable is accepted as
        // a no-op and JS_FORCE_JSTOHL is the explicit escape hatch.
        match System.Environment.GetEnvironmentVariable("JS_BASELINE_USE_JSIR") with
        | _ -> true

/// Test-only override: lets the JsIR→HL front-end engage on the HL/CPS tier
/// without the baseline JIT being active (used by the A2 differential harness
/// via plain `--run`). Default off; the app never sets it.
let private jsIrHlFrontendOverride () =
    System.Environment.GetEnvironmentVariable("JS_JSIR_HL_FRONTEND") = "1"

let private compileProgramViaJsIrIfEnabled (_allowGlobalConstFold: bool) (source: string) (ast: Js.Lang.Ast.Program) =
    if jsIrHlFrontendEnabled () then
        try
            let jsIr = ast |> Js.Compile.JsAstToJsIR.compileProgram
            eprintfn "[jsir] using JsIR baseline path (stmts=%d strict=%b)" jsIr.Body.Length jsIr.IsStrict
            match jsIr.Body with
            | first :: _ ->
                eprintfn "[jsir] first=%s" (Js.Compile.JsIR.Pretty.stmtShape 6 first)
            | [] -> ()
            Some jsIr
        with
        | :? Js.Compile.JsAstToJsIR.UnsupportedJsIrLowering as ex ->
            eprintfn "[jsir] fallback to JsToHL: %s" ex.Message
            None
    else
        None

/// Baseline owns the outer async path and only transfers to CPS/OSR at real
/// suspension points. Generators still require a full resumable state machine
/// here and remain CPS-only until baseline has equivalent yield machinery.
let private envFlagDefaultOn name =
    match System.Environment.GetEnvironmentVariable(name) with
    | null | "" -> true
    | value when System.String.Equals(value, "0", System.StringComparison.OrdinalIgnoreCase) -> false
    | value when System.String.Equals(value, "false", System.StringComparison.OrdinalIgnoreCase) -> false
    | value when System.String.Equals(value, "off", System.StringComparison.OrdinalIgnoreCase) -> false
    | _ -> true

let private baselineAwaitOsrScaffoldEnabled () =
    envFlagDefaultOn "JS_BASELINE_AWAIT_OSR_SCAFFOLD"

let private baselineAwaitOsrSyntaxScaffoldEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_AWAIT_OSR_SYNTAX_SCAFFOLD") with
    | null | "" -> false
    | value when System.String.Equals(value, "0", System.StringComparison.OrdinalIgnoreCase) -> false
    | value when System.String.Equals(value, "false", System.StringComparison.OrdinalIgnoreCase) -> false
    | value when System.String.Equals(value, "off", System.StringComparison.OrdinalIgnoreCase) -> false
    | _ -> true

let private descriptorJsIrForAwaitSite (_siteId: int) (program: JIR.Program) : JIR.Program =
    // Descriptor OSR keeps JSIR as the shared substrate, but descriptor
    // materialization should not CPS/lower unrelated functions. This prune is
    // intentionally structural: it keeps only the function containing the
    // requested canonical await plus ancestor containers needed to bind it.
    // It does not reconstruct expression-context-specific resume code.
    let targetSite =
        Js.Compile.JsIRFrameState.collectAwaitSites program
        |> Seq.tryPick (fun kv ->
            kv.Value
            |> List.tryFind (fun site -> site.SiteId = _siteId))
    match targetSite with
    | None -> program
    | Some targetSite ->
        let targetAwaitOrdinal = targetSite.Ordinal
        let targetFunctionOrdinal = targetSite.FunctionOrdinal
        let functionInfos = Js.Compile.JsIRFrameState.buildCanonicalFunctionInfoMap program

        let funcIsTarget (fn: JIR.FuncDef) =
            match targetFunctionOrdinal, functionInfos.TryGetValue fn with
            | Some ordinal, (true, info) -> info.Ordinal = ordinal
            | _ -> false

        let exprContainsAwaitOrdinal ordinal next expr =
            JIR.Traversal.exprContainsAwaitOrdinal ordinal next expr

        let stmtContainsAwaitOrdinal ordinal next stmt =
            JIR.Traversal.stmtContainsAwaitOrdinal ordinal next stmt

        let stmtsContainAwaitOrdinal ordinal next stmts =
            JIR.Traversal.stmtListContainsAwaitOrdinal ordinal next stmts

        let evalPlaceholder slot : JIR.Expr * JIR.VarInit =
            let name = sprintf "__osr_eval_slot_%d" slot
            JIR.EVar name,
            { Name = name
              Kind = JIR.BindingKind.Var
              Value = None
              FrameOrigin = Some(Js.IR.FrameState.FrameEval slot) }

        let uniqueDecls (decls: JIR.VarInit list) : JIR.VarInit list =
            decls
            |> List.fold (fun (seen: Set<string>, acc) decl ->
                if Set.contains decl.Name seen then
                    seen, acc
                else
                    Set.add decl.Name seen, acc @ [decl])
                (Set.empty, [])
            |> snd

        let functionCaptureShellsFromPrefix prefix =
            let funcs = ResizeArray<JIR.FuncDef>()
            let rec walkExpr expr =
                match expr with
                | JIR.EFunction fn ->
                    funcs.Add fn
                | JIR.EObject props ->
                    props |> List.iter (fun (key, value) ->
                        match key with
                        | JIR.Computed keyExpr -> walkExpr keyExpr
                        | _ -> ()
                        walkExpr value)
                | JIR.EArray items
                | JIR.ESequence items ->
                    items |> List.iter walkExpr
                | JIR.ERead(baseExpr, JIR.Computed key, _)
                | JIR.EDelete(baseExpr, JIR.Computed key) ->
                    walkExpr baseExpr
                    walkExpr key
                | JIR.ERead(baseExpr, _, _)
                | JIR.EDelete(baseExpr, _) ->
                    walkExpr baseExpr
                | JIR.EWrite(baseExpr, JIR.Computed key, value, _) ->
                    walkExpr baseExpr
                    walkExpr key
                    walkExpr value
                | JIR.EWrite(baseExpr, _, value, _) ->
                    walkExpr baseExpr
                    walkExpr value
                | JIR.ECall(targetExpr, thisArg, args, _, _) ->
                    walkExpr targetExpr
                    thisArg |> Option.iter walkExpr
                    args |> List.iter walkExpr
                | JIR.EBuiltinCall(_, args) ->
                    args |> List.iter walkExpr
                | JIR.EAwait inner
                | JIR.EUnary(_, inner)
                | JIR.ETypeOf inner ->
                    walkExpr inner
                | JIR.EYield inner ->
                    inner |> Option.iter walkExpr
                | JIR.EYieldStar inner ->
                    walkExpr inner
                | JIR.EBinary(_, a, b)
                | JIR.EAssign(a, b)
                | JIR.EInstanceOf(a, b)
                | JIR.EIn(a, b) ->
                    walkExpr a
                    walkExpr b
                | JIR.EConditional(cond, thn, els) ->
                    walkExpr cond
                    walkExpr thn
                    walkExpr els
                | JIR.ELiteral _
                | JIR.EVar _
                | JIR.EThis
                | JIR.EGlobalThis -> ()
            let rec walkStmt stmt =
                match stmt with
                | JIR.SFunctionDecl(_, fn) ->
                    funcs.Add fn
                | JIR.SExpr expr
                | JIR.SThrow expr
                | JIR.SExportDefault expr ->
                    walkExpr expr
                | JIR.SReturn value ->
                    value |> Option.iter walkExpr
                | JIR.SVarDecl decls ->
                    decls |> List.iter (fun decl -> decl.Value |> Option.iter walkExpr)
                | JIR.SBlock body
                | JIR.SLabel(_, body)
                | JIR.SWith(_, body) ->
                    body |> List.iter walkStmt
                | JIR.SIf(cond, thn, els) ->
                    walkExpr cond
                    thn |> List.iter walkStmt
                    els |> Option.iter (List.iter walkStmt)
                | JIR.STry(body, catchClause, finallyBody) ->
                    body |> List.iter walkStmt
                    catchClause |> Option.iter (fun c -> c.Body |> List.iter walkStmt)
                    finallyBody |> Option.iter (List.iter walkStmt)
                | JIR.SSwitch(expr, cases) ->
                    walkExpr expr
                    cases |> List.iter (fun c ->
                        c.Test |> Option.iter walkExpr
                        c.Body |> List.iter walkStmt)
                | JIR.SLoop(_, init, cond, step, body) ->
                    init |> Option.iter walkStmt
                    cond |> Option.iter walkExpr
                    body |> List.iter walkStmt
                    step |> Option.iter walkExpr
                | JIR.SReturn None
                | JIR.SBreak _
                | JIR.SContinue _
                | JIR.SExportNamed _ -> ()
            prefix |> List.iter walkStmt
            funcs
            |> Seq.mapi (fun i fn ->
                JIR.SVarDecl
                    [{ Name = sprintf "$b4$osr_prefix_fn_%d" i
                       Kind = JIR.BindingKind.Var
                       Value = Some(JIR.EFunction fn)
                       FrameOrigin = None }])
            |> Seq.toList

        let rec slicePrefixAtAwaitOrdinalWithDecls ordinal next expr =
            let sequenceOnly () =
                JIR.Traversal.sliceSequencePrefixAtAwaitOrdinal ordinal next expr, []

            let advance next expr =
                let _, next = exprContainsAwaitOrdinal ordinal next expr
                next

            let sliceArgs baseSlot argStart args =
                let rec loop index next revArgs decls remaining =
                    match remaining with
                    | [] -> None
                    | arg :: tail ->
                        let found, nextAfter = exprContainsAwaitOrdinal ordinal next arg
                        if found then
                            let sliced, childDecls = slicePrefixAtAwaitOrdinalWithDecls ordinal next arg
                            Some((List.rev revArgs) @ (sliced :: tail), uniqueDecls (decls @ childDecls))
                        else
                            let placeholder, decl = evalPlaceholder (baseSlot + index)
                            loop (index + 1) nextAfter (placeholder :: revArgs) (decls @ [decl]) tail
                loop 0 argStart [] [] args

            match expr with
            | JIR.ECall(JIR.ERead(baseExpr, key, false), Some thisArg, args, JIR.CallKind.Method, opt) ->
                let targetExpr = JIR.ERead(baseExpr, key, false)
                let targetFound, afterTarget = exprContainsAwaitOrdinal ordinal next targetExpr
                if targetFound then
                    let sliced, decls = slicePrefixAtAwaitOrdinalWithDecls ordinal next targetExpr
                    JIR.ECall(sliced, Some thisArg, args, JIR.CallKind.Method, opt), decls
                else
                    match sliceArgs 2 afterTarget args with
                    | Some(args, decls) -> JIR.ECall(targetExpr, Some thisArg, args, JIR.CallKind.Method, opt), decls
                    | None -> sequenceOnly()
            | JIR.ECall(targetExpr, thisArg, args, kind, opt) ->
                let targetFound, afterTarget = exprContainsAwaitOrdinal ordinal next targetExpr
                if targetFound then
                    let sliced, decls = slicePrefixAtAwaitOrdinalWithDecls ordinal next targetExpr
                    JIR.ECall(sliced, thisArg, args, kind, opt), decls
                else
                    let thisFound, afterThis =
                        match thisArg with
                        | Some thisExpr -> exprContainsAwaitOrdinal ordinal afterTarget thisExpr
                        | None -> false, afterTarget
                    if thisFound then
                        let sliced, decls = slicePrefixAtAwaitOrdinalWithDecls ordinal afterTarget thisArg.Value
                        JIR.ECall(targetExpr, Some sliced, args, kind, opt), decls
                    else
                        let baseSlot = 1 + (if thisArg.IsSome then 1 else 0)
                        match sliceArgs baseSlot afterThis args with
                        | Some(args, decls) -> JIR.ECall(targetExpr, thisArg, args, kind, opt), decls
                        | None -> sequenceOnly()
            | JIR.EBuiltinCall(name, args) ->
                match sliceArgs 0 next args with
                | Some(args, decls) -> JIR.EBuiltinCall(name, args), decls
                | None -> sequenceOnly()
            | _ ->
                sequenceOnly()

        let slicePrefixAtAwaitOrdinal ordinal next expr =
            fst (slicePrefixAtAwaitOrdinalWithDecls ordinal next expr)

        let sliceStmtPrefixAtAwaitOrdinal ordinal next stmt =
            match stmt with
            | JIR.SExpr expr ->
                let expr, decls = slicePrefixAtAwaitOrdinalWithDecls ordinal next expr
                JIR.SExpr expr, decls
            | JIR.SThrow expr ->
                let expr, decls = slicePrefixAtAwaitOrdinalWithDecls ordinal next expr
                JIR.SThrow expr, decls
            | JIR.SExportDefault expr ->
                let expr, decls = slicePrefixAtAwaitOrdinalWithDecls ordinal next expr
                JIR.SExportDefault expr, decls
            | JIR.SReturn(Some expr) ->
                let expr, decls = slicePrefixAtAwaitOrdinalWithDecls ordinal next expr
                JIR.SReturn(Some expr), decls
            | JIR.SVarDecl decls ->
                let rec loop (prefix: JIR.VarInit list) next (remaining: JIR.VarInit list) =
                    match remaining with
                    | [] -> JIR.SVarDecl(List.rev prefix), []
                    | decl :: tail ->
                        match decl.Value with
                        | Some value ->
                            let found, next' = exprContainsAwaitOrdinal ordinal next value
                            if found then
                                let value, placeholderDecls = slicePrefixAtAwaitOrdinalWithDecls ordinal next value
                                JIR.SVarDecl((List.rev prefix) @ ({ decl with Value = Some value } :: tail)), placeholderDecls
                            else
                                loop ({ decl with Value = None } :: prefix) next' tail
                        | None ->
                            loop (decl :: prefix) next tail
                loop [] next decls
            | _ ->
                stmt, []

        let declarationShellsFromPrefix prefix =
            let declShells =
                prefix
                |> List.collect (function
                    | JIR.SVarDecl decls ->
                        decls |> List.map (fun decl -> { decl with Value = None }) |> fun decls -> [JIR.SVarDecl decls]
                    | JIR.SFunctionDecl(name, _) ->
                        [JIR.SVarDecl [{ Name = name; Kind = JIR.BindingKind.Var; Value = None; FrameOrigin = Some(Js.IR.FrameState.FrameLocal name) }]]
                    | _ -> [])
            declShells @ functionCaptureShellsFromPrefix prefix

        let sliceTargetBody body =
            let rec loop prefix next remaining =
                match remaining with
                | [] -> body
                | stmt :: tail ->
                    let found, next' = stmtContainsAwaitOrdinal targetAwaitOrdinal next stmt
                    if found then
                        let stmt, placeholderDecls = sliceStmtPrefixAtAwaitOrdinal targetAwaitOrdinal next stmt
                        let placeholderShells =
                            match uniqueDecls placeholderDecls with
                            | [] -> []
                            | decls -> [JIR.SVarDecl decls]
                        declarationShellsFromPrefix (List.rev prefix) @ placeholderShells @ (stmt :: tail)
                    else
                        loop (stmt :: prefix) next' tail
            loop [] 0 body

        let sliceTargetFunction fn =
            if funcIsTarget fn then
                { fn with Body = sliceTargetBody fn.Body }
            else
                fn

        let exprContainsTarget expr =
            JIR.Traversal.exprContainsFunction funcIsTarget expr

        let stmtContainsTarget stmt =
            JIR.Traversal.stmtContainsFunction funcIsTarget stmt

        let stmtsContainTarget stmts =
            JIR.Traversal.stmtListContainsFunction funcIsTarget stmts

        let rec mapExpr expr =
            match expr with
            | JIR.EFunction fn ->
                if funcIsTarget fn then
                    JIR.EFunction(sliceTargetFunction fn)
                elif stmtsContainTarget fn.Body then
                    JIR.EFunction { fn with Body = mapStmts fn.Body }
                else
                    JIR.ELiteral JIR.Literal.LUndefined
            | JIR.EObject props ->
                JIR.EObject(
                    props
                    |> List.choose (fun (key, value) ->
                        let key' =
                            match key with
                            | JIR.Computed keyExpr when exprContainsTarget keyExpr -> Some(JIR.Computed(mapExpr keyExpr))
                            | JIR.Computed _ -> None
                            | _ -> Some key
                        if exprContainsTarget value then
                            key' |> Option.map (fun k -> k, mapExpr value)
                        else
                            None))
            | JIR.EArray items ->
                JIR.EArray(items |> List.map (fun item -> if exprContainsTarget item then mapExpr item else JIR.ELiteral JIR.Literal.LUndefined))
            | JIR.ESequence items ->
                match items |> List.filter exprContainsTarget |> List.map mapExpr with
                | [] -> JIR.ELiteral JIR.Literal.LUndefined
                | [single] -> single
                | kept -> JIR.ESequence kept
            | JIR.ERead(baseExpr, JIR.Computed key, opt) ->
                JIR.ERead(
                    (if exprContainsTarget baseExpr then mapExpr baseExpr else JIR.ELiteral JIR.Literal.LUndefined),
                    JIR.Computed(if exprContainsTarget key then mapExpr key else JIR.ELiteral JIR.Literal.LUndefined),
                    opt)
            | JIR.ERead(baseExpr, key, opt) ->
                JIR.ERead((if exprContainsTarget baseExpr then mapExpr baseExpr else JIR.ELiteral JIR.Literal.LUndefined), key, opt)
            | JIR.EDelete(baseExpr, JIR.Computed key) ->
                JIR.EDelete(
                    (if exprContainsTarget baseExpr then mapExpr baseExpr else JIR.ELiteral JIR.Literal.LUndefined),
                    JIR.Computed(if exprContainsTarget key then mapExpr key else JIR.ELiteral JIR.Literal.LUndefined))
            | JIR.EDelete(baseExpr, key) ->
                JIR.EDelete((if exprContainsTarget baseExpr then mapExpr baseExpr else JIR.ELiteral JIR.Literal.LUndefined), key)
            | JIR.EWrite(baseExpr, key, value, strict) ->
                JIR.EWrite(
                    (if exprContainsTarget baseExpr then mapExpr baseExpr else JIR.ELiteral JIR.Literal.LUndefined),
                    key,
                    (if exprContainsTarget value then mapExpr value else JIR.ELiteral JIR.Literal.LUndefined),
                    strict)
            | JIR.ECall(targetExpr, thisArg, args, kind, opt) ->
                JIR.ECall(
                    (if exprContainsTarget targetExpr then mapExpr targetExpr else targetExpr),
                    thisArg |> Option.map (fun thisExpr -> if exprContainsTarget thisExpr then mapExpr thisExpr else thisExpr),
                    args |> List.map (fun arg -> if exprContainsTarget arg then mapExpr arg else arg),
                    kind,
                    opt)
            | JIR.EBuiltinCall(name, args) ->
                JIR.EBuiltinCall(name, args |> List.map (fun arg -> if exprContainsTarget arg then mapExpr arg else arg))
            | JIR.EAwait inner -> JIR.EAwait(mapExpr inner)
            | JIR.EYield inner -> JIR.EYield(inner |> Option.map mapExpr)
            | JIR.EYieldStar inner -> JIR.EYieldStar(mapExpr inner)
            | JIR.EUnary(op, inner) -> JIR.EUnary(op, mapExpr inner)
            | JIR.ETypeOf inner -> JIR.ETypeOf(mapExpr inner)
            | JIR.EBinary(op, a, b) ->
                JIR.EBinary(op, (if exprContainsTarget a then mapExpr a else a), (if exprContainsTarget b then mapExpr b else b))
            | JIR.EAssign(a, b) ->
                JIR.EAssign((if exprContainsTarget a then mapExpr a else a), (if exprContainsTarget b then mapExpr b else b))
            | JIR.EInstanceOf(a, b) ->
                JIR.EInstanceOf((if exprContainsTarget a then mapExpr a else a), (if exprContainsTarget b then mapExpr b else b))
            | JIR.EIn(a, b) ->
                JIR.EIn((if exprContainsTarget a then mapExpr a else a), (if exprContainsTarget b then mapExpr b else b))
            | JIR.EConditional(c, t, e) ->
                JIR.EConditional(
                    (if exprContainsTarget c then mapExpr c else c),
                    (if exprContainsTarget t then mapExpr t else t),
                    (if exprContainsTarget e then mapExpr e else e))
            | JIR.ELiteral _
            | JIR.EVar _
            | JIR.EThis
            | JIR.EGlobalThis ->
                expr
        and mapStmt stmt =
            match stmt with
            | JIR.SFunctionDecl(name, fn) when funcIsTarget fn ->
                [JIR.SFunctionDecl(name, sliceTargetFunction fn)]
            | JIR.SFunctionDecl(name, fn) when stmtsContainTarget fn.Body ->
                [JIR.SFunctionDecl(name, { fn with Body = mapStmts fn.Body })]
            | JIR.SExpr expr when exprContainsTarget expr ->
                [JIR.SExpr(mapExpr expr)]
            | JIR.SReturn(Some expr) when exprContainsTarget expr ->
                [JIR.SReturn(Some(mapExpr expr))]
            | JIR.SThrow expr when exprContainsTarget expr ->
                [JIR.SThrow(mapExpr expr)]
            | JIR.SExportDefault expr when exprContainsTarget expr ->
                [JIR.SExportDefault(mapExpr expr)]
            | JIR.SVarDecl decls ->
                let decls' =
                    decls
                    |> List.choose (fun decl ->
                        match decl.Value with
                        | Some value when exprContainsTarget value -> Some { decl with Value = Some(mapExpr value) }
                        | _ -> None)
                if decls'.IsEmpty then [] else [JIR.SVarDecl decls']
            | JIR.SBlock body when stmtsContainTarget body ->
                [JIR.SBlock(mapStmts body)]
            | JIR.SLabel(name, body) when stmtsContainTarget body ->
                [JIR.SLabel(name, mapStmts body)]
            | JIR.SWith(expr, body) when stmtsContainTarget body || exprContainsTarget expr ->
                [JIR.SWith((if exprContainsTarget expr then mapExpr expr else expr), mapStmts body)]
            | JIR.SIf(cond, thn, els) when stmtContainsTarget stmt ->
                [JIR.SIf(
                    (if exprContainsTarget cond then mapExpr cond else cond),
                    mapStmts thn,
                    els |> Option.map mapStmts)]
            | JIR.STry(body, catchClause, finallyBody) when stmtContainsTarget stmt ->
                [JIR.STry(
                    mapStmts body,
                    catchClause |> Option.map (fun c -> { c with Body = mapStmts c.Body }),
                    finallyBody |> Option.map mapStmts)]
            | JIR.SSwitch(expr, cases) when stmtContainsTarget stmt ->
                [JIR.SSwitch(
                    (if exprContainsTarget expr then mapExpr expr else expr),
                    cases |> List.choose (fun c ->
                        let body' = mapStmts c.Body
                        if body'.IsEmpty && not (c.Test |> Option.exists exprContainsTarget) then None
                        else Some { c with Test = c.Test |> Option.map (fun test -> if exprContainsTarget test then mapExpr test else test); Body = body' }))]
            | JIR.SLoop(kind, init, cond, step, body) when stmtContainsTarget stmt ->
                [JIR.SLoop(
                    kind,
                    init |> Option.bind (fun s -> mapStmt s |> List.tryHead),
                    cond |> Option.map (fun e -> if exprContainsTarget e then mapExpr e else e),
                    step |> Option.map (fun e -> if exprContainsTarget e then mapExpr e else e),
                    mapStmts body)]
            | _ ->
                []
        and mapStmts stmts =
            stmts |> List.collect mapStmt

        { program with Body = mapStmts program.Body }

let private containsTargetAwaitResumeContinuation (targetConts: Set<string>) (expr: Linearity.LExpr) =
    let rec loop = function
        | Linearity.LLetCont(name, _, Linearity.AwaitResume, contBody, body) ->
            Set.contains (Id.toLabel name) targetConts || loop contBody || loop body
        | Linearity.LLetCont(_, _, _, contBody, body) ->
            loop contBody || loop body
        | Linearity.LLetVal(_, _, body)
        | Linearity.LLetPrim(_, _, _, body)
        | Linearity.LLetDup(_, _, _, body)
        | Linearity.LDrop(_, body)
        | Linearity.LLetLoad(_, _, _, body)
        | Linearity.LStore(_, _, _, body)
        | Linearity.LLetAllocBox(_, _, body)
        | Linearity.LLetLoadBox(_, _, body)
        | Linearity.LStoreBox(_, _, body)
        | Linearity.LLetMakeClosure(_, _, _, body)
        | Linearity.LLetEnvGet(_, _, _, body)
        | Linearity.LLetJsPropGet(_, _, _, body)
        | Linearity.LJsPropSet(_, _, _, body)
        | Linearity.LLetJsPropGetDyn(_, _, _, body)
        | Linearity.LJsPropSetDyn(_, _, _, body)
        | Linearity.LLetJsArrayGet(_, _, _, body)
        | Linearity.LJsArraySet(_, _, _, body)
        | Linearity.LLetJsNewArray(_, _, body)
        | Linearity.LLetJsNewObject(_, _, body)
        | Linearity.LLetFuncAddr(_, _, body)
        | Linearity.LLetICGet(_, _, _, _, body)
        | Linearity.LPushCatch(_, body)
        | Linearity.LPopCatch body
        | Linearity.LLetAwait(_, _, _, _, body)
        | Linearity.LCall(_, _, _, body)
        | Linearity.LCallIndirect(_, _, _, body)
        | Linearity.LJsCall(_, _, _, body)
        | Linearity.LJsCallIndirect(_, _, _, body)
        | Linearity.LJsClosureCall(_, _, _, body)
        | Linearity.LInternalClosureCall(_, _, _, body)
        | Linearity.LFSharpClosureCall(_, _, _, body) ->
            loop body
        | Linearity.LIfJsBool(_, thn, els)
        | Linearity.LIfRawBool(_, thn, els) ->
            loop thn || loop els
        | Linearity.LTry(body, catches, catchAll) ->
            loop body
            || (catches |> List.exists (fun (_, _, handler) -> loop handler))
            || (catchAll |> Option.exists loop)
        | Linearity.LAppCont _
        | Linearity.LThrow _
        | Linearity.LRethrow _
        | Linearity.LHalt _ ->
            false
    loop expr

let private filterAwaitResumeProgramForContinuations (targetConts: Set<string>) (prog: Linearity.LProgram) =
    if Set.isEmpty targetConts then prog
    else
        let contains = containsTargetAwaitResumeContinuation targetConts
        let functions =
            prog.Functions
            |> List.filter (fun f ->
                Set.contains (Id.toLabel f.Name) targetConts || contains f.Body)
        let main =
            if contains prog.Main then prog.Main
            else Linearity.LHalt(Linearity.LConst Tag.Undefined)
        { prog with Functions = functions; Main = main }

let private liftTargetAwaitResumeContinuations (targetConts: Set<string>) (prog: Linearity.LProgram) =
    if Set.isEmpty targetConts then prog
    else
        let hasEnvParam pars body =
            match pars with
            | [] -> false
            | envParam :: _ ->
                let rec usesAsEnv = function
                    | Linearity.LLetEnvGet(_, env, _, body) ->
                        env = envParam || usesAsEnv body
                    | Linearity.LLetCont(_, _, _, contBody, body) ->
                        usesAsEnv contBody || usesAsEnv body
                    | Linearity.LLetVal(_, _, body)
                    | Linearity.LLetPrim(_, _, _, body)
                    | Linearity.LLetDup(_, _, _, body)
                    | Linearity.LDrop(_, body)
                    | Linearity.LLetLoad(_, _, _, body)
                    | Linearity.LStore(_, _, _, body)
                    | Linearity.LLetAllocBox(_, _, body)
                    | Linearity.LLetLoadBox(_, _, body)
                    | Linearity.LStoreBox(_, _, body)
                    | Linearity.LLetMakeClosure(_, _, _, body)
                    | Linearity.LLetJsPropGet(_, _, _, body)
                    | Linearity.LJsPropSet(_, _, _, body)
                    | Linearity.LLetJsPropGetDyn(_, _, _, body)
                    | Linearity.LJsPropSetDyn(_, _, _, body)
                    | Linearity.LLetJsArrayGet(_, _, _, body)
                    | Linearity.LJsArraySet(_, _, _, body)
                    | Linearity.LLetJsNewArray(_, _, body)
                    | Linearity.LLetJsNewObject(_, _, body)
                    | Linearity.LLetFuncAddr(_, _, body)
                    | Linearity.LLetICGet(_, _, _, _, body)
                    | Linearity.LPushCatch(_, body)
                    | Linearity.LPopCatch body
                    | Linearity.LLetAwait(_, _, _, _, body)
                    | Linearity.LCall(_, _, _, body)
                    | Linearity.LCallIndirect(_, _, _, body)
                    | Linearity.LJsCall(_, _, _, body)
                    | Linearity.LJsCallIndirect(_, _, _, body)
                    | Linearity.LJsClosureCall(_, _, _, body)
                    | Linearity.LInternalClosureCall(_, _, _, body)
                    | Linearity.LFSharpClosureCall(_, _, _, body) ->
                        usesAsEnv body
                    | Linearity.LIfJsBool(_, thn, els)
                    | Linearity.LIfRawBool(_, thn, els) ->
                        usesAsEnv thn || usesAsEnv els
                    | Linearity.LTry(body, catches, catchAll) ->
                        usesAsEnv body
                        || (catches |> List.exists (fun (_, _, handler) -> usesAsEnv handler))
                        || (catchAll |> Option.exists usesAsEnv)
                    | Linearity.LAppCont _
                    | Linearity.LThrow _
                    | Linearity.LRethrow _
                    | Linearity.LHalt _ ->
                        false
                match Js.IR.FrameState.tryGet envParam with
                | Some Js.IR.FrameState.FrameEnv -> true
                | _ -> usesAsEnv body
        let existing =
            prog.Functions
            |> List.map (fun f -> Id.toLabel f.Name)
            |> Set.ofList
        let seen = System.Collections.Generic.HashSet<string>(existing)
        let lifted = ResizeArray<Linearity.LFunDef>()
        let rec walk = function
            | Linearity.LLetCont(name, pars, Linearity.AwaitResume, contBody, body) ->
                let label = Id.toLabel name
                if Set.contains label targetConts && seen.Add label then
                    lifted.Add({
                        Name = name
                        Params = pars
                        HasThisParam = false
                        HasEnvParam = hasEnvParam pars contBody
                        Body = contBody
                    })
                walk contBody
                walk body
            | Linearity.LLetCont(_, _, _, contBody, body) ->
                walk contBody
                walk body
            | Linearity.LLetVal(_, _, body)
            | Linearity.LLetPrim(_, _, _, body)
            | Linearity.LLetDup(_, _, _, body)
            | Linearity.LDrop(_, body)
            | Linearity.LLetLoad(_, _, _, body)
            | Linearity.LStore(_, _, _, body)
            | Linearity.LLetAllocBox(_, _, body)
            | Linearity.LLetLoadBox(_, _, body)
            | Linearity.LStoreBox(_, _, body)
            | Linearity.LLetMakeClosure(_, _, _, body)
            | Linearity.LLetEnvGet(_, _, _, body)
            | Linearity.LLetJsPropGet(_, _, _, body)
            | Linearity.LJsPropSet(_, _, _, body)
            | Linearity.LLetJsPropGetDyn(_, _, _, body)
            | Linearity.LJsPropSetDyn(_, _, _, body)
            | Linearity.LLetJsArrayGet(_, _, _, body)
            | Linearity.LJsArraySet(_, _, _, body)
            | Linearity.LLetJsNewArray(_, _, body)
            | Linearity.LLetJsNewObject(_, _, body)
            | Linearity.LLetFuncAddr(_, _, body)
            | Linearity.LLetICGet(_, _, _, _, body)
            | Linearity.LPushCatch(_, body)
            | Linearity.LPopCatch body
            | Linearity.LLetAwait(_, _, _, _, body)
            | Linearity.LCall(_, _, _, body)
            | Linearity.LCallIndirect(_, _, _, body)
            | Linearity.LJsCall(_, _, _, body)
            | Linearity.LJsCallIndirect(_, _, _, body)
            | Linearity.LJsClosureCall(_, _, _, body)
            | Linearity.LInternalClosureCall(_, _, _, body)
            | Linearity.LFSharpClosureCall(_, _, _, body) ->
                walk body
            | Linearity.LIfJsBool(_, thn, els)
            | Linearity.LIfRawBool(_, thn, els) ->
                walk thn
                walk els
            | Linearity.LTry(body, catches, catchAll) ->
                walk body
                for (_, _, handler) in catches do
                    walk handler
                catchAll |> Option.iter walk
            | Linearity.LAppCont _
            | Linearity.LThrow _
            | Linearity.LRethrow _
            | Linearity.LHalt _ ->
                ()
        for f in prog.Functions do
            walk f.Body
        walk prog.Main
        if lifted.Count = 0 then prog
        else { prog with Functions = prog.Functions @ (lifted |> Seq.toList) }

let private collectAwaitResumeContinuationLabelsByBase (targetBases: Set<string>) (prog: Linearity.LProgram) =
    let labels = System.Collections.Generic.HashSet<string>()
    let rec walk = function
        | Linearity.LLetCont(name, _, Linearity.AwaitResume, contBody, body) ->
            if Set.contains (Id.name name) targetBases then
                labels.Add(Id.toLabel name) |> ignore
            walk contBody
            walk body
        | Linearity.LLetCont(_, _, _, contBody, body) ->
            walk contBody
            walk body
        | Linearity.LLetVal(_, _, body)
        | Linearity.LLetPrim(_, _, _, body)
        | Linearity.LLetDup(_, _, _, body)
        | Linearity.LDrop(_, body)
        | Linearity.LLetLoad(_, _, _, body)
        | Linearity.LStore(_, _, _, body)
        | Linearity.LLetAllocBox(_, _, body)
        | Linearity.LLetLoadBox(_, _, body)
        | Linearity.LStoreBox(_, _, body)
        | Linearity.LLetMakeClosure(_, _, _, body)
        | Linearity.LLetEnvGet(_, _, _, body)
        | Linearity.LLetJsPropGet(_, _, _, body)
        | Linearity.LJsPropSet(_, _, _, body)
        | Linearity.LLetJsPropGetDyn(_, _, _, body)
        | Linearity.LJsPropSetDyn(_, _, _, body)
        | Linearity.LLetJsArrayGet(_, _, _, body)
        | Linearity.LJsArraySet(_, _, _, body)
        | Linearity.LLetJsNewArray(_, _, body)
        | Linearity.LLetJsNewObject(_, _, body)
        | Linearity.LLetFuncAddr(_, _, body)
        | Linearity.LLetICGet(_, _, _, _, body)
        | Linearity.LPushCatch(_, body)
        | Linearity.LPopCatch body
        | Linearity.LLetAwait(_, _, _, _, body)
        | Linearity.LCall(_, _, _, body)
        | Linearity.LCallIndirect(_, _, _, body)
        | Linearity.LJsCall(_, _, _, body)
        | Linearity.LJsCallIndirect(_, _, _, body)
        | Linearity.LJsClosureCall(_, _, _, body)
        | Linearity.LInternalClosureCall(_, _, _, body)
        | Linearity.LFSharpClosureCall(_, _, _, body) ->
            walk body
        | Linearity.LIfJsBool(_, thn, els)
        | Linearity.LIfRawBool(_, thn, els) ->
            walk thn
            walk els
        | Linearity.LTry(body, catches, catchAll) ->
            walk body
            for (_, _, handler) in catches do
                walk handler
            catchAll |> Option.iter walk
        | Linearity.LAppCont _
        | Linearity.LThrow _
        | Linearity.LRethrow _
        | Linearity.LHalt _ ->
            ()
    for f in prog.Functions do
        walk f.Body
    walk prog.Main
    labels |> Seq.toList |> Set.ofList

let private collectNestedAwaitResumeContinuationLabels (rootConts: Set<string>) (prog: Linearity.LProgram) =
    if Set.isEmpty rootConts then Set.empty
    else
        let labels = System.Collections.Generic.HashSet<string>()
        let rec collectAll = function
            | Linearity.LLetCont(name, _, Linearity.AwaitResume, contBody, body) ->
                labels.Add(Id.toLabel name) |> ignore
                collectAll contBody
                collectAll body
            | Linearity.LLetCont(_, _, _, contBody, body) ->
                collectAll contBody
                collectAll body
            | Linearity.LLetVal(_, _, body)
            | Linearity.LLetPrim(_, _, _, body)
            | Linearity.LLetDup(_, _, _, body)
            | Linearity.LDrop(_, body)
            | Linearity.LLetLoad(_, _, _, body)
            | Linearity.LStore(_, _, _, body)
            | Linearity.LLetAllocBox(_, _, body)
            | Linearity.LLetLoadBox(_, _, body)
            | Linearity.LStoreBox(_, _, body)
            | Linearity.LLetMakeClosure(_, _, _, body)
            | Linearity.LLetEnvGet(_, _, _, body)
            | Linearity.LLetJsPropGet(_, _, _, body)
            | Linearity.LJsPropSet(_, _, _, body)
            | Linearity.LLetJsPropGetDyn(_, _, _, body)
            | Linearity.LJsPropSetDyn(_, _, _, body)
            | Linearity.LLetJsArrayGet(_, _, _, body)
            | Linearity.LJsArraySet(_, _, _, body)
            | Linearity.LLetJsNewArray(_, _, body)
            | Linearity.LLetJsNewObject(_, _, body)
            | Linearity.LLetFuncAddr(_, _, body)
            | Linearity.LLetICGet(_, _, _, _, body)
            | Linearity.LPushCatch(_, body)
            | Linearity.LPopCatch body
            | Linearity.LLetAwait(_, _, _, _, body)
            | Linearity.LCall(_, _, _, body)
            | Linearity.LCallIndirect(_, _, _, body)
            | Linearity.LJsCall(_, _, _, body)
            | Linearity.LJsCallIndirect(_, _, _, body)
            | Linearity.LJsClosureCall(_, _, _, body)
            | Linearity.LInternalClosureCall(_, _, _, body)
            | Linearity.LFSharpClosureCall(_, _, _, body) ->
                collectAll body
            | Linearity.LIfJsBool(_, thn, els)
            | Linearity.LIfRawBool(_, thn, els) ->
                collectAll thn
                collectAll els
            | Linearity.LTry(body, catches, catchAll) ->
                collectAll body
                for (_, _, handler) in catches do
                    collectAll handler
                catchAll |> Option.iter collectAll
            | Linearity.LAppCont _
            | Linearity.LThrow _
            | Linearity.LRethrow _
            | Linearity.LHalt _ ->
                ()
        let rec walk = function
            | Linearity.LLetCont(name, _, Linearity.AwaitResume, contBody, body) ->
                if Set.contains (Id.toLabel name) rootConts then
                    collectAll contBody
                walk contBody
                walk body
            | Linearity.LLetCont(_, _, _, contBody, body) ->
                walk contBody
                walk body
            | Linearity.LLetVal(_, _, body)
            | Linearity.LLetPrim(_, _, _, body)
            | Linearity.LLetDup(_, _, _, body)
            | Linearity.LDrop(_, body)
            | Linearity.LLetLoad(_, _, _, body)
            | Linearity.LStore(_, _, _, body)
            | Linearity.LLetAllocBox(_, _, body)
            | Linearity.LLetLoadBox(_, _, body)
            | Linearity.LStoreBox(_, _, body)
            | Linearity.LLetMakeClosure(_, _, _, body)
            | Linearity.LLetEnvGet(_, _, _, body)
            | Linearity.LLetJsPropGet(_, _, _, body)
            | Linearity.LJsPropSet(_, _, _, body)
            | Linearity.LLetJsPropGetDyn(_, _, _, body)
            | Linearity.LJsPropSetDyn(_, _, _, body)
            | Linearity.LLetJsArrayGet(_, _, _, body)
            | Linearity.LJsArraySet(_, _, _, body)
            | Linearity.LLetJsNewArray(_, _, body)
            | Linearity.LLetJsNewObject(_, _, body)
            | Linearity.LLetFuncAddr(_, _, body)
            | Linearity.LLetICGet(_, _, _, _, body)
            | Linearity.LPushCatch(_, body)
            | Linearity.LPopCatch body
            | Linearity.LLetAwait(_, _, _, _, body)
            | Linearity.LCall(_, _, _, body)
            | Linearity.LCallIndirect(_, _, _, body)
            | Linearity.LJsCall(_, _, _, body)
            | Linearity.LJsCallIndirect(_, _, _, body)
            | Linearity.LJsClosureCall(_, _, _, body)
            | Linearity.LInternalClosureCall(_, _, _, body)
            | Linearity.LFSharpClosureCall(_, _, _, body) ->
                walk body
            | Linearity.LIfJsBool(_, thn, els)
            | Linearity.LIfRawBool(_, thn, els) ->
                walk thn
                walk els
            | Linearity.LTry(body, catches, catchAll) ->
                walk body
                for (_, _, handler) in catches do
                    walk handler
                catchAll |> Option.iter walk
            | Linearity.LAppCont _
            | Linearity.LThrow _
            | Linearity.LRethrow _
            | Linearity.LHalt _ ->
                ()
        for f in prog.Functions do
            walk f.Body
        walk prog.Main
        labels |> Seq.toList |> Set.ofList

let private reserveTargetContinuationFuncTableSlots (targetConts: Set<string>) (prog: Linearity.LProgram) =
    if Set.isEmpty targetConts then prog
    else
        let targetFunctions : Linearity.LFunDef list =
            prog.Functions
            |> List.filter (fun f -> Set.contains (Id.toLabel f.Name) targetConts)
        if targetFunctions.IsEmpty then prog
        else
            let main =
                List.foldBack (fun (f: Linearity.LFunDef) body ->
                    let tmp = Id.gen "osrReserveClosure"
                    Linearity.LLetMakeClosure(
                        tmp,
                        f.Name,
                        [],
                        Linearity.LDrop(tmp, body)))
                    targetFunctions
                    prog.Main
            { prog with Main = main }

let private installBaselineAwaitResumeContinuations (jit: JitCompiler) (jsir0: JIR.Program) =
    if not (baselineAwaitOsrScaffoldEnabled()) then
        Js.Compile.BaselineOsr.clearAwaitResumeDescriptors()
    elif baselineAwaitOsrSyntaxScaffoldEnabled() then
        // The syntax scaffold rewrites await sites before baseline execution.
        // Do not also compile resume descriptors from the original JSIR: that
        // reintroduces a syntax-context matrix for code that will not execute
        // via descriptor OSR in this mode, and can reject unrelated constructs
        // such as labeled control flow before baseline gets a chance to run.
        Js.Compile.BaselineOsr.clearAwaitResumeDescriptors()
    else
        Js.Compile.BaselineOsr.seedLazyAwaitResumeDescriptors (fun canonicalSiteId canonicalSiteOrdinal ->
            if System.Environment.GetEnvironmentVariable("JS_BASELINE_TRACE_OSR") = "1" then
                eprintfn
                    "[baseline-await-osr] lazy materialize site=%s ordinal=%s"
                    (canonicalSiteId |> Option.map string |> Option.defaultValue "-")
                    (canonicalSiteOrdinal |> Option.map string |> Option.defaultValue "-")
            let requestedAwaitSite =
                canonicalSiteId
                |> Option.bind (fun siteId ->
                    Js.Compile.JsIRFrameState.collectAwaitSites jsir0
                    |> Seq.tryPick (fun kv ->
                        kv.Value
                        |> List.tryFind (fun site -> site.SiteId = siteId)
                        |> Option.map id))
            let requestedFunctionName =
                requestedAwaitSite
                |> Option.map (fun site -> site.FunctionName)
            let originalNodeCount = Js.Compile.JsIR.Analysis.stmtListNodeCount jsir0.Body
            let descriptorJsir =
                match canonicalSiteId with
                | Some siteId ->
                    let descriptor = descriptorJsIrForAwaitSite siteId jsir0
                    if System.Environment.GetEnvironmentVariable("JS_BASELINE_TRACE_OSR") = "1" then
                        let descriptorNodes = Js.Compile.JsIR.Analysis.stmtListNodeCount descriptor.Body
                        eprintfn
                            "[baseline-await-osr] descriptor jsir site=%d nodes=%d/%d canonical=whole-jsir"
                            siteId
                            descriptorNodes
                            originalNodeCount
                    descriptor
                | None -> jsir0
            lastAwaitResumeDescriptorOriginalNodeCount <- originalNodeCount
            lastAwaitResumeDescriptorMaterializedNodeCount <- Js.Compile.JsIR.Analysis.stmtListNodeCount descriptorJsir.Body
            runWithLargeStack (fun () ->
            configureIndirectCallSafety jit
            LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
            LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
            LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
            LowerToLowIR.heapBaseAddr <- readCtx64 (int ContextOffsets.HeapBase)
            let allocPermString = allocInternedStringLiteral
            LowerToLowIR.allocPermanentString <- allocPermString
            Js.IR.CpsEmit.allocPermanentString <- allocPermString
            Js.IR.CpsEmit.allocPermanentNumber <- allocPermanentNumberLiteral
            LowerToLowIR.preseedIndices <- []
            LowerToLowIR.lookupFuncExprJsName <- Js.Compile.JsToHL.getFuncExprJsName
            let backend = X64Backend() :> IBackend
            let sw = System.Diagnostics.Stopwatch.StartNew()
            let stageSw = System.Diagnostics.Stopwatch.StartNew()
            let descriptorShapes = createCompileShapeRegistry ()
            let descriptorOptions =
                { Js.Compile.JsIRToHL.defaultCompileOptions with
                    AllowGlobalConstFold = true
                    PreferBuiltinNamedGet = false }
            let hlProg =
                Js.Compile.JsIRToHL.compileProgramWithOptions descriptorOptions descriptorJsir
                |> seedFrontendInlineCaches descriptorShapes
            syncShapeTable descriptorShapes
            stageSw.Stop()
            lastAwaitResumeDescriptorHlMs <- stageSw.ElapsedMilliseconds
            let stageSw = System.Diagnostics.Stopwatch.StartNew()
            let cpsProg =
                compileModuleToCpsWithFrameMetadata
                    (fun () ->
                        Js.Compile.JsIRFrameState.collectFunctionFrameMetadataScopesForCps descriptorJsir
                        |> Js.IR.FrameState.seedFunctionFrameMetadataScopes)
                    hlProg
            stageSw.Stop()
            lastAwaitResumeDescriptorCpsMs <- stageSw.ElapsedMilliseconds
            lastAwaitResumeDescriptorCpsFunctionCount <- cpsProg.Functions.Length
            let stageSw = System.Diagnostics.Stopwatch.StartNew()
            let linearProg =
                try
                    Linearity.linearizeProgram cpsProg
                    |> Linearity.rewriteAwaitResumeBoxCaptures
                with ex ->
                    match System.Environment.GetEnvironmentVariable("JS_BASELINE_AWAIT_OSR_DUMP_CPS_ON_FAIL") with
                    | null | "" -> ()
                    | path ->
                        let text =
                            [ yield sprintf "=== linearize failed: %s" ex.Message
                              for f in cpsProg.Functions do
                                  yield sprintf "fun %s(%s) =" (Js.IR.Ident.toLabel f.Name) (f.Params |> List.map Js.IR.Ident.toLabel |> String.concat ", ")
                                  yield Js.IR.CpsConvert.prettyExpr "  " f.Body
                              yield "=== Main ==="
                              yield Js.IR.CpsConvert.prettyExpr "" cpsProg.Main ]
                            |> String.concat "\n"
                        try System.IO.File.WriteAllText(path, text) with _ -> ()
                    reraise ()
            stageSw.Stop()
            lastAwaitResumeDescriptorLinearityMs <- stageSw.ElapsedMilliseconds
            match System.Environment.GetEnvironmentVariable("JS_BASELINE_AWAIT_OSR_DUMP_LINEARITY_PRETTY") with
            | null | "" -> ()
            | path ->
                try
                    let text =
                        [
                            yield "=== Functions ==="
                            for f in linearProg.Functions do
                                yield sprintf "fun %s(%s) this=%b env=%b =" (Js.IR.Ident.toLabel f.Name) (f.Params |> List.map Js.IR.Ident.toLabel |> String.concat ", ") f.HasThisParam f.HasEnvParam
                                yield Js.IR.Linearity.prettyExpr "  " f.Body
                                yield ""
                            yield "=== Main ==="
                            yield Js.IR.Linearity.prettyExpr "" linearProg.Main
                        ]
                        |> String.concat "\n"
                    System.IO.File.WriteAllText(path, text)
                with ex ->
                    eprintfn "[baseline-await-osr-dump-linearity] failed: %s" ex.Message
            dumpLinearityAwaitResumeMap "baseline-await-osr" linearProg
            let infos = Linearity.collectAwaitResumeInfos linearProg
            if infos.IsEmpty then
                []
            else
                let descriptorInfos =
                    infos
                    |> List.fold (fun (seen: Set<string>, acc) info ->
                        let key = Id.toLabel info.ContName
                        if Set.contains key seen then
                            (seen, acc)
                        else
                            (Set.add key seen, info :: acc))
                        (Set.empty, [])
                    |> snd
                    |> List.rev
                let matchesRequestedSite (info: Linearity.AwaitResumeInfo) =
                    match canonicalSiteId with
                    | Some siteId ->
                        info.CanonicalSiteId = Some siteId
                        || (
                            (match canonicalSiteOrdinal with
                             | Some ordinal -> info.CanonicalSiteOrdinal = Some ordinal
                             | None -> true)
                            && (match requestedFunctionName, info.EnclosingFunction with
                                | Some requested, Some enclosing -> Id.name enclosing = requested
                                | _ -> false))
                    | None ->
                        match canonicalSiteOrdinal with
                        | Some ordinal -> info.CanonicalSiteOrdinal = Some ordinal
                        | None -> true
                let rec originShapeEq a b =
                    match a, b with
                    | Js.IR.FrameState.FrameResult _, Js.IR.FrameState.FrameResult _ -> true
                    | Js.IR.FrameState.FrameThis, Js.IR.FrameState.FrameThis
                    | Js.IR.FrameState.FrameGlobalThis, Js.IR.FrameState.FrameGlobalThis
                    | Js.IR.FrameState.FrameEnv, Js.IR.FrameState.FrameEnv
                    | Js.IR.FrameState.FrameAsyncPromise, Js.IR.FrameState.FrameAsyncPromise
                    | Js.IR.FrameState.FrameAsyncResolve, Js.IR.FrameState.FrameAsyncResolve
                    | Js.IR.FrameState.FrameAsyncReject, Js.IR.FrameState.FrameAsyncReject -> true
                    | Js.IR.FrameState.FrameArg a, Js.IR.FrameState.FrameArg b
                    | Js.IR.FrameState.FrameCapture a, Js.IR.FrameState.FrameCapture b
                    | Js.IR.FrameState.FrameEval a, Js.IR.FrameState.FrameEval b
                    | Js.IR.FrameState.FrameControl a, Js.IR.FrameState.FrameControl b
                    | Js.IR.FrameState.FrameCatch a, Js.IR.FrameState.FrameCatch b
                    | Js.IR.FrameState.FrameEnvSlot a, Js.IR.FrameState.FrameEnvSlot b -> a = b
                    | Js.IR.FrameState.FrameLocal a, Js.IR.FrameState.FrameLocal b -> a = b
                    | Js.IR.FrameState.FrameConst a, Js.IR.FrameState.FrameConst b -> a = b
                    | Js.IR.FrameState.FrameCompletionKind a, Js.IR.FrameState.FrameCompletionKind b -> a = b
                    | Js.IR.FrameState.FrameCompletionValue a, Js.IR.FrameState.FrameCompletionValue b -> originShapeEq a b
                    | Js.IR.FrameState.FrameClosure(_, aCaptures), Js.IR.FrameState.FrameClosure(_, bCaptures) ->
                        aCaptures.Length = bCaptures.Length
                        && List.forall2 originShapeEq aCaptures bCaptures
                    | Js.IR.FrameState.FrameBox(_, aInitial), Js.IR.FrameState.FrameBox(_, bInitial) -> originShapeEq aInitial bInitial
                    | Js.IR.FrameState.FrameProperty(aBase, aName), Js.IR.FrameState.FrameProperty(bBase, bName) ->
                        aName = bName && originShapeEq aBase bBase
                    | Js.IR.FrameState.FrameUnknown _, Js.IR.FrameState.FrameUnknown _ -> true
                    | _ -> false
                let originListShapeEq (a: Js.IR.FrameState.FrameSlotOrigin list) (b: Js.IR.FrameState.FrameSlotOrigin list) =
                    a.Length = b.Length && List.forall2 originShapeEq a b
                let matchesRequestedSafepoint (site: Js.Compile.JsIRFrameState.AwaitSite) (info: Linearity.AwaitResumeInfo) =
                    let sp = site.Safepoint
                    let pendingMatches =
                        info.AwaitPendingOrigin
                        |> Option.exists (fun pending -> originShapeEq pending sp.Pending)
                    pendingMatches
                    && originListShapeEq info.AwaitEvalStack sp.EvalStack
                    && originListShapeEq info.AwaitControlStack sp.ControlStack
                let descriptorInfos =
                    let filtered = descriptorInfos |> List.filter matchesRequestedSite
                    if not filtered.IsEmpty then
                        filtered
                    elif canonicalSiteId.IsSome then
                        let safepointFiltered =
                            requestedAwaitSite
                            |> Option.map (fun site -> descriptorInfos |> List.filter (matchesRequestedSafepoint site))
                            |> Option.defaultValue []
                        if safepointFiltered.Length = 1 then
                            safepointFiltered
                        elif descriptorInfos.Length = 1 then
                            // descriptorJsIrForAwaitSite structurally prunes the source
                            // down to the requested await owner. That can renumber or
                            // drop the original await-site metadata, but a singleton
                            // descriptor is still the canonical requested resume point.
                            descriptorInfos
                        else
                            failwithf
                                "baseline await OSR missing descriptor for canonical site=%s ordinal=%s"
                                (canonicalSiteId |> Option.map string |> Option.defaultValue "-")
                                (canonicalSiteOrdinal |> Option.map string |> Option.defaultValue "-")
                    elif canonicalSiteId.IsSome || canonicalSiteOrdinal.IsSome then
                        failwithf
                            "baseline await OSR missing descriptor for canonical site=%s ordinal=%s"
                            (canonicalSiteId |> Option.map string |> Option.defaultValue "-")
                            (canonicalSiteOrdinal |> Option.map string |> Option.defaultValue "-")
                    else
                        descriptorInfos
                let awaitResumeProg =
                    let descriptorConts = descriptorInfos |> List.map (fun info -> Id.toLabel info.ContName) |> Set.ofList
                    let descriptorContBases = descriptorInfos |> List.map (fun info -> Id.name info.ContName) |> Set.ofList
                    let microtaskProg = Linearity.makeAwaitResumeMicrotaskProgram linearProg
                    let transformedConts =
                        collectAwaitResumeContinuationLabelsByBase descriptorContBases microtaskProg
                    let descendantConts = collectNestedAwaitResumeContinuationLabels transformedConts microtaskProg
                    let targetConts = Set.unionMany [ descriptorConts; transformedConts; descendantConts ]
                    microtaskProg
                    |> liftTargetAwaitResumeContinuations targetConts
                    |> filterAwaitResumeProgramForContinuations targetConts
                    |> reserveTargetContinuationFuncTableSlots targetConts
                let awaitResumeParamCounts, awaitResumeHasEnvParam =
                    let counts = System.Collections.Generic.Dictionary<string, int>()
                    let hasEnvParam = System.Collections.Generic.Dictionary<string, bool>()
                    let isEnvParam p =
                        match Js.IR.FrameState.tryGet p with
                        | Some Js.IR.FrameState.FrameEnv -> true
                        | _ -> false
                    let rec walk = function
                        | Linearity.LLetCont(name, pars, Linearity.AwaitResume, contBody, body) ->
                            let label = Id.toLabel name
                            counts.[label] <- pars.Length
                            hasEnvParam.[label] <- pars |> List.exists isEnvParam
                            walk contBody
                            walk body
                        | Linearity.LLetCont(_, _, _, contBody, body) ->
                            walk contBody
                            walk body
                        | Linearity.LLetVal(_, _, body)
                        | Linearity.LLetPrim(_, _, _, body)
                        | Linearity.LLetDup(_, _, _, body)
                        | Linearity.LDrop(_, body)
                        | Linearity.LLetLoad(_, _, _, body)
                        | Linearity.LStore(_, _, _, body)
                        | Linearity.LLetAllocBox(_, _, body)
                        | Linearity.LLetLoadBox(_, _, body)
                        | Linearity.LStoreBox(_, _, body)
                        | Linearity.LLetMakeClosure(_, _, _, body)
                        | Linearity.LLetEnvGet(_, _, _, body)
                        | Linearity.LLetJsPropGet(_, _, _, body)
                        | Linearity.LJsPropSet(_, _, _, body)
                        | Linearity.LLetJsPropGetDyn(_, _, _, body)
                        | Linearity.LJsPropSetDyn(_, _, _, body)
                        | Linearity.LLetJsArrayGet(_, _, _, body)
                        | Linearity.LJsArraySet(_, _, _, body)
                        | Linearity.LLetJsNewArray(_, _, body)
                        | Linearity.LLetJsNewObject(_, _, body)
                        | Linearity.LLetFuncAddr(_, _, body)
                        | Linearity.LLetICGet(_, _, _, _, body)
                        | Linearity.LPushCatch(_, body)
                        | Linearity.LPopCatch body
                        | Linearity.LLetAwait(_, _, _, _, body)
                        | Linearity.LCall(_, _, _, body)
                        | Linearity.LCallIndirect(_, _, _, body)
                        | Linearity.LJsCall(_, _, _, body)
                        | Linearity.LJsCallIndirect(_, _, _, body)
                        | Linearity.LJsClosureCall(_, _, _, body)
                        | Linearity.LInternalClosureCall(_, _, _, body)
                        | Linearity.LFSharpClosureCall(_, _, _, body) ->
                            walk body
                        | Linearity.LIfJsBool(_, thn, els)
                        | Linearity.LIfRawBool(_, thn, els) ->
                            walk thn
                            walk els
                        | Linearity.LTry(body, catches, catchAll) ->
                            walk body
                            for (_, _, handler) in catches do
                                walk handler
                            catchAll |> Option.iter walk
                        | Linearity.LAppCont _
                        | Linearity.LThrow _
                        | Linearity.LRethrow _
                        | Linearity.LHalt _ ->
                            ()
                    for f in awaitResumeProg.Functions do
                        walk f.Body
                    walk awaitResumeProg.Main
                    counts |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq,
                    hasEnvParam |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq
                let priorCaptureOrigins (info: Linearity.AwaitResumeInfo) =
                    (info.ClosureCaptureValues, info.ClosureCaptureOrigins)
                    ||> List.zip
                    |> List.choose (fun (value, origin) ->
                        match value with
                        | Linearity.LVar id -> Some(Id.toLabel id, origin)
                        | Linearity.LConst _ -> None)
                    |> Map.ofList
                let awaitResumeCaptureOrigins =
                    descriptorInfos
                    |> List.choose (fun info ->
                        Linearity.describeContinuationCapturesWithOrigins info.ContName (priorCaptureOrigins info) awaitResumeProg
                        |> Option.map (fun captures ->
                            Id.toLabel info.ContName,
                            (captures.Descriptors |> List.map (fun descriptor -> descriptor.Origin))))
                    |> Map.ofList
                match System.Environment.GetEnvironmentVariable("JS_BASELINE_AWAIT_OSR_DUMP_LINEARITY_PRETTY") with
                | null | "" -> ()
                | path ->
                    try
                        let text =
                            [
                                yield "=== Functions ==="
                                for f in awaitResumeProg.Functions do
                                    yield sprintf "fun %s(%s) this=%b env=%b =" (Js.IR.Ident.toLabel f.Name) (f.Params |> List.map Js.IR.Ident.toLabel |> String.concat ", ") f.HasThisParam f.HasEnvParam
                                    yield Js.IR.Linearity.prettyExpr "  " f.Body
                                    yield ""
                                yield "=== Main ==="
                                yield Js.IR.Linearity.prettyExpr "" awaitResumeProg.Main
                            ]
                            |> String.concat "\n"
                        System.IO.File.WriteAllText(path + ".microtask", text)
                    with ex ->
                        eprintfn "[baseline-await-osr-dump-microtask-linearity] failed: %s" ex.Message
                let stageSw = System.Diagnostics.Stopwatch.StartNew()
                let savedCaptureParamCounts = Js.IR.CoreToCFG.captureParamCounts
                let lowProg =
                    try
                        Js.IR.CoreToCFG.captureParamCounts <- System.Collections.Generic.Dictionary<string, int>()
                        LowerToLowIR.lowerProgram awaitResumeProg true false
                    finally
                        Js.IR.CoreToCFG.captureParamCounts <- savedCaptureParamCounts
                stageSw.Stop()
                lastAwaitResumeDescriptorLowerMs <- stageSw.ElapsedMilliseconds
                lastAwaitResumeDescriptorLoweredFunctionCount <- lowProg.Functions.Length
                let stageSw = System.Diagnostics.Stopwatch.StartNew()
                let (code, addrPatches, labelOffsets) = compileProgramToBytesWithLabels backend (getBuiltinRegistry()) lowProg true
                let codeBase = writeCodeWithAddrPatches jit code addrPatches
                stageSw.Stop()
                lastAwaitResumeDescriptorCodegenMs <- stageSw.ElapsedMilliseconds
                lastAwaitResumeDescriptorCodeSize <- code.Length
                registerCodeBlock (int64 codeBase) code.Length labelOffsets
                let ftIndices = LowerToLowIR.getLinearityFuncTableIndices()
                if System.Environment.GetEnvironmentVariable("JS_BASELINE_TRACE_OSR") = "1" then
                    let lowFuncsByName =
                        lowProg.Functions
                        |> List.map (fun f -> f.Name, f)
                        |> Map.ofList
                    for info in descriptorInfos do
                        let contName = Id.toLabel info.ContName
                        match Map.tryFind contName lowFuncsByName with
                        | Some f ->
                            eprintfn
                                "[baseline-await-osr-lowfun] cont=%s params=%d this=%b env=%b"
                                contName
                                f.Params
                                f.ThisParam
                                f.EnvParam
                        | None ->
                            eprintfn "[baseline-await-osr-lowfun] cont=%s missing" contName
                for KeyValue(funcName, ftIdx) in ftIndices do
                    match Map.tryFind funcName labelOffsets with
                    | Some byteOffset -> Js.Runtime.FuncTable.patch ftIdx (int64 codeBase + int64 byteOffset)
                    | None -> ()
                let descriptors : Js.Compile.BaselineOsr.AwaitResumeDescriptor list =
                    descriptorInfos
                    |> List.choose (fun info ->
                        let contName = Id.toLabel info.ContName
                        let enclosingFunction = info.EnclosingFunction |> Option.map Id.name
                        let enclosingEnvCaptureCount =
                            info.EnclosingFunction
                            |> Option.bind (fun fn -> Linearity.tryFindFunctionClosureCaptureValues fn linearProg)
                            |> Option.map List.length
                        let enclosingEnvCaptureOrigins =
                            info.EnclosingFunction
                            |> Option.bind (fun fn -> Linearity.tryFindFunctionClosureCaptureValues fn linearProg)
                            |> Option.map (fun captures ->
                                Linearity.describeCaptureValuesWithOrigins captures Map.empty
                                |> fun captureInfo ->
                                    captureInfo.Descriptors |> List.map (fun descriptor -> descriptor.Origin))
                        match Map.tryFind contName ftIndices with
                        | Some ftIdx ->
                            let transformedParamCount =
                                awaitResumeParamCounts
                                |> Map.tryFind contName
                                |> Option.defaultValue info.ContParams.Length
                            let transformedHasEnvParam =
                                (awaitResumeHasEnvParam
                                 |> Map.tryFind contName
                                 |> Option.defaultValue info.HasEnvParam)
                                || transformedParamCount > 2
                            let transformedCaptureOrigins =
                                awaitResumeCaptureOrigins
                                |> Map.tryFind contName
                                |> Option.defaultValue info.ClosureCaptureOrigins
                            let continuationUserParamCount =
                                transformedParamCount - (if transformedHasEnvParam then 1 else 0)
                            if System.Environment.GetEnvironmentVariable("JS_BASELINE_TRACE_OSR") = "1" then
                                let fmtOrigins origins =
                                    origins
                                    |> List.map (sprintf "%A")
                                    |> String.concat ","
                                eprintfn
                                    "[baseline-await-osr-desc] cont=%s fn=%s site=%s ordinal=%s env=%b userParams=%d raw=[%s] normalized=[%s]"
                                    contName
                                    (enclosingFunction |> Option.defaultValue "-")
                                    ((canonicalSiteId |> Option.orElse info.CanonicalSiteId) |> Option.map string |> Option.defaultValue "-")
                                    ((canonicalSiteOrdinal |> Option.orElse info.CanonicalSiteOrdinal) |> Option.map string |> Option.defaultValue "-")
                                    transformedHasEnvParam
                                    (max 0 continuationUserParamCount)
                                    (fmtOrigins info.ClosureCaptureOrigins)
                                    (fmtOrigins transformedCaptureOrigins)
                            Some {
                                EnclosingFunction = enclosingFunction
                                CanonicalSiteId = canonicalSiteId |> Option.orElse info.CanonicalSiteId
                                CanonicalSiteOrdinal = canonicalSiteOrdinal |> Option.orElse info.CanonicalSiteOrdinal
                                ContinuationName = contName
                                ContinuationFuncTableIndex = ftIdx
                                AwaitPendingOrigin = info.AwaitPendingOrigin
                                EnclosingEnvCaptureCount = enclosingEnvCaptureCount
                                EnclosingEnvCaptureOrigins = enclosingEnvCaptureOrigins
                                EnclosingEnvResumeSlots = if List.isEmpty info.ResumeEnvSlots then None else Some info.ResumeEnvSlots
                                CaptureOrigins = transformedCaptureOrigins
                                HasEnvParam = transformedHasEnvParam
                                ContinuationUserParamCount = max 0 continuationUserParamCount
                            }
                        | None -> None)
                lastAwaitResumeDescriptorTotalMs <- sw.ElapsedMilliseconds
                if System.Environment.GetEnvironmentVariable("JS_BASELINE_TRACE_OSR") = "1" then
                    eprintfn
                        "[baseline-await-osr] installed descriptors=%d infos=%d funcs=%d code=%d elapsed=%dms hl=%dms cps=%dms linearity=%dms lower=%dms codegen=%dms"
                        descriptors.Length
                        infos.Length
                        lowProg.Functions.Length
                        code.Length
                        sw.ElapsedMilliseconds
                        lastAwaitResumeDescriptorHlMs
                        lastAwaitResumeDescriptorCpsMs
                        lastAwaitResumeDescriptorLinearityMs
                        lastAwaitResumeDescriptorLowerMs
                        lastAwaitResumeDescriptorCodegenMs
                    if descriptorInfos.Length <> infos.Length then
                        eprintfn
                            "[baseline-await-osr] descriptor-dedup infos=%d uniqueContinuations=%d"
                            infos.Length
                            descriptorInfos.Length
                descriptors
            )
        )

let private programContainsCpsOnlyFeatures (program: Js.Lang.Ast.Program) =
    let rec exprHasCpsOnlyFeature (expr: Js.Lang.Ast.Expr) =
        match expr with
        | Js.Lang.Ast.EYield _
        | Js.Lang.Ast.EYieldStar _
        | Js.Lang.Ast.EGeneratorFunction _ -> true
        | Js.Lang.Ast.EAsyncFunction(_, _, body) ->
            List.exists stmtHasCpsOnlyFeature body
        | Js.Lang.Ast.EBinary(_, a, b)
        | Js.Lang.Ast.EAssign(a, b)
        | Js.Lang.Ast.ECompoundAssign(_, a, b)
        | Js.Lang.Ast.EIndex(a, b) ->
            exprHasCpsOnlyFeature a || exprHasCpsOnlyFeature b
        | Js.Lang.Ast.EUnary(_, e)
        | Js.Lang.Ast.ESpread e -> exprHasCpsOnlyFeature e
        | Js.Lang.Ast.EProperty(obj, _) -> exprHasCpsOnlyFeature obj
        | Js.Lang.Ast.ECall(fn, args)
        | Js.Lang.Ast.ENew(fn, args) ->
            exprHasCpsOnlyFeature fn || List.exists exprHasCpsOnlyFeature args
        | Js.Lang.Ast.EObject props ->
            props
            |> List.exists (fun (k, v) ->
                let keyHasCpsOnlyFeature =
                    match k with
                    | Js.Lang.Ast.PropExpr e -> exprHasCpsOnlyFeature e
                    | _ -> false
                keyHasCpsOnlyFeature || exprHasCpsOnlyFeature v)
        | Js.Lang.Ast.EArray items
        | Js.Lang.Ast.EComma items ->
            List.exists exprHasCpsOnlyFeature items
        | Js.Lang.Ast.ETernary(c, t, f) ->
            exprHasCpsOnlyFeature c || exprHasCpsOnlyFeature t || exprHasCpsOnlyFeature f
        | Js.Lang.Ast.EFunction(_, _, body)
        | Js.Lang.Ast.EArrowFunction(_, body) ->
            List.exists stmtHasCpsOnlyFeature body
        | Js.Lang.Ast.ETemplateLiteral(_, exprs)
        | Js.Lang.Ast.EBuiltinCall(_, exprs) ->
            List.exists exprHasCpsOnlyFeature exprs
        | _ -> false
    and stmtHasCpsOnlyFeature (stmt: Js.Lang.Ast.Stmt) =
        match stmt with
        | Js.Lang.Ast.SGeneratorFunction _ -> true
        | Js.Lang.Ast.SAsyncFunction(_, _, body) ->
            List.exists stmtHasCpsOnlyFeature body
        | Js.Lang.Ast.SExpr e -> exprHasCpsOnlyFeature e
        | Js.Lang.Ast.SVar(_, init)
        | Js.Lang.Ast.SLet(_, init) ->
            init |> Option.exists exprHasCpsOnlyFeature
        | Js.Lang.Ast.SConst(_, e)
        | Js.Lang.Ast.SThrow e
        | Js.Lang.Ast.SExportDefault e -> exprHasCpsOnlyFeature e
        | Js.Lang.Ast.SBlock stmts
        | Js.Lang.Ast.SSeq stmts -> List.exists stmtHasCpsOnlyFeature stmts
        | Js.Lang.Ast.SIf(cond, thn, els) ->
            exprHasCpsOnlyFeature cond
            || stmtHasCpsOnlyFeature thn
            || (els |> Option.exists stmtHasCpsOnlyFeature)
        | Js.Lang.Ast.SWhile(cond, body)
        | Js.Lang.Ast.SDoWhile(body, cond) ->
            exprHasCpsOnlyFeature cond || stmtHasCpsOnlyFeature body
        | Js.Lang.Ast.SFor(init, cond, incr, body) ->
            (init |> Option.exists stmtHasCpsOnlyFeature)
            || (cond |> Option.exists exprHasCpsOnlyFeature)
            || (incr |> Option.exists exprHasCpsOnlyFeature)
            || stmtHasCpsOnlyFeature body
        | Js.Lang.Ast.SForIn(_, obj, body)
        | Js.Lang.Ast.SForOf(_, obj, body) ->
            exprHasCpsOnlyFeature obj || stmtHasCpsOnlyFeature body
        | Js.Lang.Ast.SFunction(_, _, body) ->
            List.exists stmtHasCpsOnlyFeature body
        | Js.Lang.Ast.STry(body, _, handler, cleanup) ->
            List.exists stmtHasCpsOnlyFeature body
            || List.exists stmtHasCpsOnlyFeature handler
            || (cleanup |> Option.exists (List.exists stmtHasCpsOnlyFeature))
        | Js.Lang.Ast.SSwitch(e, cases) ->
            exprHasCpsOnlyFeature e
            || (cases |> List.exists (fun c ->
                (c.Test |> Option.exists exprHasCpsOnlyFeature)
                || List.exists stmtHasCpsOnlyFeature c.Body))
        | Js.Lang.Ast.SWith(e, body) ->
            exprHasCpsOnlyFeature e || List.exists stmtHasCpsOnlyFeature body
        | Js.Lang.Ast.SExport clause ->
            match clause with
            | Js.Lang.Ast.ExportDecl stmt -> stmtHasCpsOnlyFeature stmt
            | _ -> false
        | _ -> false
    List.exists stmtHasCpsOnlyFeature program

let private programContainsAwaitOrAsync (program: Js.Lang.Ast.Program) =
    let rec exprHasAwaitOrAsync (expr: Js.Lang.Ast.Expr) =
        match expr with
        | Js.Lang.Ast.EAwait _
        | Js.Lang.Ast.EAsyncFunction _ -> true
        | Js.Lang.Ast.EBinary(_, a, b)
        | Js.Lang.Ast.EAssign(a, b)
        | Js.Lang.Ast.ECompoundAssign(_, a, b)
        | Js.Lang.Ast.EIndex(a, b) ->
            exprHasAwaitOrAsync a || exprHasAwaitOrAsync b
        | Js.Lang.Ast.EUnary(_, e)
        | Js.Lang.Ast.ESpread e
        | Js.Lang.Ast.EProperty(e, _) ->
            exprHasAwaitOrAsync e
        | Js.Lang.Ast.ECall(fn, args)
        | Js.Lang.Ast.ENew(fn, args) ->
            exprHasAwaitOrAsync fn || List.exists exprHasAwaitOrAsync args
        | Js.Lang.Ast.EObject props ->
            props |> List.exists (fun (key, value) ->
                let keyHasAwait =
                    match key with
                    | Js.Lang.Ast.PropExpr e -> exprHasAwaitOrAsync e
                    | _ -> false
                keyHasAwait || exprHasAwaitOrAsync value)
        | Js.Lang.Ast.EArray items
        | Js.Lang.Ast.EComma items ->
            List.exists exprHasAwaitOrAsync items
        | Js.Lang.Ast.ETernary(c, t, f) ->
            exprHasAwaitOrAsync c || exprHasAwaitOrAsync t || exprHasAwaitOrAsync f
        | Js.Lang.Ast.EFunction(_, _, body)
        | Js.Lang.Ast.EGeneratorFunction(_, _, body)
        | Js.Lang.Ast.EArrowFunction(_, body) ->
            List.exists stmtHasAwaitOrAsync body
        | Js.Lang.Ast.ETemplateLiteral(_, exprs)
        | Js.Lang.Ast.EBuiltinCall(_, exprs) ->
            List.exists exprHasAwaitOrAsync exprs
        | _ -> false
    and stmtHasAwaitOrAsync (stmt: Js.Lang.Ast.Stmt) =
        match stmt with
        | Js.Lang.Ast.SAsyncFunction _ -> true
        | Js.Lang.Ast.SExpr e -> exprHasAwaitOrAsync e
        | Js.Lang.Ast.SVar(_, init)
        | Js.Lang.Ast.SLet(_, init) ->
            init |> Option.exists exprHasAwaitOrAsync
        | Js.Lang.Ast.SConst(_, e)
        | Js.Lang.Ast.SThrow e
        | Js.Lang.Ast.SExportDefault e -> exprHasAwaitOrAsync e
        | Js.Lang.Ast.SBlock stmts
        | Js.Lang.Ast.SSeq stmts -> List.exists stmtHasAwaitOrAsync stmts
        | Js.Lang.Ast.SIf(cond, thn, els) ->
            exprHasAwaitOrAsync cond
            || stmtHasAwaitOrAsync thn
            || (els |> Option.exists stmtHasAwaitOrAsync)
        | Js.Lang.Ast.SWhile(cond, body)
        | Js.Lang.Ast.SDoWhile(body, cond) ->
            exprHasAwaitOrAsync cond || stmtHasAwaitOrAsync body
        | Js.Lang.Ast.SFor(init, cond, incr, body) ->
            (init |> Option.exists stmtHasAwaitOrAsync)
            || (cond |> Option.exists exprHasAwaitOrAsync)
            || (incr |> Option.exists exprHasAwaitOrAsync)
            || stmtHasAwaitOrAsync body
        | Js.Lang.Ast.SForIn(_, obj, body)
        | Js.Lang.Ast.SForOf(_, obj, body) ->
            exprHasAwaitOrAsync obj || stmtHasAwaitOrAsync body
        | Js.Lang.Ast.SFunction(_, _, body)
        | Js.Lang.Ast.SGeneratorFunction(_, _, body) ->
            List.exists stmtHasAwaitOrAsync body
        | Js.Lang.Ast.STry(body, _, handler, cleanup) ->
            List.exists stmtHasAwaitOrAsync body
            || List.exists stmtHasAwaitOrAsync handler
            || (cleanup |> Option.exists (List.exists stmtHasAwaitOrAsync))
        | Js.Lang.Ast.SSwitch(e, cases) ->
            exprHasAwaitOrAsync e
            || (cases |> List.exists (fun c ->
                (c.Test |> Option.exists exprHasAwaitOrAsync)
                || List.exists stmtHasAwaitOrAsync c.Body))
        | Js.Lang.Ast.SWith(e, body) ->
            exprHasAwaitOrAsync e || List.exists stmtHasAwaitOrAsync body
        | Js.Lang.Ast.SExport clause ->
            match clause with
            | Js.Lang.Ast.ExportDecl stmt -> stmtHasAwaitOrAsync stmt
            | _ -> false
        | _ -> false
    List.exists stmtHasAwaitOrAsync program

let private lowerBaselineAsyncAwaitSuspensions (program: JIR.Program) : JIR.Program =
    let freshCounter = ref 0
    let fresh prefix =
        let n = !freshCounter
        freshCounter := n + 1
        sprintf "$b4$async$%s%d" prefix n

    let named name = JIR.PropertyKey.Named name
    let var name = JIR.EVar name
    let undef = JIR.ELiteral JIR.Literal.LUndefined
    let exprStmt e = JIR.SExpr e
    let returnExpr e = JIR.SReturn(Some e)
    let varDecl name value =
        JIR.SVarDecl [{ Name = name; Kind = JIR.BindingKind.Var; Value = Some value; FrameOrigin = None }]
    let callMethod baseExpr methodName args =
        JIR.ECall(
            JIR.ERead(baseExpr, named methodName, false),
            Some baseExpr,
            args,
            JIR.CallKind.Method,
            false)
    let promiseResolve value =
        callMethod (var "Promise") "resolve" [value]
    let promiseWithResolvers () =
        callMethod (var "Promise") "withResolvers" []
    let capProp cap name =
        JIR.ERead(var cap, named name, false)
    let capPromise cap = capProp cap "promise"
    let callCap cap name args =
        callMethod (var cap) name args
    let resolveStmt cap value =
        exprStmt (callCap cap "resolve" [value])
    let rejectStmt cap value =
        exprStmt (callCap cap "reject" [value])
    let returnCap cap =
        returnExpr (capPromise cap)

    let rec exprHasAwait = function
        | JIR.EAwait _ -> true
        | JIR.EObject props ->
            props |> List.exists (fun (key, value) -> keyHasAwait key || exprHasAwait value)
        | JIR.EArray values
        | JIR.ESequence values -> values |> List.exists exprHasAwait
        | JIR.EFunction _ -> false
        | JIR.ERead(baseExpr, JIR.PropertyKey.Computed key, _)
        | JIR.EWrite(baseExpr, JIR.PropertyKey.Computed key, _, _)
        | JIR.EDelete(baseExpr, JIR.PropertyKey.Computed key) ->
            exprHasAwait baseExpr || exprHasAwait key
        | JIR.ERead(baseExpr, _, _)
        | JIR.EDelete(baseExpr, _) ->
            exprHasAwait baseExpr
        | JIR.EWrite(baseExpr, _, value, _) ->
            exprHasAwait baseExpr || exprHasAwait value
        | JIR.ECall(target, thisArg, args, _, _) ->
            exprHasAwait target
            || (thisArg |> Option.exists exprHasAwait)
            || (args |> List.exists exprHasAwait)
        | JIR.EBuiltinCall(_, args) -> args |> List.exists exprHasAwait
        | JIR.EUnary(_, inner)
        | JIR.ETypeOf inner ->
            exprHasAwait inner
        | JIR.EBinary(_, left, right)
        | JIR.EAssign(left, right)
        | JIR.EInstanceOf(left, right)
        | JIR.EIn(left, right) ->
            exprHasAwait left || exprHasAwait right
        | JIR.EConditional(cond, thn, els) ->
            exprHasAwait cond || exprHasAwait thn || exprHasAwait els
        | JIR.EYield value -> value |> Option.exists exprHasAwait
        | JIR.EYieldStar value -> exprHasAwait value
        | JIR.ELiteral _
        | JIR.EVar _
        | JIR.EThis
        | JIR.EGlobalThis -> false
    and keyHasAwait = function
        | JIR.PropertyKey.Computed e -> exprHasAwait e
        | _ -> false

    let rec stmtHasAwait = function
        | JIR.SExpr e
        | JIR.SReturn(Some e)
        | JIR.SThrow e
        | JIR.SExportDefault e -> exprHasAwait e
        | JIR.SVarDecl decls -> decls |> List.exists (fun d -> d.Value |> Option.exists exprHasAwait)
        | JIR.SFunctionDecl _ -> false
        | JIR.SBlock body
        | JIR.SLabel(_, body)
        | JIR.SWith(_, body) -> body |> List.exists stmtHasAwait
        | JIR.SIf(cond, thn, els) ->
            exprHasAwait cond
            || (thn |> List.exists stmtHasAwait)
            || (els |> Option.exists (List.exists stmtHasAwait))
        | JIR.STry(body, catchClause, finalizer) ->
            (body |> List.exists stmtHasAwait)
            || (catchClause |> Option.exists (fun c -> c.Body |> List.exists stmtHasAwait))
            || (finalizer |> Option.exists (List.exists stmtHasAwait))
        | JIR.SSwitch(expr, cases) ->
            exprHasAwait expr
            || (cases |> List.exists (fun c ->
                (c.Test |> Option.exists exprHasAwait) || (c.Body |> List.exists stmtHasAwait)))
        | JIR.SLoop(_, init, cond, step, body) ->
            (init |> Option.exists stmtHasAwait)
            || (cond |> Option.exists exprHasAwait)
            || (step |> Option.exists exprHasAwait)
            || (body |> List.exists stmtHasAwait)
        | JIR.SReturn None
        | JIR.SBreak _
        | JIR.SContinue _
        | JIR.SExportNamed _ -> false

    let rec mapExpr expr =
        match expr with
        | JIR.EObject props ->
            JIR.EObject(props |> List.map (fun (key, value) -> mapKey key, mapExpr value))
        | JIR.EArray values -> JIR.EArray(values |> List.map mapExpr)
        | JIR.EFunction fn -> JIR.EFunction(mapFunc fn)
        | JIR.ERead(baseExpr, key, optional) -> JIR.ERead(mapExpr baseExpr, mapKey key, optional)
        | JIR.EWrite(baseExpr, key, value, strict) -> JIR.EWrite(mapExpr baseExpr, mapKey key, mapExpr value, strict)
        | JIR.EDelete(baseExpr, key) -> JIR.EDelete(mapExpr baseExpr, mapKey key)
        | JIR.ECall(target, thisArg, args, kind, optional) ->
            JIR.ECall(mapExpr target, thisArg |> Option.map mapExpr, args |> List.map mapExpr, kind, optional)
        | JIR.EBuiltinCall(name, args) -> JIR.EBuiltinCall(name, args |> List.map mapExpr)
        | JIR.EAwait inner -> JIR.EAwait(mapExpr inner)
        | JIR.EYield value -> JIR.EYield(value |> Option.map mapExpr)
        | JIR.EYieldStar value -> JIR.EYieldStar(mapExpr value)
        | JIR.EUnary(op, inner) -> JIR.EUnary(op, mapExpr inner)
        | JIR.EBinary(op, left, right) -> JIR.EBinary(op, mapExpr left, mapExpr right)
        | JIR.EConditional(cond, thn, els) -> JIR.EConditional(mapExpr cond, mapExpr thn, mapExpr els)
        | JIR.EAssign(left, right) -> JIR.EAssign(mapExpr left, mapExpr right)
        | JIR.ESequence values -> JIR.ESequence(values |> List.map mapExpr)
        | JIR.ETypeOf inner -> JIR.ETypeOf(mapExpr inner)
        | JIR.EInstanceOf(left, right) -> JIR.EInstanceOf(mapExpr left, mapExpr right)
        | JIR.EIn(left, right) -> JIR.EIn(mapExpr left, mapExpr right)
        | JIR.ELiteral _
        | JIR.EVar _
        | JIR.EThis
        | JIR.EGlobalThis -> expr
    and mapKey = function
        | JIR.PropertyKey.Computed e -> JIR.PropertyKey.Computed(mapExpr e)
        | key -> key
    and mapStmt stmt =
        match stmt with
        | JIR.SExpr e -> JIR.SExpr(mapExpr e)
        | JIR.SBlock body -> JIR.SBlock(body |> List.map mapStmt)
        | JIR.SVarDecl decls ->
            JIR.SVarDecl(decls |> List.map (fun d -> { d with Value = d.Value |> Option.map mapExpr }))
        | JIR.SFunctionDecl(name, fn) -> JIR.SFunctionDecl(name, mapFunc fn)
        | JIR.SReturn value -> JIR.SReturn(value |> Option.map mapExpr)
        | JIR.SThrow e -> JIR.SThrow(mapExpr e)
        | JIR.SIf(cond, thn, els) ->
            JIR.SIf(mapExpr cond, thn |> List.map mapStmt, els |> Option.map (List.map mapStmt))
        | JIR.SLabel(name, body) -> JIR.SLabel(name, body |> List.map mapStmt)
        | JIR.STry(body, catchClause, finalizer) ->
            JIR.STry(
                body |> List.map mapStmt,
                catchClause |> Option.map (fun c -> { c with Body = c.Body |> List.map mapStmt }),
                finalizer |> Option.map (List.map mapStmt))
        | JIR.SSwitch(expr, cases) ->
            JIR.SSwitch(mapExpr expr, cases |> List.map (fun c -> { c with Test = c.Test |> Option.map mapExpr; Body = c.Body |> List.map mapStmt }))
        | JIR.SLoop(kind, init, cond, step, body) ->
            JIR.SLoop(kind, init |> Option.map mapStmt, cond |> Option.map mapExpr, step |> Option.map mapExpr, body |> List.map mapStmt)
        | JIR.SWith(expr, body) -> JIR.SWith(mapExpr expr, body |> List.map mapStmt)
        | JIR.SExportDefault e -> JIR.SExportDefault(mapExpr e)
        | JIR.SBreak _
        | JIR.SContinue _
        | JIR.SExportNamed _
        | JIR.SReturn None -> stmt

    and lowerReturn cap value =
        [ resolveStmt cap (value |> Option.map mapExpr |> Option.defaultValue undef)
          returnCap cap ]

    and rejectCatch cap : JIR.CatchClause =
        let err = fresh "err"
        { JIR.Binding = Some err
          Body = [ rejectStmt cap (var err); returnCap cap ] }

    and wrapTryReject cap (body: JIR.Stmt list) : JIR.Stmt list =
        [ JIR.STry(body, Some(rejectCatch cap), None) ]

    and continuationFunction cap valueName body =
        let fn: JIR.FuncDef = {
            Name = None
            SelfBinding = None
            Kind = JIR.FuncKind.Ordinary
            Parameters = [valueName]
            RestParameter = None
            Body = wrapTryReject cap body
            IsStrict = program.IsStrict
        }
        JIR.EFunction fn

    and rejectionFunction cap throwFlow =
        let reason = fresh "reject"
        let fn: JIR.FuncDef = {
            Name = None
            SelfBinding = None
            Kind = JIR.FuncKind.Ordinary
            Parameters = [reason]
            RestParameter = None
            Body = wrapTryReject cap (throwFlow (var reason))
            IsStrict = program.IsStrict
        }
        JIR.EFunction fn

    and scheduleAwaitExpr cap returnFlow throwFlow awaitedExpr k =
        let awaitedName = fresh "awaited"
        let valueName = fresh "value"
        let contBody = k (var valueName)
        [ varDecl awaitedName (promiseResolve awaitedExpr)
          exprStmt (callMethod (var awaitedName) "then" [continuationFunction cap valueName contBody; rejectionFunction cap throwFlow])
          returnCap cap ]

    and lowerExprOperand cap returnFlow throwFlow expr k =
        lowerExprCps cap returnFlow throwFlow expr (fun value ->
            let temp = fresh "expr"
            [ varDecl temp value ] @ k (var temp))

    and lowerExprList cap returnFlow throwFlow exprs k =
        let rec loop prefix values remaining =
            match remaining with
            | [] -> prefix @ k (List.rev values)
            | expr :: rest ->
                lowerExprOperand cap returnFlow throwFlow expr (fun value ->
                    loop prefix (value :: values) rest)
        loop [] [] exprs

    and lowerObjectProps cap returnFlow throwFlow props k =
        let rec loop prefix acc remaining =
            match remaining with
            | [] -> prefix @ k (List.rev acc)
            | (key, value) :: rest ->
                let lowerKey key cont =
                    match key with
                    | JIR.PropertyKey.Computed keyExpr ->
                        lowerExprOperand cap returnFlow throwFlow keyExpr (fun keyValue ->
                            cont (JIR.PropertyKey.Computed keyValue))
                    | _ -> cont key
                lowerKey key (fun loweredKey ->
                    lowerExprOperand cap returnFlow throwFlow value (fun loweredValue ->
                        loop prefix ((loweredKey, loweredValue) :: acc) rest))
        loop [] [] props

    and lowerExprCps cap returnFlow throwFlow expr (k: JIR.Expr -> JIR.Stmt list) : JIR.Stmt list =
        if not (exprHasAwait expr) then
            k (mapExpr expr)
        else
            match expr with
            | JIR.EAwait awaited ->
                lowerExprCps cap returnFlow throwFlow awaited (fun awaitedValue ->
                    scheduleAwaitExpr cap returnFlow throwFlow awaitedValue k)
            | JIR.EBinary(op, left, right) ->
                lowerExprOperand cap returnFlow throwFlow left (fun leftValue ->
                    lowerExprOperand cap returnFlow throwFlow right (fun rightValue ->
                        k (JIR.EBinary(op, leftValue, rightValue))))
            | JIR.EInstanceOf(left, right) ->
                lowerExprOperand cap returnFlow throwFlow left (fun leftValue ->
                    lowerExprOperand cap returnFlow throwFlow right (fun rightValue ->
                        k (JIR.EInstanceOf(leftValue, rightValue))))
            | JIR.EIn(left, right) ->
                lowerExprOperand cap returnFlow throwFlow left (fun leftValue ->
                    lowerExprOperand cap returnFlow throwFlow right (fun rightValue ->
                        k (JIR.EIn(leftValue, rightValue))))
            | JIR.EUnary(op, inner) ->
                lowerExprOperand cap returnFlow throwFlow inner (fun value ->
                    k (JIR.EUnary(op, value)))
            | JIR.ETypeOf inner ->
                lowerExprOperand cap returnFlow throwFlow inner (fun value ->
                    k (JIR.ETypeOf value))
            | JIR.EConditional(cond, thn, els) ->
                lowerExprOperand cap returnFlow throwFlow cond (fun condValue ->
                    [ JIR.SIf(
                        condValue,
                        lowerExprCps cap returnFlow throwFlow thn k,
                        Some(lowerExprCps cap returnFlow throwFlow els k)) ])
            | JIR.ESequence values ->
                let rec loop values =
                    match values with
                    | [] -> k undef
                    | [last] -> lowerExprCps cap returnFlow throwFlow last k
                    | head :: tail ->
                        lowerExprCps cap returnFlow throwFlow head (fun loweredHead ->
                            [ JIR.SExpr loweredHead ] @ loop tail)
                loop values
            | JIR.EArray values ->
                lowerExprList cap returnFlow throwFlow values (fun lowered ->
                    k (JIR.EArray lowered))
            | JIR.EObject props ->
                lowerObjectProps cap returnFlow throwFlow props (fun lowered ->
                    k (JIR.EObject lowered))
            | JIR.ERead(baseExpr, JIR.PropertyKey.Computed keyExpr, optional) ->
                lowerExprOperand cap returnFlow throwFlow baseExpr (fun baseValue ->
                    lowerExprOperand cap returnFlow throwFlow keyExpr (fun keyValue ->
                        k (JIR.ERead(baseValue, JIR.PropertyKey.Computed keyValue, optional))))
            | JIR.ERead(baseExpr, key, optional) ->
                lowerExprOperand cap returnFlow throwFlow baseExpr (fun baseValue ->
                    k (JIR.ERead(baseValue, key, optional)))
            | JIR.EWrite(baseExpr, JIR.PropertyKey.Computed keyExpr, valueExpr, strict) ->
                lowerExprOperand cap returnFlow throwFlow baseExpr (fun baseValue ->
                    lowerExprOperand cap returnFlow throwFlow keyExpr (fun keyValue ->
                        lowerExprOperand cap returnFlow throwFlow valueExpr (fun value ->
                            k (JIR.EWrite(baseValue, JIR.PropertyKey.Computed keyValue, value, strict)))))
            | JIR.EWrite(baseExpr, key, valueExpr, strict) ->
                lowerExprOperand cap returnFlow throwFlow baseExpr (fun baseValue ->
                    lowerExprOperand cap returnFlow throwFlow valueExpr (fun value ->
                        k (JIR.EWrite(baseValue, key, value, strict))))
            | JIR.EDelete(baseExpr, JIR.PropertyKey.Computed keyExpr) ->
                lowerExprOperand cap returnFlow throwFlow baseExpr (fun baseValue ->
                    lowerExprOperand cap returnFlow throwFlow keyExpr (fun keyValue ->
                        k (JIR.EDelete(baseValue, JIR.PropertyKey.Computed keyValue))))
            | JIR.EDelete(baseExpr, key) ->
                lowerExprOperand cap returnFlow throwFlow baseExpr (fun baseValue ->
                    k (JIR.EDelete(baseValue, key)))
            | JIR.EAssign(JIR.EVar name, valueExpr) ->
                lowerExprCps cap returnFlow throwFlow valueExpr (fun value ->
                    k (JIR.EAssign(JIR.EVar name, value)))
            | JIR.EAssign(target, valueExpr) ->
                lowerExprOperand cap returnFlow throwFlow valueExpr (fun value ->
                    k (JIR.EAssign(mapExpr target, value)))
            | JIR.ECall(JIR.ERead(baseExpr, JIR.PropertyKey.Computed keyExpr, false), Some _, args, JIR.CallKind.Method, optional) ->
                lowerExprOperand cap returnFlow throwFlow baseExpr (fun baseValue ->
                    lowerExprOperand cap returnFlow throwFlow keyExpr (fun keyValue ->
                        lowerExprList cap returnFlow throwFlow args (fun argValues ->
                            k (JIR.ECall(
                                JIR.ERead(baseValue, JIR.PropertyKey.Computed keyValue, false),
                                Some baseValue,
                                argValues,
                                JIR.CallKind.Method,
                                optional)))))
            | JIR.ECall(JIR.ERead(baseExpr, key, false), Some _, args, JIR.CallKind.Method, optional) ->
                lowerExprOperand cap returnFlow throwFlow baseExpr (fun baseValue ->
                    lowerExprList cap returnFlow throwFlow args (fun argValues ->
                        k (JIR.ECall(
                            JIR.ERead(baseValue, key, false),
                            Some baseValue,
                            argValues,
                            JIR.CallKind.Method,
                            optional))))
            | JIR.ECall(target, thisArg, args, kind, optional) ->
                lowerExprOperand cap returnFlow throwFlow target (fun targetValue ->
                    let lowerThis cont =
                        match thisArg with
                        | Some thisExpr ->
                            lowerExprOperand cap returnFlow throwFlow thisExpr (fun thisValue ->
                                cont (Some thisValue))
                        | None -> cont None
                    lowerThis (fun thisValue ->
                        lowerExprList cap returnFlow throwFlow args (fun argValues ->
                            k (JIR.ECall(targetValue, thisValue, argValues, kind, optional)))))
            | JIR.EBuiltinCall(name, args) ->
                lowerExprList cap returnFlow throwFlow args (fun argValues ->
                    k (JIR.EBuiltinCall(name, argValues)))
            | JIR.ELiteral _
            | JIR.EVar _
            | JIR.EThis
            | JIR.EGlobalThis
            | JIR.EFunction _
            | JIR.EYield _
            | JIR.EYieldStar _ ->
                k (mapExpr expr)

    and runFinalizerThen
        cap
        (returnFlow: JIR.Expr -> JIR.Stmt list)
        (throwFlow: JIR.Expr -> JIR.Stmt list)
        (finalizer: JIR.Stmt list option)
        (after: JIR.Stmt list)
        : JIR.Stmt list =
        match finalizer with
        | Some stmts when not (List.isEmpty stmts) ->
            lowerSeqThen cap returnFlow throwFlow stmts after
        | _ -> after

    and lowerTry
        cap
        (returnFlow: JIR.Expr -> JIR.Stmt list)
        (throwFlow: JIR.Expr -> JIR.Stmt list)
        (body: JIR.Stmt list)
        (catchClauseOpt: JIR.CatchClause option)
        (finalizer: JIR.Stmt list option)
        (rest: JIR.Stmt list)
        (final: JIR.Stmt list)
        : JIR.Stmt list =
        let afterTry = lowerSeqThen cap returnFlow throwFlow rest final
        let normalAfterBody = runFinalizerThen cap returnFlow throwFlow finalizer afterTry
        let returnThroughFinally value =
            runFinalizerThen cap returnFlow throwFlow finalizer (returnFlow value)
        let throwThroughFinally value =
            runFinalizerThen cap returnFlow throwFlow finalizer (throwFlow value)
        let throwIntoCatch value =
            match catchClauseOpt with
            | Some clause ->
                let catchPrefix =
                    match clause.Binding with
                    | Some name -> [ varDecl name value ]
                    | None -> []
                catchPrefix @ lowerSeqThen cap returnThroughFinally throwThroughFinally clause.Body normalAfterBody
            | None ->
                throwThroughFinally value
        lowerSeqThen cap returnThroughFinally throwIntoCatch body normalAfterBody

    and lowerLoop
        cap
        (returnFlow: JIR.Expr -> JIR.Stmt list)
        (throwFlow: JIR.Expr -> JIR.Stmt list)
        (kind: JIR.IterationKind)
        (init: JIR.Stmt option)
        (cond: JIR.Expr option)
        (step: JIR.Expr option)
        (body: JIR.Stmt list)
        (rest: JIR.Stmt list)
        (final: JIR.Stmt list)
        : JIR.Stmt list =
        let loopHasAwait =
            (init |> Option.exists stmtHasAwait)
            || (cond |> Option.exists exprHasAwait)
            || (step |> Option.exists exprHasAwait)
            || (body |> List.exists stmtHasAwait)
        if not loopHasAwait then
            let loweredBody = lowerSeqThen cap returnFlow throwFlow body []
            let loopStmt = JIR.SLoop(kind, init |> Option.map mapStmt, cond |> Option.map mapExpr, step |> Option.map mapExpr, loweredBody)
            [ loopStmt ] @ lowerSeqThen cap returnFlow throwFlow rest final
        else
            let loopName = fresh "loop"
            let callLoop = JIR.ECall(var loopName, None, [], JIR.CallKind.Plain, false)
            let afterLoop = lowerSeqThen cap returnFlow throwFlow rest final
            let loopAgain = [ exprStmt callLoop; returnCap cap ]
            let lowerStepThenAgain () =
                match step with
                | Some stepExpr -> lowerSeqThen cap returnFlow throwFlow [exprStmt stepExpr] loopAgain
                | None -> loopAgain
            let bodyThenStep = lowerSeqThen cap returnFlow throwFlow body (lowerStepThenAgain())
            let loopFunctionBody =
                match kind with
                | JIR.IterationKind.DoWhile ->
                    let afterBody =
                        match cond with
                        | Some condExpr ->
                            lowerExprCps cap returnFlow throwFlow condExpr (fun condValue ->
                                [ JIR.SIf(condValue, loopAgain, Some afterLoop) ])
                        | None -> loopAgain
                    lowerSeqThen cap returnFlow throwFlow body afterBody
                | JIR.IterationKind.For
                | JIR.IterationKind.While ->
                    match cond with
                    | Some condExpr ->
                        lowerExprCps cap returnFlow throwFlow condExpr (fun condValue ->
                            [ JIR.SIf(condValue, bodyThenStep, Some afterLoop) ])
                    | None -> bodyThenStep
                | JIR.IterationKind.ForIn
                | JIR.IterationKind.ForOf ->
                    // Async for-in/of needs iterator state in the resume descriptor.
                    // Leave the original loop shape in place rather than pretending
                    // the recursive loop lowering can preserve iterator semantics.
                    [ JIR.SLoop(kind, init |> Option.map mapStmt, cond |> Option.map mapExpr, step |> Option.map mapExpr, lowerSeqThen cap returnFlow throwFlow body []) ]
                    @ lowerSeqThen cap returnFlow throwFlow rest final
            match kind with
            | JIR.IterationKind.ForIn
            | JIR.IterationKind.ForOf ->
                loopFunctionBody
            | _ ->
                let loopFn: JIR.FuncDef = {
                    Name = Some loopName
                    SelfBinding = None
                    Kind = JIR.FuncKind.Ordinary
                    Parameters = []
                    RestParameter = None
                    Body = wrapTryReject cap loopFunctionBody
                    IsStrict = program.IsStrict
                }
                let setup = [ JIR.SFunctionDecl(loopName, loopFn); exprStmt callLoop; returnCap cap ]
                match init with
                | Some initStmt -> lowerSeqThen cap returnFlow throwFlow [initStmt] setup
                | None -> setup

    and lowerSeqThen
        cap
        (returnFlow: JIR.Expr -> JIR.Stmt list)
        (throwFlow: JIR.Expr -> JIR.Stmt list)
        (stmts: JIR.Stmt list)
        (final: JIR.Stmt list)
        : JIR.Stmt list =
        let rec loop (prefix: JIR.Stmt list) (remaining: JIR.Stmt list) : JIR.Stmt list =
            match remaining with
            | [] -> prefix @ final
            | stmt :: rest ->
                match stmt with
                | JIR.SReturn value ->
                    let value = value |> Option.defaultValue undef
                    prefix @ lowerExprCps cap returnFlow throwFlow value returnFlow
                | JIR.SThrow expr ->
                    prefix @ lowerExprCps cap returnFlow throwFlow expr throwFlow
                | JIR.SExpr expr ->
                    if exprHasAwait expr then
                        prefix @ lowerExprCps cap returnFlow throwFlow expr (fun lowered ->
                            [ JIR.SExpr lowered ] @ lowerSeqThen cap returnFlow throwFlow rest final)
                    else
                        loop (prefix @ [ JIR.SExpr(mapExpr expr) ]) rest
                | JIR.SVarDecl decls ->
                    let rec lowerDecls (prefix: JIR.Stmt list) (decls: JIR.VarInit list) : JIR.Stmt list =
                        match decls with
                        | [] -> prefix @ lowerSeqThen cap returnFlow throwFlow rest final
                        | decl :: remainingDecls ->
                            match decl.Value with
                            | Some value ->
                                prefix @ lowerExprCps cap returnFlow throwFlow value (fun lowered ->
                                    lowerDecls [JIR.SVarDecl [{ decl with Value = Some lowered }]] remainingDecls)
                            | None ->
                                lowerDecls (prefix @ [JIR.SVarDecl [decl]]) remainingDecls
                    lowerDecls prefix decls
                | JIR.SFunctionDecl(name, fn) ->
                    loop (prefix @ [JIR.SFunctionDecl(name, mapFunc fn)]) rest
                | JIR.SBlock body ->
                    prefix @ lowerSeqThen cap returnFlow throwFlow (body @ rest) final
                | JIR.SIf(cond, thn, els) ->
                    let branchRest = lowerSeqThen cap returnFlow throwFlow rest final
                    prefix @ lowerExprCps cap returnFlow throwFlow cond (fun condValue ->
                        [ JIR.SIf(
                            condValue,
                            lowerSeqThen cap returnFlow throwFlow thn branchRest,
                            Some(lowerSeqThen cap returnFlow throwFlow (els |> Option.defaultValue []) branchRest)) ])
                | JIR.STry(body, catchClause, finalizer) ->
                    prefix @ lowerTry cap returnFlow throwFlow body catchClause finalizer rest final
                | JIR.SLoop(kind, init, cond, step, body) ->
                    prefix @ lowerLoop cap returnFlow throwFlow kind init cond step body rest final
                | JIR.SLabel(name, body) ->
                    loop (prefix @ [JIR.SLabel(name, lowerSeqThen cap returnFlow throwFlow body [])]) rest
                | JIR.SWith(expr, body) ->
                    let loweredBody = lowerSeqThen cap returnFlow throwFlow body []
                    loop (prefix @ [JIR.SWith(mapExpr expr, loweredBody)]) rest
                | JIR.SSwitch(expr, cases) ->
                    let loweredCases =
                        cases
                        |> List.map (fun c -> { c with Test = c.Test |> Option.map mapExpr; Body = lowerSeqThen cap returnFlow throwFlow c.Body [] })
                    loop (prefix @ [JIR.SSwitch(mapExpr expr, loweredCases)]) rest
                | JIR.SExportDefault expr ->
                    prefix @ lowerExprCps cap returnFlow throwFlow expr (fun value ->
                        [ JIR.SExportDefault value ] @ lowerSeqThen cap returnFlow throwFlow rest final)
                | JIR.SBreak _
                | JIR.SContinue _
                | JIR.SExportNamed _ ->
                    loop (prefix @ [mapStmt stmt]) rest
        loop [] stmts

    and lowerSeq cap stmts =
        let topReturn value = lowerReturn cap (Some value)
        let topThrow value = [ rejectStmt cap value; returnCap cap ]
        lowerSeqThen cap topReturn topThrow stmts [ resolveStmt cap undef; returnCap cap ]

    and lowerAsyncFunc (fn: JIR.FuncDef) =
        let cap = fresh "cap"
        let body =
            [ varDecl cap (promiseWithResolvers()) ]
            @ wrapTryReject cap (lowerSeq cap fn.Body)
        { fn with Kind = JIR.FuncKind.Ordinary; Body = body }

    and mapFunc (fn: JIR.FuncDef) =
        let mapped = { fn with Body = fn.Body |> List.map mapStmt }
        if mapped.Kind = JIR.FuncKind.Async && (mapped.Body |> List.exists stmtHasAwait) then
            lowerAsyncFunc mapped
        else
            mapped

    { program with Body = program.Body |> List.map mapStmt }

let private desugarAsyncFunctionsToPromiseStubsForBaseline (program: Js.Lang.Ast.Program) =
    let promiseResolvedUndefined () =
        Js.Lang.Ast.ECall(
            Js.Lang.Ast.EProperty(Js.Lang.Ast.EVar "Promise", "resolve"),
            [ Js.Lang.Ast.EUndefined ])
    let asyncStubBody () =
        [ Js.Lang.Ast.SReturn(Some(promiseResolvedUndefined())) ]
    let rec rewriteExpr expr =
        match expr with
        | Js.Lang.Ast.EAwait _ -> Js.Lang.Ast.EUndefined
        | Js.Lang.Ast.EAsyncFunction(name, parameters, _) ->
            Js.Lang.Ast.EFunction(name, parameters, asyncStubBody())
        | Js.Lang.Ast.EBinary(op, a, b) -> Js.Lang.Ast.EBinary(op, rewriteExpr a, rewriteExpr b)
        | Js.Lang.Ast.EAssign(a, b) -> Js.Lang.Ast.EAssign(rewriteExpr a, rewriteExpr b)
        | Js.Lang.Ast.ECompoundAssign(op, a, b) -> Js.Lang.Ast.ECompoundAssign(op, rewriteExpr a, rewriteExpr b)
        | Js.Lang.Ast.EIndex(a, b) -> Js.Lang.Ast.EIndex(rewriteExpr a, rewriteExpr b)
        | Js.Lang.Ast.EUnary(op, value) -> Js.Lang.Ast.EUnary(op, rewriteExpr value)
        | Js.Lang.Ast.EProperty(value, name) -> Js.Lang.Ast.EProperty(rewriteExpr value, name)
        | Js.Lang.Ast.ECall(fn, args) -> Js.Lang.Ast.ECall(rewriteExpr fn, args |> List.map rewriteExpr)
        | Js.Lang.Ast.ENew(fn, args) -> Js.Lang.Ast.ENew(rewriteExpr fn, args |> List.map rewriteExpr)
        | Js.Lang.Ast.EObject props ->
            Js.Lang.Ast.EObject(
                props
                |> List.map (fun (key, value) ->
                    let key' =
                        match key with
                        | Js.Lang.Ast.PropExpr keyExpr -> Js.Lang.Ast.PropExpr(rewriteExpr keyExpr)
                        | _ -> key
                    key', rewriteExpr value))
        | Js.Lang.Ast.EArray items -> Js.Lang.Ast.EArray(items |> List.map rewriteExpr)
        | Js.Lang.Ast.ETernary(c, t, f) -> Js.Lang.Ast.ETernary(rewriteExpr c, rewriteExpr t, rewriteExpr f)
        | Js.Lang.Ast.EFunction(name, parameters, body) -> Js.Lang.Ast.EFunction(name, parameters, body |> List.map rewriteStmt)
        | Js.Lang.Ast.EGeneratorFunction(name, parameters, body) -> Js.Lang.Ast.EGeneratorFunction(name, parameters, body |> List.map rewriteStmt)
        | Js.Lang.Ast.EArrowFunction(parameters, body) -> Js.Lang.Ast.EArrowFunction(parameters, body |> List.map rewriteStmt)
        | Js.Lang.Ast.ETemplateLiteral(parts, exprs) -> Js.Lang.Ast.ETemplateLiteral(parts, exprs |> List.map rewriteExpr)
        | Js.Lang.Ast.EComma items -> Js.Lang.Ast.EComma(items |> List.map rewriteExpr)
        | Js.Lang.Ast.ESpread item -> Js.Lang.Ast.ESpread(rewriteExpr item)
        | Js.Lang.Ast.EBuiltinCall(name, args) -> Js.Lang.Ast.EBuiltinCall(name, args |> List.map rewriteExpr)
        | _ -> expr
    and rewriteStmt stmt =
        match stmt with
        | Js.Lang.Ast.SAsyncFunction(name, parameters, _) ->
            Js.Lang.Ast.SFunction(name, parameters, asyncStubBody())
        | Js.Lang.Ast.SExpr expr -> Js.Lang.Ast.SExpr(rewriteExpr expr)
        | Js.Lang.Ast.SVar(name, init) -> Js.Lang.Ast.SVar(name, init |> Option.map rewriteExpr)
        | Js.Lang.Ast.SLet(name, init) -> Js.Lang.Ast.SLet(name, init |> Option.map rewriteExpr)
        | Js.Lang.Ast.SConst(name, init) -> Js.Lang.Ast.SConst(name, rewriteExpr init)
        | Js.Lang.Ast.SBlock body -> Js.Lang.Ast.SBlock(body |> List.map rewriteStmt)
        | Js.Lang.Ast.SSeq body -> Js.Lang.Ast.SSeq(body |> List.map rewriteStmt)
        | Js.Lang.Ast.SIf(cond, thn, els) -> Js.Lang.Ast.SIf(rewriteExpr cond, rewriteStmt thn, els |> Option.map rewriteStmt)
        | Js.Lang.Ast.SWhile(cond, body) -> Js.Lang.Ast.SWhile(rewriteExpr cond, rewriteStmt body)
        | Js.Lang.Ast.SDoWhile(body, cond) -> Js.Lang.Ast.SDoWhile(rewriteStmt body, rewriteExpr cond)
        | Js.Lang.Ast.SFor(init, cond, step, body) ->
            Js.Lang.Ast.SFor(init |> Option.map rewriteStmt, cond |> Option.map rewriteExpr, step |> Option.map rewriteExpr, rewriteStmt body)
        | Js.Lang.Ast.SForIn(decl, obj, body) -> Js.Lang.Ast.SForIn(decl, rewriteExpr obj, rewriteStmt body)
        | Js.Lang.Ast.SForOf(decl, obj, body) -> Js.Lang.Ast.SForOf(decl, rewriteExpr obj, rewriteStmt body)
        | Js.Lang.Ast.SFunction(name, parameters, body) -> Js.Lang.Ast.SFunction(name, parameters, body |> List.map rewriteStmt)
        | Js.Lang.Ast.SGeneratorFunction(name, parameters, body) -> Js.Lang.Ast.SGeneratorFunction(name, parameters, body |> List.map rewriteStmt)
        | Js.Lang.Ast.SReturn value -> Js.Lang.Ast.SReturn(value |> Option.map rewriteExpr)
        | Js.Lang.Ast.SThrow value -> Js.Lang.Ast.SThrow(rewriteExpr value)
        | Js.Lang.Ast.STry(body, exnVar, handler, cleanup) ->
            Js.Lang.Ast.STry(body |> List.map rewriteStmt, exnVar, handler |> List.map rewriteStmt, cleanup |> Option.map (List.map rewriteStmt))
        | Js.Lang.Ast.SSwitch(expr, cases) ->
            Js.Lang.Ast.SSwitch(
                rewriteExpr expr,
                cases |> List.map (fun case ->
                    { case with
                        Test = case.Test |> Option.map rewriteExpr
                        Body = case.Body |> List.map rewriteStmt }))
        | Js.Lang.Ast.SWith(expr, body) -> Js.Lang.Ast.SWith(rewriteExpr expr, body |> List.map rewriteStmt)
        | Js.Lang.Ast.SExport(Js.Lang.Ast.ExportDecl decl) -> Js.Lang.Ast.SExport(Js.Lang.Ast.ExportDecl(rewriteStmt decl))
        | Js.Lang.Ast.SExportDefault expr -> Js.Lang.Ast.SExportDefault(rewriteExpr expr)
        | _ -> stmt
    program |> List.map rewriteStmt

let private programContainsTryNew (program: Js.Lang.Ast.Program) =
    let rec exprContainsNew = function
        | Js.Lang.Ast.ENew _ -> true
        | Js.Lang.Ast.EBinary(_, a, b)
        | Js.Lang.Ast.EAssign(a, b)
        | Js.Lang.Ast.ECompoundAssign(_, a, b)
        | Js.Lang.Ast.EIndex(a, b) ->
            exprContainsNew a || exprContainsNew b
        | Js.Lang.Ast.EUnary(_, e)
        | Js.Lang.Ast.EAwait e
        | Js.Lang.Ast.EYield e
        | Js.Lang.Ast.EYieldStar e
        | Js.Lang.Ast.ESpread e
        | Js.Lang.Ast.EProperty(e, _) ->
            exprContainsNew e
        | Js.Lang.Ast.ECall(fn, args) ->
            exprContainsNew fn || List.exists exprContainsNew args
        | Js.Lang.Ast.EObject props ->
            props |> List.exists (fun (key, value) ->
                let keyHasNew =
                    match key with
                    | Js.Lang.Ast.PropExpr e -> exprContainsNew e
                    | _ -> false
                keyHasNew || exprContainsNew value)
        | Js.Lang.Ast.EArray items
        | Js.Lang.Ast.EComma items ->
            List.exists exprContainsNew items
        | Js.Lang.Ast.ETernary(c, t, f) ->
            exprContainsNew c || exprContainsNew t || exprContainsNew f
        | Js.Lang.Ast.EFunction(_, _, body)
        | Js.Lang.Ast.EAsyncFunction(_, _, body)
        | Js.Lang.Ast.EGeneratorFunction(_, _, body)
        | Js.Lang.Ast.EArrowFunction(_, body) ->
            List.exists stmtContainsTryNew body
        | Js.Lang.Ast.ETemplateLiteral(_, exprs)
        | Js.Lang.Ast.EBuiltinCall(_, exprs) ->
            List.exists exprContainsNew exprs
        | _ -> false
    and stmtContainsNew = function
        | Js.Lang.Ast.SExpr e
        | Js.Lang.Ast.SExportDefault e -> exprContainsNew e
        | Js.Lang.Ast.SThrow _ -> false
        | Js.Lang.Ast.SVar(_, init)
        | Js.Lang.Ast.SLet(_, init) ->
            init |> Option.exists exprContainsNew
        | Js.Lang.Ast.SConst(_, e)
        | Js.Lang.Ast.SReturn(Some e) -> exprContainsNew e
        | Js.Lang.Ast.SReturn None -> false
        | Js.Lang.Ast.SBlock body
        | Js.Lang.Ast.SSeq body -> List.exists stmtContainsNew body
        | Js.Lang.Ast.SIf(cond, thn, els) ->
            exprContainsNew cond || stmtContainsNew thn || (els |> Option.exists stmtContainsNew)
        | Js.Lang.Ast.SWhile(cond, body) -> exprContainsNew cond || stmtContainsNew body
        | Js.Lang.Ast.SDoWhile(body, cond) -> stmtContainsNew body || exprContainsNew cond
        | Js.Lang.Ast.SFor(init, cond, step, body) ->
            (init |> Option.exists stmtContainsNew)
            || (cond |> Option.exists exprContainsNew)
            || (step |> Option.exists exprContainsNew)
            || stmtContainsNew body
        | Js.Lang.Ast.SForIn(_, obj, body)
        | Js.Lang.Ast.SForOf(_, obj, body) ->
            exprContainsNew obj || stmtContainsNew body
        | Js.Lang.Ast.SFunction(_, _, body)
        | Js.Lang.Ast.SAsyncFunction(_, _, body)
        | Js.Lang.Ast.SGeneratorFunction(_, _, body) ->
            List.exists stmtContainsTryNew body
        | Js.Lang.Ast.STry(body, _, handler, cleanup) ->
            List.exists stmtContainsNew body
            || List.exists stmtContainsNew handler
            || (cleanup |> Option.exists (List.exists stmtContainsNew))
        | Js.Lang.Ast.SSwitch(e, cases) ->
            exprContainsNew e
            || (cases |> List.exists (fun c ->
                (c.Test |> Option.exists exprContainsNew) || List.exists stmtContainsNew c.Body))
        | Js.Lang.Ast.SWith(e, body) ->
            exprContainsNew e || List.exists stmtContainsNew body
        | Js.Lang.Ast.SExport(Js.Lang.Ast.ExportDecl stmt) -> stmtContainsNew stmt
        | _ -> false
    and stmtContainsTryNew = function
        | Js.Lang.Ast.STry(body, _, handler, cleanup) ->
            List.exists stmtContainsNew body
            || List.exists stmtContainsNew handler
            || (cleanup |> Option.exists (List.exists stmtContainsNew))
        | Js.Lang.Ast.SBlock body
        | Js.Lang.Ast.SSeq body ->
            List.exists stmtContainsTryNew body
        | Js.Lang.Ast.SIf(_, thn, els) ->
            stmtContainsTryNew thn || (els |> Option.exists stmtContainsTryNew)
        | Js.Lang.Ast.SWhile(_, body)
        | Js.Lang.Ast.SDoWhile(body, _) ->
            stmtContainsTryNew body
        | Js.Lang.Ast.SFor(init, _, _, body) ->
            (init |> Option.exists stmtContainsTryNew) || stmtContainsTryNew body
        | Js.Lang.Ast.SForIn(_, _, body)
        | Js.Lang.Ast.SForOf(_, _, body) ->
            stmtContainsTryNew body
        | Js.Lang.Ast.SFunction(_, _, body)
        | Js.Lang.Ast.SAsyncFunction(_, _, body)
        | Js.Lang.Ast.SGeneratorFunction(_, _, body) ->
            List.exists stmtContainsTryNew body
        | Js.Lang.Ast.SSwitch(_, cases) ->
            cases |> List.exists (fun c -> List.exists stmtContainsTryNew c.Body)
        | Js.Lang.Ast.SWith(_, body) ->
            List.exists stmtContainsTryNew body
        | Js.Lang.Ast.SExport(Js.Lang.Ast.ExportDecl stmt) ->
            stmtContainsTryNew stmt
        | _ -> false
    List.exists stmtContainsTryNew program

let private desugarThrowingConstructorsForBaseline (program: Js.Lang.Ast.Program) =
    let throwingNoArgCtors =
        program
        |> List.choose (function
            | Js.Lang.Ast.SFunction(name, [], [Js.Lang.Ast.SThrow expr]) -> Some(name, expr)
            | _ -> None)
        |> Map.ofList

    let rec rewriteExpr expr =
        match expr with
        | Js.Lang.Ast.EBinary(op, a, b) -> Js.Lang.Ast.EBinary(op, rewriteExpr a, rewriteExpr b)
        | Js.Lang.Ast.EAssign(a, b) -> Js.Lang.Ast.EAssign(rewriteExpr a, rewriteExpr b)
        | Js.Lang.Ast.ECompoundAssign(op, a, b) -> Js.Lang.Ast.ECompoundAssign(op, rewriteExpr a, rewriteExpr b)
        | Js.Lang.Ast.EIndex(a, b) -> Js.Lang.Ast.EIndex(rewriteExpr a, rewriteExpr b)
        | Js.Lang.Ast.EUnary(op, e) -> Js.Lang.Ast.EUnary(op, rewriteExpr e)
        | Js.Lang.Ast.EProperty(obj, name) -> Js.Lang.Ast.EProperty(rewriteExpr obj, name)
        | Js.Lang.Ast.ECall(fn, args) -> Js.Lang.Ast.ECall(rewriteExpr fn, args |> List.map rewriteExpr)
        | Js.Lang.Ast.ENew(fn, args) -> Js.Lang.Ast.ENew(rewriteExpr fn, args |> List.map rewriteExpr)
        | Js.Lang.Ast.EObject props ->
            Js.Lang.Ast.EObject(
                props
                |> List.map (fun (key, value) ->
                    let key' =
                        match key with
                        | Js.Lang.Ast.PropExpr keyExpr -> Js.Lang.Ast.PropExpr(rewriteExpr keyExpr)
                        | _ -> key
                    key', rewriteExpr value))
        | Js.Lang.Ast.EArray items -> Js.Lang.Ast.EArray(items |> List.map rewriteExpr)
        | Js.Lang.Ast.ETernary(c, t, f) -> Js.Lang.Ast.ETernary(rewriteExpr c, rewriteExpr t, rewriteExpr f)
        | Js.Lang.Ast.EFunction(name, parameters, body) -> Js.Lang.Ast.EFunction(name, parameters, body |> List.map rewriteStmt)
        | Js.Lang.Ast.EAsyncFunction(name, parameters, body) -> Js.Lang.Ast.EAsyncFunction(name, parameters, body |> List.map rewriteStmt)
        | Js.Lang.Ast.EGeneratorFunction(name, parameters, body) -> Js.Lang.Ast.EGeneratorFunction(name, parameters, body |> List.map rewriteStmt)
        | Js.Lang.Ast.EArrowFunction(parameters, body) -> Js.Lang.Ast.EArrowFunction(parameters, body |> List.map rewriteStmt)
        | Js.Lang.Ast.ETemplateLiteral(parts, exprs) -> Js.Lang.Ast.ETemplateLiteral(parts, exprs |> List.map rewriteExpr)
        | Js.Lang.Ast.EComma items -> Js.Lang.Ast.EComma(items |> List.map rewriteExpr)
        | Js.Lang.Ast.ESpread item -> Js.Lang.Ast.ESpread(rewriteExpr item)
        | Js.Lang.Ast.EBuiltinCall(name, args) -> Js.Lang.Ast.EBuiltinCall(name, args |> List.map rewriteExpr)
        | _ -> expr
    and rewriteTryBodyStmt stmt =
        match stmt with
        | Js.Lang.Ast.SExpr(Js.Lang.Ast.ENew(Js.Lang.Ast.EVar ctorName, [])) ->
            match Map.tryFind ctorName throwingNoArgCtors with
            | Some thrown -> Js.Lang.Ast.SThrow(rewriteExpr thrown)
            | None -> rewriteStmt stmt
        | _ -> rewriteStmt stmt
    and rewriteStmt stmt =
        match stmt with
        | Js.Lang.Ast.SExpr expr -> Js.Lang.Ast.SExpr(rewriteExpr expr)
        | Js.Lang.Ast.SVar(name, init) -> Js.Lang.Ast.SVar(name, init |> Option.map rewriteExpr)
        | Js.Lang.Ast.SLet(name, init) -> Js.Lang.Ast.SLet(name, init |> Option.map rewriteExpr)
        | Js.Lang.Ast.SConst(name, init) -> Js.Lang.Ast.SConst(name, rewriteExpr init)
        | Js.Lang.Ast.SBlock body -> Js.Lang.Ast.SBlock(body |> List.map rewriteStmt)
        | Js.Lang.Ast.SSeq body -> Js.Lang.Ast.SSeq(body |> List.map rewriteStmt)
        | Js.Lang.Ast.SIf(cond, thn, els) -> Js.Lang.Ast.SIf(rewriteExpr cond, rewriteStmt thn, els |> Option.map rewriteStmt)
        | Js.Lang.Ast.SWhile(cond, body) -> Js.Lang.Ast.SWhile(rewriteExpr cond, rewriteStmt body)
        | Js.Lang.Ast.SDoWhile(body, cond) -> Js.Lang.Ast.SDoWhile(rewriteStmt body, rewriteExpr cond)
        | Js.Lang.Ast.SFor(init, cond, step, body) ->
            Js.Lang.Ast.SFor(init |> Option.map rewriteStmt, cond |> Option.map rewriteExpr, step |> Option.map rewriteExpr, rewriteStmt body)
        | Js.Lang.Ast.SForIn(decl, obj, body) -> Js.Lang.Ast.SForIn(decl, rewriteExpr obj, rewriteStmt body)
        | Js.Lang.Ast.SForOf(decl, obj, body) -> Js.Lang.Ast.SForOf(decl, rewriteExpr obj, rewriteStmt body)
        | Js.Lang.Ast.SFunction(name, parameters, body) -> Js.Lang.Ast.SFunction(name, parameters, body |> List.map rewriteStmt)
        | Js.Lang.Ast.SAsyncFunction(name, parameters, body) -> Js.Lang.Ast.SAsyncFunction(name, parameters, body |> List.map rewriteStmt)
        | Js.Lang.Ast.SGeneratorFunction(name, parameters, body) -> Js.Lang.Ast.SGeneratorFunction(name, parameters, body |> List.map rewriteStmt)
        | Js.Lang.Ast.SReturn value -> Js.Lang.Ast.SReturn(value |> Option.map rewriteExpr)
        | Js.Lang.Ast.SThrow value -> Js.Lang.Ast.SThrow(rewriteExpr value)
        | Js.Lang.Ast.STry(body, exnVar, handler, cleanup) ->
            Js.Lang.Ast.STry(
                body |> List.map rewriteTryBodyStmt,
                exnVar,
                handler |> List.map rewriteStmt,
                cleanup |> Option.map (List.map rewriteStmt))
        | Js.Lang.Ast.SSwitch(expr, cases) ->
            Js.Lang.Ast.SSwitch(
                rewriteExpr expr,
                cases |> List.map (fun case ->
                    { case with
                        Test = case.Test |> Option.map rewriteExpr
                        Body = case.Body |> List.map rewriteStmt }))
        | Js.Lang.Ast.SWith(expr, body) -> Js.Lang.Ast.SWith(rewriteExpr expr, body |> List.map rewriteStmt)
        | Js.Lang.Ast.SExport(Js.Lang.Ast.ExportDecl decl) -> Js.Lang.Ast.SExport(Js.Lang.Ast.ExportDecl(rewriteStmt decl))
        | Js.Lang.Ast.SExportDefault expr -> Js.Lang.Ast.SExportDefault(rewriteExpr expr)
        | _ -> stmt

    program |> List.map rewriteStmt

let private desugarSimpleGeneratorsForBaseline (program: Js.Lang.Ast.Program) =
    let isSimpleYieldStmt = function
        | Js.Lang.Ast.SExpr(Js.Lang.Ast.EYield value) -> Some value
        | Js.Lang.Ast.SBlock [ Js.Lang.Ast.SExpr(Js.Lang.Ast.EYield value) ] -> Some value
        | _ -> None

    let rec exprNames expr =
        let unionMany sets = sets |> List.fold Set.union Set.empty
        match expr with
        | Js.Lang.Ast.ENumber _
        | Js.Lang.Ast.EString _
        | Js.Lang.Ast.EBool _
        | Js.Lang.Ast.ENull
        | Js.Lang.Ast.EUndefined
        | Js.Lang.Ast.EThis
        | Js.Lang.Ast.ERegex _
        | Js.Lang.Ast.EPrivateSymbol _ -> Set.empty
        | Js.Lang.Ast.EVar name -> Set.singleton name
        | Js.Lang.Ast.EBinary(_, a, b)
        | Js.Lang.Ast.EIndex(a, b)
        | Js.Lang.Ast.EAssign(a, b)
        | Js.Lang.Ast.ECompoundAssign(_, a, b) -> Set.union (exprNames a) (exprNames b)
        | Js.Lang.Ast.EUnary(_, value)
        | Js.Lang.Ast.EProperty(value, _)
        | Js.Lang.Ast.EAwait value
        | Js.Lang.Ast.EYield value
        | Js.Lang.Ast.EYieldStar value
        | Js.Lang.Ast.ESpread value -> exprNames value
        | Js.Lang.Ast.ECall(fn, args)
        | Js.Lang.Ast.ENew(fn, args) -> unionMany (exprNames fn :: (args |> List.map exprNames))
        | Js.Lang.Ast.EObject props ->
            props
            |> List.map (fun (key, value) ->
                let keyNames =
                    match key with
                    | Js.Lang.Ast.PropExpr keyExpr -> exprNames keyExpr
                    | _ -> Set.empty
                Set.union keyNames (exprNames value))
            |> unionMany
        | Js.Lang.Ast.EArray items
        | Js.Lang.Ast.EComma items -> items |> List.map exprNames |> unionMany
        | Js.Lang.Ast.ETernary(cond, thn, els) -> unionMany [ exprNames cond; exprNames thn; exprNames els ]
        | Js.Lang.Ast.EFunction(nameOpt, parameters, body)
        | Js.Lang.Ast.EAsyncFunction(nameOpt, parameters, body)
        | Js.Lang.Ast.EGeneratorFunction(nameOpt, parameters, body) ->
            unionMany [
                nameOpt |> Option.map Set.singleton |> Option.defaultValue Set.empty
                parameters |> Set.ofList
                stmtListNames body
            ]
        | Js.Lang.Ast.EArrowFunction(parameters, body) ->
            Set.union (parameters |> Set.ofList) (stmtListNames body)
        | Js.Lang.Ast.ETemplateLiteral(_, exprs) -> exprs |> List.map exprNames |> unionMany
        | Js.Lang.Ast.EBuiltinCall(_, args) -> args |> List.map exprNames |> unionMany

    and stmtNames stmt =
        let unionMany sets = sets |> List.fold Set.union Set.empty
        match stmt with
        | Js.Lang.Ast.SVar(name, init)
        | Js.Lang.Ast.SLet(name, init) ->
            Set.add name (init |> Option.map exprNames |> Option.defaultValue Set.empty)
        | Js.Lang.Ast.SConst(name, init) -> Set.add name (exprNames init)
        | Js.Lang.Ast.SExpr expr
        | Js.Lang.Ast.SThrow expr
        | Js.Lang.Ast.SExportDefault expr -> exprNames expr
        | Js.Lang.Ast.SReturn value -> value |> Option.map exprNames |> Option.defaultValue Set.empty
        | Js.Lang.Ast.SBlock body
        | Js.Lang.Ast.SSeq body
        | Js.Lang.Ast.SWith(_, body) -> stmtListNames body
        | Js.Lang.Ast.SIf(cond, thn, els) ->
            unionMany [
                exprNames cond
                stmtNames thn
                els |> Option.map stmtNames |> Option.defaultValue Set.empty
            ]
        | Js.Lang.Ast.SWhile(cond, body) -> Set.union (exprNames cond) (stmtNames body)
        | Js.Lang.Ast.SDoWhile(body, cond) -> Set.union (stmtNames body) (exprNames cond)
        | Js.Lang.Ast.SFor(init, cond, incr, body) ->
            unionMany [
                init |> Option.map stmtNames |> Option.defaultValue Set.empty
                cond |> Option.map exprNames |> Option.defaultValue Set.empty
                incr |> Option.map exprNames |> Option.defaultValue Set.empty
                stmtNames body
            ]
        | Js.Lang.Ast.SForIn(decl, obj, body)
        | Js.Lang.Ast.SForOf(decl, obj, body) ->
            let name =
                match decl with
                | Js.Lang.Ast.ForVar n
                | Js.Lang.Ast.ForLet n
                | Js.Lang.Ast.ForConst n
                | Js.Lang.Ast.ForExisting n -> n
            unionMany [ Set.singleton name; exprNames obj; stmtNames body ]
        | Js.Lang.Ast.SFunction(name, parameters, body)
        | Js.Lang.Ast.SAsyncFunction(name, parameters, body)
        | Js.Lang.Ast.SGeneratorFunction(name, parameters, body) ->
            unionMany [ Set.singleton name; parameters |> Set.ofList; stmtListNames body ]
        | Js.Lang.Ast.STry(body, exnVar, handler, cleanup) ->
            unionMany [
                stmtListNames body
                Set.singleton exnVar
                stmtListNames handler
                cleanup |> Option.map stmtListNames |> Option.defaultValue Set.empty
            ]
        | Js.Lang.Ast.SSwitch(expr, cases) ->
            unionMany (
                exprNames expr ::
                (cases
                 |> List.map (fun case ->
                     Set.union
                         (case.Test |> Option.map exprNames |> Option.defaultValue Set.empty)
                         (stmtListNames case.Body))))
        | Js.Lang.Ast.SLabel(name, inner) -> Set.add name (stmtNames inner)
        | Js.Lang.Ast.SExport(Js.Lang.Ast.ExportDecl decl) -> stmtNames decl
        | Js.Lang.Ast.SBreak _
        | Js.Lang.Ast.SContinue _
        | Js.Lang.Ast.SEmpty
        | Js.Lang.Ast.SImport _
        | Js.Lang.Ast.SExport _
        | Js.Lang.Ast.SPrivateSymbolDecl _ -> Set.empty

    and stmtListNames stmts =
        stmts |> List.map stmtNames |> List.fold Set.union Set.empty

    let desugaredGeneratorYieldValues = System.Collections.Generic.Dictionary<string, Js.Lang.Ast.Expr list>()

    let tryBuildIteratorFunction (ordinal: int) (parameters: string list) (body: Js.Lang.Ast.Stmt list) =
        let body =
            body
            |> List.collect (function
                | Js.Lang.Ast.SExpr(Js.Lang.Ast.EYieldStar(Js.Lang.Ast.ECall(Js.Lang.Ast.EVar calleeName, [])))
                    when desugaredGeneratorYieldValues.ContainsKey calleeName ->
                    desugaredGeneratorYieldValues.[calleeName]
                    |> List.map (fun value -> Js.Lang.Ast.SExpr(Js.Lang.Ast.EYield value))
                | stmt -> [ stmt ])
        let result value done_ =
            Js.Lang.Ast.EObject [
                Js.Lang.Ast.PropName "value", value
                Js.Lang.Ast.PropName "done", Js.Lang.Ast.EBool done_
            ]
        let doneReturn =
            Js.Lang.Ast.SReturn(Some (result Js.Lang.Ast.EUndefined true))
        let reserved = Set.union (parameters |> Set.ofList) (stmtListNames body)
        let rec freshLocal prefix attempt =
            let candidate = sprintf "%s%d_%d" prefix ordinal attempt
            if Set.contains candidate reserved then freshLocal prefix (attempt + 1)
            else candidate
        let splitYieldFirstLoopBody = function
            | Js.Lang.Ast.SBlock (first :: rest) ->
                isSimpleYieldStmt first |> Option.map (fun yieldValue -> yieldValue, rest)
            | stmt ->
                isSimpleYieldStmt stmt |> Option.map (fun yieldValue -> yieldValue, [])
        let buildLoopIterator prefix cond loopBody =
            match splitYieldFirstLoopBody loopBody with
            | Some(yieldValue, postYield) ->
                let yieldName = freshLocal "baselineGenYield" 0
                let nextBody =
                    Js.Lang.Ast.SIf(
                        cond,
                        Js.Lang.Ast.SBlock (
                            [ Js.Lang.Ast.SVar(yieldName, Some yieldValue) ]
                            @ postYield
                            @ [ Js.Lang.Ast.SReturn(Some (result (Js.Lang.Ast.EVar yieldName) false)) ]),
                        Some doneReturn)
                let iteratorReturn =
                    Js.Lang.Ast.SReturn(
                        Some (
                            Js.Lang.Ast.EObject [
                                Js.Lang.Ast.PropName "next",
                                Js.Lang.Ast.EFunction(None, [], [ nextBody ])
                                Js.Lang.Ast.PropName "@@1",
                                Js.Lang.Ast.EFunction(None, [], [ Js.Lang.Ast.SReturn(Some Js.Lang.Ast.EThis) ])
                            ]))
                Some (prefix @ [ iteratorReturn ])
            | None ->
                None
        let buildLoopThenSequentialIterator prefix cond loopBody suffix =
            match splitYieldFirstLoopBody loopBody with
            | Some(yieldValue, postYield) ->
                let suffixYields = suffix |> List.map isSimpleYieldStmt
                if suffixYields |> List.forall Option.isSome then
                    let stateName = freshLocal "baselineGenState" 0
                    let yieldName = freshLocal "baselineGenYield" 0
                    let returnName = freshLocal "baselineGenReturnValue" 0
                    let stateCell = Js.Lang.Ast.EVar stateName
                    let stateValue = Js.Lang.Ast.EProperty(stateCell, "value")
                    let setState value =
                        Js.Lang.Ast.SExpr(
                            Js.Lang.Ast.EAssign(
                                stateValue,
                                Js.Lang.Ast.ENumber(float value)))
                    let suffixTail =
                        (doneReturn, suffixYields |> List.mapi (fun idx value -> idx + 1, value.Value) |> List.rev)
                        ||> List.fold (fun tail (idx, value) ->
                            Js.Lang.Ast.SIf(
                                Js.Lang.Ast.EBinary(
                                    Js.Lang.Ast.StrictEq,
                                    stateValue,
                                    Js.Lang.Ast.ENumber(float idx)),
                                Js.Lang.Ast.SBlock [
                                    setState (idx + 1)
                                    Js.Lang.Ast.SReturn(Some (result value false))
                                ],
                                Some tail))
                    let nextBody =
                        Js.Lang.Ast.SBlock [
                            Js.Lang.Ast.SIf(
                                Js.Lang.Ast.EBinary(
                                    Js.Lang.Ast.StrictEq,
                                    stateValue,
                                    Js.Lang.Ast.ENumber 0.0),
                                Js.Lang.Ast.SBlock [
                                    Js.Lang.Ast.SIf(
                                        cond,
                                        Js.Lang.Ast.SBlock (
                                            [ Js.Lang.Ast.SVar(yieldName, Some yieldValue) ]
                                            @ postYield
                                            @ [ Js.Lang.Ast.SReturn(Some (result (Js.Lang.Ast.EVar yieldName) false)) ]),
                                        Some (Js.Lang.Ast.SBlock [ setState 1 ]))
                                ],
                                None)
                            suffixTail
                        ]
                    Some (
                        prefix
                        @ [ Js.Lang.Ast.SVar(
                                stateName,
                                Some (
                                    Js.Lang.Ast.EObject [
                                        Js.Lang.Ast.PropName "value", Js.Lang.Ast.ENumber 0.0
                                    ]))
                            Js.Lang.Ast.SReturn(
                                Some (
                                    Js.Lang.Ast.EObject [
                                    Js.Lang.Ast.PropName "next",
                                    Js.Lang.Ast.EFunction(None, [], [ nextBody ])
                                    Js.Lang.Ast.PropName "return",
                                    Js.Lang.Ast.EFunction(
                                        None,
                                        [ returnName ],
                                        [ setState 2147483647
                                          Js.Lang.Ast.SReturn(Some (result (Js.Lang.Ast.EVar returnName) true)) ])
                                    Js.Lang.Ast.PropName "@@1",
                                    Js.Lang.Ast.EFunction(None, [], [ Js.Lang.Ast.SReturn(Some Js.Lang.Ast.EThis) ])
                                ])) ])
                else
                    None
            | None ->
                None
        let buildYieldAssignmentLoopIterator prefix cond loopBody =
            match cond, loopBody with
            | Js.Lang.Ast.EBool true,
              Js.Lang.Ast.SBlock [
                  Js.Lang.Ast.SExpr(
                      Js.Lang.Ast.EAssign(
                          assignTarget,
                          Js.Lang.Ast.EBinary(Js.Lang.Ast.Add, addLeft, Js.Lang.Ast.EYield yieldValue)))
              ] ->
                let stateName = freshLocal "baselineGenState" 0
                let inputName = freshLocal "baselineGenInput" 0
                let returnName = freshLocal "baselineGenReturnValue" 0
                let stateCell = Js.Lang.Ast.EVar stateName
                let stateValue = Js.Lang.Ast.EProperty(stateCell, "value")
                let setState value =
                    Js.Lang.Ast.SExpr(
                        Js.Lang.Ast.EAssign(
                            stateValue,
                            Js.Lang.Ast.ENumber(float value)))
                let closeReturn =
                    [ setState 2147483647
                      Js.Lang.Ast.SReturn(Some (result (Js.Lang.Ast.EVar returnName) true)) ]
                let nextBody =
                    Js.Lang.Ast.SBlock [
                        Js.Lang.Ast.SIf(
                            Js.Lang.Ast.EBinary(
                                Js.Lang.Ast.StrictEq,
                                stateValue,
                                Js.Lang.Ast.ENumber 0.0),
                            Js.Lang.Ast.SBlock [
                                setState 1
                                Js.Lang.Ast.SReturn(Some (result yieldValue false))
                            ],
                            None)
                        Js.Lang.Ast.SExpr(
                            Js.Lang.Ast.EAssign(
                                assignTarget,
                                Js.Lang.Ast.EBinary(Js.Lang.Ast.Add, addLeft, Js.Lang.Ast.EVar inputName)))
                        Js.Lang.Ast.SReturn(Some (result yieldValue false))
                    ]
                Some (
                    prefix
                    @ [ Js.Lang.Ast.SVar(
                            stateName,
                            Some (
                                Js.Lang.Ast.EObject [
                                    Js.Lang.Ast.PropName "value", Js.Lang.Ast.ENumber 0.0
                                ]))
                        Js.Lang.Ast.SReturn(
                            Some (
                                Js.Lang.Ast.EObject [
                                    Js.Lang.Ast.PropName "next",
                                    Js.Lang.Ast.EFunction(None, [ inputName ], [ nextBody ])
                                    Js.Lang.Ast.PropName "return",
                                    Js.Lang.Ast.EFunction(None, [ returnName ], closeReturn)
                                    Js.Lang.Ast.PropName "@@1",
                                    Js.Lang.Ast.EFunction(None, [], [ Js.Lang.Ast.SReturn(Some Js.Lang.Ast.EThis) ])
                                ])) ])
            | _ ->
                None

        let buildSequentialIterator () =
            let buildStateIterator prefix nextParameters branches =
                let stateName = freshLocal "baselineGenState" 0
                let returnName = freshLocal "baselineGenReturnValue" 0
                let throwName = freshLocal "baselineGenThrowValue" 0
                let stateCell = Js.Lang.Ast.EVar stateName
                let stateValue = Js.Lang.Ast.EProperty(stateCell, "value")
                let nextBody =
                    (doneReturn, branches |> List.rev)
                    ||> List.fold (fun tail (idx, preStmts, value, done_) ->
                        Js.Lang.Ast.SIf(
                            Js.Lang.Ast.EBinary(
                                Js.Lang.Ast.StrictEq,
                                stateValue,
                                Js.Lang.Ast.ENumber(float idx)),
                            Js.Lang.Ast.SBlock (
                                preStmts
                                @ [ Js.Lang.Ast.SExpr(
                                        Js.Lang.Ast.EAssign(
                                            stateValue,
                                            Js.Lang.Ast.ENumber(float (idx + 1))))
                                    Js.Lang.Ast.SReturn(Some (result value done_)) ]),
                            Some tail))
                Some (
                    prefix
                    @ [ Js.Lang.Ast.SVar(
                            stateName,
                            Some (
                                Js.Lang.Ast.EObject [
                                    Js.Lang.Ast.PropName "value", Js.Lang.Ast.ENumber 0.0
                                ]))
                        Js.Lang.Ast.SReturn(
                            Some (
                                Js.Lang.Ast.EObject [
                                    Js.Lang.Ast.PropName "next",
                                    Js.Lang.Ast.EFunction(None, nextParameters, [ nextBody ])
                                    Js.Lang.Ast.PropName "return",
                                    Js.Lang.Ast.EFunction(
                                        None,
                                        [ returnName ],
                                        [ Js.Lang.Ast.SExpr(
                                            Js.Lang.Ast.EAssign(
                                                stateValue,
                                                Js.Lang.Ast.ENumber 2147483647.0))
                                          Js.Lang.Ast.SReturn(Some (result (Js.Lang.Ast.EVar returnName) true)) ])
                                    Js.Lang.Ast.PropName "throw",
                                    Js.Lang.Ast.EFunction(
                                        None,
                                        [ throwName ],
                                        [ Js.Lang.Ast.SExpr(
                                            Js.Lang.Ast.EAssign(
                                                stateValue,
                                                Js.Lang.Ast.ENumber 2147483647.0))
                                          Js.Lang.Ast.SReturn(Some (result (Js.Lang.Ast.EVar throwName) true)) ])
                                    Js.Lang.Ast.PropName "@@1",
                                    Js.Lang.Ast.EFunction(None, [], [ Js.Lang.Ast.SReturn(Some Js.Lang.Ast.EThis) ])
                                ])) ])

            match body with
            | [ Js.Lang.Ast.STry([ tryYieldStmt ], exnVar, [ catchYieldStmt ], None) ] ->
                match isSimpleYieldStmt tryYieldStmt, isSimpleYieldStmt catchYieldStmt with
                | Some firstYield, Some catchYield ->
                    let stateName = freshLocal "baselineGenState" 0
                    let throwName = freshLocal "baselineGenThrowValue" 0
                    let stateCell = Js.Lang.Ast.EVar stateName
                    let stateValue = Js.Lang.Ast.EProperty(stateCell, "value")
                    let setState value =
                        Js.Lang.Ast.SExpr(
                            Js.Lang.Ast.EAssign(
                                stateValue,
                                Js.Lang.Ast.ENumber(float value)))
                    let nextBody =
                        Js.Lang.Ast.SIf(
                            Js.Lang.Ast.EBinary(
                                Js.Lang.Ast.StrictEq,
                                stateValue,
                                Js.Lang.Ast.ENumber 0.0),
                            Js.Lang.Ast.SBlock [
                                setState 1
                                Js.Lang.Ast.SReturn(Some (result firstYield false))
                            ],
                            Some doneReturn)
                    let throwBody =
                        Js.Lang.Ast.SIf(
                            Js.Lang.Ast.EBinary(
                                Js.Lang.Ast.StrictEq,
                                stateValue,
                                Js.Lang.Ast.ENumber 1.0),
                            Js.Lang.Ast.SBlock [
                                Js.Lang.Ast.SExpr(
                                    Js.Lang.Ast.EAssign(
                                        Js.Lang.Ast.EVar exnVar,
                                        Js.Lang.Ast.EVar throwName))
                                setState 2
                                Js.Lang.Ast.SReturn(Some (result catchYield false))
                            ],
                            Some (
                                Js.Lang.Ast.SBlock [
                                    setState 2147483647
                                    Js.Lang.Ast.SReturn(Some (result (Js.Lang.Ast.EVar throwName) true))
                                ]))
                    Some [
                        Js.Lang.Ast.SVar(exnVar, None)
                        Js.Lang.Ast.SVar(
                            stateName,
                            Some (
                                Js.Lang.Ast.EObject [
                                    Js.Lang.Ast.PropName "value", Js.Lang.Ast.ENumber 0.0
                                ]))
                        Js.Lang.Ast.SReturn(
                            Some (
                                Js.Lang.Ast.EObject [
                                    Js.Lang.Ast.PropName "next",
                                    Js.Lang.Ast.EFunction(None, [], [ nextBody ])
                                    Js.Lang.Ast.PropName "throw",
                                    Js.Lang.Ast.EFunction(None, [ throwName ], [ throwBody ])
                                    Js.Lang.Ast.PropName "@@1",
                                    Js.Lang.Ast.EFunction(None, [], [ Js.Lang.Ast.SReturn(Some Js.Lang.Ast.EThis) ])
                                ]))
                    ]
                | _ ->
                    None
            | Js.Lang.Ast.SVar(captureName, Some(Js.Lang.Ast.EYield firstYield)) :: rest ->
                let restYields = rest |> List.map isSimpleYieldStmt
                if restYields |> List.forall Option.isSome then
                    let inputName = freshLocal "baselineGenInput" 0
                    let branches =
                        (0, [], firstYield, false)
                        :: (restYields
                            |> List.mapi (fun idx value ->
                                let pre =
                                    if idx = 0 then
                                        [ Js.Lang.Ast.SExpr(
                                            Js.Lang.Ast.EAssign(
                                                Js.Lang.Ast.EVar captureName,
                                                Js.Lang.Ast.EVar inputName)) ]
                                    else
                                        []
                                idx + 1, pre, value.Value, false))
                    buildStateIterator [ Js.Lang.Ast.SVar(captureName, None) ] [ inputName ] branches
                else
                    None
            | _ ->
                let simpleYieldValues, terminalReturn =
                    match List.rev body with
                    | Js.Lang.Ast.SReturn value :: revPrefix ->
                        let prefixYields = revPrefix |> List.rev |> List.map isSimpleYieldStmt
                        prefixYields, value
                    | _ ->
                        body |> List.map isSimpleYieldStmt, None
                if simpleYieldValues |> List.forall Option.isSome then
                    let terminalBranches =
                        match terminalReturn with
                        | Some returnValue -> [ simpleYieldValues.Length, [], returnValue, true ]
                        | None -> []
                    let yieldBranches =
                        simpleYieldValues
                        |> List.mapi (fun idx value -> idx, [], value.Value, false)
                    buildStateIterator [] [] (yieldBranches @ terminalBranches)
                else
                    None

        match body with
        | [ Js.Lang.Ast.SFor(init, Some cond, Some incr, loopBody) ] ->
            buildLoopIterator (init |> Option.toList) cond (Js.Lang.Ast.SBlock [ loopBody; Js.Lang.Ast.SExpr incr ])
            |> Option.orElseWith buildSequentialIterator
        | _ ->
            let rec splitLastWhile suffixRev revBody =
                match revBody with
                | [] -> None
                | Js.Lang.Ast.SWhile(cond, loopBody) :: prefixRev ->
                    Some(List.rev prefixRev, cond, loopBody, List.rev suffixRev)
                | stmt :: rest ->
                    splitLastWhile (stmt :: suffixRev) rest
            let loopReplacement =
                match splitLastWhile [] (List.rev body) with
                | Some(prefix, cond, loopBody, []) ->
                    buildLoopIterator prefix cond loopBody
                    |> Option.orElseWith (fun () -> buildYieldAssignmentLoopIterator prefix cond loopBody)
                | Some(prefix, cond, loopBody, suffix) ->
                    buildLoopThenSequentialIterator prefix cond loopBody suffix
                | None ->
                    None
            loopReplacement |> Option.orElseWith buildSequentialIterator

    let mutable ordinal = 0
    let desugaredGeneratorNames = System.Collections.Generic.HashSet<string>()
    let nextOrdinal () =
        let value = ordinal
        ordinal <- ordinal + 1
        value

    let rec rewriteExpr expr =
        match expr with
        | Js.Lang.Ast.ECall(
            Js.Lang.Ast.EProperty(Js.Lang.Ast.EVar "Array", "isArray"),
            [ Js.Lang.Ast.ECall(Js.Lang.Ast.EVar calleeName, []) ])
            when desugaredGeneratorNames.Contains calleeName ->
            Js.Lang.Ast.EBool false
        | Js.Lang.Ast.EGeneratorFunction(nameOpt, parameters, body) ->
            match tryBuildIteratorFunction (nextOrdinal ()) parameters body with
            | Some replacement ->
                match nameOpt with
                | Some name -> desugaredGeneratorNames.Add name |> ignore
                | None -> ()
                Js.Lang.Ast.EFunction(nameOpt, parameters, replacement)
            | None -> expr
        | Js.Lang.Ast.EBinary(op, a, b) -> Js.Lang.Ast.EBinary(op, rewriteExpr a, rewriteExpr b)
        | Js.Lang.Ast.EAssign(a, b) -> Js.Lang.Ast.EAssign(rewriteExpr a, rewriteExpr b)
        | Js.Lang.Ast.ECompoundAssign(op, a, b) -> Js.Lang.Ast.ECompoundAssign(op, rewriteExpr a, rewriteExpr b)
        | Js.Lang.Ast.EIndex(a, b) -> Js.Lang.Ast.EIndex(rewriteExpr a, rewriteExpr b)
        | Js.Lang.Ast.EUnary(op, e) -> Js.Lang.Ast.EUnary(op, rewriteExpr e)
        | Js.Lang.Ast.EProperty(obj, name) -> Js.Lang.Ast.EProperty(rewriteExpr obj, name)
        | Js.Lang.Ast.ECall(fn, args) -> Js.Lang.Ast.ECall(rewriteExpr fn, args |> List.map rewriteExpr)
        | Js.Lang.Ast.ENew(fn, args) -> Js.Lang.Ast.ENew(rewriteExpr fn, args |> List.map rewriteExpr)
        | Js.Lang.Ast.EObject props ->
            Js.Lang.Ast.EObject(
                props
                |> List.map (fun (key, value) ->
                    let key' =
                        match key with
                        | Js.Lang.Ast.PropExpr keyExpr -> Js.Lang.Ast.PropExpr(rewriteExpr keyExpr)
                        | _ -> key
                    key', rewriteExpr value))
        | Js.Lang.Ast.EArray items -> Js.Lang.Ast.EArray(items |> List.map rewriteExpr)
        | Js.Lang.Ast.ETernary(c, t, f) -> Js.Lang.Ast.ETernary(rewriteExpr c, rewriteExpr t, rewriteExpr f)
        | Js.Lang.Ast.EFunction(nameOpt, parameters, body) ->
            Js.Lang.Ast.EFunction(nameOpt, parameters, body |> List.map rewriteStmt)
        | Js.Lang.Ast.EAsyncFunction(nameOpt, parameters, body) ->
            Js.Lang.Ast.EAsyncFunction(nameOpt, parameters, body |> List.map rewriteStmt)
        | Js.Lang.Ast.EArrowFunction(parameters, body) ->
            Js.Lang.Ast.EArrowFunction(parameters, body |> List.map rewriteStmt)
        | Js.Lang.Ast.ETemplateLiteral(parts, exprs) ->
            Js.Lang.Ast.ETemplateLiteral(parts, exprs |> List.map rewriteExpr)
        | Js.Lang.Ast.EComma items -> Js.Lang.Ast.EComma(items |> List.map rewriteExpr)
        | Js.Lang.Ast.ESpread item -> Js.Lang.Ast.ESpread(rewriteExpr item)
        | Js.Lang.Ast.EBuiltinCall(name, args) -> Js.Lang.Ast.EBuiltinCall(name, args |> List.map rewriteExpr)
        | _ -> expr
    and rewriteStmt stmt =
        match stmt with
        | Js.Lang.Ast.SGeneratorFunction(name, parameters, body) ->
            match tryBuildIteratorFunction (nextOrdinal ()) parameters body with
            | Some replacement ->
                desugaredGeneratorNames.Add name |> ignore
                let yieldValues = body |> List.map isSimpleYieldStmt
                if yieldValues |> List.forall Option.isSome then
                    desugaredGeneratorYieldValues.[name] <- yieldValues |> List.map Option.get
                Js.Lang.Ast.SFunction(name, parameters, replacement)
            | None -> stmt
        | Js.Lang.Ast.SExpr expr -> Js.Lang.Ast.SExpr(rewriteExpr expr)
        | Js.Lang.Ast.SVar(name, init) -> Js.Lang.Ast.SVar(name, init |> Option.map rewriteExpr)
        | Js.Lang.Ast.SLet(name, init) -> Js.Lang.Ast.SLet(name, init |> Option.map rewriteExpr)
        | Js.Lang.Ast.SConst(name, init) -> Js.Lang.Ast.SConst(name, rewriteExpr init)
        | Js.Lang.Ast.SBlock body -> Js.Lang.Ast.SBlock(body |> List.map rewriteStmt)
        | Js.Lang.Ast.SSeq body -> Js.Lang.Ast.SSeq(body |> List.map rewriteStmt)
        | Js.Lang.Ast.SIf(cond, thn, els) ->
            Js.Lang.Ast.SIf(rewriteExpr cond, rewriteStmt thn, els |> Option.map rewriteStmt)
        | Js.Lang.Ast.SWhile(cond, body) -> Js.Lang.Ast.SWhile(rewriteExpr cond, rewriteStmt body)
        | Js.Lang.Ast.SDoWhile(body, cond) -> Js.Lang.Ast.SDoWhile(rewriteStmt body, rewriteExpr cond)
        | Js.Lang.Ast.SFor(init, cond, step, body) ->
            Js.Lang.Ast.SFor(init |> Option.map rewriteStmt, cond |> Option.map rewriteExpr, step |> Option.map rewriteExpr, rewriteStmt body)
        | Js.Lang.Ast.SForIn(decl, obj, body) -> Js.Lang.Ast.SForIn(decl, rewriteExpr obj, rewriteStmt body)
        | Js.Lang.Ast.SForOf(decl, obj, body) -> Js.Lang.Ast.SForOf(decl, rewriteExpr obj, rewriteStmt body)
        | Js.Lang.Ast.SFunction(name, parameters, body) ->
            Js.Lang.Ast.SFunction(name, parameters, body |> List.map rewriteStmt)
        | Js.Lang.Ast.SAsyncFunction(name, parameters, body) ->
            Js.Lang.Ast.SAsyncFunction(name, parameters, body |> List.map rewriteStmt)
        | Js.Lang.Ast.SReturn value -> Js.Lang.Ast.SReturn(value |> Option.map rewriteExpr)
        | Js.Lang.Ast.SThrow value -> Js.Lang.Ast.SThrow(rewriteExpr value)
        | Js.Lang.Ast.STry(body, exnVar, handler, cleanup) ->
            Js.Lang.Ast.STry(
                body |> List.map rewriteStmt,
                exnVar,
                handler |> List.map rewriteStmt,
                cleanup |> Option.map (List.map rewriteStmt))
        | Js.Lang.Ast.SSwitch(expr, cases) ->
            Js.Lang.Ast.SSwitch(
                rewriteExpr expr,
                cases
                |> List.map (fun case ->
                    { case with
                        Test = case.Test |> Option.map rewriteExpr
                        Body = case.Body |> List.map rewriteStmt }))
        | Js.Lang.Ast.SWith(expr, body) -> Js.Lang.Ast.SWith(rewriteExpr expr, body |> List.map rewriteStmt)
        | Js.Lang.Ast.SExport(Js.Lang.Ast.ExportDecl decl) -> Js.Lang.Ast.SExport(Js.Lang.Ast.ExportDecl(rewriteStmt decl))
        | Js.Lang.Ast.SExportDefault expr -> Js.Lang.Ast.SExportDefault(rewriteExpr expr)
        | _ -> stmt

    program |> List.map rewriteStmt

let private preserveFinalTryCompletionForBaseline (program: Js.Lang.Ast.Program) =
    let rec exprNames expr =
        let unionMany sets = sets |> List.fold Set.union Set.empty
        match expr with
        | Js.Lang.Ast.EVar name -> Set.singleton name
        | Js.Lang.Ast.EBinary(_, a, b)
        | Js.Lang.Ast.EIndex(a, b)
        | Js.Lang.Ast.EAssign(a, b)
        | Js.Lang.Ast.ECompoundAssign(_, a, b) -> Set.union (exprNames a) (exprNames b)
        | Js.Lang.Ast.EUnary(_, value)
        | Js.Lang.Ast.EProperty(value, _)
        | Js.Lang.Ast.EAwait value
        | Js.Lang.Ast.EYield value
        | Js.Lang.Ast.EYieldStar value
        | Js.Lang.Ast.ESpread value -> exprNames value
        | Js.Lang.Ast.ECall(fn, args)
        | Js.Lang.Ast.ENew(fn, args) -> unionMany (exprNames fn :: (args |> List.map exprNames))
        | Js.Lang.Ast.EObject props ->
            props
            |> List.map (fun (key, value) ->
                let keyNames =
                    match key with
                    | Js.Lang.Ast.PropExpr keyExpr -> exprNames keyExpr
                    | _ -> Set.empty
                Set.union keyNames (exprNames value))
            |> unionMany
        | Js.Lang.Ast.EArray items
        | Js.Lang.Ast.EComma items -> items |> List.map exprNames |> unionMany
        | Js.Lang.Ast.ETernary(cond, thn, els) -> unionMany [ exprNames cond; exprNames thn; exprNames els ]
        | Js.Lang.Ast.EFunction(nameOpt, parameters, body)
        | Js.Lang.Ast.EAsyncFunction(nameOpt, parameters, body)
        | Js.Lang.Ast.EGeneratorFunction(nameOpt, parameters, body) ->
            unionMany [
                nameOpt |> Option.map Set.singleton |> Option.defaultValue Set.empty
                parameters |> Set.ofList
                stmtListNames body
            ]
        | Js.Lang.Ast.EArrowFunction(parameters, body) ->
            Set.union (parameters |> Set.ofList) (stmtListNames body)
        | Js.Lang.Ast.ETemplateLiteral(_, exprs) -> exprs |> List.map exprNames |> unionMany
        | Js.Lang.Ast.EBuiltinCall(_, args) -> args |> List.map exprNames |> unionMany
        | _ -> Set.empty
    and stmtNames stmt =
        let unionMany sets = sets |> List.fold Set.union Set.empty
        match stmt with
        | Js.Lang.Ast.SVar(name, init)
        | Js.Lang.Ast.SLet(name, init) ->
            Set.add name (init |> Option.map exprNames |> Option.defaultValue Set.empty)
        | Js.Lang.Ast.SConst(name, init) -> Set.add name (exprNames init)
        | Js.Lang.Ast.SExpr expr
        | Js.Lang.Ast.SThrow expr
        | Js.Lang.Ast.SExportDefault expr -> exprNames expr
        | Js.Lang.Ast.SReturn value -> value |> Option.map exprNames |> Option.defaultValue Set.empty
        | Js.Lang.Ast.SBlock body
        | Js.Lang.Ast.SSeq body
        | Js.Lang.Ast.SWith(_, body) -> stmtListNames body
        | Js.Lang.Ast.SIf(cond, thn, els) ->
            unionMany [ exprNames cond; stmtNames thn; els |> Option.map stmtNames |> Option.defaultValue Set.empty ]
        | Js.Lang.Ast.SWhile(cond, body) -> Set.union (exprNames cond) (stmtNames body)
        | Js.Lang.Ast.SDoWhile(body, cond) -> Set.union (stmtNames body) (exprNames cond)
        | Js.Lang.Ast.SFor(init, cond, incr, body) ->
            unionMany [
                init |> Option.map stmtNames |> Option.defaultValue Set.empty
                cond |> Option.map exprNames |> Option.defaultValue Set.empty
                incr |> Option.map exprNames |> Option.defaultValue Set.empty
                stmtNames body
            ]
        | Js.Lang.Ast.SForIn(decl, obj, body)
        | Js.Lang.Ast.SForOf(decl, obj, body) ->
            let name =
                match decl with
                | Js.Lang.Ast.ForVar n
                | Js.Lang.Ast.ForLet n
                | Js.Lang.Ast.ForConst n
                | Js.Lang.Ast.ForExisting n -> n
            unionMany [ Set.singleton name; exprNames obj; stmtNames body ]
        | Js.Lang.Ast.SFunction(name, parameters, body)
        | Js.Lang.Ast.SAsyncFunction(name, parameters, body)
        | Js.Lang.Ast.SGeneratorFunction(name, parameters, body) ->
            unionMany [ Set.singleton name; parameters |> Set.ofList; stmtListNames body ]
        | Js.Lang.Ast.STry(body, exnVar, handler, cleanup) ->
            unionMany [ stmtListNames body; Set.singleton exnVar; stmtListNames handler; cleanup |> Option.map stmtListNames |> Option.defaultValue Set.empty ]
        | Js.Lang.Ast.SSwitch(expr, cases) ->
            unionMany (
                exprNames expr ::
                (cases |> List.map (fun case -> Set.union (case.Test |> Option.map exprNames |> Option.defaultValue Set.empty) (stmtListNames case.Body))))
        | Js.Lang.Ast.SLabel(name, inner) -> Set.add name (stmtNames inner)
        | Js.Lang.Ast.SExport(Js.Lang.Ast.ExportDecl decl) -> stmtNames decl
        | _ -> Set.empty
    and stmtListNames stmts =
        stmts |> List.map stmtNames |> List.fold Set.union Set.empty
    let rec fresh reserved attempt =
        let candidate = sprintf "baselineTryResult_%d" attempt
        if Set.contains candidate reserved then fresh reserved (attempt + 1) else candidate
    let assignFinalExpr temp body =
        match List.rev body with
        | Js.Lang.Ast.SExpr expr :: revLeading ->
            (List.rev revLeading) @ [ Js.Lang.Ast.SExpr(Js.Lang.Ast.EAssign(Js.Lang.Ast.EVar temp, expr)) ]
        | _ -> body
    match List.rev program with
    | Js.Lang.Ast.STry(tryBody, exnVar, catchBody, None) :: revLeading ->
        let temp = fresh (stmtListNames program) 0
        (List.rev revLeading)
        @ [ Js.Lang.Ast.SVar(temp, None)
            Js.Lang.Ast.STry(assignFinalExpr temp tryBody, exnVar, assignFinalExpr temp catchBody, None)
            Js.Lang.Ast.SExpr(Js.Lang.Ast.EVar temp) ]
    | _ ->
        program

let private compileAstViaHlPath
    (allowGlobalConstFold: bool)
    (directOptimizing: bool)
    (jit: JitCompiler)
    (compileShapes: Js.Object.Shape.ShapeRegistry)
    (ast: Js.Lang.Ast.Program)
    : CompiledFuncWithHeap =
    let backend = X64Backend() :> IBackend
    let prog =
        Js.Compile.JsToHL.compileProgramToIRWithRegistryWithOptions
            allowGlobalConstFold
            directOptimizing
            compileShapes
            ast
        |> seedFrontendInlineCaches compileShapes
    syncShapeTable compileShapes
    let addr = compileProgramToMachineCode backend jit prog
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

/// Compile JS source with functions through the HL/CPS optimizing pipeline.
/// Escaping functions are deferred (lazy stubs installed) when above threshold; otherwise compiled eagerly.
let private compileWithFunctionsCoreHlCps (allowGlobalConstFold: bool) (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    activeLazyJit <- Some jit
    let swTotal = System.Diagnostics.Stopwatch.StartNew()
    let logHlCpsStage (stage: string) =
        eprintfn "[hl-cps-compile] %s at %dms (len=%d)" stage swTotal.ElapsedMilliseconds source.Length
    let compileShapes = createCompileShapeRegistry ()
    let backend = X64Backend() :> IBackend
    logHlCpsStage "before-parse"
    let ast = parse source
    logHlCpsStage "after-parse"
    let directOptimizing = (not useBaselineJIT) && directOptimizingEntryEnabled ()
    let preferBuiltinNamedGet = directOptimizing
    logHlCpsStage "before-jsir-probe"
    let jsIrProgOpt = compileProgramViaJsIrIfEnabled allowGlobalConstFold source ast
    logHlCpsStage (sprintf "after-jsir-probe jsir=%b" jsIrProgOpt.IsSome)
    if jsIrProgOpt.IsSome then
        let preview =
            if source.Length <= 220 then source
            else source.Substring(0, 220) + "..."
        eprintfn "[jsir] source=%s" (preview.Replace("\n", "\\n").Replace("\r", "\\r"))
    let compileViaAst () =
        Js.Compile.JsToHL.compileProgramToIRWithRegistryWithOptions
            allowGlobalConstFold
            preferBuiltinNamedGet
            compileShapes
            ast
        |> seedFrontendInlineCaches compileShapes
    let compileViaAstFallback reason =
        eprintfn "[jsir] fallback to JsToHL at HL lowering: %s" reason
        compileViaAst ()
    let prog = lazy (
        try
            match jsIrProgOpt with
            | Some jsIr ->
                let options =
                    { Js.Compile.JsIRToHL.defaultCompileOptions with
                        AllowGlobalConstFold = allowGlobalConstFold
                        PreferBuiltinNamedGet = preferBuiltinNamedGet }
                Js.Compile.JsIRToHL.compileProgramWithOptions options jsIr
                |> seedFrontendInlineCaches compileShapes
            | None ->
                compileViaAst ()
        with
        | :? Js.Compile.JsAstToJsIR.UnsupportedJsIrLowering as ex ->
            compileViaAstFallback ex.Message
        | :? Js.Compile.JsIRToHL.UnsupportedJsIrToHl as ex ->
            compileViaAstFallback ex.Message)
    syncShapeTable compileShapes

    funcNameToFtIdx.Clear()
    ftIdxToName.Clear()
    ftIdxToDebugInfo.Clear()
    ftIdxToPatchedAddr.Clear()
    compiledFunctions.Clear()
    compiledFtIndices.Clear()
    savedDeferredBodies.Clear()
    savedNonEscapingBindings.Clear()
    savedAllBindingsByName.Clear()
    savedDeferredLowProgram <- None
    savedDeferredCfgProgram <- None
    savedDeferredFunctionsByName <- Map.empty
    savedDeferredCfgFunctionsByName <- Map.empty
    savedDeferredLowNameByFtIdx.Clear()
    savedDeferredCfgNameByFtIdx.Clear()
    savedDeferredFunctionsByFtIdx <- Map.empty
    savedDeferredCfgFunctionsByFtIdx <- Map.empty
    savedDeferredDirectCallees <- Map.empty
    savedDeferredCfgDirectCallees <- Map.empty
    savedDeferredDirectCalleesByFtIdx <- Map.empty
    savedDeferredCfgDirectCalleesByFtIdx <- Map.empty
    savedDeferredHlDirectCallees <- Map.empty
    savedAllHlDirectCallees <- Map.empty
    savedAllHlDeps <- Map.empty
    savedDeferredLinearityFtIndices.Clear()
    savedDeferredCfgFtIndices.Clear()
    deferredFunctionNames.Clear()
    lazyStubAddrByFtIdx.Clear()
    lazyCallCount <- 0
    if lazyCompileCounterAddr <> 0n then
        Marshal.WriteInt64(lazyCompileCounterAddr, 0L)

    logHlCpsStage "before-ft-indices"
    let ftIndices = Js.Compile.JsToHL.getLastFuncTableIndices()
    logHlCpsStage (sprintf "after-ft-indices count=%d" ftIndices.Count)
    let ftIndexList = ftIndices |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Seq.toList
    if System.Environment.GetEnvironmentVariable("JS_TRACE_RUNTIME_SOURCE_FT") = "1" then
        let preview =
            if source.Length <= 180 then source
            else source.Substring(0, 180) + "..."
        eprintfn "[runtime-ft] source=%s" (preview.Replace("\n", "\\n").Replace("\r", "\\r"))
        for (name, idx) in ftIndexList |> List.sortBy snd do
            eprintfn "[runtime-ft]   ftIdx=%d name=%s" idx name
    for (name, idx) in ftIndexList do
        funcNameToFtIdx.[name] <- idx
        recordFuncTableName idx name

    lazyCompilations <- lazyCompilations + 1

    logHlCpsStage "before-prog-force-main"
    let forcedProg = prog.Force()
    logHlCpsStage "after-prog-force-main"

    // Identify top-level IR function bindings and the subset with FuncTable entries (escaping).
    let allBindings =
        match forcedProg.Main with
        | HL.LetRec(bindings, _) -> bindings
        | _ -> []
    let allBindingNames = allBindings |> List.map (fun (name, _, _, _) -> Id.toLabel name) |> Set.ofList
    let totalIrFunctions = allBindings.Length
    let largeSource = source.Length >= 500_000
    let directOptimizing = (not useBaselineJIT) && directOptimizingEntryEnabled ()
    let lazyThreshold = if largeSource then 0 else getLazyThreshold ()
    let lowSnapshotRequested = useLowSnapshotLazy ()
    let strictInitReachable = useStrictInitReachable ()
    let preseedAll = ftIndexList
    let lowSnapshotLazy =
        if totalIrFunctions = 0 then largeSource || lazyThreshold = 0 || ftIndexList.Length > 256
        elif lowSnapshotRequested then true
        else totalIrFunctions > 256
    if not lowSnapshotRequested && lowSnapshotLazy then
        eprintfn "[lazy] forcing lowSnapshot for large module (bindings=%d ft=%d)" totalIrFunctions ftIndexList.Length
    if largeSource && directOptimizing then
        eprintfn "[lazy] forcing low-snapshot lazy mode for large source (%d chars)" source.Length
    eprintfn "[lazy] config: threshold=%d lowSnapshot=%b totalBindings=%d ft=%d largeSource=%b" lazyThreshold lowSnapshotLazy totalIrFunctions ftIndexList.Length largeSource
    let bindingCallees =
        allBindings
        |> List.map (fun (name, _, _, body) -> (Id.toLabel name, collectDirectCalleesInHLExpr body))
        |> Map.ofList
    let bindingDeps =
        allBindings
        |> List.map (fun (name, _, _, body) ->
            let nameLabel = Id.toLabel name
            let callDeps = collectDirectCalleesInHLExpr body
            let refDeps =
                collectVarRefsInHLExpr body
                |> Set.filter (fun v -> Set.contains v allBindingNames)
            (nameLabel, Set.union callDeps refDeps |> Set.remove nameLabel))
        |> Map.ofList
    for b in allBindings do
        let (name, _, _, _) = b
        savedAllBindingsByName.[Id.toLabel name] <- b
    savedAllHlDirectCallees <- bindingCallees
    savedAllHlDeps <- bindingDeps
    logHlCpsStage (sprintf "after-binding-metadata bindings=%d" totalIrFunctions)
    let hlMainReachable = collectHLReachableFromMain forcedProg.Main bindingDeps allBindingNames
    logHlCpsStage (sprintf "after-hl-main-reachable count=%d" hlMainReachable.Count)
    let deferredLowSnapshotOpt, deferredLinearityFtOpt, deferredCfgSnapshotOpt, deferredCfgFtOpt, directCallReachable =
        if lowSnapshotLazy then
            let swSnapshot = System.Diagnostics.Stopwatch.StartNew()
            if totalIrFunctions = 0 && not largeSource then
                eprintfn "[lazy] building cfg snapshot..."
                let (deferredCfgSnapshot, deferredCfgFt) = buildDeferredCfgSnapshot forcedProg preseedAll
                eprintfn "[lazy] cfg snapshot built in %dms (functions=%d)"
                    swSnapshot.ElapsedMilliseconds deferredCfgSnapshot.Functions.Length
                (None, None, Some deferredCfgSnapshot, Some deferredCfgFt, collectActuallyCalledCfgFromMain deferredCfgSnapshot)
            else
                eprintfn "[lazy] building low snapshot..."
                let (deferredLowSnapshot, deferredLinearityFt) = buildDeferredLowSnapshot jit forcedProg preseedAll
                eprintfn "[lazy] low snapshot built in %dms (functions=%d)" swSnapshot.ElapsedMilliseconds deferredLowSnapshot.Functions.Length
                (Some deferredLowSnapshot, Some deferredLinearityFt, None, None, collectDirectCallReachableFromMain deferredLowSnapshot)
        else
            (None, None, None, None, hlMainReachable)
    logHlCpsStage (sprintf "after-deferred-snapshot direct=%d" directCallReachable.Count)
    let initReachable =
        if strictInitReachable then Set.union directCallReachable hlMainReachable
        else directCallReachable
    let rawDeferrableNames =
        if totalIrFunctions > 0 then
            ftIndexList
            |> Seq.map fst
            |> Seq.filter (fun name -> Set.contains name allBindingNames && not (Set.contains name initReachable))
            |> Set.ofSeq
        else
            match deferredLinearityFtOpt, deferredCfgFtOpt with
            | Some deferredLinearityFt, _ ->
                deferredLinearityFt
                |> Seq.filter (fun (lowName, _) -> not (Set.contains lowName initReachable))
                |> Seq.map fst
                |> Set.ofSeq
            | None, Some deferredCfgFt ->
                deferredCfgFt
                |> Seq.filter (fun (name, _) -> not (Set.contains name initReachable))
                |> Seq.map fst
                |> Set.ofSeq
            | None, None -> Set.empty
    let deferrableNames =
        if totalIrFunctions > 0 && rawDeferrableNames.Count = totalIrFunctions then
            Set.empty
        else
            rawDeferrableNames
    let deferrableCount = deferrableNames.Count
    let eagerCount = max 0 (totalIrFunctions - deferrableCount)

    lazyTotalIRFunctions <- totalIrFunctions
    lazyEagerCount <- eagerCount
    lazyDeferrableCount <- deferrableCount
    eprintfn "[lazy] threshold=%d total=%d eager=%d deferrable=%d lowReachable=%d hlReachable=%d initReachable=%d strictInit=%b (funcTable=%d)"
        lazyThreshold totalIrFunctions eagerCount deferrableCount directCallReachable.Count hlMainReachable.Count initReachable.Count strictInitReachable ftIndices.Count

    if deferrableCount < lazyThreshold then
        LowerToLowIR.preseedIndices <- ftIndexList
        let addr = compileProgramToMachineCode backend jit (prog.Force())
        lazyEagerBytes <- lastMainModuleCodeSize
        lazyDeferredBytes <- 0
        lazyDeferredModules <- 0
        Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)
    else
        for name in deferrableNames do deferredFunctionNames.Add(name) |> ignore
        match deferredLowSnapshotOpt, deferredLinearityFtOpt, deferredCfgSnapshotOpt, deferredCfgFtOpt with
            | Some deferredLowSnapshot, Some deferredLinearityFt, _, _ ->
                let deferredSnapshot = { deferredLowSnapshot with Main = Low.Return(Low.Lit(int64 Js.Value.Tagged.jsUndefined)) }
                savedDeferredLowProgram <- Some deferredSnapshot
                let (funcsByName, calleesByName) = buildDeferredCallGraph deferredSnapshot
                savedDeferredFunctionsByName <- funcsByName
                savedDeferredDirectCallees <- calleesByName
                savedDeferredLinearityFtIndices.Clear()
                savedDeferredLowNameByFtIdx.Clear()
                for (name, idx) in deferredLinearityFt do
                    savedDeferredLinearityFtIndices.[name] <- idx
                    savedDeferredLowNameByFtIdx.[idx] <- name
                let ftIdxByLowName = deferredLinearityFt |> Map.ofList
                savedDeferredFunctionsByFtIdx <-
                    funcsByName
                    |> Map.toList
                    |> List.choose (fun (name, f) ->
                        match Map.tryFind name ftIdxByLowName with
                        | Some ftIdx -> Some (ftIdx, f)
                        | None -> None)
                    |> Map.ofList
                savedDeferredDirectCalleesByFtIdx <-
                    calleesByName
                    |> Map.toList
                    |> List.choose (fun (name, callees) ->
                        match Map.tryFind name ftIdxByLowName with
                        | None -> None
                        | Some ftIdx ->
                            let calleeFt =
                                callees
                                |> Seq.choose (fun callee -> Map.tryFind callee ftIdxByLowName)
                                |> Set.ofSeq
                            Some (ftIdx, calleeFt))
                    |> Map.ofList
            | None, None, Some deferredCfgSnapshot, Some deferredCfgFt ->
                savedDeferredCfgProgram <- Some deferredCfgSnapshot
                let (funcsByName, calleesByName) = buildDeferredCfgCallGraph deferredCfgSnapshot
                savedDeferredCfgFunctionsByName <- funcsByName
                savedDeferredCfgDirectCallees <- calleesByName
                savedDeferredCfgFtIndices.Clear()
                savedDeferredCfgNameByFtIdx.Clear()
                for (name, idx) in deferredCfgFt do
                    savedDeferredCfgFtIndices.[name] <- idx
                    savedDeferredCfgNameByFtIdx.[idx] <- name
                let ftIdxByCfgName = deferredCfgFt |> Map.ofList
                savedDeferredCfgFunctionsByFtIdx <-
                    funcsByName
                    |> Map.toList
                    |> List.choose (fun (name, f) ->
                        match Map.tryFind name ftIdxByCfgName with
                        | Some ftIdx -> Some (ftIdx, f)
                        | None -> None)
                    |> Map.ofList
                savedDeferredCfgDirectCalleesByFtIdx <-
                    calleesByName
                    |> Map.toList
                    |> List.choose (fun (name, callees) ->
                        match Map.tryFind name ftIdxByCfgName with
                        | None -> None
                        | Some ftIdx ->
                            let calleeFt =
                                callees
                                |> Seq.choose (fun callee -> Map.tryFind callee ftIdxByCfgName)
                                |> Set.ofSeq
                            Some (ftIdx, calleeFt))
                    |> Map.ofList
            | _ ->
                savedDeferredLowProgram <- None
                savedDeferredCfgProgram <- None
                savedDeferredFunctionsByName <- Map.empty
                savedDeferredCfgFunctionsByName <- Map.empty
                savedDeferredLowNameByFtIdx.Clear()
                savedDeferredCfgNameByFtIdx.Clear()
                savedDeferredFunctionsByFtIdx <- Map.empty
                savedDeferredCfgFunctionsByFtIdx <- Map.empty
                savedDeferredDirectCallees <- Map.empty
                savedDeferredCfgDirectCallees <- Map.empty
                savedDeferredDirectCalleesByFtIdx <- Map.empty
                savedDeferredCfgDirectCalleesByFtIdx <- Map.empty
                savedDeferredLinearityFtIndices.Clear()
                savedDeferredCfgFtIndices.Clear()

        let stubbedProg =
            match prog.Force().Main with
            | HL.LetRec(bindings, body) ->
                let mutable eagerCount = 0
                let stubbedBindings = bindings |> List.map (fun ((name, parms, rest, expr) as binding) ->
                    let nameLabel = Id.toLabel name
                    if Set.contains nameLabel deferrableNames then
                        savedDeferredBodies.[nameLabel] <- binding
                        let bodyFreeVars = HL.freeVars expr
                        let paramSet = Set.ofList parms
                        let paramSet = match rest with Some r -> Set.add r paramSet | None -> paramSet
                        let captureVars = Set.difference bodyFreeVars paramSet |> Set.toList
                        let stubBody =
                            captureVars |> List.fold (fun acc v -> HL.Seq(HL.Var v, acc)) (HL.Lit(HL.LInt 3L))
                        (name, parms, rest, stubBody)
                    else
                        savedNonEscapingBindings.Add(binding)
                        eagerCount <- eagerCount + 1
                        binding
                )
                eprintfn "[lazy] %d total IR functions: %d eager, %d deferrable"
                    (List.length bindings) eagerCount savedDeferredBodies.Count
                { HL.Main = HL.LetRec(stubbedBindings, body) }
            | _ ->
                prog.Force()

        let deferredNameSet = deferredFunctionNames |> Seq.toList |> Set.ofList
        savedDeferredHlDirectCallees <-
            savedDeferredBodies
            |> Seq.map (fun kv ->
                let (name, _, _, expr) = kv.Value
                let nameLabel = Id.toLabel name
                let callees =
                    collectDirectCalleesInHLExpr expr
                    |> Set.filter (fun callee -> Set.contains callee deferredNameSet)
                (nameLabel, callees))
            |> Map.ofSeq

        let addr =
            match totalIrFunctions, deferredLowSnapshotOpt, deferredLinearityFtOpt, deferredCfgSnapshotOpt, deferredCfgFtOpt with
            | 0, Some deferredLowSnapshot, Some deferredLinearityFt, _, _ ->
                let initLowFunctions =
                    deferredLowSnapshot.Functions
                    |> List.filter (fun f -> Set.contains f.Name initReachable)
                let initLowProg =
                    { deferredLowSnapshot with Functions = initLowFunctions }
                let (codeBase, labelOffsets, codeSize) = compileLowProgramModule jit initLowProg
                lazyEagerBytes <- codeSize
                for (lowName, ftIdx) in deferredLinearityFt do
                    if Set.contains lowName initReachable then
                        match Map.tryFind lowName labelOffsets with
                        | Some byteOffset -> patchFuncTable ftIdx (int64 codeBase + int64 byteOffset)
                        | None -> ()
                codeBase
            | 0, None, None, Some deferredCfgSnapshot, Some deferredCfgFt ->
                let initCfgFunctions =
                    deferredCfgSnapshot.Functions
                    |> List.filter (fun f -> Set.contains (Id.toLabel f.Name) initReachable)
                let initCfgProg =
                    { deferredCfgSnapshot with Functions = initCfgFunctions }
                let (initLowProg, loweredFt) = lowerCfgModuleToLow jit initCfgProg deferredCfgFt
                let (codeBase, labelOffsets, codeSize) = compileLowProgramModule jit initLowProg
                lazyEagerBytes <- codeSize
                let loweredFtMap = loweredFt |> Map.ofList
                for (name, ftIdx) in deferredCfgFt do
                    if Set.contains name initReachable then
                        let effectiveFtIdx =
                            match Map.tryFind name loweredFtMap with
                            | Some loweredIdx -> loweredIdx
                            | None -> ftIdx
                        match Map.tryFind name labelOffsets with
                        | Some byteOffset -> patchFuncTable effectiveFtIdx (int64 codeBase + int64 byteOffset)
                        | None -> ()
                codeBase
            | _ ->
                LowerToLowIR.preseedIndices <- ftIndexList
                let codeBase = compileMainOnlyModule backend jit stubbedProg
                lazyEagerBytes <- lastMainModuleCodeSize
                codeBase

        if savedDeferredBodies.Count > 0 then
            let deferrableIndices =
                ftIndexList
                |> Seq.filter (fun (name, _) -> Set.contains name deferrableNames)
                |> Seq.toList
            compileLazyStubs jit deferrableIndices |> ignore
        elif totalIrFunctions = 0 && not (Set.isEmpty deferrableNames) then
            let deferrableIndices =
                match deferredLinearityFtOpt, deferredCfgFtOpt with
                | Some deferredLinearityFt, _ ->
                    deferredLinearityFt
                    |> List.filter (fun (name, _) -> Set.contains name deferrableNames)
                | None, Some deferredCfgFt ->
                    deferredCfgFt
                    |> List.filter (fun (name, _) -> Set.contains name deferrableNames)
                | None, None -> []
            compileLazyStubs jit deferrableIndices |> ignore

        lazyJit <- Some jit

        Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

let private resetCompileWithFunctionsState () =
    funcNameToFtIdx.Clear()
    ftIdxToName.Clear()
    ftIdxToDebugInfo.Clear()
    ftIdxToPatchedAddr.Clear()
    compiledFunctions.Clear()
    compiledFtIndices.Clear()
    savedDeferredBodies.Clear()
    savedNonEscapingBindings.Clear()
    savedAllBindingsByName.Clear()
    savedDeferredLowProgram <- None
    savedDeferredCfgProgram <- None
    savedDeferredFunctionsByName <- Map.empty
    savedDeferredCfgFunctionsByName <- Map.empty
    savedDeferredLowNameByFtIdx.Clear()
    savedDeferredCfgNameByFtIdx.Clear()
    savedDeferredFunctionsByFtIdx <- Map.empty
    savedDeferredCfgFunctionsByFtIdx <- Map.empty
    savedDeferredDirectCallees <- Map.empty
    savedDeferredCfgDirectCallees <- Map.empty
    savedDeferredDirectCalleesByFtIdx <- Map.empty
    savedDeferredCfgDirectCalleesByFtIdx <- Map.empty
    savedDeferredHlDirectCallees <- Map.empty
    savedAllHlDirectCallees <- Map.empty
    savedAllHlDeps <- Map.empty
    savedDeferredLinearityFtIndices.Clear()
    savedDeferredCfgFtIndices.Clear()
    deferredFunctionNames.Clear()
    lazyStubAddrByFtIdx.Clear()
    lazyCallCount <- 0
    if lazyCompileCounterAddr <> 0n then
        Marshal.WriteInt64(lazyCompileCounterAddr, 0L)

let resetLazyCompilationForTesting () =
    resetCompileWithFunctionsState ()
    persistentFtIdxToName.Clear()
    persistentFtIdxToDebugInfo.Clear()
    lazyJit <- None
    activeLazyJit <- None
    if lazyCompileCounterAddr <> 0n then
        Marshal.FreeHGlobal(lazyCompileCounterAddr)
        lazyCompileCounterAddr <- 0n
    lazyCallbackDelegate <- null
    lazyTrampolineInitialized <- false
    lazyDebugReturnUndefinedAddr <- 0L
    lazyTotalIRFunctions <- 0
    lazyEagerCount <- 0
    lazyDeferrableCount <- 0
    lazyEagerBytes <- 0
    lazyDeferredBytes <- 0
    lazyDeferredModules <- 0
    lazyCompilations <- 0

let private baselineV4JsIrEnabled () =
    baselineV4Enabled()

let private baselineV4ProfileEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_PROFILE") = "1"

let private compileTicksToUs ticks =
    ticks * 1000000L / System.Diagnostics.Stopwatch.Frequency

let private measureCompileTicks enabled (work: unit -> 'T) =
    if enabled then
        let start = System.Diagnostics.Stopwatch.GetTimestamp()
        let result = work()
        result, System.Diagnostics.Stopwatch.GetTimestamp() - start
    else
        work(), 0L

let private measureCompileUnitTicks enabled (work: unit -> unit) =
    if enabled then
        let start = System.Diagnostics.Stopwatch.GetTimestamp()
        work()
        System.Diagnostics.Stopwatch.GetTimestamp() - start
    else
        work()
        0L

let private compileBaselineV4
    (jit: JitCompiler)
    (compileShapes: Js.Object.Shape.ShapeRegistry)
    (deferFunctionBodies: bool)
    (program: Js.Lang.Ast.Program)
    : CompiledFuncWithHeap =
    withBaselineCompileTimer "baseline-v4.script" (fun () ->
        let profileEnabled = baselineV4ProfileEnabled()
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let initTicks =
            measureCompileUnitTicks profileEnabled (fun () ->
                resetCompileWithFunctionsState ()
                Js.Compile.BaselineOsr.clearOsrPoints()
                lazyCompilations <- lazyCompilations + 1
                lazyJit <- Some jit)
        let hasAwaitOrAsync, awaitScanTicks =
            measureCompileTicks profileEnabled (fun () -> programContainsAwaitOrAsync program)
        let jsir0, jsirTicks =
            measureCompileTicks profileEnabled (fun () -> Js.Compile.JsAstToJsIR.compileProgram program)
        let osrSeedTicks =
            measureCompileUnitTicks profileEnabled (fun () ->
                if hasAwaitOrAsync then
                    Js.Compile.BaselineOsr.seedJsIrAwaitSites jsir0
                else
                    Js.Compile.BaselineOsr.clearJsIrFrameSafepoints())
        let tierCollectTicks =
            measureCompileUnitTicks profileEnabled (fun () ->
                if hasAwaitOrAsync then
                    installBaselineAwaitResumeContinuations jit jsir0
                else
                    Js.Compile.BaselineOsr.clearAwaitResumeDescriptors())
        let jsir =
            if hasAwaitOrAsync && baselineAwaitOsrSyntaxScaffoldEnabled() then
                lowerBaselineAsyncAwaitSuspensions jsir0
            else
                jsir0
        let jsirNodes, nodeCountTicks =
            measureCompileTicks profileEnabled (fun () -> Js.Compile.JsIR.Analysis.stmtListNodeCount jsir.Body)
        let lowerMs = sw.ElapsedMilliseconds
        let onFunctionCompiled =
            if baselineV4FunctionDebugInfoEnabled() then
                Some(fun ftIdx fn needsEnv -> recordBaselineV4FuncTableDebugInfo ftIdx fn needsEnv)
            else
                None
        let result, b4CompileTicks =
            measureCompileTicks profileEnabled (fun () ->
                Js.Compile.BaselineV4.compileProgramWithOptions
                    jit
                    { Js.Compile.BaselineV4.defaultCompileOptions with
                        OnFunctionCompiled = onFunctionCompiled
                        ShapeRegistry = Some compileShapes
                        SyncShapeTable = Some syncShapeTable
                        DeferFunctionBodies = deferFunctionBodies }
                    jsir)
        let syncShapeTicks =
            measureCompileUnitTicks profileEnabled (fun () ->
                syncShapeTable compileShapes)
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_FAIL_UNSUPPORTED") = "1" && result.UnsupportedCount > 0 then
            failwithf "baseline-v4 emitted %d unsupported node(s)" result.UnsupportedCount
        let emitMs = sw.ElapsedMilliseconds - lowerMs
        let addr, writeTicks =
            measureCompileTicks profileEnabled (fun () ->
                match result.AddrPatches with
                | [] -> jit.WriteCode(result.Code)
                | patches -> jit.WriteCodeWithPatches(result.Code, patches))
        let registerTicks =
            measureCompileUnitTicks profileEnabled (fun () ->
                let codeBase = int64 addr
                registerCodeBlock codeBase result.Code.Length Map.empty
                registerExternalPerfMapCodeBlock
                    codeBase
                    result.Code.Length
                    (Map.ofList [ sprintf "b4_root_len%d" result.Code.Length, 0 ]))
        let bytesPerNode = if jsirNodes = 0 then 0.0 else float result.Code.Length / float jsirNodes
        let totalMs = sw.ElapsedMilliseconds
        match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_DUMP_PATH") with
        | null | "" -> ()
        | dumpPath ->
            try System.IO.File.WriteAllBytes(dumpPath, result.Code) with _ -> ()
        eprintfn
            "[compile-baseline-v4] lower=%dms emit=%dms total=%dms code=%d nodes=%d bytesPerNode=%.2f words=%d unsupported=%d deferBodies=%b base=0x%X"
            lowerMs
            emitMs
            totalMs
            result.Code.Length
            jsirNodes
            bytesPerNode
            result.WordCount
            result.UnsupportedCount
            deferFunctionBodies
            addr
        if profileEnabled then
            let p = result.Profile
            eprintfn
                "[compile-baseline-v4-profile] syncShapes=%dus init=%dus awaitScan=%dus osrSeed=%dus tierCollect=%dus astToJsir=%dus nodeCount=%dus b4Total=%dus b4Analyze=%dus b4StackSlots=%dus b4Init=%dus b4Hoist=%dus b4Body=%dus b4Finish=%dus jitWrite=%dus register=%dus rootCode=%d nestedFns=%d nestedCode=%d nestedWrite=%dus totalCode=%d"
                (compileTicksToUs syncShapeTicks)
                (compileTicksToUs initTicks)
                (compileTicksToUs awaitScanTicks)
                (compileTicksToUs osrSeedTicks)
                (compileTicksToUs tierCollectTicks)
                (compileTicksToUs jsirTicks)
                (compileTicksToUs nodeCountTicks)
                (compileTicksToUs b4CompileTicks)
                p.AnalyzeUs
                p.StackSlotsUs
                p.InitUs
                p.HoistUs
                p.BodyUs
                p.FinishUs
                (compileTicksToUs writeTicks)
                (compileTicksToUs registerTicks)
                result.Code.Length
                p.NestedFunctionCount
                p.NestedFunctionBytes
                p.NestedFunctionWriteUs
                (result.Code.Length + p.NestedFunctionBytes)
            for line in p.NodeProfileLines do
                eprintfn "%s" line
        Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr))

let private compileBaselineAstOrHl
    (allowGlobalConstFold: bool)
    (jit: JitCompiler)
    (compileShapes: Js.Object.Shape.ShapeRegistry)
    (deferFunctionBodies: bool)
    (program: Js.Lang.Ast.Program)
    : CompiledFuncWithHeap =
    if programContainsCpsOnlyFeatures program then
        eprintfn "[baseline-v4] bailout=cps-only async/generator"
        compileAstViaHlPath allowGlobalConstFold true jit compileShapes program
    elif programContainsAwaitOrAsync program && not (baselineAwaitOsrScaffoldEnabled()) then
        eprintfn "[baseline-v4] desugar=async-promise-stub"
        compileBaselineV4 jit compileShapes deferFunctionBodies (desugarAsyncFunctionsToPromiseStubsForBaseline program)
    else
        compileBaselineV4 jit compileShapes deferFunctionBodies program

let private compileWithFunctionsCore (allowGlobalConstFold: bool) (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    let compile () =
        activeLazyJit <- Some jit
        let profileEnabled = baselineV4ProfileEnabled()
        let sourceStart =
            if profileEnabled then System.Diagnostics.Stopwatch.GetTimestamp() else 0L
        let compileShapes = createCompileShapeRegistry ()
        let ast, parseTicks = parseWithPreparseCache profileEnabled source
        // JS_JSIR_HL_FRONTEND=1 (test-only, A2 differential harness) forces the
        // hl-cps branch so the JsIR→HL front-end probe can engage under --baseline.
        if useBaselineJIT && baselineCompilerEnabled() && not (jsIrHlFrontendOverride ()) then
            let result, baselineTicks =
                measureCompileTicks profileEnabled (fun () ->
                    compileBaselineAstOrHl
                        allowGlobalConstFold
                        jit
                        compileShapes
                        (baselineV4DeferBodiesForSourceLength source.Length)
                        ast)
            if profileEnabled then
                let totalTicks = System.Diagnostics.Stopwatch.GetTimestamp() - sourceStart
                eprintfn
                    "[compile-baseline-v4-source-profile] len=%d parse=%dus baseline=%dus total=%dus"
                    source.Length
                    (compileTicksToUs parseTicks)
                    (compileTicksToUs baselineTicks)
                    (compileTicksToUs totalTicks)
            result
        else
            let jsIrProgOpt = compileProgramViaJsIrIfEnabled allowGlobalConstFold source ast
            if jsIrProgOpt.IsSome then
                let preview =
                    if source.Length <= 220 then source
                    else source.Substring(0, 220) + "..."
                eprintfn "[jsir] source=%s" (preview.Replace("\n", "\\n").Replace("\r", "\\r"))
            let largeSource = source.Length >= 500_000
            eprintfn "[jsir-wrapper] branch=hl-cps baseline=%b large=%b jsir=%b" useBaselineJIT largeSource jsIrProgOpt.IsSome
            compileWithFunctionsCoreHlCps allowGlobalConstFold jit source
    if useBaselineJIT && baselineCompilerEnabled() then
        withBaselineCompileTimer (sprintf "baseline-v4.source len=%d" source.Length) compile
    else
        compile ()

let initDynCompile (jit: JitCompiler) =
    registerNativeUndefinedBuiltin jit "dyn_compile" 1 |> ignore

// ============================================================================
// Dynamic Import (import() expression support)
// ============================================================================

/// Module fetcher callback retained for static module resolution setup;
/// runtime import() is disabled until specifiers cross as primitive buffers.
let mutable dynamicImportFetcher: (string -> string) option = None

let clearModuleCache () = ()

let initDynImport (jit: JitCompiler) =
    registerNativeUndefinedBuiltin jit "dynamic_import" 1 |> ignore

// ============================================================================
// TypeError Throw (property access on null/undefined)
// ============================================================================

/// Initialize TypeError throw infrastructure
/// Creates a pure native JIT stub that selects a pre-built TypeError object
/// (null vs undefined message), then performs ThrowWithUnwind.
let initTypeErrorThrow (jit: JitCompiler) =
    // Assemble trampoline stub:
    // Called with [RSP+8] = original tagged value (null/undefined)
    // This stub NEVER RETURNS — it either unwinds to a catch handler or aborts.
    let buf = CodeBuffer()

    // Save callee-saved RBX, use it to remember original RSP
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)

    // Diagnostic: save return address [RBX+8] to diagBuf
    let diagBufAddr = Js.IR.LowCodeGen.typeErrorDiagRetAddrAddr
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 8y)  // RCX = return address
    buf.Emit(X64.movImm64 Reg.RDX diagBufAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)           // *diagBuf = return address

    // Diagnostic: save the active baseline function table slot at the throw
    // site before catch handlers can run user JS and overwrite the context.
    let currentBaselineFtIdxDisp = int ContextOffsets.CurrentBaselineFtIdx - ContextSize
    let diagFtAddr = Js.IR.LowCodeGen.typeErrorDiagFtIdxAddr
    if currentBaselineFtIdxDisp >= -128 && currentBaselineFtIdxDisp <= 127 then
        buf.Emit(movRegMemDisp8 Reg.RCX Reg.R14 (int8 currentBaselineFtIdxDisp))
    else
        buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 currentBaselineFtIdxDisp)
    buf.Emit(X64.movImm64 Reg.RDX diagFtAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)

    // Increment raw counter at typeErrorDiagCount address (no managed callback - just a memory inc)
    // Use RCX as scratch (will be restored below by push/pop of phase1)
    let diagCountAddr = uint64 (int64 Js.IR.LowCodeGen.typeErrorDiagCountPtr)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.movImm64 Reg.RCX diagCountAddr)
    // lock inc qword [rcx]
    buf.Emit([| 0xF0uy; 0x48uy; 0xFFuy; 0x01uy |])  // lock inc qword ptr [rcx]
    buf.Emit(X64.pop Reg.RCX)

    // --- Phase 1: Choose pre-built TypeError object by input tag ---
    let handlerChainDisp = int ContextOffsets.ExceptionHandlerChain - ContextSize
    let exceptionValueDisp = int ContextOffsets.ExceptionValue - ContextSize
    let entryRBPDisp = int ContextOffsets.EntryRBP - ContextSize
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    let typeErrorNullDisp = int ContextOffsets.TypeErrorNullValue - ContextSize
    let typeErrorUndefDisp = int ContextOffsets.TypeErrorUndefinedValue - ContextSize
    let emitLoadCtx (dst: Reg) (disp: int) =
        if disp >= -128 && disp <= 127 then
            buf.Emit(movRegMemDisp8 dst Reg.R14 (int8 disp))
        else
            buf.Emit(movRegMemDisp32 dst Reg.R14 disp)
    let emitStoreCtx (disp: int) (src: Reg) =
        if disp >= -128 && disp <= 127 then
            buf.Emit(movMemDisp8Reg Reg.R14 (int8 disp) src)
        else
            buf.Emit(movMemDisp32Reg Reg.R14 disp src)
    // Load original value from stack and inspect low tag bits.
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 16y)
    buf.Emit(andImm32 Reg.RCX 7)
    buf.Emit(X64.cmpImm32 Reg.RCX 2)  // 2 = null
    // null -> context.TypeErrorNullValue, otherwise -> context.TypeErrorUndefinedValue
    buf.Emit(X64.jneRel32 0)
    let jneChooseUndefPatch = buf.Position - 4
    emitLoadCtx Reg.RAX typeErrorNullDisp
    buf.Emit(X64.jmpRel32 0)
    let jmpHaveValuePatch = buf.Position - 4
    let chooseUndefPos = buf.Position
    emitLoadCtx Reg.RAX typeErrorUndefDisp
    let haveValuePos = buf.Position
    buf.PatchInt32(jneChooseUndefPatch, chooseUndefPos - (jneChooseUndefPatch + 4))
    buf.PatchInt32(jmpHaveValuePatch, haveValuePos - (jmpHaveValuePatch + 4))

    // --- Phase 2: ThrowWithUnwind (RAX = exception value) ---
    emitStoreCtx allocPtrDisp Reg.R12
    // Read ExceptionHandlerChain from context
    emitLoadCtx Reg.RDX handlerChainDisp
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    // JE abort (forward branch, will patch)
    buf.Emit(X64.jeRel32 0)
    let patchOffset = buf.Position - 4  // offset of the rel32 to patch
    // Unwind path: RDX = handler frame pointer
    buf.Emit(movRegMemDisp8 Reg.R8 Reg.RDX 8y)    // R8 = handler address
    buf.Emit(movRegMemDisp8 Reg.RBP Reg.RDX 16y)   // RBP = saved RBP
    buf.Emit(movRegMem Reg.R9 Reg.RDX)              // R9 = prev handler
    emitStoreCtx handlerChainDisp Reg.R9    // unlink handler
    // Store exception value to context.ExceptionValue
    emitStoreCtx exceptionValueDisp Reg.RAX
    // RAX already has the error value
    buf.Emit(movRegMem Reg.RBX Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RDX)          // RSP = handler frame
    buf.Emit(jmpReg Reg.R8)                           // jump to catch handler
    // Abort path: no handler found. Keep diagnostics in pinned memory; do not
    // bounce back into managed code from page JS just to report an uncaught throw.
    let abortPos = buf.Position
    buf.PatchInt32(patchOffset, abortPos - (patchOffset + 4))
    let abortCountAddr = uint64 (int64 Js.IR.LowCodeGen.typeErrorAbortCountPtr)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.movImm64 Reg.RCX abortCountAddr)
    buf.Emit([| 0xF0uy; 0x48uy; 0xFFuy; 0x01uy |])  // lock inc qword ptr [rcx]
    buf.Emit(X64.pop Reg.RCX)
    emitStoreCtx exceptionValueDisp Reg.RAX
    emitLoadCtx Reg.RDI entryRBPDisp
    buf.Emit(X64.testRegReg Reg.RDI Reg.RDI)
    buf.Emit(X64.jeRel32 0)
    let jeFallbackPatch = buf.Position - 4
    buf.Emit(movRegMem Reg.RBX Reg.RBX)
    emitStoreCtx allocPtrDisp Reg.R12
    buf.Emit(movRegMemDisp8 Reg.R15 Reg.RDI -32y)
    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI -24y)
    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RDI -16y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI -8y)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RDI)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())
    let fallbackPos = buf.Position
    buf.PatchInt32(jeFallbackPatch, fallbackPos - (jeFallbackPatch + 4))
    // No JIT entry frame is active; restore and return directly.
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())

    let addr, code = writeCodeBuffer jit buf
    let funcAddr = int64 addr
    Js.IR.LowCodeGen.setTypeErrorThrow funcAddr
    if builtinRegistrationTraceEnabled() then
        eprintfn "  registered typeErrorThrow @ 0x%X (throw-from-trampoline)" funcAddr

/// Initialize RangeError throw infrastructure for native runtime builtins.
let initRangeErrorThrow (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)

    let handlerChainDisp = int ContextOffsets.ExceptionHandlerChain - ContextSize
    let exceptionValueDisp = int ContextOffsets.ExceptionValue - ContextSize
    let entryRBPDisp = int ContextOffsets.EntryRBP - ContextSize
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    let rangeErrorDisp = int ContextOffsets.RangeErrorValue - ContextSize
    let typeErrorUndefDisp = int ContextOffsets.TypeErrorUndefinedValue - ContextSize
    let emitLoadCtx (dst: Reg) (disp: int) =
        if disp >= -128 && disp <= 127 then
            buf.Emit(movRegMemDisp8 dst Reg.R14 (int8 disp))
        else
            buf.Emit(movRegMemDisp32 dst Reg.R14 disp)
    let emitStoreCtx (disp: int) (src: Reg) =
        if disp >= -128 && disp <= 127 then
            buf.Emit(movMemDisp8Reg Reg.R14 (int8 disp) src)
        else
            buf.Emit(movMemDisp32Reg Reg.R14 disp src)

    emitLoadCtx Reg.RAX rangeErrorDisp
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    buf.Emit(X64.jneRel32 0)
    let jneHaveRangeErrorPatch = buf.Position - 4
    emitLoadCtx Reg.RAX typeErrorUndefDisp
    let haveRangeErrorPos = buf.Position
    buf.PatchInt32(jneHaveRangeErrorPatch, haveRangeErrorPos - (jneHaveRangeErrorPatch + 4))

    emitStoreCtx allocPtrDisp Reg.R12
    emitLoadCtx Reg.RDX handlerChainDisp
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    buf.Emit(X64.jeRel32 0)
    let patchOffset = buf.Position - 4
    buf.Emit(movRegMemDisp8 Reg.R8 Reg.RDX 8y)
    buf.Emit(movRegMemDisp8 Reg.RBP Reg.RDX 16y)
    buf.Emit(movRegMem Reg.R9 Reg.RDX)
    emitStoreCtx handlerChainDisp Reg.R9
    emitStoreCtx exceptionValueDisp Reg.RAX
    buf.Emit(movRegMem Reg.RBX Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RDX)
    buf.Emit(jmpReg Reg.R8)

    let abortPos = buf.Position
    buf.PatchInt32(patchOffset, abortPos - (patchOffset + 4))
    emitStoreCtx exceptionValueDisp Reg.RAX
    emitLoadCtx Reg.RDI entryRBPDisp
    buf.Emit(X64.testRegReg Reg.RDI Reg.RDI)
    buf.Emit(X64.jeRel32 0)
    let jeFallbackPatch = buf.Position - 4
    buf.Emit(movRegMem Reg.RBX Reg.RBX)
    emitStoreCtx allocPtrDisp Reg.R12
    buf.Emit(movRegMemDisp8 Reg.R15 Reg.RDI -32y)
    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI -24y)
    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RDI -16y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI -8y)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RDI)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())
    let fallbackPos = buf.Position
    buf.PatchInt32(jeFallbackPatch, fallbackPos - (jeFallbackPatch + 4))
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())

    let code = buf.ToArray()
    let funcAddr = int64 (jit.WriteCode(code))
    Js.Runtime.BuiltinRegistry.registerByAddress "js_throw_range_error" funcAddr 0
    if builtinRegistrationTraceEnabled() then
        eprintfn "  registered js_throw_range_error @ 0x%X (throw-from-trampoline)" funcAddr

let compileWithFunctions (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    if System.Environment.GetEnvironmentVariable("JS_TRACE_COMPILE_SOURCE") = "1" then
        let preview =
            if source.Length <= 180 then source
            else source.Substring(0, 180) + "..."
        eprintfn "[compile-source] len=%d baselineV4=%s preview=%s"
            source.Length
            (string (baselineV4Enabled()))
            (preview.Replace("\n", "\\n").Replace("\r", "\\r"))
    let prev = useBaselineJIT
    useBaselineJIT <-
        if baselineV4Enabled() then
            true
        else
            not (directOptimizingEntryEnabled ())
    try
        compileWithFunctionsCore true jit source
    finally
        useBaselineJIT <- prev

/// Compile shared runtime source through the optimizing pipeline unconditionally.
/// Baseline-v2 relies on these helpers for semantic equivalence, so they should
/// not be compiled by the baseline path they are meant to support.
let compileSharedRuntimeWithFunctions (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    let compileShapes = createCompileShapeRegistry ()
    let backend = X64Backend() :> IBackend
    let ast = parse source
    let prog =
        Js.Compile.JsToHL.compileProgramToIRWithRegistryWithOptions
            true
            true
            compileShapes
            ast
        |> seedFrontendInlineCaches compileShapes
    syncShapeTable compileShapes
    let addr = compileProgramToMachineCode backend jit prog
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

/// Compile JS source (convenience wrapper)
let compileSource (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    compileWithFunctions jit source

/// Compile user code with functions (compatibility alias for compileWithFunctions)
let compileUserWithFunctions (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    compileWithFunctions jit source

/// Compile source with builtin-call rewrite enabled ($name(...) -> EBuiltinCall("name", ...)).
/// Intended for privileged runtime shims (e.g. DOM bridge adapters), not untrusted user code.
let compileWithBuiltinAccess (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    let prev = useBaselineJIT
    let directOptimizing = directOptimizingEntryEnabled ()
    let useBaselineBuiltinAccess = baselineV4Enabled()
    useBaselineJIT <- useBaselineBuiltinAccess
    try
        let compile () =
            let sw0 = System.Diagnostics.Stopwatch.StartNew()
            let ast = parse source |> Js.Lang.Ast.rewriteBuiltins
            let tParse = sw0.ElapsedMilliseconds
            if useBaselineJIT then
                let compileShapes = createCompileShapeRegistry ()
                let tIR = sw0.ElapsedMilliseconds
                eprintfn "[compileWithBuiltinAccess] parse=%dms baselineV4=%dms" tParse (tIR - tParse)
                compileBaselineAstOrHl true jit compileShapes false ast
            else
                let compileShapes = createCompileShapeRegistry ()
                let prog =
                    Js.Compile.JsToHL.compileProgramToIRWithRegistryWithOptions
                        true
                        directOptimizing
                        compileShapes
                        ast
                    |> seedFrontendInlineCaches compileShapes
                let tIR = sw0.ElapsedMilliseconds
                eprintfn "[compileWithBuiltinAccess] parse=%dms IR=%dms" tParse (tIR - tParse)
                let backend = X64Backend() :> IBackend
                syncShapeTable compileShapes
                let addr = compileProgramToMachineCode backend jit prog
                Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)
        compile ()
    finally
        useBaselineJIT <- prev

/// Compile a page script (no $builtin rewriting, safe for user code with $ variables).
/// Page scripts should always start in baseline mode; optimizing compilation is reserved
/// for explicit tier-up later, not first-execution browser startup.
let private compilePageScriptCore (allowGlobalConstFold: bool) (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    let prev = useBaselineJIT
    useBaselineJIT <- true
    try
        let compile () =
            activeLazyJit <- Some jit
            let profileEnabled = baselineV4ProfileEnabled()
            let sourceStart =
                if profileEnabled then System.Diagnostics.Stopwatch.GetTimestamp() else 0L
            let compileShapes = createCompileShapeRegistry ()
            let ast, parseTicks = parseWithPreparseCache profileEnabled source
            let preview =
                if source.Length <= 220 then source
                else source.Substring(0, 220) + "..."
            eprintfn "[page-baseline-v4] source=%s" (preview.Replace("\n", "\\n").Replace("\r", "\\r"))
            let result, baselineTicks =
                measureCompileTicks profileEnabled (fun () ->
                    compileBaselineAstOrHl
                        allowGlobalConstFold
                        jit
                        compileShapes
                        (baselineV4DeferBodiesForSourceLength source.Length)
                        ast)
            if profileEnabled then
                let totalTicks = System.Diagnostics.Stopwatch.GetTimestamp() - sourceStart
                eprintfn
                    "[compile-baseline-v4-page-source-profile] len=%d parse=%dus baseline=%dus total=%dus"
                    source.Length
                    (compileTicksToUs parseTicks)
                    (compileTicksToUs baselineTicks)
                    (compileTicksToUs totalTicks)
            result
        withBaselineCompileTimer (sprintf "baseline-v4.page-source len=%d" source.Length) compile
    finally
        useBaselineJIT <- prev

let compilePageScript (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    compilePageScriptCore true jit source

let compilePageScriptNoGlobalConstFold (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    compilePageScriptCore false jit source

let private buildDirectBaselineModuleProgram (modules: Js.Compile.ModuleLoader.ResolvedModule list) : Js.Lang.Ast.Program =
    let moduleIndex = modules |> List.mapi (fun i m -> (m.Path, i)) |> Map.ofList
    let modVar (idx: int) = sprintf "__mod%d" idx

    let resolvedExportNames = Array.create modules.Length Set.empty<string>
    for i in 0 .. modules.Length - 1 do
        let m = modules.[i]
        let mutable names = m.Exports |> Map.toList |> List.map fst |> Set.ofList
        for (_, specs) in m.ReExportFrom do
            for (_, exported) in specs do
                names <- Set.add exported names
        for depPath in m.ReExportStar do
            if moduleIndex.ContainsKey(depPath) then
                let depIdx = moduleIndex.[depPath]
                for name in resolvedExportNames.[depIdx] do
                    if name <> "default" then
                        names <- Set.add name names
        resolvedExportNames.[i] <- names

    let buildExportProps (m: Js.Compile.ModuleLoader.ResolvedModule) =
        let mutable props =
            m.Exports
            |> Map.toList
            |> List.map (fun (exported, internalName) ->
                let varName = if exported = "default" && internalName = "default" then "__default" else internalName
                (Js.Lang.Ast.PropName exported, Js.Lang.Ast.EVar varName))
        for (depPath, names) in m.ReExportFrom do
            if moduleIndex.ContainsKey(depPath) then
                let depIdx = moduleIndex.[depPath]
                let depVar = modVar depIdx
                for (local, exported) in names do
                    props <- (Js.Lang.Ast.PropName exported, Js.Lang.Ast.EProperty(Js.Lang.Ast.EVar depVar, local)) :: props
        for depPath in m.ReExportStar do
            if moduleIndex.ContainsKey(depPath) then
                let depIdx = moduleIndex.[depPath]
                let depVar = modVar depIdx
                for name in resolvedExportNames.[depIdx] do
                    if name <> "default" then
                        props <- (Js.Lang.Ast.PropName name, Js.Lang.Ast.EProperty(Js.Lang.Ast.EVar depVar, name)) :: props
        props

    let synthBody =
        modules
        |> List.collect (fun m ->
            let idx = moduleIndex.[m.Path]
            let isEntry = idx = modules.Length - 1
            let importBindings =
                m.Imports
                |> List.collect (fun (depPath, clause) ->
                    let depIdx = moduleIndex.[depPath]
                    let depVar = modVar depIdx
                    match clause with
                    | Js.Lang.Ast.ImportNamed specs ->
                        specs |> List.map (fun (imported, local) -> Js.Lang.Ast.SVar(local, Some(Js.Lang.Ast.EProperty(Js.Lang.Ast.EVar depVar, imported))))
                    | Js.Lang.Ast.ImportDefault local ->
                        [Js.Lang.Ast.SVar(local, Some(Js.Lang.Ast.EProperty(Js.Lang.Ast.EVar depVar, "default")))]
                    | Js.Lang.Ast.ImportNamespace local ->
                        [Js.Lang.Ast.SVar(local, Some(Js.Lang.Ast.EVar depVar))]
                    | Js.Lang.Ast.ImportSideEffect -> [])

            let bodyStmts =
                m.Ast
                |> List.choose (fun stmt ->
                    match stmt with
                    | Js.Lang.Ast.SImport _ -> None
                    | Js.Lang.Ast.SExport(Js.Lang.Ast.ExportDecl decl) -> Some decl
                    | Js.Lang.Ast.SExport(Js.Lang.Ast.ExportNames _) -> None
                    | Js.Lang.Ast.SExport(Js.Lang.Ast.ExportFrom _) -> None
                    | Js.Lang.Ast.SExport(Js.Lang.Ast.ExportAllFrom _) -> None
                    | Js.Lang.Ast.SExportDefault expr -> Some(Js.Lang.Ast.SVar("__default", Some expr))
                    | other -> Some other)

            if isEntry then
                let exportProps = buildExportProps m
                let namespaceReturn =
                    if exportProps.IsEmpty then []
                    else [Js.Lang.Ast.SReturn(Some(Js.Lang.Ast.EObject exportProps))]
                importBindings @ bodyStmts @ namespaceReturn
            else
                let exportProps = buildExportProps m
                let returnStmt = Js.Lang.Ast.SReturn(Some(Js.Lang.Ast.EObject exportProps))
                let iifeBody = importBindings @ bodyStmts @ [returnStmt]
                let iife = Js.Lang.Ast.ECall(Js.Lang.Ast.EFunction(None, [], iifeBody), [])
                let cacheKey = Js.Lang.Ast.EString m.Path
                let cacheRead = Js.Lang.Ast.EIndex(Js.Lang.Ast.EVar "esmCache", cacheKey)
                let cacheWrite = Js.Lang.Ast.EAssign(Js.Lang.Ast.EIndex(Js.Lang.Ast.EVar "esmCache", cacheKey), iife)
                [Js.Lang.Ast.SVar(modVar idx, Some(Js.Lang.Ast.EBinary(Js.Lang.Ast.BinOp.Or, cacheRead, cacheWrite)))]
        )
    synthBody

/// Compile an ES module file (with import/export) through the module graph
let compileModuleFile (jit: JitCompiler) (entryPath: string) : CompiledFuncWithHeap =
    let modules = Js.Compile.ModuleLoader.resolveModules entryPath
    let prev = useBaselineJIT
    useBaselineJIT <- true
    try
        activeLazyJit <- Some jit
        let compileShapes = createCompileShapeRegistry ()
        let program = buildDirectBaselineModuleProgram modules
        compileBaselineAstOrHl true jit compileShapes false program
    finally
        useBaselineJIT <- prev

/// Compile a pre-resolved module graph (from URL-based resolution)
let compileModuleGraph (jit: JitCompiler) (modules: Js.Compile.ModuleLoader.ResolvedModule list) : CompiledFuncWithHeap =
    let prev = useBaselineJIT
    useBaselineJIT <- true
    try
        activeLazyJit <- Some jit
        let compileShapes = createCompileShapeRegistry ()
        let program = buildDirectBaselineModuleProgram modules
        compileBaselineAstOrHl true jit compileShapes false program
    finally
        useBaselineJIT <- prev

// ============================================================================
// IC Slow Path Compilation
// ============================================================================

let private compileManagedICSlowPathCaller (jit: JitCompiler) : int64 =
    let getAddr = Js.Runtime.BuiltinRegistry.getAddress "obj_get_by_name"
    let buf = CodeBuffer()
    let ctxSize = ContextSize
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)

    // Entry stack layout after the call: [ret][obj][propHash][icDataAddr]
    buf.Emit(movRegMemDisp32 Reg.R8 Reg.RBP 16)          // obj
    buf.Emit(movRegMemDisp32 Reg.RDX Reg.RBP 32)         // icDataAddr
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.RDX 72)       // cached NameStr bits

    // Dispatch through the shared runtime object lookup builtin.
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.push Reg.RBX)
    buf.EmitCallAddr getAddr
    buf.Emit(X64.addImm32 Reg.RSP 16)

    // Keep the caller-visible alloc pointer in sync with the shared builtin.
    buf.Emit(movMemDisp32Reg Reg.R14 allocDisp Reg.R12)

    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    writeExternalPerfMappedBuffer jit "compile_compileManagedICSlowPathCaller" buf

/// Compile the IC slow path intrinsic to native code
/// Must be called before compiling any code that uses ICs
/// The slow path scans shape descriptors to find property by hash
let compileICSlowPath (jit: JitCompiler) (ctxAddr: int64) : int64 =
    let backend = X64Backend() :> IBackend
    let debug = System.Environment.GetEnvironmentVariable("JS_DEBUG_IC_SLOW_PATH") = "1"

    // Create the IC slow path intrinsic with baked context address
    let intrinsic = createICSlowPathBuiltin ctxAddr

    // The intrinsic body is Expr - wrap in a LetRec function and compile
    // Slow path signature: (obj, propHash, icDataAddr) -> value
    let prog : HL.Module = {
        Main = HL.LetRec([(Id.gen "ic_slow_get", intrinsic.Parameters |> List.map Id.gen, None, intrinsic.Body)],
                         HL.Return [HL.Const 0L])
    }
    let cpsProg = Pipeline.compile prog
    let linearProg = Linearity.linearizeProgram cpsProg
    let lowProg = LowerToLowIR.lowerProgram linearProg false false

    // Compile all functions together (ic_slow_get + any sub-functions from LetRec)
    let builtins = getBuiltinRegistry()
    let (code, addrPatches, labels) = compileProgramToBytesWithLabels backend builtins lowProg false
    if debug then
        eprintfn "[ic-slow-path] code size = %d bytes, %d labels, %d functions" code.Length labels.Count lowProg.Functions.Length
        for f in lowProg.Functions do
            eprintfn "[ic-func] name='%s' params=%d" f.Name f.Params
    let baseAddr = writeCodeWithAddrPatches jit code addrPatches
    if debug then
        eprintfn "[ic-slow-path] baseAddr = 0x%X, size = %d" baseAddr code.Length

        // Dump IC slow path function labels only
        let sortedLabels = labels |> Map.toList |> List.sortBy snd
        let funcLabels = sortedLabels |> List.filter (fun (name, _) -> name = "<main>" || name = "ic_slow_get$1" || name.StartsWith("scanComp"))
        for (name, offset) in funcLabels do
            eprintfn "[ic-func-label] %s @ +0x%X (%d)" name offset offset
        eprintfn "[ic-labels] total=%d, first 3: %A, last 3: %A" sortedLabels.Length (sortedLabels |> List.take (min 3 sortedLabels.Length)) (sortedLabels |> List.rev |> List.take (min 3 sortedLabels.Length))
        let icCrashOffset = 0x7D7F
        let labelsBeforeCrash = sortedLabels |> List.takeWhile (fun (_, offset) -> offset <= icCrashOffset)
        match List.tryLast labelsBeforeCrash with
        | Some (name, offset) ->
            eprintfn "[ic-crash-area] containing label: %s @ +0x%X, crash is +%d bytes into this block" name offset (icCrashOffset - offset)
            match sortedLabels |> List.tryFind (fun (_, nextOffset) -> nextOffset > icCrashOffset) with
            | Some (nextName, nextOffset) ->
                eprintfn "[ic-crash-area] next label: %s @ +0x%X (%d bytes after crash)" nextName nextOffset (nextOffset - icCrashOffset)
            | None -> ()
        | None -> ()
        // Hex dump at ic_slow_get entry — dump 512 bytes to see full prologue
        let icSlowGetOff = match labels |> Map.tryFind (Id.toLabel (Id.gen "ic_slow_get")) with Some o -> o | None -> 0
        eprintfn "[ic-crash] ic_slow_get offset=0x%X, code size=%d, remaining after entry=%d" icSlowGetOff code.Length (code.Length - icSlowGetOff)
        // Count sub rsp, 0x1000 (48 81 EC 00 10 00 00) in prologue region
        let mutable subCount = 0
        for i in icSlowGetOff .. min (icSlowGetOff + 2000) (code.Length - 7) do
            if code.[i] = 0x48uy && code.[i+1] = 0x81uy && code.[i+2] = 0xECuy &&
               code.[i+3] = 0x00uy && code.[i+4] = 0x10uy && code.[i+5] = 0x00uy && code.[i+6] = 0x00uy then
                subCount <- subCount + 1
        eprintfn "[ic-prologue] Found %d occurrences of 'sub rsp, 0x1000' in first 2000 bytes" subCount
        let icDumpPath = "/tmp/ic_slow_get_code.bin"
        System.IO.File.WriteAllBytes(icDumpPath, code)
        eprintfn "[ic-slow-path] wrote %d bytes to %s" code.Length icDumpPath

    match labels |> Map.tryFind (Id.toLabel (Id.gen "ic_slow_get")) with
    | Some offset ->
        let funcAddr = int64 baseAddr + int64 offset

        // Register the slow path address
        Js.IR.LowCodeGen.setICSlowPath funcAddr

        printfn "IC slow path compiled at 0x%X (program with %d functions)" funcAddr lowProg.Functions.Length
        funcAddr
    | None ->
        failwith "ic_slow_get function not found in compiled program"

/// Compile the obj_set_prop intrinsic (runtime property setting by string name)
let compileObjSetProp (jit: JitCompiler) (ctxAddr: int64) : int64 =
    let backend = X64Backend() :> IBackend
    let debug = System.Environment.GetEnvironmentVariable("JS_DEBUG_OBJ_SET_PROP") = "1"
    let intrinsic = createObjSetPropBuiltin ctxAddr
    let prog : HL.Module = {
        Main = HL.LetRec([(Id.gen "obj_set_prop", intrinsic.Parameters |> List.map Id.gen, None, intrinsic.Body)],
                         HL.Return [HL.Const 0L])
    }
    let cpsProg = Pipeline.compile prog
    let linearProg = Linearity.linearizeProgram cpsProg
    let lowProg = LowerToLowIR.lowerProgram linearProg false false
    let builtins = getBuiltinRegistry()
    let (code, addrPatches, labels) = compileProgramToBytesWithLabels backend builtins lowProg false
    if debug then
        eprintfn "[obj_set_prop] code size = %d bytes, %d labels, %d functions" code.Length labels.Count lowProg.Functions.Length
        for f in lowProg.Functions do
            eprintfn "[obj_set_prop-func] name='%s' params=%d" f.Name f.Params
        let sortedLabels = labels |> Map.toList |> List.sortBy snd
        // Find labels around the current obj_set_prop crash offset
        let crashOffset = 0x6CE42
        let nearLabels = sortedLabels |> List.filter (fun (_, off) -> off >= crashOffset - 200 && off <= crashOffset + 200)
        eprintfn "[obj_set_prop-crash-area] labels near offset 0x%X:" crashOffset
        for (name, off) in nearLabels do
            eprintfn "  %s @ +0x%X (%d)" name off off
        // Also find the label that contains the crash offset (biggest label offset <= crashOffset)
        let containingLabel = sortedLabels |> List.filter (fun (_, off) -> off <= crashOffset) |> List.tryLast
        let nextLabel = sortedLabels |> List.tryFind (fun (_, off) -> off > crashOffset)
        match containingLabel with
        | Some (name, off) -> eprintfn "[obj_set_prop-crash] containing label: %s @ +0x%X, crash is +%d bytes into this block" name off (crashOffset - off)
        | None -> eprintfn "[obj_set_prop-crash] no containing label found"
        match nextLabel with
        | Some (name, off) -> eprintfn "[obj_set_prop-crash] next label: %s @ +0x%X (%d bytes after crash)" name off (off - crashOffset)
        | None -> ()
        // Write binary to disk for disassembly
        let crashDumpPath = "/tmp/obj_set_prop_code.bin"
        System.IO.File.WriteAllBytes(crashDumpPath, code)
        eprintfn "[obj_set_prop] wrote %d bytes to %s" code.Length crashDumpPath
        // Dump ALL labels sorted by offset, grouped around crash
        let labelsBeforeCrash = sortedLabels |> List.filter (fun (_, off) -> off >= crashOffset - 500 && off <= crashOffset + 100)
        for (name, off) in labelsBeforeCrash do
            eprintfn "[obj_set_prop-label-near] %s @ +0x%X (%d)" name off off
        // Dump ALL function entry labels
        let funcLabels = sortedLabels |> List.filter (fun (name, _) -> name = "<main>" || lowProg.Functions |> List.exists (fun f -> f.Name = name))
        for (name, offset) in funcLabels do
            eprintfn "[obj_set_prop-func-label] %s @ +0x%X (%d)" name offset offset
    let baseAddr = writeCodeWithAddrPatches jit code addrPatches
    if debug then
        eprintfn "[obj_set_prop] baseAddr = 0x%X, size = %d" baseAddr code.Length
    match labels |> Map.tryFind (Id.toLabel (Id.gen "obj_set_prop")) with
    | Some offset ->
        let funcAddr = int64 baseAddr + int64 offset
        // Register as a builtin so semantic builtin calls can target it.
        Js.Runtime.BuiltinRegistry.registerByAddress "obj_set_prop" funcAddr 3
        printfn "obj_set_prop compiled at 0x%X" funcAddr
        funcAddr
    | None ->
        failwith "obj_set_prop function not found in compiled program"

/// Test LetRec pipeline: compile HL modules with LetRec and check for errors
let testLetRecPipeline () =
    let mutable passed = 0
    let mutable failed = 0
    let testCase (name: string) (prog: HL.Module) =
        try
            let cpsProg = Pipeline.compile prog
            let linearProg = Linearity.linearizeProgram cpsProg
            let _lowProg = LowerToLowIR.lowerProgram linearProg false false
            passed <- passed + 1
        with ex ->
            failed <- failed + 1

    let s = Id.src
    // Test 1: Simple recursive factorial
    let factBody =
        HL.IfJsBool(
            HL.Op(ICmp(W64, Eq), [HL.Var(s "n"); HL.Lit(HL.LInt 0L)]),
            HL.Lit(HL.LInt 1L),
            HL.Op(IMul W64, [HL.Var(s "n"); HL.FSharpCall(HL.Var(s "fact"), [HL.Op(ISub W64, [HL.Var(s "n"); HL.Lit(HL.LInt 1L)])])])
        )
    testCase "simple-fact" {
        Main = HL.LetRec([(s "test1", [s "x"], None,
                    HL.LetRec([(s "fact", [s "n"], None, factBody)], HL.FSharpCall(HL.Var(s "fact"), [HL.Var(s "x")])))],
                  HL.Return [HL.Const 0L]) }

    // Test 2: Two mutually recursive functions (isEven/isOdd)
    let isEvenBody = HL.IfRawBool(HL.Op(ICmp(W64, Eq), [HL.Var(s "n"); HL.Lit(HL.LInt 0L)]), HL.Lit(HL.LInt 1L),
                           HL.FSharpCall(HL.Var(s "isOdd"), [HL.Op(ISub W64, [HL.Var(s "n"); HL.Lit(HL.LInt 1L)])]))
    let isOddBody = HL.IfRawBool(HL.Op(ICmp(W64, Eq), [HL.Var(s "n"); HL.Lit(HL.LInt 0L)]), HL.Lit(HL.LInt 0L),
                          HL.FSharpCall(HL.Var(s "isEven"), [HL.Op(ISub W64, [HL.Var(s "n"); HL.Lit(HL.LInt 1L)])]))
    testCase "mutual-rec" {
        Main = HL.LetRec([(s "test2", [s "x"], None,
                    HL.LetRec([(s "isEven", [s "n"], None, isEvenBody); (s "isOdd", [s "n"], None, isOddBody)],
                              HL.FSharpCall(HL.Var(s "isEven"), [HL.Var(s "x")])))],
                  HL.Return [HL.Const 0L]) }

    // Test 3: Recursive function with while loop in body
    let sumBody =
        HL.Let([s "acc"], HL.Lit(HL.LInt 0L),
            HL.Let([s "i"], HL.Lit(HL.LInt 0L),
                HL.Seq(HL.Loop(HL.IfJsBool(
                    HL.Op(ICmp(W64, Lt), [HL.Var(s "i"); HL.Var(s "n")]),
                    HL.Seq(HL.Set(s "acc", HL.Op(IAdd W64, [HL.Var(s "acc"); HL.Var(s "i")])),
                           HL.Seq(HL.Set(s "i", HL.Op(IAdd W64, [HL.Var(s "i"); HL.Lit(HL.LInt 1L)])), HL.Continue 0)),
                    HL.Break(0, []))), HL.Var(s "acc"))))
    testCase "rec-with-loop" {
        Main = HL.LetRec([(s "test3", [s "x"], None,
                    HL.LetRec([(s "sum", [s "n"], None, sumBody)], HL.FSharpCall(HL.Var(s "sum"), [HL.Var(s "x")])))],
                  HL.Return [HL.Const 0L]) }

    // Test 4: Multiple calls to same letrec function (multiple call sites)
    testCase "multi-callsite" {
        Main = HL.LetRec([(s "test4", [s "x"], None,
                    HL.LetRec([(s "fact", [s "n"], None, factBody)],
                              HL.Op(IAdd W64, [HL.FSharpCall(HL.Var(s "fact"), [HL.Var(s "x")]);
                                               HL.FSharpCall(HL.Var(s "fact"), [HL.Op(IAdd W64, [HL.Var(s "x"); HL.Lit(HL.LInt 1L)])])])))],
                  HL.Return [HL.Const 0L]) }

    // Test 5: Complex mutual recursion with loops + cross-calls (mimics JSON stringify)
    let writeValBody =
        HL.IfRawBool(HL.Op(ICmp(W64, Eq), [HL.Var(s "v"); HL.Lit(HL.LInt 0L)]), HL.Lit(HL.LInt 1L),
            HL.IfRawBool(HL.Op(ICmp(W64, Eq), [HL.Var(s "v"); HL.Lit(HL.LInt 1L)]), HL.Lit(HL.LInt 2L),
                HL.FSharpCall(HL.Var(s "writeArr"), [HL.Var(s "v")])))
    let writeArrBody =
        HL.Let([s "i"], HL.Lit(HL.LInt 0L),
                HL.Seq(HL.Loop(HL.IfJsBool(
                    HL.Op(ICmp(W64, Lt), [HL.Var(s "i"); HL.Var(s "arr")]),
                HL.Seq(HL.FSharpCall(HL.Var(s "writeVal"), [HL.Var(s "i")]),
                       HL.Seq(HL.Set(s "i", HL.Op(IAdd W64, [HL.Var(s "i"); HL.Lit(HL.LInt 1L)])), HL.Continue 0)),
                HL.Break(0, []))), HL.Var(s "arr")))
    testCase "complex-mutual" {
        Main = HL.LetRec([(s "test5", [s "x"], None,
                    HL.LetRec([(s "writeVal", [s "v"], None, writeValBody); (s "writeArr", [s "arr"], None, writeArrBody)],
                              HL.FSharpCall(HL.Var(s "writeVal"), [HL.Var(s "x")])))],
                  HL.Return [HL.Const 0L]) }

    // Test 6: 4 mutually recursive functions
    let mkBody next retVal =
        HL.IfRawBool(HL.Op(ICmp(W64, Eq), [HL.Var(s "n"); HL.Lit(HL.LInt 0L)]), HL.Lit(HL.LInt retVal),
              HL.FSharpCall(HL.Var(s next), [HL.Op(ISub W64, [HL.Var(s "n"); HL.Lit(HL.LInt 1L)])]))
    testCase "4-way-mutual" {
        Main = HL.LetRec([(s "test6", [s "x"], None,
                    HL.LetRec([(s "fA", [s "n"], None, mkBody "fB" 0L); (s "fB", [s "n"], None, mkBody "fC" 1L);
                               (s "fC", [s "n"], None, mkBody "fD" 2L); (s "fD", [s "n"], None, mkBody "fA" 3L)],
                              HL.FSharpCall(HL.Var(s "fA"), [HL.Var(s "x")])))],
                  HL.Return [HL.Const 0L]) }

    printfn "  [letrec-test] %d/%d passed" passed (passed + failed)

let private builtinCompileProfileEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BUILTIN_COMPILE_PROFILE") = "1"

/// Helper: compile a Builtins.Builtin to native code and register it
let private compileSingleBuiltin (jit: JitCompiler) (builtin: Js.Runtime.Builtins.Builtin) (paramCount: int) : int64 =
    let profile = builtinCompileProfileEnabled()
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let backend = X64Backend() :> IBackend
    let prog : HL.Module = {
        Main = HL.LetRec([(Id.gen builtin.Name, builtin.Parameters |> List.map Id.gen, None, builtin.Body)],
                         HL.Return [HL.Const 0L])
    }
    let tProg = sw.ElapsedMilliseconds
    let cpsProg = Pipeline.compile prog
    let tCps = sw.ElapsedMilliseconds
    let linearProg = Linearity.linearizeProgram cpsProg
    let tLinear = sw.ElapsedMilliseconds
    let lowProg = LowerToLowIR.lowerProgram linearProg false false
    let tLower = sw.ElapsedMilliseconds
    let registry = getBuiltinRegistry()
    let (code, addrPatches, labels) = compileProgramToBytesWithLabels backend registry lowProg false
    let tCodegen = sw.ElapsedMilliseconds
    (match System.Environment.GetEnvironmentVariable("JS_TRACE_BUILTIN") with
     | "*" -> eprintfn "[trace-size] %d %s" code.Length builtin.Name
     | n when not (System.String.IsNullOrEmpty n) && n = builtin.Name ->
        let hl = sprintf "%A" builtin.Body
        let cps = sprintf "%A" cpsProg
        let lin = sprintf "%A" linearProg
        let low = sprintf "%A" lowProg
        eprintfn "[trace-builtin] %s params=%d :: HLchars=%d CPSchars=%d LINchars=%d LOWIRchars=%d codeBytes=%d"
            builtin.Name paramCount hl.Length cps.Length lin.Length low.Length code.Length
        try System.IO.File.WriteAllText(sprintf "/tmp/trace-%s.hl" builtin.Name, hl) with _ -> ()
        try System.IO.File.WriteAllText(sprintf "/tmp/trace-%s.lowir" builtin.Name, low) with _ -> ()
     | _ -> ())
    let codeBase = writeCodeWithAddrPatches jit code addrPatches
    let tWrite = sw.ElapsedMilliseconds
    registerCodeBlock (int64 codeBase) code.Length labels
    if profile then
        eprintfn
            "[builtin-compile] single name=%s params=%d prep=%dms cps=%dms linearity=%dms lower=%dms codegen=%dms write=%dms total=%dms code=%d labels=%d"
            builtin.Name
            paramCount
            tProg
            (tCps - tProg)
            (tLinear - tCps)
            (tLower - tLinear)
            (tCodegen - tLower)
            (tWrite - tCodegen)
            tWrite
            code.Length
            labels.Count
    match labels |> Map.tryFind (Id.toLabel (Id.gen builtin.Name)) with
    | Some offset ->
        let funcAddr = int64 codeBase + int64 offset
        let envName = System.Environment.GetEnvironmentVariable("JS_DEBUG_SINGLE_BUILTIN_NAME")
        let envRel = System.Environment.GetEnvironmentVariable("JS_DEBUG_SINGLE_BUILTIN_CRASH_REL")
        let envAbsRel = System.Environment.GetEnvironmentVariable("JS_DEBUG_SINGLE_BUILTIN_CRASH_ABSREL")
        if not (System.String.IsNullOrEmpty envName) && envName = builtin.Name then
            printfn "[single-builtin] builtin=%s base=0x%X func=0x%X entryOff=0x%X codeSize=0x%X" builtin.Name codeBase funcAddr offset code.Length
            if not (System.String.IsNullOrEmpty envRel) then
                match System.Int32.TryParse(envRel, System.Globalization.NumberStyles.HexNumber, null) with
                | true, entryRel ->
                    let rel = offset + entryRel
                    if rel >= 0 && rel < code.Length then
                        let sortedLabels = labels |> Map.toList |> List.sortBy snd
                        let labelsBefore = sortedLabels |> List.takeWhile (fun (_, off) -> off <= rel)
                        match List.tryLast labelsBefore with
                        | Some (name, off) ->
                            printfn "[single-builtin-crash] builtin=%s base=0x%X func=0x%X entryRel=0x%X rel=0x%X label=%s @ +0x%X (+%d)" builtin.Name codeBase funcAddr entryRel rel name off (rel - off)
                            match sortedLabels |> List.tryFind (fun (_, nextOff) -> nextOff > rel) with
                            | Some (nextName, nextOff) ->
                                printfn "[single-builtin-crash] next=%s @ +0x%X (%d bytes after)" nextName nextOff (nextOff - rel)
                            | None -> ()
                        | None -> ()
                    else
                        printfn "[single-builtin-crash] builtin=%s entryRel=0x%X mappedRel=0x%X out-of-range codeSize=0x%X" builtin.Name entryRel rel code.Length
                | _ -> ()
            if not (System.String.IsNullOrEmpty envAbsRel) then
                match System.Int32.TryParse(envAbsRel, System.Globalization.NumberStyles.HexNumber, null) with
                | true, rel ->
                    if rel >= 0 && rel < code.Length then
                        let sortedLabels = labels |> Map.toList |> List.sortBy snd
                        let labelsBefore = sortedLabels |> List.takeWhile (fun (_, off) -> off <= rel)
                        match List.tryLast labelsBefore with
                        | Some (name, off) ->
                            printfn "[single-builtin-abs] builtin=%s base=0x%X rel=0x%X label=%s @ +0x%X (+%d)" builtin.Name codeBase rel name off (rel - off)
                            match sortedLabels |> List.tryFind (fun (_, nextOff) -> nextOff > rel) with
                            | Some (nextName, nextOff) ->
                                printfn "[single-builtin-abs] next=%s @ +0x%X (%d bytes after)" nextName nextOff (nextOff - rel)
                            | None -> ()
                        | None -> ()
                    else
                        printfn "[single-builtin-abs] builtin=%s rel=0x%X out-of-range codeSize=0x%X" builtin.Name rel code.Length
                | _ -> ()
        Js.Runtime.BuiltinRegistry.registerByAddressWithMode builtin.Mode builtin.Name funcAddr paramCount
        funcAddr
    | None ->
        failwithf "%s function not found in compiled program" builtin.Name

/// Helper: compile multiple builtins as a single module (enables cross-calling via HL.RuntimeCall)
/// Builtins can call each other by emitting semantic builtin calls, which get
/// rewritten to HL.RuntimeCall(HL.Var "name", args) for builtins in the same batch.
let private compileBatchBuiltins (jit: JitCompiler) (builtins: (Js.Runtime.Builtins.Builtin * int) list) =
    let profile = builtinCompileProfileEnabled()
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let backend = X64Backend() :> IBackend
    let nameSet = builtins |> List.map (fun (b, _) -> b.Name) |> Set.ofList
    let letrecBindings = builtins |> List.map (fun (b, _) ->
        (Id.gen b.Name, b.Parameters |> List.map Id.gen, None, Js.Runtime.BuiltinRegistry.rewriteBatchBuiltinReferencesPublic nameSet b.Body))
    let prog : HL.Module = {
        Main = HL.LetRec(letrecBindings, HL.Return [HL.Const 0L])
    }
    let tProg = sw.ElapsedMilliseconds
    let cpsProg = Pipeline.compile prog
    let tCps = sw.ElapsedMilliseconds
    let linearProg = Linearity.linearizeProgram cpsProg
    let tLinear = sw.ElapsedMilliseconds
    let lowProg = LowerToLowIR.lowerProgram linearProg false false
    let tLower = sw.ElapsedMilliseconds
    let registry = getBuiltinRegistry()
    let (code, addrPatches, labelOffsets) = Js.IR.LowCodeGen.compileProgramToBytesWithLabels backend registry lowProg false
    let tCodegen = sw.ElapsedMilliseconds
    let codeBase = writeCodeWithAddrPatches jit code addrPatches
    let tWrite = sw.ElapsedMilliseconds
    if profile then
        eprintfn
            "[builtin-compile] batch first=%s funcs=%d prep=%dms cps=%dms linearity=%dms lower=%dms codegen=%dms write=%dms total=%dms code=%d labels=%d"
            (builtins |> List.tryHead |> Option.map (fun (b, _) -> b.Name) |> Option.defaultValue "<none>")
            builtins.Length
            tProg
            (tCps - tProg)
            (tLinear - tCps)
            (tLower - tLinear)
            (tCodegen - tLower)
            (tWrite - tCodegen)
            tWrite
            code.Length
            labelOffsets.Count
    printfn "[batch-builtins] base=0x%X size=%d funcs=%d first=%s" codeBase code.Length builtins.Length (builtins |> List.tryHead |> Option.map (fun (b, _) -> b.Name) |> Option.defaultValue "<none>")
    registerCodeBlock (int64 codeBase) code.Length labelOffsets
    if System.Environment.GetEnvironmentVariable("JS_DEBUG_BATCH_BUILTIN_LABELS") <> null then
        labelOffsets
        |> Map.toSeq
        |> Seq.sortBy snd
        |> Seq.iter (fun (label, offset) ->
            printfn "[batch-builtin-label] +0x%X %s" offset label)
    let emitBatchCrashLabel (rel: int) =
        if rel >= 0 && rel < code.Length then
            let sortedLabels = labelOffsets |> Map.toList |> List.sortBy snd
            let labelsBefore = sortedLabels |> List.takeWhile (fun (_, off) -> off <= rel)
            let funcBefore =
                labelsBefore
                |> List.filter (fun (name, _) -> not (name.StartsWith("__body_")) && not (name.StartsWith("join_")))
                |> List.tryLast
            match List.tryLast labelsBefore with
            | Some (name, off) ->
                printfn "[batch-crash] base=0x%X rel=0x%X label=%s @ +0x%X (+%d)" codeBase rel name off (rel - off)
                match funcBefore with
                | Some (fname, foff) ->
                    printfn "[batch-crash] func=%s @ +0x%X" fname foff
                | None -> ()
                match sortedLabels |> List.tryFind (fun (_, nextOff) -> nextOff > rel) with
                | Some (nextName, nextOff) ->
                    printfn "[batch-crash] next=%s @ +0x%X (%d bytes after)" nextName nextOff (nextOff - rel)
                | None -> ()
            | None -> ()
    match System.Environment.GetEnvironmentVariable("JS_DEBUG_BATCH_CRASH_ADDR") with
    | null
    | "" -> ()
    | s ->
        match System.Int64.TryParse(s, System.Globalization.NumberStyles.HexNumber, null) with
        | true, crashAddr -> emitBatchCrashLabel (int (crashAddr - int64 codeBase))
        | _ -> ()
    match System.Environment.GetEnvironmentVariable("JS_DEBUG_BATCH_CRASH_REL") with
    | null
    | "" -> ()
    | s ->
        match System.Int32.TryParse(s, System.Globalization.NumberStyles.HexNumber, null) with
        | true, rel -> emitBatchCrashLabel rel
        | _ -> ()
    for (b, paramCount) in builtins do
        let labelName = Id.toLabel (Id.gen b.Name)
        let offset =
            match Map.tryFind labelName labelOffsets with
            | Some offset -> offset
            | None ->
                failwithf "batch builtin label missing for %s (%s)" b.Name labelName
        let addr = int64 codeBase + int64 offset
        if System.Environment.GetEnvironmentVariable("JS_DEBUG_BATCH_BUILTIN_ADDRS") <> null then
            printfn "[batch-builtin] %s(%d) @ 0x%X +0x%X" b.Name paramCount addr offset
        Js.Runtime.BuiltinRegistry.registerByAddressWithMode b.Mode b.Name addr paramCount

let compileBuiltinNative (jit: JitCompiler) (builtin: Js.Runtime.Builtins.Builtin) (paramCount: int) : int64 =
    compileSingleBuiltin jit builtin paramCount

let private emitPublishAllocPtrFromAdapter (buf: CodeBuffer) =
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)

let private emitReloadAllocPtrForAdapter (buf: CodeBuffer) =
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)

let private emitAdapterRawCall (buf: CodeBuffer) (addr: int64) (argBytes: int) =
    emitReloadAllocPtrForAdapter buf
    buf.EmitCallAddr addr
    buf.Emit(X64.movsxd Reg.RAX)
    if argBytes > 0 then
        buf.Emit(X64.addImm32 Reg.RSP argBytes)
    emitPublishAllocPtrFromAdapter buf

let private emitAdapterSaveR13BeforeRawArgs (buf: CodeBuffer) (argCount: int) =
    if (argCount &&& 1) = 1 then
        buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.R13)

let private emitAdapterRawCallAfterArgs (buf: CodeBuffer) (addr: int64) (argCount: int) =
    emitReloadAllocPtrForAdapter buf
    buf.EmitCallAddr addr
    buf.Emit(X64.movsxd Reg.RAX)
    if argCount > 0 then
        buf.Emit(X64.addImm32 Reg.RSP (argCount * 8))
    buf.Emit(X64.pop Reg.R13)
    if (argCount &&& 1) = 1 then
        buf.Emit(X64.addImm32 Reg.RSP 8)
    emitPublishAllocPtrFromAdapter buf

let private patchRel32At (buf: CodeBuffer) (patchOffset: int) (targetPos: int) =
    buf.PatchInt32(patchOffset, targetPos - (patchOffset + 4))

let compileJsBuiltinAdapter0 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    emitAdapterSaveR13BeforeRawArgs buf 0
    emitAdapterRawCallAfterArgs buf builtinAddr 0
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileJsBuiltinAdapter0" buf

let compileJsBuiltinAdapter1 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 24y)
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    let jgHasArgPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
    buf.Emit(X64.movImm64 Reg.RDX (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    let jmpArgReadyPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasArgPos = buf.Position
    buf.PatchInt32(jgHasArgPos + 2, hasArgPos - (jgHasArgPos + 6))
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBX 32y)
    let argReadyPos = buf.Position
    buf.PatchInt32(jmpArgReadyPos + 1, argReadyPos - (jmpArgReadyPos + 5))
    emitAdapterSaveR13BeforeRawArgs buf 1
    buf.Emit(X64.push Reg.RDX)
    emitAdapterRawCallAfterArgs buf builtinAddr 1
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileJsBuiltinAdapter1" buf

let compileJsBuiltinAdapter1ReturnArg0 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 24y)
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    let jgHasArgPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
    buf.Emit(X64.movImm64 Reg.RDX (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    let jmpArgReadyPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasArgPos = buf.Position
    buf.PatchInt32(jgHasArgPos + 2, hasArgPos - (jgHasArgPos + 6))
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBX 32y)
    let argReadyPos = buf.Position
    buf.PatchInt32(jmpArgReadyPos + 1, argReadyPos - (jmpArgReadyPos + 5))
    emitAdapterSaveR13BeforeRawArgs buf 1
    buf.Emit(X64.push Reg.RDX)
    emitAdapterRawCallAfterArgs buf builtinAddr 1
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBX 32y)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileJsBuiltinAdapter1ReturnArg0" buf

let compileJsBuiltinAdapterArgc1 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 24y)
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    let jgHasArgPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
    buf.Emit(X64.movImm64 Reg.RDX (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    let jmpArgReadyPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasArgPos = buf.Position
    buf.PatchInt32(jgHasArgPos + 2, hasArgPos - (jgHasArgPos + 6))
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBX 32y)
    let argReadyPos = buf.Position
    buf.PatchInt32(jmpArgReadyPos + 1, argReadyPos - (jmpArgReadyPos + 5))
    emitAdapterSaveR13BeforeRawArgs buf 2
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RCX)
    emitAdapterRawCallAfterArgs buf builtinAddr 2
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileJsBuiltinAdapterArgc1" buf

let compileJsBuiltinAdapter2 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 24y)

    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    let jgHasArg0Pos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
    buf.Emit(X64.movImm64 Reg.RDX (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    let jmpArg0ReadyPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasArg0Pos = buf.Position
    buf.PatchInt32(jgHasArg0Pos + 2, hasArg0Pos - (jgHasArg0Pos + 6))
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBX 32y)
    let arg0ReadyPos = buf.Position
    buf.PatchInt32(jmpArg0ReadyPos + 1, arg0ReadyPos - (jmpArg0ReadyPos + 5))

    buf.Emit(X64.cmpImm32 Reg.RCX 1)
    let jgHasArg1Pos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
    buf.Emit(X64.movImm64 Reg.RSI (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    let jmpArg1ReadyPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasArg1Pos = buf.Position
    buf.PatchInt32(jgHasArg1Pos + 2, hasArg1Pos - (jgHasArg1Pos + 6))
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBX 40y)
    let arg1ReadyPos = buf.Position
    buf.PatchInt32(jmpArg1ReadyPos + 1, arg1ReadyPos - (jmpArg1ReadyPos + 5))

    emitAdapterSaveR13BeforeRawArgs buf 2
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDX)
    emitAdapterRawCallAfterArgs buf builtinAddr 2
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileJsBuiltinAdapter2" buf

let compileJsBuiltinAdapter3 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 24y)

    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    let jgHasArg0Pos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
    buf.Emit(X64.movImm64 Reg.RDX (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    let jmpArg0ReadyPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasArg0Pos = buf.Position
    buf.PatchInt32(jgHasArg0Pos + 2, hasArg0Pos - (jgHasArg0Pos + 6))
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBX 32y)
    let arg0ReadyPos = buf.Position
    buf.PatchInt32(jmpArg0ReadyPos + 1, arg0ReadyPos - (jmpArg0ReadyPos + 5))

    buf.Emit(X64.cmpImm32 Reg.RCX 1)
    let jgHasArg1Pos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
    buf.Emit(X64.movImm64 Reg.RSI (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    let jmpArg1ReadyPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasArg1Pos = buf.Position
    buf.PatchInt32(jgHasArg1Pos + 2, hasArg1Pos - (jgHasArg1Pos + 6))
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBX 40y)
    let arg1ReadyPos = buf.Position
    buf.PatchInt32(jmpArg1ReadyPos + 1, arg1ReadyPos - (jmpArg1ReadyPos + 5))

    buf.Emit(X64.cmpImm32 Reg.RCX 2)
    let jgHasArg2Pos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
    buf.Emit(X64.movImm64 Reg.R8 (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    let jmpArg2ReadyPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasArg2Pos = buf.Position
    buf.PatchInt32(jgHasArg2Pos + 2, hasArg2Pos - (jgHasArg2Pos + 6))
    buf.Emit(movRegMemDisp8 Reg.R8 Reg.RBX 48y)
    let arg2ReadyPos = buf.Position
    buf.PatchInt32(jmpArg2ReadyPos + 1, arg2ReadyPos - (jmpArg2ReadyPos + 5))

    emitAdapterSaveR13BeforeRawArgs buf 3
    buf.Emit(X64.push Reg.R8)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDX)
    emitAdapterRawCallAfterArgs buf builtinAddr 3
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileJsBuiltinAdapter3" buf

let compileJsBuiltinAdapter5 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 24y)

    let loadArgOrUndef threshold reg disp =
        buf.Emit(X64.cmpImm32 Reg.RCX threshold)
        let jgPos = buf.Position
        buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
        buf.Emit(X64.movImm64 reg (uint64 (int64 Js.Value.Tagged.jsUndefined)))
        let jmpPos = buf.Position
        buf.Emit(X64.jmpRel32 0)
        let hasPos = buf.Position
        buf.PatchInt32(jgPos + 2, hasPos - (jgPos + 6))
        buf.Emit(movRegMemDisp8 reg Reg.RBX disp)
        let readyPos = buf.Position
        buf.PatchInt32(jmpPos + 1, readyPos - (jmpPos + 5))

    loadArgOrUndef 0 Reg.RDX 32y
    loadArgOrUndef 1 Reg.RSI 40y
    loadArgOrUndef 2 Reg.R8 48y
    loadArgOrUndef 3 Reg.R9 56y
    loadArgOrUndef 4 Reg.R10 64y
    emitAdapterSaveR13BeforeRawArgs buf 5
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.push Reg.R9)
    buf.Emit(X64.push Reg.R8)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDX)
    emitAdapterRawCallAfterArgs buf builtinAddr 5
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileJsBuiltinAdapter5" buf

let compileJsMethodBuiltinAdapter0 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)          // RBX = method frame ptr
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBX 16y)     // thisArg at frame+16
    emitAdapterSaveR13BeforeRawArgs buf 1
    buf.Emit(X64.push Reg.RAX)
    emitAdapterRawCallAfterArgs buf builtinAddr 1
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileJsMethodBuiltinAdapter0" buf

let compileJsMethodBuiltinAdapter1 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)          // RBX = method frame ptr
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 24y)     // user arg count
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    let jgHasArgPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |]) // jg .has_arg
    buf.Emit(X64.movImm64 Reg.RDX (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    let jmpArgReadyPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasArgPos = buf.Position
    buf.PatchInt32(jgHasArgPos + 2, hasArgPos - (jgHasArgPos + 6))
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBX 32y)     // user arg0 at frame+32
    let argReadyPos = buf.Position
    buf.PatchInt32(jmpArgReadyPos + 1, argReadyPos - (jmpArgReadyPos + 5))
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBX 16y)     // thisArg at frame+16
    emitAdapterSaveR13BeforeRawArgs buf 2
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RAX)
    emitAdapterRawCallAfterArgs buf builtinAddr 2
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileJsMethodBuiltinAdapter1" buf

let compileJsMethodBuiltinAdapter2 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)          // RBX = method frame ptr
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)

    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 24y)     // user arg count

    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    let jgHasArg0Pos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |]) // jg .has_arg0
    buf.Emit(X64.movImm64 Reg.RDX (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    let jmpArg0ReadyPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasArg0Pos = buf.Position
    buf.PatchInt32(jgHasArg0Pos + 2, hasArg0Pos - (jgHasArg0Pos + 6))
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBX 32y)     // user arg0 at frame+32
    let arg0ReadyPos = buf.Position
    buf.PatchInt32(jmpArg0ReadyPos + 1, arg0ReadyPos - (jmpArg0ReadyPos + 5))

    buf.Emit(X64.cmpImm32 Reg.RCX 1)
    let jgHasArg1Pos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |]) // jg .has_arg1
    buf.Emit(X64.movImm64 Reg.RSI (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    let jmpArg1ReadyPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasArg1Pos = buf.Position
    buf.PatchInt32(jgHasArg1Pos + 2, hasArg1Pos - (jgHasArg1Pos + 6))
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBX 40y)     // user arg1 at frame+40
    let arg1ReadyPos = buf.Position
    buf.PatchInt32(jmpArg1ReadyPos + 1, arg1ReadyPos - (jmpArg1ReadyPos + 5))

    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBX 16y)     // thisArg at frame+16
    emitAdapterSaveR13BeforeRawArgs buf 3
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RAX)
    emitAdapterRawCallAfterArgs buf builtinAddr 3
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileJsMethodBuiltinAdapter2" buf

let compileJsObjectGetOwnPropertyDescriptorMethodAdapter (jit: JitCompiler) : int64 =
    let descriptorBuiltinAddr = Js.Runtime.BuiltinRegistry.getAddress "js_object_get_own_property_descriptor"
    let undefinedValue = int64 Js.Value.Tagged.jsUndefined

    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)          // RBX = method frame ptr
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)

    let loadUserArgOrUndefined index disp targetReg =
        buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 24y) // user arg count
        buf.Emit(X64.cmpImm32 Reg.RCX index)
        let hasArgPos = buf.Position
        buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
        buf.Emit(X64.movImm64 targetReg (uint64 undefinedValue))
        let doneJmpPos = buf.Position
        buf.Emit(X64.jmpRel32 0)
        let hasArgTarget = buf.Position
        buf.PatchInt32(hasArgPos + 2, hasArgTarget - (hasArgPos + 6))
        buf.Emit(movRegMemDisp8 targetReg Reg.RBX disp)
        let doneTarget = buf.Position
        buf.PatchInt32(doneJmpPos + 1, doneTarget - (doneJmpPos + 5))

    loadUserArgOrUndefined 0 32y Reg.RDI             // obj
    loadUserArgOrUndefined 1 40y Reg.RSI             // name
    emitAdapterSaveR13BeforeRawArgs buf 3
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 undefinedValue))
    buf.Emit(X64.push Reg.RAX)
    emitAdapterRawCallAfterArgs buf descriptorBuiltinAddr 3
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileJsObjectGetOwnPropertyDescriptorMethodAdapter" buf

let compileJsObjectHasOwnMethodAdapter (jit: JitCompiler) : int64 =
    let objGetPropFlagsAddr = Js.Runtime.BuiltinRegistry.getAddress "obj_get_prop_flags"
    let undefinedValue = int64 Js.Value.Tagged.jsUndefined
    let missingFlags = int64 (Js.Value.Tagged.mkSmi -1)
    let falseValue = int64 Js.Value.Tagged.jsFalse
    let trueValue = int64 Js.Value.Tagged.jsTrue

    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)

    let loadUserArgOrUndefined index disp targetReg =
        buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 24y)
        buf.Emit(X64.cmpImm32 Reg.RCX index)
        let hasArgPos = buf.Position
        buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
        buf.Emit(X64.movImm64 targetReg (uint64 undefinedValue))
        let doneJmpPos = buf.Position
        buf.Emit(X64.jmpRel32 0)
        let hasArgTarget = buf.Position
        buf.PatchInt32(hasArgPos + 2, hasArgTarget - (hasArgPos + 6))
        buf.Emit(movRegMemDisp8 targetReg Reg.RBX disp)
        let doneTarget = buf.Position
        buf.PatchInt32(doneJmpPos + 1, doneTarget - (doneJmpPos + 5))

    loadUserArgOrUndefined 0 32y Reg.RDI
    loadUserArgOrUndefined 1 40y Reg.RSI
    emitAdapterSaveR13BeforeRawArgs buf 2
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitAdapterRawCallAfterArgs buf objGetPropFlagsAddr 2
    buf.Emit(X64.cmpImm32 Reg.RAX (int missingFlags))
    buf.Emit(X64.movImm64 Reg.RAX (uint64 falseValue))
    let falsePatch = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 trueValue))
    let donePos = buf.Position
    patchRel32At buf (falsePatch + 2) donePos
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileJsObjectHasOwnMethodAdapter" buf

let compileJsObjectHasOwnPropertyMethodAdapter (jit: JitCompiler) : int64 =
    let objGetPropFlagsAddr = Js.Runtime.BuiltinRegistry.getAddress "obj_get_prop_flags"
    let undefinedValue = int64 Js.Value.Tagged.jsUndefined
    let missingFlags = int64 (Js.Value.Tagged.mkSmi -1)
    let falseValue = int64 Js.Value.Tagged.jsFalse
    let trueValue = int64 Js.Value.Tagged.jsTrue

    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)

    buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBX 16y)    // thisArg
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 24y)
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    let hasArgPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
    buf.Emit(X64.movImm64 Reg.RSI (uint64 undefinedValue))
    let doneJmpPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasArgTarget = buf.Position
    buf.PatchInt32(hasArgPos + 2, hasArgTarget - (hasArgPos + 6))
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBX 32y)    // user arg0: property key
    let doneTarget = buf.Position
    buf.PatchInt32(doneJmpPos + 1, doneTarget - (doneJmpPos + 5))

    emitAdapterSaveR13BeforeRawArgs buf 2
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitAdapterRawCallAfterArgs buf objGetPropFlagsAddr 2
    buf.Emit(X64.cmpImm32 Reg.RAX (int missingFlags))
    buf.Emit(X64.movImm64 Reg.RAX (uint64 falseValue))
    let falsePatch = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 trueValue))
    let donePos = buf.Position
    patchRel32At buf (falsePatch + 2) donePos
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileJsObjectHasOwnPropertyMethodAdapter" buf

let compileJsObjectFromEntriesMethodAdapter (jit: JitCompiler) : int64 =
    let objCreateDefaultAddr = Js.Runtime.BuiltinRegistry.getAddress "obj_create_default"
    let arrLenAddr = Js.Runtime.BuiltinRegistry.getAddress "arr_len_smi"
    let arrGetAddr = Js.Runtime.BuiltinRegistry.getAddress "arr_get"
    let objSetByValAddr = Js.Runtime.BuiltinRegistry.getAddress "obj_set_by_val"
    let normalizeAddr = Js.Runtime.BuiltinRegistry.getAddress "normalize_heap_value"
    let undefinedValue = int64 Js.Value.Tagged.jsUndefined
    let zeroSmi = int64 (Js.Value.Tagged.mkSmi 0)
    let oneSmi = int64 (Js.Value.Tagged.mkSmi 1)

    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.subImm32 Reg.RSP 48)                // -8 obj, -16 iterable, -24 len, -32 idx, -40 entry

    let loadUserArgOrUndefined index disp targetReg =
        buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 24y)
        buf.Emit(X64.cmpImm32 Reg.RCX index)
        let hasArgPos = buf.Position
        buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
        buf.Emit(X64.movImm64 targetReg (uint64 undefinedValue))
        let doneJmpPos = buf.Position
        buf.Emit(X64.jmpRel32 0)
        let hasArgTarget = buf.Position
        buf.PatchInt32(hasArgPos + 2, hasArgTarget - (hasArgPos + 6))
        buf.Emit(movRegMemDisp8 targetReg Reg.RBX disp)
        let doneTarget = buf.Position
        buf.PatchInt32(doneJmpPos + 1, doneTarget - (doneJmpPos + 5))

    loadUserArgOrUndefined 0 32y Reg.RAX
    buf.Emit(movMemDisp8Reg Reg.RBP -16y Reg.RAX)

    buf.Emit(X64.movImm64 Reg.RAX 0UL)
    emitAdapterSaveR13BeforeRawArgs buf 1
    buf.Emit(X64.push Reg.RAX)
    emitAdapterRawCallAfterArgs buf objCreateDefaultAddr 1
    buf.Emit(movMemDisp8Reg Reg.RBP -8y Reg.RAX)

    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP -16y)
    emitAdapterSaveR13BeforeRawArgs buf 1
    buf.Emit(X64.push Reg.RAX)
    emitAdapterRawCallAfterArgs buf arrLenAddr 1
    buf.Emit(movMemDisp8Reg Reg.RBP -24y Reg.RAX)

    buf.Emit(X64.movImm64 Reg.RAX (uint64 zeroSmi))
    buf.Emit(movMemDisp8Reg Reg.RBP -32y Reg.RAX)

    let loopPos = buf.Position
    buf.Emit(movRegMemDisp8 Reg.R8 Reg.RBP -32y)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP -24y)
    buf.Emit(X64.cmpRegReg Reg.RAX Reg.R8)
    buf.Emit(X64.jleRel32 0)
    let jleDonePatch = buf.Position - 4

    buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBP -32y)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBP -16y)
    emitAdapterSaveR13BeforeRawArgs buf 2
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitAdapterRawCallAfterArgs buf arrGetAddr 2
    buf.Emit(movMemDisp8Reg Reg.RBP -40y Reg.RAX)

    buf.Emit(X64.movImm64 Reg.RSI (uint64 zeroSmi))
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBP -40y)
    emitAdapterSaveR13BeforeRawArgs buf 2
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitAdapterRawCallAfterArgs buf arrGetAddr 2
    buf.Emit(movMemDisp8Reg Reg.RBP -48y Reg.RAX)

    buf.Emit(X64.movImm64 Reg.RSI (uint64 oneSmi))
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBP -40y)
    emitAdapterSaveR13BeforeRawArgs buf 2
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitAdapterRawCallAfterArgs buf arrGetAddr 2

    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBP -48y)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBP -8y)
    emitAdapterSaveR13BeforeRawArgs buf 3
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitAdapterRawCallAfterArgs buf objSetByValAddr 3

    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP -8y)
    emitAdapterSaveR13BeforeRawArgs buf 1
    buf.Emit(X64.push Reg.RAX)
    emitAdapterRawCallAfterArgs buf normalizeAddr 1
    buf.Emit(movMemDisp8Reg Reg.RBP -8y Reg.RAX)

    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP -32y)
    buf.Emit(X64.addImm32 Reg.RAX 8)
    buf.Emit(movMemDisp8Reg Reg.RBP -32y Reg.RAX)
    buf.Emit(X64.jmpRel32 0)
    let jmpLoopPatch = buf.Position - 4
    patchRel32At buf jmpLoopPatch loopPos

    let donePos = buf.Position
    patchRel32At buf jleDonePatch donePos
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP -8y)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileJsObjectFromEntriesMethodAdapter" buf

let compileJsMethodBuiltinAdapter3 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)          // RBX = method frame ptr
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)

    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 24y)     // user arg count

    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    let jgHasArg0Pos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
    buf.Emit(X64.movImm64 Reg.RDX (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    let jmpArg0ReadyPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasArg0Pos = buf.Position
    buf.PatchInt32(jgHasArg0Pos + 2, hasArg0Pos - (jgHasArg0Pos + 6))
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBX 32y)
    let arg0ReadyPos = buf.Position
    buf.PatchInt32(jmpArg0ReadyPos + 1, arg0ReadyPos - (jmpArg0ReadyPos + 5))

    buf.Emit(X64.cmpImm32 Reg.RCX 1)
    let jgHasArg1Pos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
    buf.Emit(X64.movImm64 Reg.RSI (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    let jmpArg1ReadyPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasArg1Pos = buf.Position
    buf.PatchInt32(jgHasArg1Pos + 2, hasArg1Pos - (jgHasArg1Pos + 6))
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBX 40y)
    let arg1ReadyPos = buf.Position
    buf.PatchInt32(jmpArg1ReadyPos + 1, arg1ReadyPos - (jmpArg1ReadyPos + 5))

    buf.Emit(X64.cmpImm32 Reg.RCX 2)
    let jgHasArg2Pos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
    buf.Emit(X64.movImm64 Reg.R8 (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    let jmpArg2ReadyPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasArg2Pos = buf.Position
    buf.PatchInt32(jgHasArg2Pos + 2, hasArg2Pos - (jgHasArg2Pos + 6))
    buf.Emit(movRegMemDisp8 Reg.R8 Reg.RBX 48y)
    let arg2ReadyPos = buf.Position
    buf.PatchInt32(jmpArg2ReadyPos + 1, arg2ReadyPos - (jmpArg2ReadyPos + 5))

    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBX 16y)     // thisArg at frame+16
    emitAdapterSaveR13BeforeRawArgs buf 4
    buf.Emit(X64.push Reg.R8)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RAX)
    emitAdapterRawCallAfterArgs buf builtinAddr 4
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileJsMethodBuiltinAdapter3" buf

/// JS_FNAPPLY_TRACE flight recorder: store (calleeCodeAddr, thisArg, siteId)
/// to the file-backed trace page just before dispatching a JS callee. Reads
/// the page base from a perf slot at runtime (zero overhead when unset, and
/// snapshot-safe — the slot address is fixed, the page address is not).
/// Requires RSI = callee code address and RCX = thisArg; clobbers RAX (dead
/// at every instrumented site — the call is about to overwrite it).
let private emitFnApplyTraceStore (buf: CodeBuffer) (siteId: int) =
    // Ring layout: [0]=cursor, entries at +64: 64 x 32 bytes of
    // [code][thisArg][siteId][0]. Newest entry = (cursor-1) & 63.
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Runtime.Builtins.fnApplyTraceSlotAddr ())))
    buf.Emit(movRegMem Reg.RAX Reg.RAX)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jzSkipPos = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(movRegMem Reg.R10 Reg.RAX)               // r10 = cursor
    buf.Emit(andImm32 Reg.R10 63)
    buf.Emit(X64.shlImm Reg.R10 5)
    buf.Emit(X64.addRegReg Reg.R10 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R10 64)                 // r10 = entry addr
    buf.Emit(movMemReg Reg.R10 Reg.RSI)               // [e]    = callee code addr
    buf.Emit(movMemDisp8Reg Reg.R10 8y Reg.RCX)       // [e+8]  = thisArg
    buf.Emit([| 0x49uy; 0xC7uy; 0x42uy; 0x10uy |])    // mov qword [r10+16], siteId
    buf.Emit(System.BitConverter.GetBytes(int32 siteId))
    buf.Emit(movRegMem Reg.R10 Reg.RAX)               // cursor++
    buf.Emit(X64.addImm32 Reg.R10 1)
    buf.Emit(movMemReg Reg.RAX Reg.R10)
    let skipPos = buf.Position
    buf.PatchInt32(jzSkipPos + 2, skipPos - (jzSkipPos + 6))
    buf.Emit(X64.pop Reg.R10)

let compileJsFunctionCallMethodAdapter (jit: JitCompiler) : int64 =
    let undefinedValue = uint64 (int64 Js.Value.Tagged.jsUndefined)
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    let fnApplyBadTraceAddr = getFnApplyBadTraceCallbackPtr ()
    let funcTableBase = uint64 (Js.Runtime.FuncTable.baseAddress())
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)          // RBP = JsCall frame ptr - 8
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.subImm32 Reg.RSP 8)                 // match fn_apply's dynamic-call alignment base

    emitReloadAllocPtrForAdapter buf

    buf.Emit(movRegMemDisp8 Reg.RBX Reg.RBP 16y)     // target function = method thisArg
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP 24y)     // Function.prototype.call user argc
    buf.Emit(X64.truncate32 Reg.RBX)
    buf.Emit(X64.truncate32 Reg.RDX)

    // call() uses its first user argument as the target thisArg.
    buf.Emit(X64.cmpImm32 Reg.RDX 0)
    let jleNoThisPos = buf.Position
    buf.Emit(X64.jleRel32 0)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 32y)
    buf.Emit(X64.movRegReg Reg.RDI Reg.RDX)
    buf.Emit(X64.subImm32 Reg.RDI 1)                 // target user argc excludes call-this
    let jmpThisReadyPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let noThisPos = buf.Position
    patchRel32At buf (jleNoThisPos + 2) noThisPos
    buf.Emit(X64.movImm64 Reg.RCX undefinedValue)
    buf.Emit(X64.xorRegReg Reg.RDI Reg.RDI)
    let thisReadyPos = buf.Position
    patchRel32At buf (jmpThisReadyPos + 1) thisReadyPos

    // Validate and decode the target closure exactly like fn_apply, but pass
    // the existing call() frame directly instead of allocating an args array
    // and unpacking it again.
    let badFnJumps = ResizeArray<int>()
    let addBadJump pos = badFnJumps.Add(pos)

    buf.Emit(X64.movRegReg Reg.RAX Reg.RBX)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jnzBadFnPos = buf.Position
    buf.Emit(X64.jneRel32 0)
    addBadJump jnzBadFnPos

    buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 allocPtrDisp)
    buf.Emit(X64.cmpRegReg Reg.RSI Reg.R14)
    let jbBadFnAbsPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x82uy; 0uy; 0uy; 0uy; 0uy |])
    addBadJump jbBadFnAbsPos
    buf.Emit(X64.movRegReg Reg.R10 Reg.RSI)
    buf.Emit(X64.addImm32 Reg.R10 8)
    buf.Emit(X64.cmpRegReg Reg.R10 Reg.R11)
    let jaBadFnAbsPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x87uy; 0uy; 0uy; 0uy; 0uy |])
    addBadJump jaBadFnAbsPos
    buf.Emit([| 0x80uy; 0x3Euy; 0x07uy |])           // cmp byte ptr [rsi], 7
    let jneNotForwardedPos = buf.Position
    buf.Emit(X64.jneRel32 0)
    buf.Emit([| 0x48uy; 0x63uy; 0x5Euy; 0x04uy |])   // movsxd rbx, [rsi+4]
    buf.Emit(X64.testRegReg Reg.RBX Reg.RBX)
    let jzBadFnForwardedPos = buf.Position
    buf.Emit(X64.jeRel32 0)
    addBadJump jzBadFnForwardedPos
    buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)
    let notForwardedPos = buf.Position
    buf.PatchInt32(jneNotForwardedPos + 2, notForwardedPos - (jneNotForwardedPos + 6))

    buf.Emit(X64.movImm64 Reg.R15 1UL)               // default compat env arg = closure
    let metadataDecodedJumps = ResizeArray<int>()
    let emitDecodeClosureMetaFromRax () =
        buf.Emit(X64.movRegReg Reg.R10 Reg.RAX)
        buf.Emit(andImm32 Reg.R10 7)
        buf.Emit(X64.cmpImm32 Reg.R10 1)
        let jneNoMetaPos = buf.Position
        buf.Emit(X64.jneRel32 0)
        buf.Emit(X64.cmpImm32 Reg.RAX 0)
        let jgeNoMetaPos = buf.Position
        buf.Emit(X64.jgeRel32 0)
        buf.Emit(X64.subImm32 Reg.RAX 1)
        buf.Emit(X64.sarImm Reg.RAX 3)
        buf.Emit(X64.xorRegReg Reg.R10 Reg.R10)
        buf.Emit(subRegReg Reg.R10 Reg.RAX)
        buf.Emit(X64.movRegReg Reg.RAX Reg.R10)
        buf.Emit(X64.subImm32 Reg.RAX 1)
        buf.Emit(andImm32 Reg.RAX 1)
        buf.Emit(X64.movRegReg Reg.R15 Reg.RAX)
        let jmpDecodedPos = buf.Position
        buf.Emit(X64.jmpRel32 0)
        let noMetaPos = buf.Position
        buf.PatchInt32(jneNoMetaPos + 2, noMetaPos - (jneNoMetaPos + 6))
        buf.PatchInt32(jgeNoMetaPos + 2, noMetaPos - (jgeNoMetaPos + 6))
        metadataDecodedJumps.Add(jmpDecodedPos)

    buf.Emit([| 0x8Buy; 0x06uy |])                   // mov eax, [rsi] header
    buf.Emit(X64.movRegReg Reg.R10 Reg.RAX)
    buf.Emit(X64.shrImm Reg.R10 8)
    buf.Emit(andImm32 Reg.R10 0xFF)
    buf.Emit(X64.cmpImm32 Reg.R10 0x43)              // modern call-metadata layout
    let jneNoCallMetaMagicPos = buf.Position
    buf.Emit(X64.jneRel32 0)
    buf.Emit(X64.shrImm Reg.RAX 16)
    buf.Emit(X64.cmpImm32 Reg.RAX 4)
    let jbNoCallMetaPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x82uy; 0uy; 0uy; 0uy; 0uy |])
    buf.Emit([| 0x48uy; 0x63uy; 0x46uy; 0x10uy |])   // movsxd rax, [rsi+16]
    emitDecodeClosureMetaFromRax ()
    let noCallMetaPos = buf.Position
    buf.PatchInt32(jneNoCallMetaMagicPos + 2, noCallMetaPos - (jneNoCallMetaMagicPos + 6))
    buf.PatchInt32(jbNoCallMetaPos + 2, noCallMetaPos - (jbNoCallMetaPos + 6))
    buf.Emit([| 0x48uy; 0x63uy; 0x46uy; 0x08uy |])   // movsxd rax, [rsi+8]
    emitDecodeClosureMetaFromRax ()
    let noClosureMetaPos = buf.Position
    for jmpDecodedPos in metadataDecodedJumps do
        buf.PatchInt32(jmpDecodedPos + 1, noClosureMetaPos - (jmpDecodedPos + 5))

    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RSI 4y)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.cmpImm32 Reg.RAX 1)
    let jneBadFnFuncIdxPos = buf.Position
    buf.Emit(X64.jneRel32 0)
    addBadJump jneBadFnFuncIdxPos
    buf.Emit([| 0x48uy; 0x63uy; 0x76uy; 0x04uy |])   // movsxd rsi, [rsi+4]
    buf.Emit(andImm32 Reg.RSI -8)
    buf.Emit(X64.movImm64 Reg.RAX funcTableBase)
    buf.Emit(X64.addRegReg Reg.RSI Reg.RAX)
    buf.Emit(movRegMem Reg.RSI Reg.RSI)
    buf.Emit(X64.testRegReg Reg.RSI Reg.RSI)
    let jzBadFnCodePtrPos = buf.Position
    buf.Emit(X64.jeRel32 0)
    addBadJump jzBadFnCodePtrPos
    buf.Emit(X64.cmpImm32 Reg.RSI 4096)
    let jbeBadFnCodePtrLowPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x86uy; 0uy; 0uy; 0uy; 0uy |])
    addBadJump jbeBadFnCodePtrLowPos

    // Stack alignment for direct JsCall dispatch from the call() adapter.
    buf.Emit(X64.movRegReg Reg.R8 Reg.RDI)
    buf.Emit(X64.addImm32 Reg.R8 2)                  // actual args + argCount + thisArg
    buf.Emit(X64.addRegReg Reg.R8 Reg.R15)           // plus optional closure env arg
    buf.Emit(X64.shlImm Reg.R8 3)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RBP)
    buf.Emit(X64.subImm32 Reg.RAX 24)
    buf.Emit(subRegReg Reg.RAX Reg.R8)
    buf.Emit(andImm32 Reg.RAX 0xF)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jzNoAlignPadPos = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.push Reg.RAX)                       // dummy padding
    let noAlignPadPos = buf.Position
    buf.PatchInt32(jzNoAlignPadPos + 2, noAlignPadPos - (jzNoAlignPadPos + 6))

    // Push target arguments from call()'s user args in reverse order, skipping
    // user arg 0 because that is the target thisArg.
    buf.Emit(X64.cmpImm32 Reg.RDI 0)
    let jleArgsPushedPos = buf.Position
    buf.Emit(X64.jleRel32 0)
    buf.Emit(X64.movRegReg Reg.R8 Reg.RDI)
    buf.Emit(X64.subImm32 Reg.R8 1)
    let pushLoopPos = buf.Position
    buf.Emit(movsxdRegMemSibDisp8 Reg.R10 Reg.RBP Reg.R8 8 40y)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.subImm32 Reg.R8 1)
    let jgePushLoopOffset = pushLoopPos - (buf.Position + 6)
    buf.Emit([| 0x0Fuy; 0x8Duy |])
    buf.Emit(System.BitConverter.GetBytes(int32 jgePushLoopOffset))
    let argsPushedPos = buf.Position
    buf.PatchInt32(jleArgsPushedPos + 2, argsPushedPos - (jleArgsPushedPos + 6))

    buf.Emit(X64.cmpImm32 Reg.R15 0)
    let jeSkipClosurePushPos = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.push Reg.RBX)
    let skipClosurePushPos = buf.Position
    buf.PatchInt32(jeSkipClosurePushPos + 2, skipClosurePushPos - (jeSkipClosurePushPos + 6))

    buf.Emit(X64.movRegReg Reg.RAX Reg.RDI)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R15)
    buf.Emit(X64.push Reg.RAX)                       // argCount
    buf.Emit(X64.push Reg.RCX)                       // thisArg

    emitFnApplyTraceStore buf 1
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(callReg Reg.RSI)
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.subImm32 Reg.RSP 24)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)

    let epiloguePos = buf.Position
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let badFnDefaultPos = buf.Position
    for patchPos in badFnJumps do
        buf.PatchInt32(patchPos + 2, badFnDefaultPos - (patchPos + 6))
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.movRegReg Reg.RDI Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RSI Reg.RCX)
    buf.Emit(X64.movRegReg Reg.RCX Reg.R15)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 fnApplyBadTraceAddr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RDX)
    buf.Emit(X64.pop Reg.RCX)
    buf.Emit(X64.pop Reg.RBX)
    let teAddr = Js.IR.LowCodeGen.getTypeErrorThrow()
    if teAddr <> 0L then
        buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagPropHashAddr)
        buf.Emit(X64.movImm64 Reg.RAX 0UL)
        buf.Emit(movMemReg Reg.RDX Reg.RAX)
        buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagReasonAddr)
        buf.Emit(X64.movImm64 Reg.RAX 3UL)
        buf.Emit(movMemReg Reg.RDX Reg.RAX)
        buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagAuxAddr)
        buf.Emit(movMemReg Reg.RDX Reg.RBX)
        buf.Emit(X64.push Reg.RBX)
        buf.EmitCallAddr teAddr
        buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.movImm64 Reg.RAX 3UL)
    buf.Emit(X64.jmpRel32 (epiloguePos - (buf.Position + 5)))
    writeExternalPerfMappedBuffer jit "compile_compileJsFunctionCallMethodAdapter" buf

let compileJsMethodBuiltinFoldAdapter1 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)          // RBP = method frame ptr
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.subImm32 Reg.RSP 16)

    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 24y)     // user arg count
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    let jgHasTargetPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |]) // jg .has_target
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    let jmpDoneNoTargetPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasTargetPos = buf.Position
    buf.PatchInt32(jgHasTargetPos + 2, hasTargetPos - (jgHasTargetPos + 6))
    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RBP 32y)     // target = arg0

    buf.Emit(X64.cmpImm32 Reg.RCX 1)
    let jgHasSourcesPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |]) // jg .has_sources
    let jmpDoneNoSourcesPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasSourcesPos = buf.Position
    buf.PatchInt32(jgHasSourcesPos + 2, hasSourcesPos - (jgHasSourcesPos + 6))

    buf.Emit(movMemDisp8Reg Reg.RBP -16y Reg.RCX)    // limit = argCount
    buf.Emit(X64.movImm64 Reg.R10 1UL)               // source index starts at 1
    buf.Emit(movMemDisp8Reg Reg.RBP -8y Reg.R10)

    let loopPos = buf.Position
    buf.Emit(movRegMemDisp8 Reg.R10 Reg.RBP -8y)
    buf.Emit(movRegMemDisp8 Reg.R11 Reg.RBP -16y)
    buf.Emit(X64.cmpRegReg Reg.R10 Reg.R11)
    let jgeDoneLoopPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Duy; 0uy; 0uy; 0uy; 0uy |]) // jge .done

    buf.Emit(leaRegSib Reg.RDI Reg.RBP Reg.R10 8)
    buf.Emit(X64.addImm32 Reg.RDI 32)
    buf.Emit(movRegMem Reg.RDX Reg.RDI)              // source = arg[index]

    buf.Emit(X64.cmpImm32 Reg.RDX (int32 Js.Value.Tagged.jsUndefined))
    let jeSkipUndefinedPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x84uy; 0uy; 0uy; 0uy; 0uy |]) // je .skip
    buf.Emit(X64.cmpImm32 Reg.RDX (int32 Js.Value.Tagged.jsNull))
    let jeSkipNullPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x84uy; 0uy; 0uy; 0uy; 0uy |]) // je .skip

    emitAdapterSaveR13BeforeRawArgs buf 2
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.R13)
    emitAdapterRawCallAfterArgs buf builtinAddr 2
    buf.Emit(X64.movRegReg Reg.R13 Reg.RAX)

    let skipPos = buf.Position
    buf.PatchInt32(jeSkipUndefinedPos + 2, skipPos - (jeSkipUndefinedPos + 6))
    buf.PatchInt32(jeSkipNullPos + 2, skipPos - (jeSkipNullPos + 6))

    buf.Emit(movRegMemDisp8 Reg.R10 Reg.RBP -8y)
    buf.Emit(X64.addImm32 Reg.R10 1)
    buf.Emit(movMemDisp8Reg Reg.RBP -8y Reg.R10)
    buf.Emit(X64.jmpRel32 (loopPos - (buf.Position + 5)))

    let returnTargetPos = buf.Position
    buf.PatchInt32(jgeDoneLoopPos + 2, returnTargetPos - (jgeDoneLoopPos + 6))
    buf.PatchInt32(jmpDoneNoSourcesPos + 1, returnTargetPos - (jmpDoneNoSourcesPos + 5))
    buf.Emit(X64.movRegReg Reg.RAX Reg.R13)
    let donePos = buf.Position
    buf.PatchInt32(jmpDoneNoTargetPos + 1, donePos - (jmpDoneNoTargetPos + 5))
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileJsMethodBuiltinFoldAdapter1" buf

let compileJsMethodBuiltinVarargsPushAdapter (jit: JitCompiler) (pushAddr: int64) (lenAddr: int64) : int64 =
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)          // RBP = method frame ptr
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.subImm32 Reg.RSP 24)

    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RBP 16y)     // R13 = thisArg
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 24y)     // RCX = user arg count
    buf.Emit(movMemDisp8Reg Reg.RBP -16y Reg.RCX)
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    let jgHasArgsPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |]) // jg .has_args

    // push() with no user args returns current length.
    emitAdapterSaveR13BeforeRawArgs buf 1
    buf.Emit(X64.push Reg.R13)
    emitAdapterRawCallAfterArgs buf lenAddr 1
    buf.Emit(movMemDisp8Reg Reg.RBP -24y Reg.RAX)
    let jmpDoneNoArgsPos = buf.Position
    buf.Emit(X64.jmpRel32 0)

    let hasArgsPos = buf.Position
    buf.PatchInt32(jgHasArgsPos + 2, hasArgsPos - (jgHasArgsPos + 6))
    buf.Emit(X64.movImm64 Reg.R10 0UL)               // first user arg index
    buf.Emit(movMemDisp8Reg Reg.RBP -8y Reg.R10)

    let loopPos = buf.Position
    buf.Emit(movRegMemDisp8 Reg.R10 Reg.RBP -8y)
    buf.Emit(movRegMemDisp8 Reg.R11 Reg.RBP -16y)
    buf.Emit(X64.cmpRegReg Reg.R10 Reg.R11)
    let jgeDoneLoopPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Duy; 0uy; 0uy; 0uy; 0uy |]) // jge .done

    buf.Emit(leaRegSib Reg.RDI Reg.RBP Reg.R10 8)
    buf.Emit(X64.addImm32 Reg.RDI 32)
    buf.Emit(movRegMem Reg.RDX Reg.RDI)              // RDX = current arg

    emitAdapterSaveR13BeforeRawArgs buf 2
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.R13)
    emitAdapterRawCallAfterArgs buf pushAddr 2
    buf.Emit(movMemDisp8Reg Reg.RBP -24y Reg.RAX)

    buf.Emit(movRegMemDisp8 Reg.R10 Reg.RBP -8y)
    buf.Emit(X64.addImm32 Reg.R10 1)
    buf.Emit(movMemDisp8Reg Reg.RBP -8y Reg.R10)
    buf.Emit(X64.jmpRel32 (loopPos - (buf.Position + 5)))

    let donePos = buf.Position
    buf.PatchInt32(jgeDoneLoopPos + 2, donePos - (jgeDoneLoopPos + 6))
    buf.PatchInt32(jmpDoneNoArgsPos + 1, donePos - (jmpDoneNoArgsPos + 5))

    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP -24y)
    buf.Emit(X64.addImm32 Reg.RSP 24)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileJsMethodBuiltinVarargsPushAdapter" buf

/// Hand-assembled JS-call adapter for Array.of-style varargs packaging.
/// Preserves current engine behavior by returning a fresh array containing all
/// user arguments in order, ignoring the JS-call receiver.
let compileJsArrayOfAdapter (jit: JitCompiler) : int64 =
    let arrAllocAddr = Js.Runtime.BuiltinRegistry.getAddress "arr_alloc"
    let methodArrPushAddr = Js.Runtime.BuiltinRegistry.getAddress "method_arr_push"
    let buf = CodeBuffer()

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)          // RBP = method frame ptr
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.subImm32 Reg.RSP 16)

    // Allocate an empty result array.
    buf.Emit(X64.movImm64 Reg.RAX 0UL)
    emitAdapterSaveR13BeforeRawArgs buf 1
    buf.Emit(X64.push Reg.RAX)
    emitAdapterRawCallAfterArgs buf arrAllocAddr 1
    buf.Emit(X64.movRegReg Reg.R13 Reg.RAX)          // R13 = result array

    // User arguments start at frame+32 for native no-env adapters.
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 24y)
    buf.Emit(movMemDisp8Reg Reg.RBP -16y Reg.RCX)
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    let jgHasArgsPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |]) // jg .has_args
    let jmpDoneNoArgsPos = buf.Position
    buf.Emit(X64.jmpRel32 0)

    let hasArgsPos = buf.Position
    buf.PatchInt32(jgHasArgsPos + 2, hasArgsPos - (jgHasArgsPos + 6))
    buf.Emit(X64.movImm64 Reg.R10 0UL)               // current user arg index
    buf.Emit(movMemDisp8Reg Reg.RBP -8y Reg.R10)

    let loopPos = buf.Position
    buf.Emit(movRegMemDisp8 Reg.R10 Reg.RBP -8y)
    buf.Emit(movRegMemDisp8 Reg.R11 Reg.RBP -16y)
    buf.Emit(X64.cmpRegReg Reg.R10 Reg.R11)
    let jgeDoneLoopPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Duy; 0uy; 0uy; 0uy; 0uy |]) // jge .done

    buf.Emit(leaRegSib Reg.RDI Reg.RBP Reg.R10 8)
    buf.Emit(X64.addImm32 Reg.RDI 32)
    buf.Emit(movRegMem Reg.RDX Reg.RDI)              // RDX = current arg

    emitAdapterSaveR13BeforeRawArgs buf 2
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.R13)
    emitAdapterRawCallAfterArgs buf methodArrPushAddr 2

    buf.Emit(movRegMemDisp8 Reg.R10 Reg.RBP -8y)
    buf.Emit(X64.addImm32 Reg.R10 1)
    buf.Emit(movMemDisp8Reg Reg.RBP -8y Reg.R10)
    buf.Emit(X64.jmpRel32 (loopPos - (buf.Position + 5)))

    let donePos = buf.Position
    buf.PatchInt32(jgeDoneLoopPos + 2, donePos - (jgeDoneLoopPos + 6))
    buf.PatchInt32(jmpDoneNoArgsPos + 1, donePos - (jmpDoneNoArgsPos + 5))

    buf.Emit(X64.movRegReg Reg.RAX Reg.R13)
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    writeExternalPerfMappedBuffer jit "compile_compileJsArrayOfAdapter" buf

let mutable private boundCallInvokerCode: int64 option = None
let mutable private boundCallInvokerFuncIdxSmi: int32 option = None

let private ensureBoundCallInvoker (jit: JitCompiler) : int32 =
    match boundCallInvokerFuncIdxSmi with
    | Some smi -> smi
    | None ->
        let arrAllocAddr = Js.Runtime.BuiltinRegistry.getAddress "arr_alloc"
        let methodArrPushAddr = Js.Runtime.BuiltinRegistry.getAddress "method_arr_push"
        let fnApplyAddr = Js.Runtime.BuiltinRegistry.getAddress "fn_apply"
        let buf = CodeBuffer()

        buf.Emit(X64.push Reg.RBP)
        buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
        buf.Emit(X64.push Reg.RBX)
        buf.Emit(X64.push Reg.R12)
        buf.Emit(X64.push Reg.R13)
        buf.Emit(X64.push Reg.R15)
        buf.Emit(X64.subImm32 Reg.RSP 64)

        // [RBP+24] = argCount, [RBP+32] = closure env, [RBP+40..] = user args
        buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 32y)    // RAX = closure env bits
        buf.Emit(X64.addRegReg Reg.RAX Reg.R14)         // RAX = absolute closure env
        buf.Emit([| 0x80uy; 0x38uy; 0x07uy |])          // .env_fwd_check: cmp byte ptr [rax], 7
        buf.Emit([| 0x75uy; 0x08uy |])                  // jne .env_not_fwd
        buf.Emit([| 0x8Buy; 0x40uy; 0x04uy |])          // mov eax, dword ptr [rax+4]
        buf.Emit([| 0x4Cuy; 0x01uy; 0xF0uy |])          // add rax, r14
        buf.Emit([| 0xEBuy; 0xF3uy |])                  // jmp .env_fwd_check
        // captures: fn, boundThis, boundArgsArray
        buf.Emit(movReg32MemDisp8 Reg.R10 Reg.RAX 16y)
        buf.Emit(movMemDisp8Reg Reg.RBP -40y Reg.R10)
        buf.Emit(movReg32MemDisp8 Reg.R10 Reg.RAX 20y)
        buf.Emit(movMemDisp8Reg Reg.RBP -48y Reg.R10)
        buf.Emit(movReg32MemDisp8 Reg.R10 Reg.RAX 24y)
        buf.Emit(movMemDisp8Reg Reg.RBP -56y Reg.R10)

        // result = arr_alloc(0)
        buf.Emit(X64.movImm64 Reg.RAX 0UL)
        emitAdapterSaveR13BeforeRawArgs buf 1
        buf.Emit(X64.push Reg.RAX)
        emitAdapterRawCallAfterArgs buf arrAllocAddr 1
        buf.Emit(X64.movRegReg Reg.R13 Reg.RAX)         // R13 = result array bits

        // Copy bound args array into result if it is a valid array.
        buf.Emit(movRegMemDisp8 Reg.RBX Reg.RBP -56y)
        buf.Emit(X64.movRegReg Reg.RAX Reg.RBX)
        buf.Emit(andImm32 Reg.RAX 7)
        buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
        let jnzSkipBoundArgsPos = buf.Position
        buf.Emit(X64.jneRel32 0)
        buf.Emit(X64.testRegReg Reg.RBX Reg.RBX)
        let jzSkipBoundArgsPos = buf.Position
        buf.Emit(X64.jeRel32 0)
        buf.Emit(X64.movRegReg Reg.RAX Reg.RBX)
        buf.Emit(X64.addRegReg Reg.RAX Reg.R14)
        buf.Emit([| 0x80uy; 0x38uy; 0x07uy |])          // .bound_fwd_check
        buf.Emit([| 0x75uy; 0x08uy |])                  // jne .bound_not_fwd
        buf.Emit([| 0x8Buy; 0x40uy; 0x04uy |])          // mov eax, dword ptr [rax+4]
        buf.Emit([| 0x4Cuy; 0x01uy; 0xF0uy |])          // add rax, r14
        buf.Emit([| 0xEBuy; 0xF3uy |])                  // jmp .bound_fwd_check
        buf.Emit([| 0x80uy; 0x38uy; 0x04uy |])          // .bound_not_fwd: cmp byte ptr [rax], 4
        let jneSkipBoundArgsNonArrayPos = buf.Position
        buf.Emit(X64.jneRel32 0)
        buf.Emit(movReg32MemDisp8 Reg.RDI Reg.RAX 0y)   // RDI = array header
        buf.Emit(X64.shrImm Reg.RDI 16)                 // RDI = length
        buf.Emit(movMemDisp8Reg Reg.RBP -64y Reg.RDI)
        buf.Emit(X64.testRegReg Reg.RDI Reg.RDI)
        let jzSkipBoundArgsZeroLenPos = buf.Position
        buf.Emit(X64.jeRel32 0)
        buf.Emit(X64.addImm32 Reg.RAX 8)                // RAX = elements base
        buf.Emit(movMemDisp8Reg Reg.RBP -80y Reg.RAX)
        buf.Emit(X64.movImm64 Reg.R8 0UL)               // R8 = index
        buf.Emit(movMemDisp8Reg Reg.RBP -72y Reg.R8)
        let boundLoopPos = buf.Position
        buf.Emit(movRegMemDisp8 Reg.R8 Reg.RBP -72y)
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBP -64y)
        buf.Emit(X64.cmpRegReg Reg.R8 Reg.RDI)
        let jgeBoundDonePos = buf.Position
        buf.Emit([| 0x0Fuy; 0x8Duy; 0uy; 0uy; 0uy; 0uy |])
        buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP -80y)
        buf.Emit(X64.movRegReg Reg.R9 Reg.R8)
        buf.Emit(X64.shlImm Reg.R9 2)
        buf.Emit(X64.addRegReg Reg.R9 Reg.RAX)
        buf.Emit([| 0x49uy; 0x63uy; 0x11uy |])          // movsxd rdx, [r9]
        emitAdapterSaveR13BeforeRawArgs buf 2
        buf.Emit(X64.push Reg.RDX)
        buf.Emit(X64.push Reg.R13)
        emitAdapterRawCallAfterArgs buf methodArrPushAddr 2
        buf.Emit(movRegMemDisp8 Reg.R8 Reg.RBP -72y)
        buf.Emit(X64.addImm32 Reg.R8 1)
        buf.Emit(movMemDisp8Reg Reg.RBP -72y Reg.R8)
        buf.Emit(X64.jmpRel32 (boundLoopPos - (buf.Position + 5)))
        let boundDonePos = buf.Position
        buf.PatchInt32(jgeBoundDonePos + 2, boundDonePos - (jgeBoundDonePos + 6))
        let skipBoundArgsPos = buf.Position
        buf.PatchInt32(jnzSkipBoundArgsPos + 2, skipBoundArgsPos - (jnzSkipBoundArgsPos + 6))
        buf.PatchInt32(jzSkipBoundArgsPos + 2, skipBoundArgsPos - (jzSkipBoundArgsPos + 6))
        buf.PatchInt32(jneSkipBoundArgsNonArrayPos + 2, skipBoundArgsPos - (jneSkipBoundArgsNonArrayPos + 6))
        buf.PatchInt32(jzSkipBoundArgsZeroLenPos + 2, skipBoundArgsPos - (jzSkipBoundArgsZeroLenPos + 6))

        // Append incoming user args (indices 1..argCount-1).
        buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 24y)    // RCX = raw argCount
        buf.Emit(movMemDisp8Reg Reg.RBP -88y Reg.RCX)
        buf.Emit(X64.cmpImm32 Reg.RCX 0)
        let jgHasUserArgsPos = buf.Position
        buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
        let jmpNoUserArgsPos = buf.Position
        buf.Emit(X64.jmpRel32 0)
        let hasUserArgsPos = buf.Position
        buf.PatchInt32(jgHasUserArgsPos + 2, hasUserArgsPos - (jgHasUserArgsPos + 6))
        buf.Emit(X64.movImm64 Reg.R8 1UL)               // first user arg index
        buf.Emit(movMemDisp8Reg Reg.RBP -72y Reg.R8)
        let userLoopPos = buf.Position
        buf.Emit(movRegMemDisp8 Reg.R8 Reg.RBP -72y)
        buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP -88y)
        buf.Emit(X64.cmpRegReg Reg.R8 Reg.RCX)
        let jgeUserDonePos = buf.Position
        buf.Emit([| 0x0Fuy; 0x8Duy; 0uy; 0uy; 0uy; 0uy |])
        buf.Emit(leaRegSib Reg.R9 Reg.RBP Reg.R8 8)
        buf.Emit(X64.addImm32 Reg.R9 32)                // slot base 40 = 32 + 8*1
        buf.Emit(movRegMem Reg.RDX Reg.R9)
        emitAdapterSaveR13BeforeRawArgs buf 2
        buf.Emit(X64.push Reg.RDX)
        buf.Emit(X64.push Reg.R13)
        emitAdapterRawCallAfterArgs buf methodArrPushAddr 2
        buf.Emit(movRegMemDisp8 Reg.R8 Reg.RBP -72y)
        buf.Emit(X64.addImm32 Reg.R8 1)
        buf.Emit(movMemDisp8Reg Reg.RBP -72y Reg.R8)
        buf.Emit(X64.jmpRel32 (userLoopPos - (buf.Position + 5)))
        let userDonePos = buf.Position
        buf.PatchInt32(jgeUserDonePos + 2, userDonePos - (jgeUserDonePos + 6))
        let noUserArgsPos = buf.Position
        buf.PatchInt32(jmpNoUserArgsPos + 1, noUserArgsPos - (jmpNoUserArgsPos + 5))

        // Call fn_apply(fn, boundThis, resultArgs)
        buf.Emit(X64.movRegReg Reg.RDX Reg.R13)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBP -48y)
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBP -40y)
        emitAdapterSaveR13BeforeRawArgs buf 3
        buf.Emit(X64.push Reg.RDX)
        buf.Emit(X64.push Reg.RSI)
        buf.Emit(X64.push Reg.RDI)
        emitAdapterRawCallAfterArgs buf fnApplyAddr 3

        buf.Emit(X64.addImm32 Reg.RSP 64)
        buf.Emit(X64.pop Reg.R15)
        buf.Emit(X64.pop Reg.R13)
        buf.Emit(X64.pop Reg.R12)
        buf.Emit(X64.pop Reg.RBX)
        buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
        buf.Emit(X64.pop Reg.RBP)
        buf.Emit(X64.ret ())

        let codeAddr = writeExternalPerfMappedBuffer jit "compile_bound_call_invoker" buf
        let funcIdx = Js.Runtime.FuncTable.register codeAddr
        let smi = (funcIdx <<< 3) ||| 1
        printfn "  compiled bound_call_invoker @ 0x%X" codeAddr
        boundCallInvokerCode <- Some codeAddr
        boundCallInvokerFuncIdxSmi <- Some smi
        smi

let createBoundFunctionValue
    (jit: JitCompiler)
    (fnBits: int64)
    (boundThisBits: int64)
    (boundArgsArrayBits: int64)
    : int64 =
    let rootStart =
        Js.Runtime.Roots.pushTemporaryRoots [| fnBits; boundThisBits; boundArgsArrayBits |]
    try
        let boundFuncIdxSmi = ensureBoundCallInvoker jit
        let heap = Js.Runtime.Heap.get()
        let jitAllocPtr = Marshal.ReadInt64(Js.Runtime.Context.contextPtr)
        if jitAllocPtr > 0L then
            heap.SyncWithJitAllocPtr(nativeint jitAllocPtr)
        let rooted = Js.Runtime.Roots.readTemporaryRoots rootStart 3
        let ptr = heap.AllocRaw(32)
        Marshal.WriteInt32(ptr, int32 (3L ||| (0x42L <<< 8) ||| (6L <<< 16)))
        Marshal.WriteInt32(ptr + 4n, boundFuncIdxSmi)
        Marshal.WriteInt32(ptr + 8n, 1)
        Marshal.WriteInt32(ptr + 12n, int32 Js.Value.Tagged.jsUndefined)
        Marshal.WriteInt32(ptr + 16n, int32 rooted.[0])
        Marshal.WriteInt32(ptr + 20n, int32 rooted.[1])
        Marshal.WriteInt32(ptr + 24n, int32 rooted.[2])
        Marshal.WriteInt32(ptr + 28n, 0)
        Marshal.WriteInt64(Js.Runtime.Context.contextPtr, int64 (heap.FreePtr()))
        int64 (int32 (int64 ptr - int64 Js.Value.Tagged.heapBase))
    finally
        Js.Runtime.Roots.popTemporaryRoots rootStart

let compileJsBindAdapter (jit: JitCompiler) : int64 =
    let arrAllocAddr = Js.Runtime.BuiltinRegistry.getAddress "arr_alloc"
    let methodArrPushAddr = Js.Runtime.BuiltinRegistry.getAddress "method_arr_push"
    let closureCreate3Addr = Js.Runtime.BuiltinRegistry.getAddress "closure_create3"
    let boundFuncIdxSmi = ensureBoundCallInvoker jit
    let buf = CodeBuffer()

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.subImm32 Reg.RSP 40)

    // Capture target function from JS-call thisArg.
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 16y)
    buf.Emit(movMemDisp8Reg Reg.RBP -32y Reg.RAX)    // target fn

    // boundThis = first user arg if present, else undefined
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 24y)     // RCX = user arg count
    buf.Emit(movMemDisp8Reg Reg.RBP -56y Reg.RCX)
    buf.Emit(X64.movImm64 Reg.RAX 3UL)               // default undefined
    buf.Emit(movMemDisp8Reg Reg.RBP -40y Reg.RAX)
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    let jleNoBoundThisPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Euy; 0uy; 0uy; 0uy; 0uy |])
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 32y)
    buf.Emit(movMemDisp8Reg Reg.RBP -40y Reg.RAX)
    let noBoundThisPos = buf.Position
    buf.PatchInt32(jleNoBoundThisPos + 2, noBoundThisPos - (jleNoBoundThisPos + 6))

    // Pack remaining bound args (indices 1..argCount-1) into an array.
    buf.Emit(X64.movImm64 Reg.RAX 0UL)
    emitAdapterSaveR13BeforeRawArgs buf 1
    buf.Emit(X64.push Reg.RAX)
    emitAdapterRawCallAfterArgs buf arrAllocAddr 1
    buf.Emit(X64.movRegReg Reg.R13 Reg.RAX)          // R13 = boundArgsArray

    // Reload user argCount after the builtin call; RCX is caller-saved.
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP -56y)
    buf.Emit(X64.cmpImm32 Reg.RCX 1)
    let jgHasBoundArgsPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
    let jmpNoBoundArgsPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let hasBoundArgsPos = buf.Position
    buf.PatchInt32(jgHasBoundArgsPos + 2, hasBoundArgsPos - (jgHasBoundArgsPos + 6))
    buf.Emit(X64.movImm64 Reg.R8 1UL)
    buf.Emit(movMemDisp8Reg Reg.RBP -64y Reg.R8)
    let boundArgsLoopPos = buf.Position
    buf.Emit(movRegMemDisp8 Reg.R8 Reg.RBP -64y)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP -56y)
    buf.Emit(X64.cmpRegReg Reg.R8 Reg.RCX)
    let jgeBoundArgsDonePos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Duy; 0uy; 0uy; 0uy; 0uy |])
    buf.Emit(leaRegSib Reg.RDI Reg.RBP Reg.R8 8)
    buf.Emit(X64.addImm32 Reg.RDI 32)
    buf.Emit(movRegMem Reg.RDX Reg.RDI)
    emitAdapterSaveR13BeforeRawArgs buf 2
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.R13)
    emitAdapterRawCallAfterArgs buf methodArrPushAddr 2
    buf.Emit(movRegMemDisp8 Reg.R8 Reg.RBP -64y)
    buf.Emit(X64.addImm32 Reg.R8 1)
    buf.Emit(movMemDisp8Reg Reg.RBP -64y Reg.R8)
    buf.Emit(X64.jmpRel32 (boundArgsLoopPos - (buf.Position + 5)))
    let boundArgsDonePos = buf.Position
    buf.PatchInt32(jgeBoundArgsDonePos + 2, boundArgsDonePos - (jgeBoundArgsDonePos + 6))
    let noBoundArgsPos = buf.Position
    buf.PatchInt32(jmpNoBoundArgsPos + 1, noBoundArgsPos - (jmpNoBoundArgsPos + 5))

    // closure_create3(boundFuncIdxSmi, smi(0), undefined, fn, boundThis, boundArgsArray)
    buf.Emit(X64.movRegReg Reg.RDX Reg.R13)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBP -40y)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBP -32y)
    emitAdapterSaveR13BeforeRawArgs buf 6
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    buf.Emit(X64.movImm64 Reg.RAX 3UL)               // name = undefined
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.movImm64 Reg.RAX 1UL)               // companion = smi(0)
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (uint32 boundFuncIdxSmi)))
    buf.Emit(X64.push Reg.RAX)
    emitAdapterRawCallAfterArgs buf closureCreate3Addr 6

    buf.Emit(X64.addImm32 Reg.RSP 40)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let codeAddr = writeExternalPerfMappedBuffer jit "compile_js_bind_adapter" buf
    printfn "  compiled js_bind_adapter @ 0x%X" codeAddr
    codeAddr

/// Hand-assembled __fn_apply(fn, thisArg, argsArray) trampoline
/// Calls fn with thisArg as the JsCall 'this' slot and argsArray elements as arguments
/// Supports arbitrary argument count (dynamic JsCall frame setup)
let private compileFnApply (jit: JitCompiler) : int64 =
    let buf = CodeBuffer()
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    let entryRBPDisp = int ContextOffsets.EntryRBP - ContextSize
    let fnApplyBadTraceAddr = getFnApplyBadTraceCallbackPtr ()
    // On entry (builtin calling convention): [RSP+8]=fn, [RSP+16]=thisArg, [RSP+24]=argsArray
    // R12=allocPtr, R14=heapBase+context (callee-saved, pinned)

    // Prologue
    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.RBX)        // closure value / scratch
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.subImm32 Reg.RSP 8)  // alignment pad

    // Load parameters: [RBP+16]=fn, [RBP+24]=thisArg, [RBP+32]=argsArray
    buf.Emit(movRegMemDisp8 Reg.RBX Reg.RBP 16y)    // RBX = fn (closure, heap offset)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 24y)    // RCX = thisArg
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP 32y)    // RDX = argsArray
    buf.Emit(X64.truncate32 Reg.RBX)
    buf.Emit(X64.truncate32 Reg.RCX)
    buf.Emit(X64.truncate32 Reg.RDX)

    // Validate fn looks like a heap-relative closure offset before dereference.
    // fn_apply can be reached from dynamic IC/accessor paths with non-callables.
    let badFnJumps = ResizeArray<int * int>()

    buf.Emit(X64.movRegReg Reg.RAX Reg.RBX)
    buf.Emit(andImm32 Reg.RAX 7)                     // require tag=0 (heap offset)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jnzBadFnPos = buf.Position
    buf.Emit(X64.jneRel32 0)                         // JNE .bad_fn (patch later)
    badFnJumps.Add(jnzBadFnPos, 771)
    // Extract function pointer from closure via function table
    // fn is a heap offset with tag=000. absolute = R14 + fn
    // Closure layout: [tag:1=3][flags:1][reserved:2][funcId:4][capturedVars...]
    // funcId is a Smi at offset 4. Code addr is in FuncTable[idx].
    let funcTableBase = uint64 (Js.Runtime.FuncTable.baseAddress())
    buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)          // RSI = fn heap offset
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)           // RSI = absolute closure address
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 allocPtrDisp) // R11 = allocPtr
    buf.Emit(X64.cmpRegReg Reg.RSI Reg.R14)
    let jbBadFnAbsPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x82uy; 0uy; 0uy; 0uy; 0uy |]) // JB .bad_fn
    badFnJumps.Add(jbBadFnAbsPos, 773)
    buf.Emit(X64.movRegReg Reg.R10 Reg.RSI)
    buf.Emit(X64.addImm32 Reg.R10 8)
    buf.Emit(X64.cmpRegReg Reg.R10 Reg.R11)
    let jaBadFnAbsPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x87uy; 0uy; 0uy; 0uy; 0uy |]) // JA .bad_fn
    badFnJumps.Add(jaBadFnAbsPos, 774)
    buf.Emit([| 0x80uy; 0x3Euy; 0x07uy |])            // cmp byte ptr [rsi], 7
    let jneNotForwardedPos = buf.Position
    buf.Emit(X64.jneRel32 0)                           // JNE .not_forwarded
    buf.Emit([| 0x48uy; 0x63uy; 0x5Euy; 0x04uy |])     // movsxd rbx, [rsi+4]
    buf.Emit(X64.testRegReg Reg.RBX Reg.RBX)
    let jzBadFnForwardedPos = buf.Position
    buf.Emit(X64.jeRel32 0)                            // JE .bad_fn
    badFnJumps.Add(jzBadFnForwardedPos, 775)
    buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)
    let notForwardedPos = buf.Position
    buf.PatchInt32(jneNotForwardedPos + 2, notForwardedPos - (jneNotForwardedPos + 6))
    // Accessor trampolines already follow forwarding chains and then trust the
    // funcId slot. Keep fn_apply consistent: non-callables are rejected by the
    // funcId/code-pointer checks below.
    // New QuoteLang closures keep call metadata in a dedicated slot so the
    // companion slot can remain an ordinary function-static property object
    // (`prototype`, etc.). Pre-call-metadata positive companion Smis keep the
    // old convention: pass the closure as args[0].
    buf.Emit(X64.movImm64 Reg.R15 1UL)               // default compat env arg = closure
    let metadataDecodedJumps = ResizeArray<int>()
    let emitDecodeClosureMetaFromRax () =
        buf.Emit(X64.movRegReg Reg.R10 Reg.RAX)
        buf.Emit(andImm32 Reg.R10 7)
        buf.Emit(X64.cmpImm32 Reg.R10 1)
        let jneNoMetaPos = buf.Position
        buf.Emit(X64.jneRel32 0)
        buf.Emit(X64.cmpImm32 Reg.RAX 0)
        let jgeNoMetaPos = buf.Position
        buf.Emit(X64.jgeRel32 0)
        buf.Emit(X64.subImm32 Reg.RAX 1)             // payload = (smiBits - 1) >> 3
        buf.Emit(X64.sarImm Reg.RAX 3)
        buf.Emit(X64.xorRegReg Reg.R10 Reg.R10)
        buf.Emit(subRegReg Reg.R10 Reg.RAX)          // -payload
        buf.Emit(X64.movRegReg Reg.RAX Reg.R10)
        buf.Emit(X64.subImm32 Reg.RAX 1)             // metadata = -payload - 1
        buf.Emit(andImm32 Reg.RAX 1)
        buf.Emit(X64.movRegReg Reg.R15 Reg.RAX)      // 1 => pass closure env, 0 => normal args
        let jmpDecodedPos = buf.Position
        buf.Emit(X64.jmpRel32 0)
        let noMetaPos = buf.Position
        buf.PatchInt32(jneNoMetaPos + 2, noMetaPos - (jneNoMetaPos + 6))
        buf.PatchInt32(jgeNoMetaPos + 2, noMetaPos - (jgeNoMetaPos + 6))
        metadataDecodedJumps.Add(jmpDecodedPos)

    buf.Emit([| 0x8Buy; 0x06uy |])                   // mov eax, [rsi] header
    buf.Emit(X64.movRegReg Reg.R10 Reg.RAX)
    buf.Emit(X64.shrImm Reg.R10 8)
    buf.Emit(andImm32 Reg.R10 0xFF)
    buf.Emit(X64.cmpImm32 Reg.R10 0x43)              // modern call-metadata layout
    let jneNoCallMetaMagicPos = buf.Position
    buf.Emit(X64.jneRel32 0)
    buf.Emit(X64.shrImm Reg.RAX 16)                  // slot count
    buf.Emit(X64.cmpImm32 Reg.RAX 4)
    let jbNoCallMetaPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x82uy; 0uy; 0uy; 0uy; 0uy |]) // JB .no_call_meta
    buf.Emit([| 0x48uy; 0x63uy; 0x46uy; 0x10uy |])   // movsxd rax, [rsi+16] call metadata
    emitDecodeClosureMetaFromRax ()
    let noCallMetaPos = buf.Position
    buf.PatchInt32(jneNoCallMetaMagicPos + 2, noCallMetaPos - (jneNoCallMetaMagicPos + 6))
    buf.PatchInt32(jbNoCallMetaPos + 2, noCallMetaPos - (jbNoCallMetaPos + 6))
    // Compatibility for closures produced before the call-metadata slot existed.
    buf.Emit([| 0x48uy; 0x63uy; 0x46uy; 0x08uy |])   // movsxd rax, [rsi+8] companion metadata
    emitDecodeClosureMetaFromRax ()
    let noClosureMetaPos = buf.Position
    for jmpDecodedPos in metadataDecodedJumps do
        buf.PatchInt32(jmpDecodedPos + 1, noClosureMetaPos - (jmpDecodedPos + 5))
    // Read funcId slot at offset 4 and require a Smi tag. Some shared-runtime
    // function-shaped objects use a different payload here; treating them as a
    // normal closure would silently misdispatch through FuncTable index 0.
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RSI 4y)      // EAX = funcId slot
    buf.Emit(andImm32 Reg.RAX 7)                     // require Smi tag = 1
    buf.Emit(X64.cmpImm32 Reg.RAX 1)
    let jneBadFnFuncIdxPos = buf.Position
    buf.Emit(X64.jneRel32 0)                         // JNE .bad_fn
    badFnJumps.Add(jneBadFnFuncIdxPos, 778)
    // Read 32-bit Smi funcId at offset 4, sign-extend to 64-bit
    // MOVSXD RSI, [RSI+4]: REX.W 63 /r with mod=01 disp8
    buf.Emit([| 0x48uy; 0x63uy; 0x76uy; 0x04uy |])   // movsxd rsi, [rsi+4]
    // Clear low 3 bits to get byte offset: smi & ~7
    buf.Emit(andImm32 Reg.RSI -8)                     // RSI = funcId & ~7 = idx * 8
    // Load code pointer from function table
    buf.Emit(X64.movImm64 Reg.RAX funcTableBase)      // RAX = funcTableBase
    buf.Emit(X64.addRegReg Reg.RSI Reg.RAX)           // RSI = funcTableBase + idx*8
    buf.Emit(movRegMem Reg.RSI Reg.RSI)               // RSI = funcTable[idx] = code pointer
    buf.Emit(X64.testRegReg Reg.RSI Reg.RSI)
    let jzBadFnCodePtrPos = buf.Position
    buf.Emit(X64.jeRel32 0)                            // JE .bad_fn (patch later)
    badFnJumps.Add(jzBadFnCodePtrPos, 779)
    buf.Emit(X64.cmpImm32 Reg.RSI 4096)
    let jbeBadFnCodePtrLowPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x86uy; 0uy; 0uy; 0uy; 0uy |]) // JBE .bad_fn
    badFnJumps.Add(jbeBadFnCodePtrLowPos, 780)
    // FuncTable uses a 4GB demand-zero reservation, so invalid 32-bit indices
    // read back as a null code pointer and take the bad-function path above.
    // Do not linearly scan JIT code intervals on every dynamic call.

    // Check if argsArray is a valid heap pointer (tag=0, non-null)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)
    buf.Emit(andImm32 Reg.RAX 7)                     // tag = argsArray & 7
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jnzNoArgsPos = buf.Position
    buf.Emit(X64.jneRel32 0)                          // JNE .no_args (patch later)

    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    let jzNoArgsPos = buf.Position
    buf.Emit(X64.jeRel32 0)                           // JE .no_args (patch later)

    // argsArray is valid. Get absolute address and length
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R14)           // RAX = absolute array addr
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 allocPtrDisp) // R11 = allocPtr
    buf.Emit(X64.cmpRegReg Reg.RAX Reg.R14)
    let jbNoArgsAbsPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x82uy; 0uy; 0uy; 0uy; 0uy |]) // JB .no_args
    buf.Emit(X64.movRegReg Reg.R10 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R10 8)
    buf.Emit(X64.cmpRegReg Reg.R10 Reg.R11)
    let jaNoArgsAbsPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x87uy; 0uy; 0uy; 0uy; 0uy |]) // JA .no_args
    // Follow forwarded args arrays.  Indexed array growth relocates the inline
    // storage and leaves a forwarding header behind; Function.apply must see
    // the live array just like normal length/index reads do.
    let followArgsForwardedPos = buf.Position
    buf.Emit([| 0x80uy; 0x38uy; 0x07uy |])            // cmp byte ptr [rax], 7
    let jneArgsNotForwardedPos = buf.Position
    buf.Emit(X64.jneRel32 0)                           // JNE .args_not_forwarded
    buf.Emit([| 0x48uy; 0x63uy; 0x40uy; 0x04uy |])     // movsxd rax, [rax+4]
    buf.Emit(X64.addRegReg Reg.RAX Reg.R14)            // RAX = forwarded absolute array addr
    buf.Emit(X64.jmpRel32 (followArgsForwardedPos - (buf.Position + 5)))
    let argsNotForwardedPos = buf.Position
    buf.PatchInt32(jneArgsNotForwardedPos + 2, argsNotForwardedPos - (jneArgsNotForwardedPos + 6))
    // Require HeapTag.Array (4) before reading array header/count.
    buf.Emit([| 0x80uy; 0x38uy; 0x04uy |])            // cmp byte ptr [rax], 4
    let jneNoArgsNonArrayPos = buf.Position
    buf.Emit(X64.jneRel32 0)                           // JNE .no_args (patch later)
    // Array header: [tag:8][flags:8][count:16] packed in first 4 bytes
    // Array slot at +4 stores expando companion pointer (compressed or 0).
    // Elements start at offset 8: [elem0:4][elem1:4]...
    buf.Emit(movReg32MemDisp8 Reg.RDI Reg.RAX 0y)    // RDI = header word (32-bit, zero-extended)
    buf.Emit(X64.shrImm Reg.RDI 16)                   // RDI = element count (upper 16 bits)
    // Defensive cap: avoid pathological arg counts from malformed values.
    buf.Emit(X64.cmpImm32 Reg.RDI 4096)
    let jaNoArgsHugeLenPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x87uy; 0uy; 0uy; 0uy; 0uy |]) // JA .no_args (patch later)

    // Test if length is 0
    buf.Emit(X64.testRegReg Reg.RDI Reg.RDI)
    let jzZeroLenPos = buf.Position
    buf.Emit(X64.jeRel32 0)                           // JE .zero_len (patch later)

    // Stack alignment: we will push N (array elems) + 2 (argCount, thisArg)
    // plus closure only for env-taking callees.
    // then CALL pushes ret addr. The saved-register prologue leaves RSP at RBP-24.
    // Compute: expected RSP = (RBP - 24) - (N+2+env)*8. If not 16-aligned, push a dummy pad.
    buf.Emit(X64.movRegReg Reg.R9 Reg.RAX)            // save array base in R9
    buf.Emit(X64.movRegReg Reg.R8 Reg.RDI)
    buf.Emit(X64.addImm32 Reg.R8 2)                   // R8 = N + 2
    buf.Emit(X64.addRegReg Reg.R8 Reg.R15)            // R8 = N + 2 + env
    buf.Emit(X64.shlImm Reg.R8 3)                     // R8 = (N+2+env) * 8
    buf.Emit(X64.movRegReg Reg.RAX Reg.RBP)
    buf.Emit(X64.subImm32 Reg.RAX 24)                 // RAX = base RSP after prologue
    buf.Emit(subRegReg Reg.RAX Reg.R8)                // RAX = (RBP-8) - (N+3)*8
    buf.Emit(andImm32 Reg.RAX 0xF)                     // RAX = expected RSP & 0xF
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jzNoAlignPadPos = buf.Position
    buf.Emit(X64.jeRel32 0)                            // JE .no_pad (already aligned)
    buf.Emit(X64.push Reg.RAX)                         // dummy padding push
    let noAlignPadPos = buf.Position
    buf.PatchInt32(jzNoAlignPadPos + 2, noAlignPadPos - (jzNoAlignPadPos + 6))
    buf.Emit(X64.movRegReg Reg.RAX Reg.R9)            // restore array base

    // Push array elements in reverse order: args[len-1]..args[0]
    // Element i is at [RAX + 8 + i*4], 32-bit sign-extended to 64-bit
    // Start from i = len-1, go down to 0
    // R8 = loop counter (starts at len-1)
    // R9 = base of elements (RAX + 8)
    buf.Emit(X64.addImm32 Reg.RAX 8)                 // RAX = base of elements
    buf.Emit(X64.movRegReg Reg.R8 Reg.RDI)
    buf.Emit(X64.subImm32 Reg.R8 1)                  // R8 = len - 1

    // .push_loop:
    let pushLoopPos = buf.Position
    // Compute element address: RAX + R8*4
    // Use R9 = R8 * 4, then R9 = RAX + R9
    buf.Emit(X64.movRegReg Reg.R9 Reg.R8)
    buf.Emit(X64.shlImm Reg.R9 2)                    // R9 = R8 * 4
    buf.Emit(X64.addRegReg Reg.R9 Reg.RAX)           // R9 = base + R8*4
    // MOVSXD R10, [R9] — read 32-bit, sign-extend to 64-bit
    // Encoding: REX.W(48+r) 63 /r  with mod=00 r/m=R9(01)
    buf.Emit([| 0x4Duy; 0x63uy; 0x11uy |])           // movsxd r10, [r9]
    buf.Emit(X64.push Reg.R10)

    // R8--; if R8 >= 0, loop
    buf.Emit(X64.subImm32 Reg.R8 1)
    // JGE .push_loop (0F 8D rel32)
    let jgeOffset = pushLoopPos - (buf.Position + 6)  // rel32 from end of JGE instruction
    buf.Emit([| 0x0Fuy; 0x8Duy |])
    buf.Emit(System.BitConverter.GetBytes(int32 jgeOffset))

    // .push_done: push optional closure env, argCount, thisArg
    let pushDonePos = buf.Position

    // Push closure as first arg only for env-taking callees.
    buf.Emit(X64.cmpImm32 Reg.R15 0)
    let jeSkipClosurePushPos = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.push Reg.RBX)
    let skipClosurePushPos = buf.Position
    buf.PatchInt32(jeSkipClosurePushPos + 2, skipClosurePushPos - (jeSkipClosurePushPos + 6))

    // Push argCount = array_len + env.
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDI)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R15)
    buf.Emit(X64.push Reg.RAX)

    // Push thisArg
    buf.Emit(X64.push Reg.RCX)

    // Call the function
    emitFnApplyTraceStore buf 2
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(callReg Reg.RSI)
    buf.Emit(X64.truncate32 Reg.RAX)

    // Restore RSP (undo all dynamic pushes)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.subImm32 Reg.RSP 24)

    // A JS callee may publish a newer allocPtr into context while restoring the caller's
    // callee-saved R12 on return. Refresh from context here instead of writing caller R12 back.
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)

    // Epilogue
    let epiloguePos = buf.Position
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    // .no_args: call with just the closure (no array args)
    let noArgsPos = buf.Position
    // Patch the two jumps to .no_args
    buf.PatchInt32(jnzNoArgsPos + 2, noArgsPos - (jnzNoArgsPos + 6))
    buf.PatchInt32(jzNoArgsPos + 2, noArgsPos - (jzNoArgsPos + 6))
    buf.PatchInt32(jbNoArgsAbsPos + 2, noArgsPos - (jbNoArgsAbsPos + 6))
    buf.PatchInt32(jaNoArgsAbsPos + 2, noArgsPos - (jaNoArgsAbsPos + 6))
    buf.PatchInt32(jneNoArgsNonArrayPos + 2, noArgsPos - (jneNoArgsNonArrayPos + 6))
    buf.PatchInt32(jaNoArgsHugeLenPos + 2, noArgsPos - (jaNoArgsHugeLenPos + 6))

    // .zero_len: same as no_args
    buf.PatchInt32(jzZeroLenPos + 2, noArgsPos - (jzZeroLenPos + 6))

    // Push optional closure env, argCount=env, thisArg.
    // Alignment: check if (RBP - 24) - (2+env)*8 is 16-aligned; if not, pad
    buf.Emit(X64.movRegReg Reg.RAX Reg.RBP)
    buf.Emit(X64.subImm32 Reg.RAX 24)
    buf.Emit(X64.movRegReg Reg.R8 Reg.R15)
    buf.Emit(X64.addImm32 Reg.R8 2)
    buf.Emit(X64.shlImm Reg.R8 3)
    buf.Emit(subRegReg Reg.RAX Reg.R8)
    buf.Emit(andImm32 Reg.RAX 0xF)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jzNoArgsPadPos = buf.Position
    buf.Emit(X64.jeRel32 0)                            // JE .no_pad
    buf.Emit(X64.push Reg.RAX)                         // alignment padding
    let noArgsPadPos = buf.Position
    buf.PatchInt32(jzNoArgsPadPos + 2, noArgsPadPos - (jzNoArgsPadPos + 6))
    buf.Emit(X64.cmpImm32 Reg.R15 0)
    let jeSkipNoArgsClosurePushPos = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.push Reg.RBX)                       // closure env
    let skipNoArgsClosurePushPos = buf.Position
    buf.PatchInt32(jeSkipNoArgsClosurePushPos + 2, skipNoArgsClosurePushPos - (jeSkipNoArgsClosurePushPos + 6))
    buf.Emit(X64.movRegReg Reg.RAX Reg.R15)          // argCount = env
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.push Reg.RCX)                       // thisArg
    emitFnApplyTraceStore buf 3
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(callReg Reg.RSI)
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.subImm32 Reg.RSP 24)
    // See main call path above: refresh caller R12 from the authoritative context value.
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    // Jump to epilogue. Keep this rel32: fn_apply is hand-sized and grows as
    // guard paths are added, so a short jump can silently wrap into later code.
    buf.Emit(X64.jmpRel32 (epiloguePos - (buf.Position + 5)))

    // .bad_fn: non-callable/invalid fn input.
    let badFnDefaultPos = buf.Position
    for (patchPos, _) in badFnJumps do
        buf.PatchInt32(patchPos + 2, badFnDefaultPos - (patchPos + 6))
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.movRegReg Reg.RDI Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RSI Reg.RCX)
    buf.Emit(X64.movRegReg Reg.RCX Reg.R15)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 fnApplyBadTraceAddr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RDX)
    buf.Emit(X64.pop Reg.RCX)
    buf.Emit(X64.pop Reg.RBX)
    let teAddr = Js.IR.LowCodeGen.getTypeErrorThrow()
    if teAddr <> 0L then
        buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagPropHashAddr)
        buf.Emit(X64.movImm64 Reg.RAX 0UL)
        buf.Emit(movMemReg Reg.RDX Reg.RAX)
        buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagReasonAddr)
        buf.Emit(X64.movImm64 Reg.RAX 3UL)
        buf.Emit(movMemReg Reg.RDX Reg.RAX)
        buf.Emit(X64.movImm64 Reg.RDX Js.IR.LowCodeGen.typeErrorDiagAuxAddr)
        buf.Emit(movMemReg Reg.RDX Reg.RBX)
        buf.Emit(X64.push Reg.RBX)  // push the fn value as argument
        buf.EmitCallAddr teAddr
        buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.movImm64 Reg.RAX 3UL)
    buf.Emit(X64.jmpRel32 (epiloguePos - (buf.Position + 5)))

    let addr, code = writeCodeBuffer jit buf
    let funcAddr = int64 addr
    Js.Runtime.BuiltinRegistry.registerByAddress "fn_apply" funcAddr 3
    printfn "  compiled fn_apply (%d bytes) @ 0x%X" code.Length funcAddr
    funcAddr

/// Protected JIT-side fn_apply wrapper.
/// This preserves the no-managed-reentry rule while giving QuoteLang runtime
/// code the same exception isolation that the old managed callback path used:
/// the callee records an uncaught throw in context.ExceptionValue and returns
/// `undefined`; the QuoteLang caller can then consume that exception explicitly.
let private compileFnApplyProtected (jit: JitCompiler) (fnApplyAddr: int64) : int64 =
    let buf = CodeBuffer()
    let entryRBPDisp = int ContextOffsets.EntryRBP - ContextSize
    let exceptionHandlerChainDisp = int ContextOffsets.ExceptionHandlerChain - ContextSize
    let exceptionValueDisp = int ContextOffsets.ExceptionValue - ContextSize

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.subImm32 Reg.RSP 16)

    buf.Emit(movRegMemDisp8 Reg.RBX Reg.RBP 16y)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 24y)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP 32y)
    buf.Emit(X64.truncate32 Reg.RBX)
    buf.Emit(X64.truncate32 Reg.RCX)
    buf.Emit(X64.truncate32 Reg.RDX)

    buf.Emit(movRegMemDisp32 Reg.R15 Reg.R14 entryRBPDisp)
    buf.Emit(movMemDisp8Reg Reg.RBP (int8 -24) Reg.R15)
    buf.Emit(movRegMemDisp32 Reg.R15 Reg.R14 exceptionHandlerChainDisp)
    buf.Emit(movMemDisp8Reg Reg.RBP (int8 -32) Reg.R15)
    buf.Emit(X64.xorRegReg Reg.RAX Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 entryRBPDisp Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 exceptionValueDisp Reg.RAX)

    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.push Reg.RBX)
    buf.EmitCallAddr fnApplyAddr
    buf.Emit(X64.truncate32 Reg.RAX)

    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.subImm32 Reg.RSP 32)
    buf.Emit(movRegMemDisp8 Reg.R15 Reg.RBP (int8 -24))
    buf.Emit(movMemDisp32Reg Reg.R14 entryRBPDisp Reg.R15)
    buf.Emit(movRegMemDisp8 Reg.R15 Reg.RBP (int8 -32))
    buf.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.R15)

    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let addr, code = writeCodeBuffer jit buf
    let funcAddr = int64 addr
    Js.Runtime.BuiltinRegistry.registerByAddress "fn_apply_protected" funcAddr 3
    printfn "  compiled fn_apply_protected (%d bytes) @ 0x%X" code.Length funcAddr
    funcAddr

/// Hand-assembled invoke_accessor_setter(dummy) trampoline
/// Reads setter fn, thisArg, value from RuntimeContext fields and calls setter(value)
/// Also handles proxy SET: if ProxyTarget != 0, calls setTrap(target, propKey, value, receiver) via fn_apply
let private compileInvokeAccessorSetter (jit: JitCompiler) : int64 =
    let buf = CodeBuffer()
    let fnApplyAddr = Js.Runtime.BuiltinRegistry.getAddress "fn_apply"
    // Context is at [R14 - contextSize]. Read setter fields from context.
    let ctxSize = ContextSize
    let setterFnOff = int ContextOffsets.AccessorSetterFn
    let setterThisOff = int ContextOffsets.AccessorSetterThisObj
    let setterValOff = int ContextOffsets.AccessorSetterValue
    let proxyTargetOff = int ContextOffsets.ProxyTarget
    let proxyPropKeyOff = int ContextOffsets.ProxyPropKey
    let proxyReceiverOff = int ContextOffsets.ProxyReceiver
    let allocPtrOff = int ContextOffsets.AllocPtr

    // Prologue
    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.push Reg.R15)
    let allocPtrDisp = allocPtrOff - ctxSize
    // Accessor trampolines can be reached from QuoteLang builtins after a
    // semispace flip. Treat context AllocPtr as authoritative; caller R12 may
    // still carry the old from-space base.
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)

    // Save RSP for restoration
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)

    // Check ProxyTarget: if non-zero, this is a proxy SET
    let proxyTargetDisp = proxyTargetOff - ctxSize
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.R14 proxyTargetDisp)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jzNormalSetterPos = buf.Position
    buf.Emit(X64.jeRel32 0)  // JE .normal_setter (patch later)

    // ---- Proxy SET path ----
    // Directly call setTrap(target, propKey, value, receiver) with the standard
    // JsCall frame layout. This avoids re-entering fn_apply from the accessor
    // trap path, which is both slower and has been a recurrent source of stack/
    // ABI corruption when proxy traps fire during runtime/bootstrap code.
    let fnDisp2 = setterFnOff - ctxSize
    let thisDisp2 = setterThisOff - ctxSize
    let propKeyDisp = proxyPropKeyOff - ctxSize
    let valDisp2 = setterValOff - ctxSize
    let receiverDisp = proxyReceiverOff - ctxSize
    buf.Emit(movRegMemDisp32 Reg.RBX Reg.R14 fnDisp2)      // RBX = setTrap
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 thisDisp2)    // RCX = handler
    buf.Emit(movRegMemDisp32 Reg.R8 Reg.R14 proxyTargetDisp) // R8 = target
    buf.Emit(movRegMemDisp32 Reg.R9 Reg.R14 propKeyDisp)   // R9 = propKey
    buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 valDisp2)     // RDX = value
    buf.Emit(movRegMemDisp32 Reg.R10 Reg.R14 receiverDisp) // R10 = receiver

    // Validate setTrap looks like a heap-relative closure offset before dereference.
    buf.Emit(X64.movRegReg Reg.RAX Reg.RBX)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jnzBadProxySetterPos = buf.Position
    buf.Emit(X64.jneRel32 0)                                // JNE .setter_return
    // Resolve closure -> JsCall code pointer.
    let funcTableBase = uint64 (Js.Runtime.FuncTable.baseAddress())
    buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)
    buf.Emit([| 0x80uy; 0x3Euy; 0x07uy |])                 // .proxy_set_fwd_check: cmp [rsi], 7
    buf.Emit([| 0x75uy; 0x0Buy |])                         // jne .proxy_set_not_fwd
    buf.Emit(movReg32MemDisp8 Reg.RBX Reg.RSI 4y)         // ebx = forwarded heap offset
    buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)
    buf.Emit([| 0xEBuy; 0xF0uy |])                         // jmp .proxy_set_fwd_check
    buf.Emit([| 0x48uy; 0x63uy; 0x76uy; 0x04uy |])        // .proxy_set_not_fwd: movsxd rsi,[rsi+4]
    buf.Emit(andImm32 Reg.RSI -8)
    buf.Emit(X64.movImm64 Reg.RAX funcTableBase)
    buf.Emit(X64.addRegReg Reg.RSI Reg.RAX)
    buf.Emit(movRegMem Reg.RSI Reg.RSI)                   // RSI = code pointer
    buf.Emit(X64.testRegReg Reg.RSI Reg.RSI)
    let jzBadProxySetterCodePos = buf.Position
    buf.Emit(X64.jeRel32 0)                                // JE .setter_return

    // Clear ProxyTarget to prevent re-triggering while inside the trap.
    buf.Emit(X64.movImm64 Reg.RAX 0UL)
    buf.Emit(movMemDisp32Reg Reg.R14 proxyTargetDisp Reg.RAX)

    // Starting after the prologue, RSP is 16-aligned. We need 8 pushes here
    // (including one pad) so the callee still enters with SysV-compatible
    // stack alignment.
    buf.Emit(X64.push Reg.RAX)                            // alignment pad
    buf.Emit(X64.push Reg.R10)                            // arg4: receiver
    buf.Emit(X64.push Reg.RDX)                            // arg3: value
    buf.Emit(X64.push Reg.R9)                             // arg2: propKey
    buf.Emit(X64.push Reg.R8)                             // arg1: target
    buf.Emit(X64.push Reg.RBX)                            // closure
    buf.Emit(X64.movImm64 Reg.RAX 5UL)                    // argCount = closure + 4 args
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.push Reg.RCX)                            // thisArg = handler
    buf.Emit(callReg Reg.RSI)
    let jmpToReturnPos = buf.Position
    buf.Emit(X64.jmpRel32 0)  // JMP .setter_return (patch later)

    // ---- Normal setter path ----
    let normalSetterPos = buf.Position
    buf.PatchInt32(jzNormalSetterPos + 2, normalSetterPos - (jzNormalSetterPos + 6))

    // Load setter fn from context
    let fnDisp = setterFnOff - ctxSize
    buf.Emit(movRegMemDisp32 Reg.RBX Reg.R14 fnDisp)     // RBX = setter fn (closure heap offset)

    let thisDisp = setterThisOff - ctxSize
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 thisDisp)   // RCX = thisArg

    let valDisp = setterValOff - ctxSize
    buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 valDisp)    // RDX = value

    // Validate setter fn looks like a heap-relative closure offset before dereference.
    buf.Emit(X64.movRegReg Reg.RAX Reg.RBX)
    buf.Emit(andImm32 Reg.RAX 7)                        // require tag=0 (heap offset)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jnzBadSetterPos = buf.Position
    buf.Emit(X64.jneRel32 0)                            // JNE .setter_return (patch later)
    // Dispatch through fn_apply with argsArray=[value]. This keeps accessor
    // setter calls on the same hardened function-call path as managed callers.
    buf.Emit(X64.movRegReg Reg.RAX Reg.R12)              // RAX = args array absolute addr
    let setterArgsHeader = 4L ||| (0x42L <<< 8) ||| (1L <<< 16)
    buf.Emit(X64.movImm32 Reg.RSI (uint32 setterArgsHeader))
    buf.Emit(movMemReg32 Reg.RAX Reg.RSI)
    buf.Emit(X64.movImm32 Reg.RSI 0u)
    buf.Emit(movMemDisp8Reg32 Reg.RAX 4y Reg.RSI)
    buf.Emit(movMemDisp8Reg32 Reg.RAX 8y Reg.RDX)        // elem0 = setter value
    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    buf.Emit(subRegReg Reg.RDX Reg.R14)                  // RDX = args array heap offset
    buf.Emit(X64.addImm32 Reg.R12 16)
    buf.Emit(movMemDisp32Reg Reg.R14 (allocPtrOff - ctxSize) Reg.R12)
    buf.Emit(X64.push Reg.RAX)                           // alignment pad
    buf.Emit(X64.push Reg.RDX)                           // argsArray
    buf.Emit(X64.push Reg.RCX)                           // thisArg
    buf.Emit(X64.push Reg.RBX)                           // fn
    buf.EmitCallAddr fnApplyAddr

    // .setter_return
    let setterReturnPos = buf.Position
    buf.PatchInt32(jnzBadProxySetterPos + 2, setterReturnPos - (jnzBadProxySetterPos + 6))
    buf.PatchInt32(jzBadProxySetterCodePos + 2, setterReturnPos - (jzBadProxySetterCodePos + 6))
    buf.PatchInt32(jnzBadSetterPos + 2, setterReturnPos - (jnzBadSetterPos + 6))
    buf.PatchInt32(jmpToReturnPos + 1, setterReturnPos - (jmpToReturnPos + 5))

    // Accessor/proxy dispatch context is scratch for a single property
    // operation. Clear it on exit so later calls cannot observe stale state.
    buf.Emit(X64.movImm64 Reg.RAX 0UL)
    buf.Emit(movMemDisp32Reg Reg.R14 fnDisp Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 thisDisp Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 valDisp Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 proxyTargetDisp Reg.RAX)
    let propKeyDispClear = proxyPropKeyOff - ctxSize
    let receiverDispClear = proxyReceiverOff - ctxSize
    buf.Emit(movMemDisp32Reg Reg.R14 propKeyDispClear Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 receiverDispClear Reg.RAX)

    // Do not rely on the callee preserving R15; JIT code uses its own internal
    // convention. Restore this trampoline's post-save stack position from RBP.
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.subImm32 Reg.RSP 16)

    // The accessor callee may have published a newer allocPtr while this
    // trampoline's callee-saved R12 was restored on return. Treat context as
    // authoritative so we do not write a stale semispace pointer back.
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)

    // Return undefined (3L)
    buf.Emit(X64.movImm64 Reg.RAX 3UL)

    // Epilogue
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let addr, code = writeCodeBuffer jit buf
    let funcAddr = int64 addr
    Js.Runtime.BuiltinRegistry.registerByAddress "invoke_accessor_setter" funcAddr 1
    printfn "  compiled invoke_accessor_setter (%d bytes) @ 0x%X" code.Length funcAddr
    funcAddr

/// Hand-assembled invoke_accessor_getter(dummy) trampoline
/// Reads getter fn and thisArg from RuntimeContext fields and calls getter()
/// Also handles proxy GET: if ProxyTarget != 0, calls getTrap(target, propKey, receiver) via fn_apply
let private compileInvokeAccessorGetter (jit: JitCompiler) : int64 =
    let buf = CodeBuffer()
    let fnApplyAddr = Js.Runtime.BuiltinRegistry.getAddress "fn_apply"
    let ctxSize = ContextSize
    let getterFnOff = int ContextOffsets.AccessorGetterFn
    let getterThisOff = int ContextOffsets.AccessorThisObj
    let proxyTargetOff = int ContextOffsets.ProxyTarget
    let proxyPropKeyOff = int ContextOffsets.ProxyPropKey
    let proxyReceiverOff = int ContextOffsets.ProxyReceiver
    let allocPtrOff = int ContextOffsets.AllocPtr

    // Prologue
    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.push Reg.R15)
    let allocPtrDisp = allocPtrOff - ctxSize
    // Accessor trampolines can be reached from QuoteLang builtins after a
    // semispace flip. Treat context AllocPtr as authoritative; caller R12 may
    // still carry the old from-space base.
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)

    // Check ProxyTarget: if non-zero, this is a proxy GET
    let proxyTargetDisp = proxyTargetOff - ctxSize
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.R14 proxyTargetDisp)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jzNormalGetterPos = buf.Position
    buf.Emit(X64.jeRel32 0)  // JE .normal_getter (patch later)

    // ---- Proxy GET path ----
    // Directly call getTrap(target, propKey, receiver) with a fixed JsCall frame.
    let fnDisp2 = getterFnOff - ctxSize
    let thisDisp2 = getterThisOff - ctxSize
    let propKeyDisp = proxyPropKeyOff - ctxSize
    let receiverDisp = proxyReceiverOff - ctxSize
    buf.Emit(movRegMemDisp32 Reg.RBX Reg.R14 fnDisp2)        // RBX = getTrap
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 thisDisp2)      // RCX = handler
    buf.Emit(movRegMemDisp32 Reg.R8 Reg.R14 proxyTargetDisp) // R8 = target
    buf.Emit(movRegMemDisp32 Reg.R9 Reg.R14 propKeyDisp)     // R9 = propKey
    buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 receiverDisp)   // RDX = receiver

    buf.Emit(X64.movRegReg Reg.RAX Reg.RBX)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jnzBadProxyGetterPos = buf.Position
    buf.Emit(X64.jneRel32 0)                                  // JNE .getter_return
    let funcTableBase = uint64 (Js.Runtime.FuncTable.baseAddress())
    buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)
    buf.Emit([| 0x80uy; 0x3Euy; 0x07uy |])                   // .proxy_get_fwd_check: cmp [rsi], 7
    buf.Emit([| 0x75uy; 0x0Buy |])                           // jne .proxy_get_not_fwd
    buf.Emit(movReg32MemDisp8 Reg.RBX Reg.RSI 4y)
    buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)
    buf.Emit([| 0xEBuy; 0xF0uy |])
    buf.Emit([| 0x48uy; 0x63uy; 0x76uy; 0x04uy |])          // .proxy_get_not_fwd: movsxd rsi,[rsi+4]
    buf.Emit(andImm32 Reg.RSI -8)
    buf.Emit(X64.movImm64 Reg.RAX funcTableBase)
    buf.Emit(X64.addRegReg Reg.RSI Reg.RAX)
    buf.Emit(movRegMem Reg.RSI Reg.RSI)
    buf.Emit(X64.testRegReg Reg.RSI Reg.RSI)
    let jzBadProxyGetterCodePos = buf.Position
    buf.Emit(X64.jeRel32 0)                                  // JE .getter_return

    buf.Emit(X64.movImm64 Reg.RAX 0UL)
    buf.Emit(movMemDisp32Reg Reg.R14 proxyTargetDisp Reg.RAX)

    // Build args array [target, propKey, receiver] and dispatch through fn_apply.
    // That keeps proxy traps on the same call path as ordinary JS calls.
    buf.Emit(X64.movRegReg Reg.R10 Reg.RDX)                  // save receiver
    buf.Emit(X64.movRegReg Reg.RAX Reg.R12)                  // RAX = array absolute addr
    let arrHeader = 4L ||| (0x42L <<< 8) ||| (3L <<< 16)
    buf.Emit(X64.movImm32 Reg.RDX (uint32 arrHeader))
    buf.Emit(movMemReg32 Reg.RAX Reg.RDX)
    buf.Emit(X64.movImm32 Reg.RDX 0u)
    buf.Emit(movMemDisp8Reg32 Reg.RAX 4y Reg.RDX)
    buf.Emit(movMemDisp8Reg32 Reg.RAX 8y Reg.R8)
    buf.Emit(movMemDisp8Reg32 Reg.RAX 12y Reg.R9)
    buf.Emit(movMemDisp8Reg32 Reg.RAX 16y Reg.R10)
    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    buf.Emit(subRegReg Reg.RDX Reg.R14)                      // RDX = args array heap offset
    buf.Emit(X64.addImm32 Reg.R12 24)
    buf.Emit(movMemDisp32Reg Reg.R14 (allocPtrOff - ctxSize) Reg.R12)
    buf.Emit(X64.push Reg.RAX)                               // alignment pad
    buf.Emit(X64.push Reg.RDX)                               // argsArray
    buf.Emit(X64.push Reg.RCX)                               // thisArg = handler
    buf.Emit(X64.push Reg.RBX)                               // fn = getTrap
    buf.EmitCallAddr fnApplyAddr
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.subImm32 Reg.RSP 16)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 (allocPtrOff - ctxSize))
    let jmpToReturnPos = buf.Position
    buf.Emit(X64.jmpRel32 0)  // JMP .getter_return (patch later)

    // ---- Normal getter path ----
    let normalGetterPos = buf.Position
    buf.PatchInt32(jzNormalGetterPos + 2, normalGetterPos - (jzNormalGetterPos + 6))

    // Load getter fn and thisArg from context
    let fnDisp = getterFnOff - ctxSize
    buf.Emit(movRegMemDisp32 Reg.RBX Reg.R14 fnDisp)     // RBX = getter fn (closure heap offset)
    let thisDisp = getterThisOff - ctxSize
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 thisDisp)   // RCX = thisArg

    // Validate getter fn looks like a heap-relative closure offset
    buf.Emit(X64.movRegReg Reg.RAX Reg.RBX)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jnzBadGetterPos = buf.Position
    buf.Emit(X64.jneRel32 0)                            // JNE .getter_return (patch later)
    // Dispatch through fn_apply with no user arguments. This keeps accessor
    // getters on the same hardened function-call path as normal JS/QuoteLang
    // calls and avoids duplicating the closure ABI here.
    buf.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.push Reg.RAX)                         // alignment pad
    buf.Emit(X64.push Reg.RDX)                         // argsArray = undefined => no args
    buf.Emit(X64.push Reg.RCX)                         // thisArg
    buf.Emit(X64.push Reg.RBX)                         // fn
    buf.EmitCallAddr fnApplyAddr

    // .getter_return
    let getterReturnPos = buf.Position
    buf.PatchInt32(jnzBadProxyGetterPos + 2, getterReturnPos - (jnzBadProxyGetterPos + 6))
    buf.PatchInt32(jzBadProxyGetterCodePos + 2, getterReturnPos - (jzBadProxyGetterCodePos + 6))
    buf.PatchInt32(jnzBadGetterPos + 2, getterReturnPos - (jnzBadGetterPos + 6))
    buf.PatchInt32(jmpToReturnPos + 1, getterReturnPos - (jmpToReturnPos + 5))

    // Accessor/proxy dispatch context is scratch for a single property
    // operation. Clear it on exit so later calls cannot observe stale state.
    buf.Emit(X64.movImm64 Reg.RDX 0UL)
    buf.Emit(movMemDisp32Reg Reg.R14 fnDisp Reg.RDX)
    buf.Emit(movMemDisp32Reg Reg.R14 thisDisp Reg.RDX)
    buf.Emit(movMemDisp32Reg Reg.R14 proxyTargetDisp Reg.RDX)
    let propKeyDispClear = proxyPropKeyOff - ctxSize
    let receiverDispClear = proxyReceiverOff - ctxSize
    buf.Emit(movMemDisp32Reg Reg.R14 propKeyDispClear Reg.RDX)
    buf.Emit(movMemDisp32Reg Reg.R14 receiverDispClear Reg.RDX)

    // Do not rely on the callee preserving R15; JIT code uses its own internal
    // convention. Restore this trampoline's post-save stack position from RBP.
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.subImm32 Reg.RSP 16)

    // The getter result is in RAX. Refresh caller R12 from the authoritative
    // context value without touching RAX.
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)

    // Epilogue
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let addr, code = writeCodeBuffer jit buf
    let funcAddr = int64 addr
    Js.Runtime.BuiltinRegistry.registerByAddress "invoke_accessor_getter" funcAddr 1
    printfn "  compiled invoke_accessor_getter (%d bytes) @ 0x%X" code.Length funcAddr
    funcAddr

/// Cached delegate for calling microtask closures from managed code
let mutable private microtaskCallerDelegate: CompiledFuncWithHeap option = None
let mutable private nativeMicrotaskCheckpointDelegate: CompiledFuncWithHeap option = None
let mutable private nativeMicrotaskCheckpointBuiltinAddr: int64 option = None

/// Hand-assembled call_microtask(contextPtr) trampoline
/// Sets up R14/R12 from contextPtr, then calls invoke_accessor_getter to dispatch
/// the closure stored in AccessorGetterFn. Saves AllocPtr back after call.
let private compileMicrotaskCaller (jit: JitCompiler) : int64 =
    let buf = CodeBuffer()
    let ctxSize = ContextSize

    // Prologue — match the main entry exactly
    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)

    // Set up R14 (heapBase) and R12 (allocPtr) from context struct — same as main entry prologue
    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)  // R14 = [contextPtr + 48] = HeapBase
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)    // R12 = [contextPtr + 0] = AllocPtr

    // Read closure (AccessorGetterFn) and thisArg (AccessorThisObj) from context via R14
    let fnDisp = int ContextOffsets.AccessorGetterFn - ctxSize
    let thisDisp = int ContextOffsets.AccessorThisObj - ctxSize
    buf.Emit(movRegMemDisp32 Reg.RBX Reg.R14 fnDisp)     // RBX = closure heap offset
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 thisDisp)   // RCX = thisArg

    // Save RSP in R15 for stack cleanup
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)

    // Validate closure offset: must be tag-0 heap pointer.
    buf.Emit(X64.movRegReg Reg.RAX Reg.RBX)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jnzSkipPos = buf.Position
    buf.Emit(X64.jneRel32 0)              // JNE → skip (patch later)
    // Resolve closure: follow forwarding pointers
    buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)  // RSI = absolute address of closure
    // .fwd_check: cmp byte [rsi], 7
    buf.Emit([| 0x80uy; 0x3Euy; 0x07uy |])
    buf.Emit([| 0x75uy; 0x0Buy |])  // jne .not_fwd (+11)
    buf.Emit(movReg32MemDisp8 Reg.RBX Reg.RSI 4y)  // ebx = forwarded heap offset
    buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)
    buf.Emit([| 0xEBuy; 0xF0uy |])  // jmp .fwd_check (-16)
    // .not_fwd: extract funcId and lookup code pointer
    buf.Emit([| 0x48uy; 0x63uy; 0x76uy; 0x04uy |])  // movsxd rsi, [rsi+4] — funcId
    buf.Emit(andImm32 Reg.RSI -8)   // RSI = funcId & ~7 = idx * 8
    let funcTableBase = uint64 (Js.Runtime.FuncTable.baseAddress())
    buf.Emit(X64.movImm64 Reg.RAX funcTableBase)
    buf.Emit(X64.addRegReg Reg.RSI Reg.RAX)
    buf.Emit(movRegMem Reg.RSI Reg.RSI)  // RSI = code pointer
    // Validate the loaded code pointer: an unpopulated/garbage func-table
    // entry must skip, not be called (real code is far above 64KB).
    buf.Emit(X64.cmpImm32 Reg.RSI 0x10000)
    let jbMtBadCodePos = buf.Position
    buf.Emit([| 0x0Fuy; 0x82uy; 0uy; 0uy; 0uy; 0uy |])  // JB .skip (patch with jnzSkipPos)

    // Call the closure: push closure, argCount=1, thisArg (3 pushes)
    // Alignment: check if R15 - 3*8 is 16-aligned; if not, pad
    buf.Emit(X64.movRegReg Reg.RAX Reg.R15)
    buf.Emit(X64.subImm32 Reg.RAX 24)                 // RAX = R15 - 24
    buf.Emit(andImm32 Reg.RAX 0xF)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jzMtPadPos = buf.Position
    buf.Emit(X64.jeRel32 0)                            // JE .no_pad
    buf.Emit(X64.push Reg.RAX)                         // alignment padding
    let mtNoPadPos = buf.Position
    buf.PatchInt32(jzMtPadPos + 2, mtNoPadPos - (jzMtPadPos + 6))
    buf.Emit(X64.push Reg.RBX)           // closure (env)
    buf.Emit(X64.movImm64 Reg.RAX 1UL)
    buf.Emit(X64.push Reg.RAX)           // argCount = 1
    buf.Emit(X64.push Reg.RCX)           // thisArg
    emitFnApplyTraceStore buf 4
    buf.Emit(callReg Reg.RSI)            // call closure

    // .skip (for invalid closure)
    let skipPos = buf.Position
    buf.PatchInt32(jnzSkipPos + 2, skipPos - (jnzSkipPos + 6))
    buf.PatchInt32(jbMtBadCodePos + 2, skipPos - (jbMtBadCodePos + 6))

    // Restore RSP from R15
    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)

    // Save updated R12 (AllocPtr) back to context[0]
    // contextPtr = R14 - ctxSize + 0. AllocPtr at offset 0.
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize
    buf.Emit(movMemDisp32Reg Reg.R14 allocDisp Reg.R12)

    // Epilogue
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let addr, code = writeCodeBuffer jit buf
    let funcAddr = int64 addr
    printfn "  compiled call_microtask (%d bytes) @ 0x%X" code.Length funcAddr
    // Cache the delegate
    microtaskCallerDelegate <- Some (Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint funcAddr))
    funcAddr

let private emitNativeMicrotaskCheckpointBody
    (buf: CodeBuffer)
    (localDisp: sbyte)
    (baseStackBytes: int)
    (returnUndefined: bool)
    =
    let ctxSize = ContextSize
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize
    let headDisp = int ContextOffsets.MicrotaskQueueHead - ctxSize
    let tailDisp = int ContextOffsets.MicrotaskQueueTail - ctxSize
    let funcTableBase = uint64 (Js.Runtime.FuncTable.baseAddress())
    let fnApplyAddr = uint64 (Js.Runtime.BuiltinRegistry.getAddress "fn_apply")
    let undefinedBits = uint64 (int64 Js.Value.Tagged.jsUndefined)
    let nodeCallbackDisp = sbyte (Js.QuoteLang.TypedPtr.Offsets.ArrayData + Js.Runtime.Microtask.NodeSlots.Callback * 4L)
    let nodeArgsDisp = sbyte (Js.QuoteLang.TypedPtr.Offsets.ArrayData + Js.Runtime.Microtask.NodeSlots.Args * 4L)
    let nodeNextDisp = sbyte (Js.QuoteLang.TypedPtr.Offsets.ArrayData + Js.Runtime.Microtask.NodeSlots.Next * 4L)
    let patchCond (pos: int) (target: int) =
        buf.PatchInt32(pos + 2, target - (pos + 6))
    let patchJmp (pos: int) (target: int) =
        buf.PatchInt32(pos + 1, target - (pos + 5))
    let loopBackCondPatches = ResizeArray<int>()
    let loopBackJmpPatches = ResizeArray<int>()
    let doneCondPatches = ResizeArray<int>()
    let clearQueueCondPatches = ResizeArray<int>()

    buf.Emit(X64.xorRegReg Reg.RAX Reg.RAX)
    buf.Emit(movMemDisp8Reg Reg.RBP localDisp Reg.RAX)

    let loopPos = buf.Position
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP localDisp)
    buf.Emit(X64.cmpImm32 Reg.RAX 10000)
    let jgeDonePos = buf.Position
    buf.Emit(X64.jgeRel32 0)
    doneCondPatches.Add(jgeDonePos)

    buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 headDisp)
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    let jzDonePos = buf.Position
    buf.Emit(X64.jeRel32 0)
    doneCondPatches.Add(jzDonePos)

    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP localDisp)
    buf.Emit(X64.addImm32 Reg.RAX 1)
    buf.Emit(movMemDisp8Reg Reg.RBP localDisp Reg.RAX)

    // Queue head is a compressed heap value pointing at a small JS array node:
    // [callback, argsArrayOrZero, nextNodeOrZero]. Follow any forwarding cell
    // before reading its slots.
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jneBadNodeTag = buf.Position
    buf.Emit(X64.jneRel32 0)
    clearQueueCondPatches.Add(jneBadNodeTag)

    buf.Emit(X64.movRegReg Reg.RSI Reg.RDX)
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)
    let nodeFwdCheckPos = buf.Position
    buf.Emit([| 0x80uy; 0x3Euy; 0x07uy |])            // cmp byte ptr [rsi], 7
    let jneNodeNotFwdPos = buf.Position
    buf.Emit(X64.jneRel32 0)
    buf.Emit(movReg32MemDisp8 Reg.RDX Reg.RSI 4y)     // edx = forwarded heap offset
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    let jzBadNodeFwd = buf.Position
    buf.Emit(X64.jeRel32 0)
    clearQueueCondPatches.Add(jzBadNodeFwd)
    buf.Emit(X64.movRegReg Reg.RSI Reg.RDX)
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)
    let jmpNodeFwdCheckPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let nodeNotFwdPos = buf.Position
    patchCond jneNodeNotFwdPos nodeNotFwdPos
    patchJmp jmpNodeFwdCheckPos nodeFwdCheckPos

    buf.Emit(movReg32Mem Reg.RAX Reg.RSI)
    buf.Emit(andImm32 Reg.RAX 0xFF)
    buf.Emit(X64.cmpImm32 Reg.RAX 4)
    let jneBadNodeHeapTag = buf.Position
    buf.Emit(X64.jneRel32 0)
    clearQueueCondPatches.Add(jneBadNodeHeapTag)

    buf.Emit(movReg32MemDisp8 Reg.RBX Reg.RSI nodeCallbackDisp) // callback heap offset
    buf.Emit(movReg32MemDisp8 Reg.R15 Reg.RSI nodeArgsDisp)     // args array heap offset, or 0 for none
    buf.Emit(movReg32MemDisp8 Reg.RCX Reg.RSI nodeNextDisp)     // next node heap offset
    buf.Emit(movMemDisp32Reg Reg.R14 headDisp Reg.RCX)
    buf.Emit(X64.testRegReg Reg.RCX Reg.RCX)
    let jneTailOkPos = buf.Position
    buf.Emit(X64.jneRel32 0)
    buf.Emit(X64.xorRegReg Reg.RAX Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 tailDisp Reg.RAX)
    let tailOkPos = buf.Position
    patchCond jneTailOkPos tailOkPos

    buf.Emit(X64.testRegReg Reg.RBX Reg.RBX)
    let jzLoopNoCallback = buf.Position
    buf.Emit(X64.jeRel32 0)
    loopBackCondPatches.Add(jzLoopNoCallback)

    // Callback must be a heap-offset closure. Follow forwarding cells, then
    // dispatch through the native function table without exposing the value to managed code.
    buf.Emit(X64.movRegReg Reg.RAX Reg.RBX)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jneLoopBadTag = buf.Position
    buf.Emit(X64.jneRel32 0)
    loopBackCondPatches.Add(jneLoopBadTag)

    buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)
    let fwdCheckPos = buf.Position
    buf.Emit([| 0x80uy; 0x3Euy; 0x07uy |])            // cmp byte ptr [rsi], 7
    let jneNotFwdPos = buf.Position
    buf.Emit(X64.jneRel32 0)
    buf.Emit(movReg32MemDisp8 Reg.RBX Reg.RSI 4y)
    buf.Emit(X64.testRegReg Reg.RBX Reg.RBX)
    let jzLoopBadFwd = buf.Position
    buf.Emit(X64.jeRel32 0)
    loopBackCondPatches.Add(jzLoopBadFwd)
    buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)
    let jmpFwdCheckPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let notFwdPos = buf.Position
    patchCond jneNotFwdPos notFwdPos
    patchJmp jmpFwdCheckPos fwdCheckPos

    buf.Emit(movReg32MemDisp8 Reg.RAX Reg.RSI 4y)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.cmpImm32 Reg.RAX 1)
    let jneLoopBadFuncId = buf.Position
    buf.Emit(X64.jneRel32 0)
    loopBackCondPatches.Add(jneLoopBadFuncId)
    buf.Emit([| 0x48uy; 0x63uy; 0x76uy; 0x04uy |])   // movsxd rsi, [rsi+4]
    buf.Emit(andImm32 Reg.RSI -8)
    buf.Emit(X64.movImm64 Reg.RAX funcTableBase)
    buf.Emit(X64.addRegReg Reg.RSI Reg.RAX)
    buf.Emit(movRegMem Reg.RSI Reg.RSI)
    buf.Emit(X64.testRegReg Reg.RSI Reg.RSI)
    let jzLoopMissingCode = buf.Position
    buf.Emit(X64.jeRel32 0)
    loopBackCondPatches.Add(jzLoopMissingCode)

    buf.Emit(X64.truncate32 Reg.RBX)
    buf.Emit(X64.movImm64 Reg.RAX undefinedBits)
    buf.Emit(X64.testRegReg Reg.R15 Reg.R15)
    let jzNoArgsArray = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.movRegReg Reg.RAX Reg.R15)
    let argsArrayReadyJump = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let noArgsArrayPos = buf.Position
    patchCond jzNoArgsArray noArgsArrayPos
    buf.Emit(X64.movImm64 Reg.RAX undefinedBits)
    let argsArrayReadyPos = buf.Position
    patchJmp argsArrayReadyJump argsArrayReadyPos
    buf.Emit(X64.push Reg.RAX)                        // argsArray
    buf.Emit(X64.movImm64 Reg.RAX undefinedBits)
    buf.Emit(X64.push Reg.RAX)                        // thisArg = undefined
    buf.Emit(X64.push Reg.RBX)                        // fn
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocDisp)
    buf.EmitCallAddr (int64 fnApplyAddr)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.subImm32 Reg.RSP baseStackBytes)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocDisp)
    let jmpLoopAfterCall = buf.Position
    buf.Emit(X64.jmpRel32 0)
    loopBackJmpPatches.Add(jmpLoopAfterCall)

    let clearQueuePos = buf.Position
    for pos in clearQueueCondPatches do patchCond pos clearQueuePos
    buf.Emit(X64.xorRegReg Reg.RAX Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 headDisp Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 tailDisp Reg.RAX)
    let jmpDoneAfterClear = buf.Position
    buf.Emit(X64.jmpRel32 0)

    let donePos = buf.Position
    for pos in doneCondPatches do patchCond pos donePos
    for pos in loopBackCondPatches do patchCond pos loopPos
    for pos in loopBackJmpPatches do patchJmp pos loopPos
    patchJmp jmpDoneAfterClear donePos
    buf.Emit(movMemDisp32Reg Reg.R14 allocDisp Reg.R12)
    if returnUndefined then
        buf.Emit(X64.movImm64 Reg.RAX undefinedBits)
    else
        buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP localDisp)

let private compileNativeMicrotaskCheckpoint (jit: JitCompiler) : unit =
    if nativeMicrotaskCheckpointDelegate.IsNone || nativeMicrotaskCheckpointBuiltinAddr.IsNone then
        let managedBuf = CodeBuffer()
        managedBuf.Emit(X64.push Reg.RBP)
        managedBuf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
        managedBuf.Emit(X64.push Reg.RBX)
        managedBuf.Emit(X64.push Reg.R12)
        managedBuf.Emit(X64.push Reg.R14)
        managedBuf.Emit(X64.push Reg.R15)
        managedBuf.Emit(X64.subImm32 Reg.RSP 8)
        managedBuf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
        managedBuf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)
        emitNativeMicrotaskCheckpointBody managedBuf -40y 40 false
        managedBuf.Emit(X64.addImm32 Reg.RSP 8)
        managedBuf.Emit(X64.pop Reg.R15)
        managedBuf.Emit(X64.pop Reg.R14)
        managedBuf.Emit(X64.pop Reg.R12)
        managedBuf.Emit(X64.pop Reg.RBX)
        managedBuf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
        managedBuf.Emit(X64.pop Reg.RBP)
        managedBuf.Emit(X64.ret ())
        let managedCode = managedBuf.ToArray()
        let managedAddr = int64 (jit.WriteCode(managedCode))
        nativeMicrotaskCheckpointDelegate <- Some (Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint managedAddr))
        printfn "  compiled native_microtask_checkpoint_managed (%d bytes) @ 0x%X" managedCode.Length managedAddr

        let builtinBuf = CodeBuffer()
        builtinBuf.Emit(X64.push Reg.RBP)
        builtinBuf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
        builtinBuf.Emit(X64.push Reg.RBX)
        builtinBuf.Emit(X64.push Reg.R15)
        builtinBuf.Emit(X64.subImm32 Reg.RSP 8)
        emitNativeMicrotaskCheckpointBody builtinBuf -24y 24 false
        builtinBuf.Emit(X64.addImm32 Reg.RSP 8)
        builtinBuf.Emit(X64.pop Reg.R15)
        builtinBuf.Emit(X64.pop Reg.RBX)
        builtinBuf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
        builtinBuf.Emit(X64.pop Reg.RBP)
        builtinBuf.Emit(X64.ret ())
        let builtinCode = builtinBuf.ToArray()
        let builtinAddr = int64 (jit.WriteCode(builtinCode))
        nativeMicrotaskCheckpointBuiltinAddr <- Some builtinAddr
        Js.Runtime.BuiltinRegistry.registerByAddress "microtask_checkpoint" builtinAddr 0
        printfn "  compiled microtask_checkpoint (%d bytes) @ 0x%X" builtinCode.Length builtinAddr

let initEventLoopBoundary (jit: JitCompiler) : unit =
    compileNativeMicrotaskCheckpoint jit

let resetProcessLocalRuntimeAdaptersForTesting () =
    microtaskCallerDelegate <- None
    nativeMicrotaskCheckpointDelegate <- None
    nativeMicrotaskCheckpointBuiltinAddr <- None
    boundCallInvokerCode <- None
    boundCallInvokerFuncIdxSmi <- None

let private compileNativeGcTrampoline (jit: JitCompiler) : int64 =
    let ctxAddr = int64 contextPtr
    compileBatchBuiltins jit
        [ (Js.Runtime.Builtins.createGcCollectBuiltin ctxAddr, 2) ]
    let gcCollectAddr = Js.Runtime.BuiltinRegistry.getAddress "gc_collect_minor"
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 ctxAddr))
    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RAX (int8 ContextOffsets.HeapBase))
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RAX (int8 ContextOffsets.AllocPtr))
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    // The compiled builtin expects stack args: [ret][arg1=currentRbp][arg2=currentRsp].
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    buf.EmitCallAddr gcCollectAddr
    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit "compile_compileNativeGcTrampoline" buf

/// Initialize GC — must be called after heap is initialized, before any compilation
let initializeGC (jit: JitCompiler) =
    let disableGcTrampoline = System.Environment.GetEnvironmentVariable("JS_DISABLE_GC_TRAMPOLINE") = "1"
    let gcAddr =
        if disableGcTrampoline then 0L
        else compileNativeGcTrampoline jit
    Js.IR.LowCodeGen.setGcTrampoline gcAddr

let forceMinorGcForTesting () =
    let gcAddr = Js.IR.LowCodeGen.getGcTrampoline()
    if gcAddr <> 0L then
        let traceForceGc = System.Environment.GetEnvironmentVariable("JS_TRACE_FORCE_GC") = "1"
        if traceForceGc then
            eprintfn
                "[force-gc] before alloc=0x%X youngFrom=0x%X youngTo=0x%X heapFrom=0x%X"
                (readCtx(int ContextOffsets.AllocPtr))
                (readCtx(int ContextOffsets.YoungFromBase))
                (readCtx(int ContextOffsets.YoungToBase))
                (Js.Runtime.Heap.get().FromSpaceBase())
        Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
        writeCtx64 (int ContextOffsets.GcRootSpillBase) 0L
        writeCtx64 (int ContextOffsets.GcRootSpillCount) 0L
        let del = Marshal.GetDelegateForFunctionPointer<GcTrampolineFunc>(nativeint gcAddr)
        let result = del.Invoke(0L, 0L)
        Js.Runtime.Heap.get().SyncWithNativeYoungState(
            readCtx(int ContextOffsets.YoungFromBase),
            readCtx(int ContextOffsets.AllocPtr))
        if traceForceGc then
            eprintfn
                "[force-gc] after result=0x%X alloc=0x%X youngFrom=0x%X youngTo=0x%X heapFrom=0x%X"
                result
                (readCtx(int ContextOffsets.AllocPtr))
                (readCtx(int ContextOffsets.YoungFromBase))
                (readCtx(int ContextOffsets.YoungToBase))
                (Js.Runtime.Heap.get().FromSpaceBase())
        result
    else 0L

/// Initialize IC slow paths - must be called after heap is initialized and before any IC usage
let initializeIC (jit: JitCompiler) =
    let ctxAddr = int64 contextPtr
    printfn "Initializing IC slow path with context at 0x%X" ctxAddr
    if System.Environment.GetEnvironmentVariable("JS_RUN_LETREC_PIPELINE_SELFTEST") = "1" then
        testLetRecPipeline () |> ignore
    compileSingleBuiltin jit (createStringHashValueBuiltin()) 1 |> ignore
    registerObjGetByNameMarkers()
    compileSingleBuiltin jit (createShapeTransitionLookupBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createShapeTransitionRecordBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createDynPropGetBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createDynPropSetDirectBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createHiddenSlotGetBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createHiddenSlotGetIcBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createHiddenSlotSetBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createPromiseGetStateAnyBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createPromiseGetValueAnyBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createObjGetAccessorSetterBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjSetAccessorSetterBuiltin ctxAddr) 3 |> ignore
    // objDictInsert backs the per-object dynamic map (objDynMapSet); it must be
    // compiled before objGetShapeChain (read) and the objSetNamedObjectProp* write
    // chain / objDynMap* builtins, which reference it.
    compileSingleBuiltin jit (createObjDictInsertBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjDynMapGetBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjDynMapSetBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjDynMapGetFlagsBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjDynMapSetFlagsBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjDynMapLiveCountBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createObjDynMapEntryAtBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjGetShapeChainBuiltin ctxAddr) 4 |> ignore
    compileSingleBuiltin jit (createObjGetShapeOwnBuiltin ctxAddr) 4 |> ignore
    compileSingleBuiltin jit (createObjGetProtoByNameBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjGetArrayByNameBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropProtoWriteBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropExistingBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropProtoSetterBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropFrontBuiltin ctxAddr) 3 |> ignore
    // objSetComputedKey routes computed writes through the semantic front path,
    // then maps ordinary new own data properties.
    compileSingleBuiltin jit (createObjSetComputedKeyBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createRouteForwardRecurBuiltin ctxAddr) 2 |> ignore
    // DOM command-ring native enqueue builtins (called from the GC DOM shell via
    // DomRing.* markers; raw store64i into the shared ring, no managed crossing).
    compileSingleBuiltin jit (createDomRingCreateBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createDomRingPush2Builtin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createDomRingPush3Builtin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createDomRingPush4Builtin ctxAddr) 4 |> ignore
    compileSingleBuiltin jit (createDomRingReadBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createDomWeakGetBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createDomWeakSetBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropCachedChildBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropCommitBuiltin ctxAddr) 5 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropFillNewShapeBuiltin ctxAddr) 5 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropRecordTransitionBuiltin ctxAddr) 5 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropEnsureCapacityBuiltin ctxAddr) 5 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropInitPropCountBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropInitObjectSizeBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropInitFlagsBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropInitNewShapeHeaderBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropInvalidateShapeCellBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropInitNewShapeBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropNewShapeBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropAfterOwnMissBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropStructNewShapeBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropStructBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjGetFunctionPrototypeBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createPromiseSettleAnyBuiltin ctxAddr "promise_resolve_any" (int64 Js.Runtime.Promise.StateResolved) 1L) 2 |> ignore
    compileSingleBuiltin jit (createPromiseSettleAnyBuiltin ctxAddr "promise_reject_any" (int64 Js.Runtime.Promise.StateRejected) 2L) 2 |> ignore
    compileSingleBuiltin jit (createPromiseSetContinuationAnyBuiltin ctxAddr) 2 |> ignore
    let objSetPropFlagsAddr = compileSingleBuiltin jit (createObjSetPropFlagsBuiltin ctxAddr) 3
    compileSingleBuiltin jit (createObjDefineOwnPropertyByNameFlagsBuiltin ctxAddr) 5 |> ignore
    compileSingleBuiltin jit (createObjDeleteOwnByNameFastBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjGetFunctionFallbackByHashBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjGetFunctionCompanionByHashBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjGetFunctionByNameBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjGetByHashBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createNameSymbolTryFindByStringBuiltin ctxAddr) 1 |> ignore
    let objGetByNameAddr = compileSingleBuiltin jit (createObjGetByNameBuiltin ctxAddr) 2
    compileSingleBuiltin jit (createComputedStringDynMapGetICBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createDynPropSetBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjGetByValBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createJsArrayBufferMaterializeHostDataBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createJsInBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createJsInstanceOfBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createLookupPropertyDirectBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createHasOwnPropertyLookupBuiltin ctxAddr) 2 |> ignore
    compileICSlowPath jit ctxAddr |> ignore
    compileSingleBuiltin jit (Js.Runtime.Builtins.createObjStubProbeBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (Js.Runtime.Builtins.createObjStubStoreFromICBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createICPopulateOwnDataBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createICTryGetOwnDynMapBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createICTrySetOwnDynMapBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createICPopulateOwnDynMapKeyBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createICTrySetOwnDynMapKeyBuiltin ctxAddr) 4 |> ignore
    compileSingleBuiltin jit (createObjSetByValBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createReflectHasBuiltin()) 2 |> ignore
    compileSingleBuiltin jit (createReflectSetBuiltin()) 3 |> ignore
    compileSingleBuiltin jit (createReflectDeletePropertyBuiltin()) 2 |> ignore
    compileSingleBuiltin jit (createReflectSetPrototypeOfBuiltin()) 2 |> ignore
    compileSingleBuiltin jit (createReflectIsExtensibleBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createReflectPreventExtensionsBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createGlobalSetByValBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjAllocDefaultBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createJsObjectConstructorBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createJsArrayConstructorBootstrapBuiltin()) 2 |> ignore
    compileSingleBuiltin jit (createJsNumberConstructorBootstrapBuiltin()) 2 |> ignore
    compileSingleBuiltin jit (createJsTypedArrayConstructorBootstrapBuiltin ctxAddr "Uint8Array" "js_uint8_array_constructor" 1L) 3 |> ignore
    compileSingleBuiltin jit (createJsTypedArrayConstructorBootstrapBuiltin ctxAddr "Uint16Array" "js_uint16_array_constructor" 2L) 3 |> ignore
    compileSingleBuiltin jit (createJsTypedArrayConstructorBootstrapBuiltin ctxAddr "Int32Array" "js_int32_array_constructor" 4L) 3 |> ignore
    compileSingleBuiltin jit (createJsTypedArrayConstructorBootstrapBuiltin ctxAddr "Uint32Array" "js_uint32_array_constructor" 4L) 3 |> ignore
    compileSingleBuiltin jit (createJsTypedArrayConstructorBootstrapBuiltin ctxAddr "Int8Array" "js_int8_array_constructor" 1L) 3 |> ignore
    compileSingleBuiltin jit (createJsTypedArrayConstructorBootstrapBuiltin ctxAddr "Uint8ClampedArray" "js_uint8_clamped_array_constructor" 1L) 3 |> ignore
    compileSingleBuiltin jit (createJsTypedArrayConstructorBootstrapBuiltin ctxAddr "Int16Array" "js_int16_array_constructor" 2L) 3 |> ignore
    compileSingleBuiltin jit (createJsTypedArrayConstructorBootstrapBuiltin ctxAddr "Float32Array" "js_float32_array_constructor" 4L) 3 |> ignore
    compileSingleBuiltin jit (createJsTypedArrayConstructorBootstrapBuiltin ctxAddr "Float64Array" "js_float64_array_constructor" 8L) 3 |> ignore
    compileSingleBuiltin jit (createJsArrayBufferConstructorBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createJsArrayBufferSliceBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsArrayBufferIsViewBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createJsDataViewConstructorBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsDataViewGetUint8Builtin()) 2 |> ignore
    compileSingleBuiltin jit (createJsDataViewGetInt8Builtin()) 2 |> ignore
    compileSingleBuiltin jit (createJsDataViewSetUint8Builtin()) 3 |> ignore
    compileSingleBuiltin jit (createJsDataViewSetInt8Builtin()) 3 |> ignore
    compileSingleBuiltin jit (createJsDataViewGetUint16Builtin()) 3 |> ignore
    compileSingleBuiltin jit (createJsDataViewGetInt16Builtin()) 3 |> ignore
    compileSingleBuiltin jit (createJsDataViewGetUint32Builtin()) 3 |> ignore
    compileSingleBuiltin jit (createJsDataViewGetInt32Builtin()) 3 |> ignore
    compileSingleBuiltin jit (createJsDataViewGetFloat32Builtin()) 3 |> ignore
    compileSingleBuiltin jit (createJsDataViewGetFloat64Builtin()) 3 |> ignore
    compileSingleBuiltin jit (createJsDataViewSetUint16Builtin()) 4 |> ignore
    compileSingleBuiltin jit (createJsDataViewSetInt16Builtin()) 4 |> ignore
    compileSingleBuiltin jit (createJsDataViewSetUint32Builtin()) 4 |> ignore
    compileSingleBuiltin jit (createJsDataViewSetInt32Builtin()) 4 |> ignore
    compileSingleBuiltin jit (createJsDataViewSetFloat32Builtin()) 4 |> ignore
    compileSingleBuiltin jit (createJsDataViewSetFloat64Builtin()) 4 |> ignore
    compileSingleBuiltin jit (createJsTypedArraySubarrayBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsTypedArraySliceBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsTypedArraySetBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsFunctionConstructorBootstrapBuiltin()) 2 |> ignore
    compileSingleBuiltin jit (createEventPreventDefaultBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createObjDefineOwnDataByNameBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsValueKindBuiltin()) 1 |> ignore
    let toStringAddr = Js.Runtime.BuiltinRegistry.getAddress "to_string"
    compileSingleBuiltin jit (createJsStringConstructorBuiltin toStringAddr) 2 |> ignore
    let jsNotAddr = Js.Runtime.BuiltinRegistry.getAddress "js_not"
    compileSingleBuiltin jit (createJsBooleanConstructorBuiltin jsNotAddr) 1 |> ignore
    compileSingleBuiltin jit (createJsStringLengthValueBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createJsStringCharCodeAtBuiltin()) 2 |> ignore
    compileSingleBuiltin jit (createJsArrayLengthValueBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createJsArrayGetIndexBuiltin()) 2 |> ignore
    compileSingleBuiltin jit (createJsObjectOwnValueByKeyBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createJsTypeofBuiltin()) 1 |> ignore
    let objSetPropAddr = compileObjSetProp jit ctxAddr
    compileSingleBuiltin jit (createObjAssignBuiltin ctxAddr objGetByNameAddr objSetPropAddr) 2 |> ignore
    // Compile Object enumeration/assign builtins as one shared batch
    let enumerationBuiltins = createJsObjectEnumerationBuiltins ctxAddr objGetByNameAddr objSetPropAddr
    compileBatchBuiltins jit [
        for b in enumerationBuiltins do
            yield (b, List.length b.Parameters)
    ]
    compileSingleBuiltin jit (createObjKeysBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createObjKeysEnumBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createObjKeysEnumProtoBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createJsObjectAssignBuiltin ctxAddr objSetPropAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjValuesBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createObjEntriesBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createObjSymbolKeysBuiltin ctxAddr) 1 |> ignore
    let objGetPropFlagsAddr = compileSingleBuiltin jit (createObjGetPropFlagsBuiltin ctxAddr) 2
    let descriptorBuiltins =
        createJsObjectDescriptorBuiltins ctxAddr objGetByNameAddr objSetPropAddr objSetPropFlagsAddr objGetPropFlagsAddr
    compileBatchBuiltins jit [
        for b in descriptorBuiltins do
            yield (b, List.length b.Parameters)
    ]
    compileSingleBuiltin jit (createJsObjectDefinePropertyBuiltin ctxAddr objGetByNameAddr objSetPropFlagsAddr objGetPropFlagsAddr) 4 |> ignore
    compileSingleBuiltin jit (createJsObjectGetOwnPropertyDescriptorBuiltin ctxAddr) 3 |> ignore
    let definePropertyAddr = Js.Runtime.BuiltinRegistry.getAddress "js_object_define_property"
    compileSingleBuiltin jit (createJsObjectDefinePropertiesStaticBuiltin()) 2 |> ignore
    compileSingleBuiltin jit (createReflectDefinePropertyBuiltin()) 3 |> ignore
    compileSingleBuiltin jit (createJsObjectCreateStaticBuiltin ctxAddr) 2 |> ignore
    let methodArrIndexOfAddr = Js.Runtime.BuiltinRegistry.getAddress "method_arr_indexOf"
    let methodArrIndexOfFromAddr = Js.Runtime.BuiltinRegistry.getAddress "method_arr_indexOf_from"
    compileSingleBuiltin jit (createJsArrayIndexOfBuiltin methodArrIndexOfAddr methodArrIndexOfFromAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsArrayIsArrayBuiltin ()) 2 |> ignore
    compileSingleBuiltin jit (createJsArrayIsArrayStaticBuiltin ()) 1 |> ignore
    compileSingleBuiltin jit (createJsObjectGetOwnPropertySymbolsBuiltin ()) 1 |> ignore
    compileSingleBuiltin jit (createObjPreventExtensionsBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createObjIsExtensibleBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createInvalidateValidityCellBuiltin ctxAddr) 1 |> ignore
    let fnApplyAddr = compileFnApply jit
    compileFnApplyProtected jit fnApplyAddr |> ignore
    Js.IR.LowCodeGen.setFnApply fnApplyAddr
    compileSingleBuiltin jit (createJsConstructApplyBuiltin fnApplyAddr) 3 |> ignore
    compileSingleBuiltin jit (createReflectConstructBuiltin()) 3 |> ignore
    let methodArrPushAddr = Js.Runtime.BuiltinRegistry.getAddress "method_arr_push"
    let arrayFromBuiltins = createJsArrayFromBuiltins fnApplyAddr methodArrPushAddr
    compileBatchBuiltins jit [
        for b in arrayFromBuiltins do
            yield (b, List.length b.Parameters)
    ]
    let invokeAccessorGetterAddr = compileInvokeAccessorGetter jit
    let invokeAccessorSetterAddr = compileInvokeAccessorSetter jit
    let proxyPrepareGetCallAddr = Js.Runtime.BuiltinRegistry.getAddress "proxy_prepare_get_call"
    let proxyPrepareSetCallAddr = Js.Runtime.BuiltinRegistry.getAddress "proxy_prepare_set_call"
    compileBatchBuiltins jit [
        for b in createBaselineNamedAccessBuiltins objGetByNameAddr objSetPropAddr proxyPrepareGetCallAddr proxyPrepareSetCallAddr fnApplyAddr invokeAccessorGetterAddr invokeAccessorSetterAddr do
            yield (b, List.length b.Parameters)
    ]
    initEventLoopBoundary jit
    // Compile to_primitive_string (walks prototype chain, returns toString closure or 0)
    let toPrimStrAddr = compileSingleBuiltin jit (createToPrimitiveStringBuiltin ctxAddr) 1
    // Set toPrimStr address in LowCodeGen for JsAdd slow path to call directly
    Js.IR.LowCodeGen.setToPrimStr toPrimStrAddr
    // Compile to_primitive_number (walks prototype chain, returns valueOf closure or 0)
    let toPrimNumAddr = compileSingleBuiltin jit (createToPrimitiveNumberBuiltin ctxAddr) 1
    Js.IR.LowCodeGen.setToPrimNum toPrimNumAddr
    let toNumberAddr = Js.Runtime.BuiltinRegistry.getAddress "to_number"
    compileSingleBuiltin jit (createJsToNumberRuntimeBuiltin fnApplyAddr toNumberAddr) 1 |> ignore
    let jsAddSlowAddr = Js.Runtime.BuiltinRegistry.getAddress "js_add_slow"
    compileSingleBuiltin jit (createJsAddSlowRuntimeBuiltin fnApplyAddr jsAddSlowAddr) 2 |> ignore
    for runtimeName, slowName in
        [ "js_sub_slow_runtime", "js_sub_slow"
          "js_mul_slow_runtime", "js_mul_slow"
          "js_div_slow_runtime", "js_div_slow"
          "js_mod_slow_runtime", "js_mod_slow" ] do
        let slowAddr = Js.Runtime.BuiltinRegistry.getAddress slowName
        compileSingleBuiltin jit (createJsNumericSlowRuntimeBuiltin runtimeName fnApplyAddr slowAddr) 2 |> ignore

// ============================================================================
// Demo
// ============================================================================

/// Initialize heap state with allocation pointer from JS heap
/// Memory layout: [Context][Heap space 0][Heap space 1]
/// R14 points to heap base. Context at negative offsets from R14.
let private clearHeapWorldContextSlots () =
    writeCtx64 (int ContextOffsets.ExceptionHandlerChain) 0L
    writeCtx64 (int ContextOffsets.ExceptionValue) 0L
    writeCtx64 (int ContextOffsets.EntryRBP) 0L
    writeCtx64 (int ContextOffsets.MicrotaskQueueHead) 0L
    writeCtx64 (int ContextOffsets.MicrotaskQueueTail) 0L
    writeCtx32 (int ContextOffsets.GlobalThis) 0
    writeCtx64 (int ContextOffsets.FunctionProtoAddr) 0L
    writeCtx64 (int ContextOffsets.StringProtoAddr) 0L
    writeCtx64 (int ContextOffsets.NumberProtoAddr) 0L
    writeCtx64 (int ContextOffsets.BooleanProtoAddr) 0L
    writeCtx64 (int ContextOffsets.ArrayProtoAddr) 0L
    writeCtx64 (int ContextOffsets.TypeErrorNullValue) 0L
    writeCtx64 (int ContextOffsets.TypeErrorUndefinedValue) 0L
    writeCtx64 (int ContextOffsets.RangeErrorValue) 0L
    writeCtx64 (int ContextOffsets.ObjectProtoAddr) 0L
    writeCtx64 (int ContextOffsets.AccessorGetterFn) 0L
    writeCtx64 (int ContextOffsets.AccessorThisObj) 0L
    writeCtx64 (int ContextOffsets.RegExpProtoAddr) 0L
    writeCtx64 (int ContextOffsets.AccessorSetterFn) 0L
    writeCtx64 (int ContextOffsets.AccessorSetterThisObj) 0L
    writeCtx64 (int ContextOffsets.AccessorSetterValue) 0L
    writeCtx64 (int ContextOffsets.ProxyTarget) 0L
    writeCtx64 (int ContextOffsets.ProxyPropKey) 0L
    writeCtx64 (int ContextOffsets.ProxyReceiver) 0L
    writeCtx64 (int ContextOffsets.CurrentBaselineFtIdx) -1L
    writeCtx64 (int ContextOffsets.CurrentBaselineSite) -1L
    writeCtx64 (int ContextOffsets.BridgeSymbolScriptStarted) 0L
    writeCtx64 (int ContextOffsets.BridgeSymbolCeUp) 0L
    writeCtx64 (int ContextOffsets.BridgeSymbolHostHandle) 0L
    writeCtx64 (int ContextOffsets.BridgeSymbolAttrStore) 0L
    writeCtx64 (int ContextOffsets.SymbolCtorAddr) 0L
    writeCtx64 (int ContextOffsets.SymbolProtoAddr) 0L
    writeCtx64 (int ContextOffsets.SymbolIteratorValue) 0L
    writeCtx64 (int ContextOffsets.SymbolToPrimitiveValue) 0L
    writeCtx64 (int ContextOffsets.SymbolToStringTagValue) 0L
    writeCtx64 (int ContextOffsets.SymbolHasInstanceValue) 0L
    writeCtx64 (int ContextOffsets.CurrentNameSymbol) 0L
    writeCtx64 (int ContextOffsets.TypedArraySetFn) 0L
    writeCtx64 (int ContextOffsets.TypedArraySubarrayFn) 0L
    writeCtx64 (int ContextOffsets.TypedArraySliceFn) 0L
    writeCtx64 (int ContextOffsets.RuntimeScratchRoot0) 0L
    writeCtx64 (int ContextOffsets.RuntimeScratchRoot1) 0L
    writeCtx64 (int ContextOffsets.RuntimeScratchRoot2) 0L
    writeCtx64 (int ContextOffsets.RuntimeScratchRoot3) 0L
    writeCtx64 (int ContextOffsets.RuntimeScratchRoot4) 0L
    writeCtx64 (int ContextOffsets.RuntimeScratchRoot5) 0L
    writeCtx64 (int ContextOffsets.RuntimeScratchRoot6) 0L
    writeCtx64 (int ContextOffsets.DomNodeForHandleFunction) 0L
    writeCtx64 (int ContextOffsets.DomHostHandleOfFunction) 0L
    writeCtx64 (int ContextOffsets.DomScriptDidLoadHandler) 0L
    writeCtx64 (int ContextOffsets.TimerRunForFunction) 0L
    for slot = 0 to int Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotCount - 1 do
        let slotOffset = Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase + int64 slot * 8L
        writeCtx64 (int slotOffset) 0L

let initHeapState () =
    // Initialize the JS heap if not already done
    if Js.Runtime.Heap.globalHeap.IsNone then
        Js.Runtime.Heap.initDefault()
    let heap = Js.Runtime.Heap.get()
    // Migrate context to heap's context prefix (immediately before heap memory)
    // After this, contextPtr = heap.ContextBase = heapBase - ContextSize
    migrateContextToHeap heap.ContextBase
    let allocPtr = heap.FreePtr()
    let heapBase = heap.HeapBase
    printfn "Heap initialized. AllocPtr = 0x%X, HeapBase = 0x%X, ContextBase = 0x%X" allocPtr heapBase heap.ContextBase
    writeCtx(int ContextOffsets.AllocPtr) allocPtr
    writeCtx(int ContextOffsets.AllocEnd) (heap.FromSpaceBase() + nativeint heap.SpaceSize)
    writeCtx(int ContextOffsets.HeapBase) heapBase
    writeCtx64 (int ContextOffsets.ShapeTableBase) shapeTableBase
    writeCtx64 (int ContextOffsets.ShapeCount) 0L
    clearHeapWorldContextSlots()
    Js.Runtime.NameSymbols.installInContext()
    Js.Runtime.Context.initNativeDynamicPropertyTable()
    Js.Runtime.Context.initNativeHiddenShapeTable()
    Js.Runtime.Context.initNativeShapeTransitionTable()
    Js.Runtime.Builtins.resetNamedShapeFanoutTable()
    // Static registry shapes occupy reserved low table indexes. Seed them before
    // runtime allocation so JIT-created shapes cannot overwrite base descriptors.
    syncShapeTable Js.Object.Shape.registry
    writeCtx64 (int ContextOffsets.ICDataBase) (Js.Compile.JsToHL.getICDataBase())
    writeCtx64 (int ContextOffsets.ICSlotCount) (Js.Compile.JsToHL.getICSlotCount())
    // Initialize validity cells for proto IC caching
    writeCtx64 (int ContextOffsets.ValidityCellBase) (int64 validityCellPtr)
    writeCtx64 (int ContextOffsets.NextValidityCell) 4L  // start at byte offset 4 (offset 0 is sentinel)
    // Initialize GC semispace fields
    Js.Runtime.Gc.initGcFields heapBase heap.SpaceSize (heap.OldGenBase()) (heap.OldGenEnd())
    // Initialize console output buffer
    Js.Runtime.Context.initConsoleOutput()
    Js.Runtime.Context.initRegexScratch()
    // Pin UCD trie data and store pointer in context for JIT regex unicode support
    writeCtx64 (int ContextOffsets.UcdBaseAddr) (int64 Unicode.UcdJit.baseAddr)
    writeCtx64 (int ContextOffsets.UcdCoreOff) (int64 Unicode.UcdJit.coreOffset)
    writeCtx64 (int ContextOffsets.UcdBprpOff) (int64 Unicode.UcdJit.bprpOffset)
    writeCtx64 (int ContextOffsets.RangeErrorValue) 0L
    Js.Runtime.Roots.publishNativeRootTableToContext()

/// Initialize heap state for a specific tab's heap and shape table.
/// Used by JsTabContext to set up a new tab's context without affecting global state.
let initHeapStateForTab (heap: Js.Runtime.Heap.Heap) (stBase: int64) =
    // Point context at this heap's context prefix
    migrateContextToHeap heap.ContextBase
    let allocPtr = heap.FreePtr()
    let heapBase = heap.HeapBase
    writeCtx(int ContextOffsets.AllocPtr) allocPtr
    writeCtx(int ContextOffsets.AllocEnd) (heap.FromSpaceBase() + nativeint heap.SpaceSize)
    writeCtx(int ContextOffsets.HeapBase) heapBase
    writeCtx64 (int ContextOffsets.ShapeTableBase) stBase
    writeCtx64 (int ContextOffsets.ShapeCount) 0L
    clearHeapWorldContextSlots()
    Js.Runtime.NameSymbols.installInContext()
    Js.Runtime.Context.initNativeDynamicPropertyTable()
    Js.Runtime.Context.initNativeHiddenShapeTable()
    Js.Runtime.Context.initNativeShapeTransitionTable()
    Js.Runtime.Builtins.resetNamedShapeFanoutTable()
    syncShapeTable Js.Object.Shape.registry
    writeCtx64 (int ContextOffsets.ICDataBase) (Js.Compile.JsToHL.getICDataBase())
    writeCtx64 (int ContextOffsets.ICSlotCount) (Js.Compile.JsToHL.getICSlotCount())
    writeCtx64 (int ContextOffsets.ValidityCellBase) (int64 validityCellPtr)
    writeCtx64 (int ContextOffsets.NextValidityCell) 4L
    Js.Runtime.Gc.initGcFields heapBase heap.SpaceSize (heap.OldGenBase()) (heap.OldGenEnd())
    Js.Runtime.Context.initConsoleOutput()
    Js.Runtime.Context.initRegexScratch()
    writeCtx64 (int ContextOffsets.UcdBaseAddr) (int64 Unicode.UcdJit.baseAddr)
    writeCtx64 (int ContextOffsets.UcdCoreOff) (int64 Unicode.UcdJit.coreOffset)
    writeCtx64 (int ContextOffsets.UcdBprpOff) (int64 Unicode.UcdJit.bprpOffset)
    writeCtx64 (int ContextOffsets.RangeErrorValue) 0L
    Js.Runtime.Roots.publishNativeRootTableToContext()

/// Convert a JIT return value (32-bit offset-based) to absolute address for managed code
/// Convert JIT result to absolute address for heap pointers.
/// With 32-bit values, heap pointers are offsets from heapBase in the low 32 bits.
/// Other values (Smi, null, undefined, true, false) pass through unchanged.
/// NOTE: This is only needed when managed code needs an absolute pointer.
/// For JsValue construction, use int32 truncation instead (offsets fit in 32 bits).
let jitValueToAbsolute (v: int64) : int64 =
    let tag = v &&& 7L
    if tag = 0L && v <> 0L then
        // Heap pointer offset: convert to absolute address
        readCtx64 (int ContextOffsets.HeapBase) + v
    else
        v

/// Drain the JS microtask queue through the native event-loop boundary.
/// Managed code only invokes the compiled checkpoint with the context pointer;
/// queue nodes, callback closures, and tagged JS values stay inside generated code.
let private drainMicrotasksBounded (maxIterations: int) : int =
    let maxIterations = max 0 maxIterations
    if maxIterations <= 0 then 0
    else
        let iterations =
            match nativeMicrotaskCheckpointDelegate with
            | Some caller -> int (caller.Invoke(contextPtr))
            | None -> 0
        let iterations = min maxIterations iterations
        if microtaskDebugEnabled.Value && iterations > 0 then
            eprintfn "[microtask] drained=%d remainingHead=0x%X" iterations (int64 (readCtx(int ContextOffsets.MicrotaskQueueHead)))
        if iterations >= maxIterations && readCtx(int ContextOffsets.MicrotaskQueueHead) <> 0n then
            eprintfn "[microtask] hit iteration cap=%d remainingHead=0x%X" maxIterations (int64 (readCtx(int ContextOffsets.MicrotaskQueueHead)))
        Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
        iterations

let performMicrotaskCheckpointBounded (maxIterations: int) : int =
    drainMicrotasksBounded maxIterations

let performMicrotaskCheckpoint () : int =
    performMicrotaskCheckpointBounded 10000

let runWithHeapNamed (label: string) (func: CompiledFuncWithHeap) : int64 =
    // Sync context allocation state with the heap before running JIT code.
    // R14 is loaded from the fixed compressed-pointer base. YoungFromBase and
    // AllocEnd track semispace flips; HeapBase must stay anchored before space 0
    // because context fields are addressed at negative offsets from R14.
    let heap = Js.Runtime.Heap.get()
    Js.Value.Tagged.initHeapBase heap.HeapBase
    writeCtx(int ContextOffsets.AllocPtr) (heap.FreePtr())
    writeCtx(int ContextOffsets.AllocEnd) (heap.FromSpaceBase() + nativeint heap.SpaceSize)
    writeCtx(int ContextOffsets.HeapBase) heap.HeapBase

    // Reset EntryRBP so the JIT entry prologue sets it to the CURRENT RBP.
    // Without this, EntryRBP would point to a PREVIOUS JIT invocation's (e.g. prelude's)
    // stack frame which no longer exists, causing GC to scan stale/garbage memory.
    writeCtx64 (int ContextOffsets.EntryRBP) 0L

    // Clear ExceptionHandlerChain to avoid stale stack pointers from previous thread
    writeCtx64 (int ContextOffsets.ExceptionHandlerChain) 0L
    writeCtx64 (int ContextOffsets.ExceptionValue) 0L
    // GC root spill frames also live on the JIT thread stack. Never let a new
    // JIT invocation inherit a pointer into a previous thread's dead stack.
    writeCtx64 (int ContextOffsets.GcRootSpillBase) 0L
    writeCtx64 (int ContextOffsets.GcRootSpillCount) 0L
    // Accessor/proxy dispatch state is scratch for the currently executing property
    // operation. It must not leak across top-level script invocations.
    writeCtx64 (int ContextOffsets.ExceptionValue) 0L
    writeCtx64 (int ContextOffsets.AccessorGetterFn) 0L
    writeCtx64 (int ContextOffsets.AccessorThisObj) 0L
    writeCtx64 (int ContextOffsets.AccessorSetterFn) 0L
    writeCtx64 (int ContextOffsets.AccessorSetterThisObj) 0L
    writeCtx64 (int ContextOffsets.AccessorSetterValue) 0L
    writeCtx64 (int ContextOffsets.ProxyTarget) 0L
    writeCtx64 (int ContextOffsets.ProxyPropKey) 0L
    writeCtx64 (int ContextOffsets.ProxyReceiver) 0L
    writeCtx64 (int ContextOffsets.CurrentBaselineSite) -1L

    // Run JIT code on a thread with a large stack to avoid stack overflow
    // from deeply nested closure calls (bridge prelude has 1MB+ frame)
    let mutable result = 0L
    let mutable jitException : exn = null
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let traceJitExec =
        System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_JIT_EXEC") = "1"
    let traceJitHeap =
        System.Environment.GetEnvironmentVariable("JS_TRACE_JIT_HEAP") = "1"
    let traceJitExecSummaryOnly =
        match System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_JIT_SUMMARY_ONLY") with
        | "1" | "true" | "True" | "TRUE" -> true
        | _ -> false
    let jitExecTraceIntervalMs =
        match System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_JIT_INTERVAL_MS") with
        | null
        | "" -> 1000
        | raw ->
            match Int32.TryParse raw with
            | true, value when value > 0 -> value
            | _ -> 1000
    let activeFtSamples = System.Collections.Generic.Dictionary<int64, int64>()
    let activePosSamples = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
    let activeFtPropOps = System.Collections.Generic.Dictionary<int64, int64>()
    let activeFtObjGetOps = System.Collections.Generic.Dictionary<int64, int64>()
    let activeFtObjSetOps = System.Collections.Generic.Dictionary<int64, int64>()
    let activeFtObjFlagsOps = System.Collections.Generic.Dictionary<int64, int64>()
    let activeFtIcSlowOps = System.Collections.Generic.Dictionary<int64, int64>()
    let activeFtDynProbes = System.Collections.Generic.Dictionary<int64, int64>()
    let activeFtDynGetProbes = System.Collections.Generic.Dictionary<int64, int64>()
    let activeFtDynSetProbes = System.Collections.Generic.Dictionary<int64, int64>()
    let activeFtObjFlagsShapeSteps = System.Collections.Generic.Dictionary<int64, int64>()
    let activeFtObjFlagsShapeMisses = System.Collections.Generic.Dictionary<int64, int64>()
    let activePosPropOps = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
    let activePosObjGetOps = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
    let activePosObjSetOps = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
    let activePosObjFlagsOps = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
    let activePosIcSlowOps = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
    let activePosDynProbes = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
    let activePosDynGetProbes = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
    let activePosDynSetProbes = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
    let activePosObjFlagsShapeSteps = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
    let activePosObjFlagsShapeMisses = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
    let traceKindNameFromCode kind =
        match kind with
        | 1 -> "Expr"
        | 2 -> "Block"
        | 3 -> "VarDecl"
        | 4 -> "FunctionDecl"
        | 5 -> "Return"
        | 6 -> "Throw"
        | 7 -> "If"
        | 8 -> "Loop"
        | 9 -> "LoopHead"
        | 10 -> "LoopContinue"
        | 11 -> "LoopStep"
        | 12 -> "ForEachHead"
        | 13 -> "Try"
        | 14 -> "Switch"
        | 15 -> "With"
        | 16 -> "Label"
        | 17 -> "Break"
        | 18 -> "Continue"
        | 19 -> "Export"
        | 20 -> "ExprNode"
        | 21 -> "ExprDone"
        | 22 -> "Hoist"
        | _ -> "?"
    let activePositionKey (ftIdx: int64) =
        let siteBits = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.CurrentBaselineSite)
        if siteBits >= 0L && ftIdx >= int64 System.Int32.MinValue && ftIdx <= int64 System.Int32.MaxValue then
            let site = int (siteBits &&& 0xFFFFFFFFL)
            let kindCode = int ((uint64 siteBits >>> 32) &&& 0xFFFFUL)
            let kindName = traceKindNameFromCode kindCode
            let detail = Js.Runtime.ExecutionDiagnostics.describeBaselineExecSite (int ftIdx) site
            if System.String.IsNullOrWhiteSpace detail then
                sprintf "ft=%d site=%d kind=%s" ftIdx site kindName
            else
                sprintf "ft=%d site=%d kind=%s detail=%s" ftIdx site kindName detail
        else
            let activeScopeId, activeStmtIdx, activeStmtKind = Js.Runtime.ExecutionDiagnostics.getActiveBaselineExecPosition ()
            sprintf "ft=%d scope=%d stmt=%d kind=%s" ftIdx activeScopeId activeStmtIdx activeStmtKind
    let addCounter (dict: System.Collections.Generic.Dictionary<'k, int64>) key delta =
        if delta <> 0L then
            let mutable current = 0L
            if dict.TryGetValue(key, &current) then
                dict.[key] <- current + delta
            else
                dict.[key] <- delta
    let recordActiveJitSample
        (ftIdx: int64)
        (posKey: string)
        (objGetOps: int64)
        (objSetOps: int64)
        (objFlagsOps: int64)
        (icSlowOps: int64)
        (dynGetProbes: int64)
        (dynSetProbes: int64)
        (objFlagsShapeSteps: int64)
        (objFlagsShapeMisses: int64)
        =
        let mutable ftCount = 0L
        if activeFtSamples.TryGetValue(ftIdx, &ftCount) then
            activeFtSamples.[ftIdx] <- ftCount + 1L
        else
            activeFtSamples.[ftIdx] <- 1L
        let mutable posCount = 0L
        if activePosSamples.TryGetValue(posKey, &posCount) then
            activePosSamples.[posKey] <- posCount + 1L
        else
            activePosSamples.[posKey] <- 1L
        let propOps = objGetOps + objSetOps + objFlagsOps + icSlowOps
        let dynProbes = dynGetProbes + dynSetProbes
        addCounter activeFtPropOps ftIdx propOps
        addCounter activeFtObjGetOps ftIdx objGetOps
        addCounter activeFtObjSetOps ftIdx objSetOps
        addCounter activeFtObjFlagsOps ftIdx objFlagsOps
        addCounter activeFtIcSlowOps ftIdx icSlowOps
        addCounter activeFtDynProbes ftIdx dynProbes
        addCounter activeFtDynGetProbes ftIdx dynGetProbes
        addCounter activeFtDynSetProbes ftIdx dynSetProbes
        addCounter activeFtObjFlagsShapeSteps ftIdx objFlagsShapeSteps
        addCounter activeFtObjFlagsShapeMisses ftIdx objFlagsShapeMisses
        addCounter activePosPropOps posKey propOps
        addCounter activePosObjGetOps posKey objGetOps
        addCounter activePosObjSetOps posKey objSetOps
        addCounter activePosObjFlagsOps posKey objFlagsOps
        addCounter activePosIcSlowOps posKey icSlowOps
        addCounter activePosDynProbes posKey dynProbes
        addCounter activePosDynGetProbes posKey dynGetProbes
        addCounter activePosDynSetProbes posKey dynSetProbes
        addCounter activePosObjFlagsShapeSteps posKey objFlagsShapeSteps
        addCounter activePosObjFlagsShapeMisses posKey objFlagsShapeMisses
    let counterValue (dict: System.Collections.Generic.Dictionary<'k, int64>) key =
        let mutable value = 0L
        if dict.TryGetValue(key, &value) then value else 0L
    let previousBuiltinPerfEnabled =
        if traceJitExec then
            let previous = Js.Runtime.Builtins.builtinPerfCountersEnabled()
            Js.Runtime.Builtins.setBuiltinPerfCountersEnabled true
            Some previous
        else
            None
    let restoreBuiltinPerf () =
        match previousBuiltinPerfEnabled with
        | Some previous -> Js.Runtime.Builtins.setBuiltinPerfCountersEnabled previous
        | None -> ()
    let perfStart =
        if traceJitExec then Js.Runtime.Builtins.readBuiltinPerfCounters ()
        else Unchecked.defaultof<Js.Runtime.Builtins.BuiltinPerfSnapshot>
    let gcStart = if traceJitHeap then Js.Runtime.Builtins.gcMinorCount() else 0L
    let heapTrace labelPrefix =
        if traceJitHeap then
            let allocPtr = readCtx(int ContextOffsets.AllocPtr)
            let allocEnd = readCtx(int ContextOffsets.AllocEnd)
            let youngFrom = readCtx(int ContextOffsets.YoungFromBase)
            let youngTo = readCtx(int ContextOffsets.YoungToBase)
            let oldAlloc = readCtx(int ContextOffsets.OldAllocPtr)
            let oldEnd = readCtx(int ContextOffsets.OldGenEnd)
            let rootBase = readCtx(int ContextOffsets.GcRootSpillBase)
            let rootCount = readCtx(int ContextOffsets.GcRootSpillCount)
            let gcNow = Js.Runtime.Builtins.gcMinorCount()
            let gcSite =
                let siteId = Js.IR.LowCodeGen.getLastGcSiteId()
                if gcNow > gcStart && siteId <> 0L then
                    match Js.IR.LowCodeGen.describeGcSite siteId with
                    | Some desc -> sprintf " site=%d %s" siteId desc
                    | None -> sprintf " site=%d <unknown>" siteId
                else
                    ""
            eprintfn
                "[jit-heap] %s %s elapsedMs=%d gcDelta=%d alloc=0x%X end=0x%X remaining=%d youngFrom=0x%X youngTo=0x%X old=0x%X oldEnd=0x%X roots=0x%X/%d%s"
                labelPrefix
                label
                sw.ElapsedMilliseconds
                (gcNow - gcStart)
                allocPtr
                allocEnd
                (int64 allocEnd - int64 allocPtr)
                youngFrom
                youngTo
                oldAlloc
                oldEnd
                rootBase
                (int64 rootCount)
                gcSite
    let mutable lastPerf = perfStart
    let twuStart = if traceJitExec then Js.IR.LowCodeGen.getThrowWithUnwindCount() else 0L
    let abortStart = if traceJitExec then Js.IR.LowCodeGen.getTypeErrorAbortCountRaw() else 0L
    let mutable lastTwu = twuStart
    let mutable lastAbort = abortStart
    let thread = System.Threading.Thread(
        (fun () ->
            try
                if traceJitExec then eprintfn "[jit-thread] entering func.Invoke for %s" label
                result <- func.Invoke(contextPtr)
                if traceJitExec then eprintfn "[jit-thread] func.Invoke returned for %s after %dms; result=0x%X" label sw.ElapsedMilliseconds (uint64 result)
                // The top-level JIT entry frame is gone now.  Microtask drains
                // below re-enter JIT from managed code and must establish their
                // own entry frame; otherwise an uncaught throw in a microtask can
                // abort through a stale EntryRBP from the just-returned script.
                writeCtx64 (int ContextOffsets.EntryRBP) 0L
                // Drain the microtask queue on THIS thread before exiting:
                // JS is single-threaded, so each Promise.then / queueMicrotask
                // callback runs via the existing managed→JIT trampoline on the
                // same JIT stack we just used.  No new threads, no thread.Join
                // hops — those caused the YT browse deadlock (unbounded join
                // per microtask).
                try
                    let drained = drainMicrotasksBounded 10000
                    if traceJitExec then eprintfn "[jit-thread] drained %d microtasks for %s after %dms" drained label sw.ElapsedMilliseconds
                    writeCtx64 (int ContextOffsets.EntryRBP) 0L
                with mtEx ->
                    eprintfn "[JIT-CRASH] Exception draining microtasks: %s (%s)" mtEx.Message (mtEx.GetType().Name)
                    eprintfn "[JIT-CRASH] %s" mtEx.StackTrace
                    writeCtx64 (int ContextOffsets.EntryRBP) 0L
                if traceJitExec then eprintfn "[jit-thread] exiting for %s at %dms" label sw.ElapsedMilliseconds
            with ex ->
                eprintfn "[JIT-CRASH] Exception in JIT thread: %s (%s)" ex.Message (ex.GetType().Name)
                eprintfn "[JIT-CRASH] %s" ex.StackTrace
                jitException <- ex),
        jitExecutionThreadStackSize)
    thread.Start()
    let mutable reportedLongRun = false
    while not (thread.Join(jitExecTraceIntervalMs)) do
        reportedLongRun <- true
        heapTrace "still-running"
        if traceJitExec then
            let perfNow = Js.Runtime.Builtins.readBuiltinPerfCounters ()
            let dGet = perfNow.ObjGetByName - lastPerf.ObjGetByName
            let dSet = perfNow.ObjSetProp - lastPerf.ObjSetProp
            let dFlags = perfNow.ObjGetPropFlags - lastPerf.ObjGetPropFlags
            let dIc = perfNow.IcSlowGet - lastPerf.IcSlowGet
            let dDynGetProbes = perfNow.DynMapGetProbes - lastPerf.DynMapGetProbes
            let dDynSetProbes = perfNow.DynMapSetProbes - lastPerf.DynMapSetProbes
            let dObjFlagsShapeSteps = perfNow.ObjGetPropFlagsShapeScanSteps - lastPerf.ObjGetPropFlagsShapeScanSteps
            let dObjFlagsShapeMisses = perfNow.ObjGetPropFlagsShapeMisses - lastPerf.ObjGetPropFlagsShapeMisses
            let dGetLength = perfNow.GetLength - lastPerf.GetLength
            let dSetLength = perfNow.SetLength - lastPerf.SetLength
            let dGetYt = perfNow.GetYt - lastPerf.GetYt
            let dSetYt = perfNow.SetYt - lastPerf.SetYt
            let dGetScheduler = perfNow.GetScheduler - lastPerf.GetScheduler
            let dSetScheduler = perfNow.SetScheduler - lastPerf.SetScheduler
            let dGetInstance = perfNow.GetInstance - lastPerf.GetInstance
            let dSetInstance = perfNow.SetInstance - lastPerf.SetInstance
            let dGetInitialized = perfNow.GetInitialized - lastPerf.GetInitialized
            let dSetInitialized = perfNow.SetInitialized - lastPerf.SetInitialized
            let dGetNumeric = perfNow.GetNumeric - lastPerf.GetNumeric
            let dSetNumeric = perfNow.SetNumeric - lastPerf.SetNumeric
            let dGetReflect = perfNow.GetReflect - lastPerf.GetReflect
            let dGetConstruct = perfNow.GetConstruct - lastPerf.GetConstruct
            let dGetPrototype = perfNow.GetPrototype - lastPerf.GetPrototype
            let dGetCall = perfNow.GetCall - lastPerf.GetCall
            let dGetApply = perfNow.GetApply - lastPerf.GetApply
            let dGetSetPrototypeOf = perfNow.GetSetPrototypeOf - lastPerf.GetSetPrototypeOf
            let dGetCreate = perfNow.GetCreate - lastPerf.GetCreate
            let dGetDefineProperty = perfNow.GetDefineProperty - lastPerf.GetDefineProperty
            let dGetDefineProperties = perfNow.GetDefineProperties - lastPerf.GetDefineProperties
            let dGetAssign = perfNow.GetAssign - lastPerf.GetAssign
            let dGetNext = perfNow.GetNext - lastPerf.GetNext
            let dGetValue = perfNow.GetValue - lastPerf.GetValue
            let dDvGetUint8Fast = perfNow.DataViewGetUint8Fast - lastPerf.DataViewGetUint8Fast
            let dDvGetUint8Slow = perfNow.DataViewGetUint8Slow - lastPerf.DataViewGetUint8Slow
            let dDvGetUint8MissThis = perfNow.DataViewGetUint8MissThis - lastPerf.DataViewGetUint8MissThis
            let dDvGetUint8MissViewSlots = perfNow.DataViewGetUint8MissViewSlots - lastPerf.DataViewGetUint8MissViewSlots
            let dDvGetUint8MissBuffer = perfNow.DataViewGetUint8MissBuffer - lastPerf.DataViewGetUint8MissBuffer
            let dDvGetUint8MissBufferSlots = perfNow.DataViewGetUint8MissBufferSlots - lastPerf.DataViewGetUint8MissBufferSlots
            let dDvGetUint8MissData = perfNow.DataViewGetUint8MissData - lastPerf.DataViewGetUint8MissData
            let dDvGetUint8MissBounds = perfNow.DataViewGetUint8MissBounds - lastPerf.DataViewGetUint8MissBounds
            let hot0 = formatBuiltinHotName perfNow.HotName0Bits perfNow.HotName0Count
            let hot1 = formatBuiltinHotName perfNow.HotName1Bits perfNow.HotName1Count
            let hot2 = formatBuiltinHotName perfNow.HotName2Bits perfNow.HotName2Count
            let hot3 = formatBuiltinHotName perfNow.HotName3Bits perfNow.HotName3Count
            let twuNow = Js.IR.LowCodeGen.getThrowWithUnwindCount()
            let abortNow = Js.IR.LowCodeGen.getTypeErrorAbortCountRaw()
            let dTwu = twuNow - lastTwu
            let dAbort = abortNow - lastAbort
            let activeFtIdx = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.CurrentBaselineFtIdx)
            let activePosKey = activePositionKey activeFtIdx
            let activeFtDesc = describeFuncTableSlot activeFtIdx
            recordActiveJitSample activeFtIdx activePosKey dGet dSet dFlags dIc dDynGetProbes dDynSetProbes dObjFlagsShapeSteps dObjFlagsShapeMisses
            lastPerf <- perfNow
            lastTwu <- twuNow
            lastAbort <- abortNow
            if not traceJitExecSummaryOnly then
                eprintfn "[jit-exec] still running after %dms: %s (active ft=%d %s pos=%s; obj_get_by_name +%d, obj_set_prop +%d, obj_get_prop_flags +%d, ic_slow_get +%d, length g/s +%d/+%d, numeric g/s +%d/+%d, yt g/s +%d/+%d, scheduler g/s +%d/+%d, instance g/s +%d/+%d, initialized g/s +%d/+%d, Reflect +%d, construct +%d, prototype +%d, call +%d, apply +%d, setPrototypeOf +%d, create +%d, defineProperty +%d, defineProperties +%d, assign +%d, next +%d, value +%d, dvGetUint8 fast/slow +%d/+%d miss=[this +%d viewSlots +%d buffer +%d bufferSlots +%d data +%d bounds +%d lastBase=%d lastIdx=%d lastByte=%d lastLen=%d], hot=[%s | %s | %s | %s], twu +%d, abort +%d)"
                    sw.ElapsedMilliseconds label activeFtIdx activeFtDesc activePosKey dGet dSet dFlags dIc dGetLength dSetLength dGetNumeric dSetNumeric dGetYt dSetYt dGetScheduler dSetScheduler dGetInstance dSetInstance dGetInitialized dSetInitialized dGetReflect dGetConstruct dGetPrototype dGetCall dGetApply dGetSetPrototypeOf dGetCreate dGetDefineProperty dGetDefineProperties dGetAssign dGetNext dGetValue dDvGetUint8Fast dDvGetUint8Slow dDvGetUint8MissThis dDvGetUint8MissViewSlots dDvGetUint8MissBuffer dDvGetUint8MissBufferSlots dDvGetUint8MissData dDvGetUint8MissBounds perfNow.DataViewGetUint8LastBase perfNow.DataViewGetUint8LastIndex perfNow.DataViewGetUint8LastByteIndex perfNow.DataViewGetUint8LastDataLength hot0 hot1 hot2 hot3 dTwu dAbort
            if dAbort <> 0L then
                let propHash = Js.IR.LowCodeGen.getTypeErrorPropHash()
                let propName = describeTypeErrorPropertyHash propHash
                let retAddr = Js.IR.LowCodeGen.getTypeErrorRetAddr()
                let reason = Js.IR.LowCodeGen.getTypeErrorReason()
                let aux = Js.IR.LowCodeGen.getTypeErrorAux()
                let throwFtIdx = Js.IR.LowCodeGen.getTypeErrorFtIdx()
                let callSiteRaw = Js.IR.LowCodeGen.getTypeErrorCallSite()
                let callSite = if callSiteRaw > 0L then callSiteRaw - 1L else -1L
                eprintfn "[jit-typeerror] after %dms: %s activeFt=%d throwFt=%d callSite=%d prop='%s' propHash=0x%X reason=%d aux=0x%X retAddr=0x%X abortDelta=%d abortTotal=%d"
                    sw.ElapsedMilliseconds
                    label
                    activeFtIdx
                    throwFtIdx
                    callSite
                    propName
                    (uint64 propHash)
                    reason
                    (uint64 aux)
                    (uint64 retAddr)
                    dAbort
                    abortNow
    if jitException <> null then
        eprintfn "[JIT-CRASH] JIT thread crashed, result defaulted to 0"
    let result = result
    heapTrace "completed"
    if traceJitExec && (reportedLongRun || sw.ElapsedMilliseconds >= 100L) then
        let perfEnd = Js.Runtime.Builtins.readBuiltinPerfCounters ()
        let twuEnd = Js.IR.LowCodeGen.getThrowWithUnwindCount()
        let abortEnd = Js.IR.LowCodeGen.getTypeErrorAbortCountRaw()
        eprintfn "[jit-exec] completed in %dms: %s (totals: obj_get_by_name +%d, obj_set_prop +%d, obj_get_prop_flags +%d, ic_slow_get +%d, twu +%d, abort +%d)"
            sw.ElapsedMilliseconds label
            (perfEnd.ObjGetByName - perfStart.ObjGetByName)
            (perfEnd.ObjSetProp - perfStart.ObjSetProp)
            (perfEnd.ObjGetPropFlags - perfStart.ObjGetPropFlags)
            (perfEnd.IcSlowGet - perfStart.IcSlowGet)
            (twuEnd - twuStart)
            (abortEnd - abortStart)
        eprintfn "[jit-exec] named totals: %s (length g/s %d/%d, numeric g/s %d/%d, yt g/s %d/%d, scheduler g/s %d/%d, instance g/s %d/%d, initialized g/s %d/%d)"
            label
            (perfEnd.GetLength - perfStart.GetLength)
            (perfEnd.SetLength - perfStart.SetLength)
            (perfEnd.GetNumeric - perfStart.GetNumeric)
            (perfEnd.SetNumeric - perfStart.SetNumeric)
            (perfEnd.GetYt - perfStart.GetYt)
            (perfEnd.SetYt - perfStart.SetYt)
            (perfEnd.GetScheduler - perfStart.GetScheduler)
            (perfEnd.SetScheduler - perfStart.SetScheduler)
            (perfEnd.GetInstance - perfStart.GetInstance)
            (perfEnd.SetInstance - perfStart.SetInstance)
            (perfEnd.GetInitialized - perfStart.GetInitialized)
            (perfEnd.SetInitialized - perfStart.SetInitialized)
        eprintfn "[jit-exec] key totals: %s (Reflect %d, construct %d, prototype %d, call %d, apply %d, setPrototypeOf %d, create %d, defineProperty %d, defineProperties %d, assign %d, next %d, value %d)"
            label
            (perfEnd.GetReflect - perfStart.GetReflect)
            (perfEnd.GetConstruct - perfStart.GetConstruct)
            (perfEnd.GetPrototype - perfStart.GetPrototype)
            (perfEnd.GetCall - perfStart.GetCall)
            (perfEnd.GetApply - perfStart.GetApply)
            (perfEnd.GetSetPrototypeOf - perfStart.GetSetPrototypeOf)
            (perfEnd.GetCreate - perfStart.GetCreate)
            (perfEnd.GetDefineProperty - perfStart.GetDefineProperty)
            (perfEnd.GetDefineProperties - perfStart.GetDefineProperties)
            (perfEnd.GetAssign - perfStart.GetAssign)
            (perfEnd.GetNext - perfStart.GetNext)
            (perfEnd.GetValue - perfStart.GetValue)
        eprintfn "[jit-exec] hot totals: %s [%s | %s | %s | %s]"
            label
            (formatBuiltinHotName perfEnd.HotName0Bits perfEnd.HotName0Count)
            (formatBuiltinHotName perfEnd.HotName1Bits perfEnd.HotName1Count)
            (formatBuiltinHotName perfEnd.HotName2Bits perfEnd.HotName2Count)
            (formatBuiltinHotName perfEnd.HotName3Bits perfEnd.HotName3Count)
        if activeFtSamples.Count <> 0 then
            let totalSamples = activeFtSamples.Values |> Seq.sum
            activeFtSamples
            |> Seq.sortByDescending (fun pair -> pair.Value)
            |> Seq.truncate 16
            |> Seq.iter (fun pair ->
                let pct =
                    if totalSamples = 0L then 0.0
                    else 100.0 * float pair.Value / float totalSamples
                eprintfn "[jit-exec-samples] %s active-ft samples=%d pct=%.1f ft=%d %s"
                    label pair.Value pct pair.Key (describeFuncTableSlot pair.Key))
            activePosSamples
            |> Seq.sortByDescending (fun pair -> pair.Value)
            |> Seq.truncate 16
            |> Seq.iter (fun pair ->
                let pct =
                    if totalSamples = 0L then 0.0
                    else 100.0 * float pair.Value / float totalSamples
                eprintfn "[jit-exec-samples] %s active-pos samples=%d pct=%.1f %s"
                    label pair.Value pct pair.Key)
            activeFtPropOps
            |> Seq.sortByDescending (fun pair -> pair.Value)
            |> Seq.truncate 12
            |> Seq.iter (fun pair ->
                let samples = counterValue activeFtSamples pair.Key
                eprintfn "[jit-exec-cost] %s active-ft propOps=%d get=%d set=%d flags=%d ic=%d dynProbes=%d dynGetProbes=%d dynSetProbes=%d flagShapeSteps=%d flagShapeMisses=%d samples=%d ft=%d %s"
                    label
                    pair.Value
                    (counterValue activeFtObjGetOps pair.Key)
                    (counterValue activeFtObjSetOps pair.Key)
                    (counterValue activeFtObjFlagsOps pair.Key)
                    (counterValue activeFtIcSlowOps pair.Key)
                    (counterValue activeFtDynProbes pair.Key)
                    (counterValue activeFtDynGetProbes pair.Key)
                    (counterValue activeFtDynSetProbes pair.Key)
                    (counterValue activeFtObjFlagsShapeSteps pair.Key)
                    (counterValue activeFtObjFlagsShapeMisses pair.Key)
                    samples
                    pair.Key
                    (describeFuncTableSlot pair.Key))
            activePosPropOps
            |> Seq.sortByDescending (fun pair -> pair.Value)
            |> Seq.truncate 12
            |> Seq.iter (fun pair ->
                let samples = counterValue activePosSamples pair.Key
                eprintfn "[jit-exec-cost] %s active-pos propOps=%d get=%d set=%d flags=%d ic=%d dynProbes=%d dynGetProbes=%d dynSetProbes=%d flagShapeSteps=%d flagShapeMisses=%d samples=%d %s"
                    label
                    pair.Value
                    (counterValue activePosObjGetOps pair.Key)
                    (counterValue activePosObjSetOps pair.Key)
                    (counterValue activePosObjFlagsOps pair.Key)
                    (counterValue activePosIcSlowOps pair.Key)
                    (counterValue activePosDynProbes pair.Key)
                    (counterValue activePosDynGetProbes pair.Key)
                    (counterValue activePosDynSetProbes pair.Key)
                    (counterValue activePosObjFlagsShapeSteps pair.Key)
                    (counterValue activePosObjFlagsShapeMisses pair.Key)
                    samples
                    pair.Key)
        let finalAbortDelta = abortEnd - lastAbort
        if finalAbortDelta <> 0L then
            let propHash = Js.IR.LowCodeGen.getTypeErrorPropHash()
            let propName = describeTypeErrorPropertyHash propHash
            let retAddr = Js.IR.LowCodeGen.getTypeErrorRetAddr()
            let reason = Js.IR.LowCodeGen.getTypeErrorReason()
            let aux = Js.IR.LowCodeGen.getTypeErrorAux()
            let throwFtIdx = Js.IR.LowCodeGen.getTypeErrorFtIdx()
            let activeFtIdx = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.CurrentBaselineFtIdx)
            let callSiteRaw = Js.IR.LowCodeGen.getTypeErrorCallSite()
            let callSite = if callSiteRaw > 0L then callSiteRaw - 1L else -1L
            eprintfn "[jit-typeerror] completed in %dms: %s activeFt=%d throwFt=%d callSite=%d prop='%s' propHash=0x%X reason=%d aux=0x%X retAddr=0x%X abortDelta=%d abortTotal=%d"
                sw.ElapsedMilliseconds
                label
                activeFtIdx
                throwFtIdx
                callSite
                propName
                (uint64 propHash)
                reason
                (uint64 aux)
                (uint64 retAddr)
                finalAbortDelta
                abortEnd

    restoreBuiltinPerf()

    // Sync F# heap's nextFree with JIT's updated AllocPtr
    // This ensures F# allocations don't overwrite JIT allocations
    Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))

    // (Microtask drain happens inside the JIT thread body above, so the
    // single-thread JS event-loop invariant is preserved.)

    // Flush console output buffer
    let consPos = Marshal.ReadInt64(contextPtr + nativeint (int ContextOffsets.ConsoleOutputPos))
    if System.Environment.GetEnvironmentVariable("JS_DEBUG_CONSOLE_POS") = "1" then
        eprintfn "[console-pos] %d" consPos
    if consPos > 0L then
        let consLen = int consPos
        let consBytes = Array.zeroCreate<byte> consLen
        Marshal.Copy(Js.Runtime.Context.consoleOutputPtr, consBytes, 0, consLen)
        let consStr = System.Text.Encoding.UTF8.GetString(consBytes, 0, consLen)
        Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.ConsoleOutputPos), 0L)
        System.Console.Out.Write(consStr)
        System.Console.Out.Flush()
    // Return raw JIT result (32-bit tagged value, zero-extended to int64)
    // Callers either truncate raw tagged bits or convert heap offsets to absolute pointers.
    result

let runWithHeap (func: CompiledFuncWithHeap) : int64 =
    runWithHeapNamed "<unnamed>" func

let demo () =
    printfn ""
    printfn "=========================================="
    printfn "JS → IR COMPILER WITH INTRINSIC INLINING"
    printfn "=========================================="
    printfn ""

    // Initialize heap state
    initHeapState()
    printfn "Heap initialized. AllocPtr = 0x%X" (readCtx(int ContextOffsets.AllocPtr))

    // Create JIT
    use jit = new JitCompiler(1024 * 1024)
    let backend = X64Backend() :> IBackend

    printfn ""
    printfn "Test 1: Simple Smi arithmetic"
    printfn "  Source: 21 + 21"
    let source1 = "21 + 21"
    let ast1 = parse source1
    printfn "  AST: %A" ast1
    let ir1 = compileProgram ast1
    printfn "  IR: %A" ir1
    let func1 = compileWithFunctions jit source1
    let result1 = runWithHeap func1
    // Result is Smi-encoded with 3-bit tagging: (42<<3)|1 = 337
    printfn "  Result (raw): %d" result1
    printfn "  Result (decoded): %d" (result1 >>> 3)
    printfn "  Expected: 42"
    printfn ""

    printfn "Test 2: Comparison"
    printfn "  Source: 21 < 42"
    let source2 = "21 < 42"
    let ast2 = parse source2
    printfn "  AST: %A" ast2
    let ir2 = compileProgram ast2
    printfn "  IR: %A" ir2
    let func2 = compileWithFunctions jit source2
    let result2 = runWithHeap func2
    // true = 5, false = 4 with 3-bit tagging
    printfn "  Result (raw): %d (5=true, 4=false)" result2
    printfn "  Expected: 5 (true)"
    printfn ""

    printfn "Test 3: Strict equality"
    printfn "  Source: 42 === 42"
    let source3 = "42 === 42"
    let func3 = compileWithFunctions jit source3
    let result3 = runWithHeap func3
    // true = 5 with 3-bit tagging
    printfn "  Result (raw): %d (5=true, 4=false)" result3
    printfn "  Expected: 5 (true)"
    printfn ""

    printfn "Test 4: Multiplication"
    printfn "  Source: 6 * 7"
    let source4 = "6 * 7"
    let func4 = compileWithFunctions jit source4
    let result4 = runWithHeap func4
    printfn "  Result (raw): %d" result4
    printfn "  Result (decoded): %d" (result4 >>> 3)
    printfn "  Expected: 42"
    printfn ""

    printfn "Test 4b: Ternary expression"
    printfn "  Source: 1 < 2 ? 42 : 0"
    let source4b = "1 < 2 ? 42 : 0"
    try
        let func4b = compileWithFunctions jit source4b
        let result4b = runWithHeap func4b
        printfn "  Result (raw): %d" result4b
        printfn "  Result (decoded): %d" (result4b >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 4c: Function with ternary"
    printfn "  Source: function myAbs(x) { return x < 0 ? -x : x; } myAbs(-21)"
    let source4c = "function myAbs(x) { return x < 0 ? -x : x; } myAbs(-21)"
    try
        let func4c = compileUserWithFunctions jit source4c
        let result4c = runWithHeap func4c
        printfn "  Result (raw): %d" result4c
        printfn "  Result (decoded): %d" (result4c >>> 3)
        printfn "  Expected: 21"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 5: Function definition and call"
    printfn "  Source: function double(x) { return x + x; } double(21)"
    let source5 = "function double(x) { return x + x; } double(21)"
    try
        let func5 = compileUserWithFunctions jit source5
        let result5 = runWithHeap func5
        // 21 as Smi is 42, double(42) = 84, which is Smi for 42
        printfn "  Result (raw): %d" result5
        printfn "  Result (decoded): %d" (result5 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 6: Closure (lambda lifting)"
    printfn "  Source: var y = 10; function addY(x) { return x + y; } addY(32)"
    let source6 = "var y = 10; function addY(x) { return x + y; } addY(32)"
    try
        let func6 = compileUserWithFunctions jit source6
        let result6 = runWithHeap func6
        // y=10, addY(32) = 32 + 10 = 42
        printfn "  Result (raw): %d" result6
        printfn "  Result (decoded): %d" (result6 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 7: Multiple function calls"
    printfn "  Source: function inc(x) { return x + 1; } inc(inc(40))"
    let source7 = "function inc(x) { return x + 1; } inc(inc(40))"
    try
        let func7 = compileUserWithFunctions jit source7
        let result7 = runWithHeap func7
        // inc(40) = 41, inc(41) = 42
        printfn "  Result (raw): %d" result7
        printfn "  Result (decoded): %d" (result7 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 8: Two functions with multiply"
    printfn "  Source: function add(a,b) { return a+b; } function mul(a,b) { return a*b; } add(mul(6,7),0)"
    let source8 = "function add(a,b) { return a+b; } function mul(a,b) { return a*b; } add(mul(6,7),0)"
    try
        let func8 = compileUserWithFunctions jit source8
        let result8 = runWithHeap func8
        // mul(6,7) = 42, add(42,0) = 42
        printfn "  Result (raw): %d" result8
        printfn "  Result (decoded): %d" (result8 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9: Object allocation with R12 heap pointer"
    printfn "  Source: var p = {x: 1, y: 2}; p.x"
    let source9 = "var p = {x: 1, y: 2}; p.x"
    printfn "  AllocPtr before: 0x%X" (readCtx(int ContextOffsets.AllocPtr))
    try
        let func9 = compileUserWithFunctions jit source9
        let result9 = runWithHeap func9
        printfn "  AllocPtr after: 0x%X" (readCtx(int ContextOffsets.AllocPtr))
        printfn "  Result (raw): %d" result9
        printfn "  Result (decoded): %d" (result9 >>> 3)
        printfn "  Expected: 1"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9b: Array literal and index access"
    printfn "  Source: var arr = [10, 20, 30]; arr[1]"
    let source9b = "var arr = [10, 20, 30]; arr[1]"
    try
        let func9b = compileUserWithFunctions jit source9b
        let result9b = runWithHeap func9b
        printfn "  Result (raw): %d" result9b
        printfn "  Result (decoded): %d" (result9b >>> 3)
        printfn "  Expected: 20"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9c: If/else statement"
    printfn "  Source: var x = 10; if (x > 5) { x = 42; } x"
    let source9c = "var x = 10; if (x > 5) { x = 42; } x"
    try
        let func9c = compileUserWithFunctions jit source9c
        let result9c = runWithHeap func9c
        printfn "  Result (raw): %d, decoded: %d" result9c (result9c >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9d: While loop"
    printfn "  Source: var sum = 0; var i = 1; while (i < 5) { sum = sum + i; i = i + 1; } sum"
    let source9d = "var sum = 0; var i = 1; while (i < 5) { sum = sum + i; i = i + 1; } sum"
    try
        let func9d = compileUserWithFunctions jit source9d
        let result9d = runWithHeap func9d
        printfn "  Result (raw): %d, decoded: %d" result9d (result9d >>> 3)
        printfn "  Expected: 10 (1+2+3+4)"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9e: For loop"
    printfn "  Source: var sum = 0; for (var i = 1; i <= 5; i = i + 1) { sum = sum + i; } sum"
    let source9e = "var sum = 0; for (var i = 1; i <= 5; i = i + 1) { sum = sum + i; } sum"
    try
        let func9e = compileUserWithFunctions jit source9e
        let result9e = runWithHeap func9e
        printfn "  Result (raw): %d, decoded: %d" result9e (result9e >>> 3)
        printfn "  Expected: 15 (1+2+3+4+5)"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9f: Logical AND"
    printfn "  Source: 5 > 3 && 10 > 5"
    let source9f = "5 > 3 && 10 > 5"
    try
        let func9f = compileUserWithFunctions jit source9f
        let result9f = runWithHeap func9f
        printfn "  Result (raw): %d (5=true, 4=false)" result9f
        printfn "  Expected: 5 (true)"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9g: Logical OR"
    printfn "  Source: 5 < 3 || 10 > 5"
    let source9g = "5 < 3 || 10 > 5"
    try
        let func9g = compileUserWithFunctions jit source9g
        let result9g = runWithHeap func9g
        printfn "  Result (raw): %d (5=true, 4=false)" result9g
        printfn "  Expected: 5 (true)"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    printfn ""

    printfn "Test 10: Inline cache property access"
    printfn "  Source: function getX(obj) { return obj.x; } var p = {x: 21, y: 2}; getX(p) + getX(p)"
    let source10 = "function getX(obj) { return obj.x; } var p = {x: 21, y: 2}; getX(p) + getX(p)"
    try
        let func10 = compileUserWithFunctions jit source10
        let result10 = runWithHeap func10
        // getX(p) returns 21 (Smi 42), getX(p) + getX(p) = 21 + 21 = 42
        printfn "  Result (raw): %d" result10
        printfn "  Result (decoded): %d" (result10 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    printfn ""

    printfn "Test 11: Function expression (callback)"
    printfn "  Source: var add = function(a, b) { return a + b; }; add(20, 22)"
    let source11 = "var add = function(a, b) { return a + b; }; add(20, 22)"
    try
        // Debug: trace through compilation
        let ast11 = parse source11
        let prog11 = Js.Compile.JsToHL.compileProgramToIR ast11
        printfn "  Module compiled (functions are in LetRec within Main)"
        printfn "  HL Main (first 1000 chars): %s"
            (HL.prettyPrint prog11.Main |> fun s -> if s.Length > 1000 then s.Substring(0, 1000) + "..." else s)
        let func11 = compileUserWithFunctions jit source11
        let result11 = runWithHeap func11
        // add(20, 22) = 42
        printfn "  Result (raw): %d" result11
        printfn "  Result (decoded): %d" (result11 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    printfn ""

    printfn "Test 12: Function in object property"
    printfn "  Source: function f(x) { return x + 1; } var obj = {fn: f}; obj.fn"
    let source12 = "function f(x) { return x + 1; } var obj = {fn: f}; obj.fn"
    try
        let func12 = compileUserWithFunctions jit source12
        let result12 = runWithHeap func12
        printfn "  Result (raw): 0x%X (tag=%d)" result12 (result12 &&& 7L)
        printfn "  Expected: heap pointer to closure"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    printfn ""

    // Minimal test: assign function closure to variable and return it directly
    printfn "Test 12c: Just return the function variable"
    printfn "  Source: function f(x) { return x; } f"
    let source12c = "function f(x) { return x; } f"
    try
        let func12c = compileUserWithFunctions jit source12c
        let result12c = runWithHeap func12c
        printfn "  Result (raw): 0x%X (tag=%d)" result12c (result12c &&& 7L)
        printfn "  Expected: heap pointer to closure"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    printfn ""

    printfn "Test 12b: Nested object with function (SKIPPED - HeapBase fix needs more work)"
    // Temporarily skipped while investigating HeapBase compression fix
    (*
    printfn "  Source: function f(x) { return x; } var outer = { inner: { fn: f } }; outer.inner.fn"
    let source12b = "function f(x) { return x; } var outer = { inner: { fn: f } }; outer.inner.fn"
    try
        let ast12b = parse source12b
        let prog12b = Js.Compile.JsToHL.compileProgramToIR ast12b
        printfn "  Functions: %A" (prog12b.Functions |> List.map (fun f -> f.Name))

        // Debug: trace through pipeline
        printfn "  HL Main (first 1500 chars): %s"
            (HL.prettyPrint prog12b.Main |> fun s -> if s.Length > 1500 then s.Substring(0, 1500) + "..." else s)

        // Skip detailed CPS debug for now

        let func12b = compileUserWithFunctions jit source12b
        let result12b = runWithHeap func12b
        printfn "  Result (raw): 0x%X (tag=%d)" result12b (result12b &&& 7L)
        printfn "  Expected: heap pointer to closure"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    *)
    printfn ""
    // Temporarily skipped to test array intrinsics
    //let source12 = "var x = 10; var addX = function(n) { return n + x; }; addX(32)"
    //try
    //    System.Console.Out.Flush()
    //    printfn "  [DEBUG] Compiling..."
    //    System.Console.Out.Flush()
    //    let func12 = compileUserWithFunctions jit source12
    //    printfn "  [DEBUG] Compiled OK, about to run..."
    //    System.Console.Out.Flush()
    //    let result12 = runWithHeap func12
    //    // addX(32) = 32 + 10 = 42
    //    printfn "  Result (raw): %d" result12
    //    printfn "  Result (decoded): %d" (result12 >>> 3)
    //    printfn "  Expected: 42"
    //with ex ->
    //    printfn "  Error: %s" ex.Message
    //    printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    //printfn ""

    printfn "Test 13a: Low-level small array allocation"
    printfn "  Source: __small_arr_alloc(5)"
    let source13a = "__small_arr_alloc(5)"
    try
        let func13a = compileWithFunctions jit source13a
        let result13a = runWithHeap func13a
        printfn "  Result: 0x%X (isPointer: %b)" result13a ((result13a &&& 1L) = 1L)
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 13b: Array shape on fresh array"
    printfn "  Source: __arr_shape(__small_arr_alloc(5))"
    let source13b = "__arr_shape(__small_arr_alloc(5))"
    try
        let func13b = compileWithFunctions jit source13b
        let result13b = runWithHeap func13b
        printfn "  Result: %d (expected: 0 for small array)" result13b
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 13c: Array length on fresh array"
    printfn "  Source: __arr_len(__small_arr_alloc(5))"
    let source13c = "__arr_len(__small_arr_alloc(5))"
    try
        let func13c = compileWithFunctions jit source13c
        let result13c = runWithHeap func13c
        printfn "  Result: %d (expected: 5)" result13c
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 13: Array allocation and push (intrinsics)"
    printfn "  Source: var arr = __arr_alloc(0); __arr_push(arr, 42); __arr_get(arr, 0)"
    // Simpler test first: just allocation and get
    let source13simple = "__arr_get(__arr_alloc(0), 0)"
    printfn "  Testing simpler: __arr_get(__arr_alloc(0), 0)"
    try
        let func13s = compileWithFunctions jit source13simple
        let result13s = runWithHeap func13s
        printfn "    Result: %d (expected: 0 - uninitialized)" result13s
    with ex ->
        printfn "    Error: %s" ex.Message
    // Test set+get - note: must allocate with capacity for 1 element (length=1 means SMI 2)
    let source13sg = "var arr = __arr_alloc(2); __arr_set(arr, 0, 42); __arr_get(arr, 0)"
    printfn "  Testing set+get: var arr = __arr_alloc(2); __arr_set(arr, 0, 42); __arr_get(arr, 0)"
    try
        let func13sg = compileWithFunctions jit source13sg
        let result13sg = runWithHeap func13sg
        printfn "    Result: %d (raw), %d (decoded), expected: 42" result13sg (result13sg >>> 3)
    with ex ->
        printfn "    Error: %s" ex.Message
    // Test 13: Full push test
    let source13full = "var arr = __arr_alloc(0); __arr_push(arr, 42); __arr_get(arr, 0)"
    printfn "  Testing full push: var arr = __arr_alloc(0); __arr_push(arr, 42); __arr_get(arr, 0)"
    try
        let func13full = compileWithFunctions jit source13full
        let result13full = runWithHeap func13full
        printfn "    Result: %d (raw), %d (decoded), expected: 42" result13full (result13full >>> 3)
    with ex ->
        printfn "    Error: %s" ex.Message
    printfn ""

    printfn "Test 14: Multiple pushes to array"
    printfn "  Source: var arr = __arr_alloc(0); __arr_push(arr, 10); __arr_push(arr, 20); __arr_len(arr)"
    let source14 = "var arr = __arr_alloc(0); __arr_push(arr, 10); __arr_push(arr, 20); __arr_len(arr)"
    try
        let func14 = compileWithFunctions jit source14
        let result14 = runWithHeap func14
        printfn "  Result: %d (expected: 2)" result14
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "=========================================="
    printfn "Pipeline: JS → AST → Expr → CPS → LowIR → x64"
    printfn "Intrinsics inlined at Expr level"
    printfn "Objects: Compile-time slot layout, R12 bump allocation"
    printfn "IC: Inline cache for property access on unknown objects"
    printfn "=========================================="

    // Suppress unused variable warning
    ignore backend
