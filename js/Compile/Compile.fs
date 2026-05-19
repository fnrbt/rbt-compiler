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
open Js.Compile.BaselineV3OsrTypes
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
open Js.IR.LowCodeGen
open Js.IR.Types
open Js.Asm.Encoding
open Js.Asm.X64Codec
open Js.IR.Ident
module Id = Js.IR.Ident

let private osrContinuationCache = System.Collections.Generic.Dictionary<int * int * BaselineV3OsrResumeMode, BaselineV3OsrCompiledContinuation>()

let private allocInternedStringLiteral (value: string) =
    let symbol = Js.Runtime.NameSymbols.internName value
    int64 (Js.Runtime.NameSymbols.stringBits symbol)

// ============================================================================
// Baseline JIT Mode Flag
// ============================================================================

/// When true, use baseline JIT for initial compilation (fast compile, slower code)
let mutable useBaselineJIT = false

let private directOptimizingEntryEnabled () =
    System.Environment.GetEnvironmentVariable("JS_DIRECT_OPTIMIZING") = "1"

/// The old BaselineJIT (HL/CPS → BaselineJIT.fs) has been archived as a stub.
/// Only BaselineJIT3 (AST-direct) and the optimizing (HL/CPS/LowCodeGen) path
/// are functional. This guard prevents the stub from being called.
let private baselineLegacyAvailable () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_LEGACY") = "1"

let private baselineV3Enabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V3") = "1"

let private baselineV4Enabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V4") = "1"

let private baselineV3BuiltinAccessEnabled () =
    let explicit = System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_BUILTIN_ACCESS")
    explicit = "1" || (baselineV3Enabled() && explicit <> "0")

let private baselineV3GeneralEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_GENERAL") = "1"

let private baselineCompilerEnabled () =
    baselineV3Enabled() || baselineV4Enabled()

let private b3CompileTimerMs () =
    match System.Environment.GetEnvironmentVariable("JS_B3_COMPILE_TIMER_MS") with
    | null
    | "" -> 0L
    | raw ->
        match Int64.TryParse raw with
        | true, value when value > 0L -> value
        | _ -> 0L

let private b3CompileTraceEnabled () =
    System.Environment.GetEnvironmentVariable("JS_B3_COMPILE_TRACE") = "1"

let mutable private b3CompileTimerDepth = 0

let private withB3CompileTimer (label: string) (work: unit -> 'T) : 'T =
    let thresholdMs = b3CompileTimerMs ()
    let trace = b3CompileTraceEnabled ()
    if b3CompileTimerDepth > 0 || (thresholdMs <= 0L && not trace) then
        work ()
    else
        let sw = System.Diagnostics.Stopwatch.StartNew()
        b3CompileTimerDepth <- b3CompileTimerDepth + 1
        use timeoutTimer =
            if thresholdMs > 0L then
                new System.Threading.Timer(
                    (fun _ ->
                        eprintfn "[b3-compile-timeout] label=%s threshold=%dms elapsed=%dms" label thresholdMs sw.ElapsedMilliseconds),
                    null,
                    int thresholdMs,
                    System.Threading.Timeout.Infinite)
            else
                null
        try
            try
                let result = work ()
                if trace || (thresholdMs > 0L && sw.ElapsedMilliseconds >= thresholdMs) then
                    eprintfn "[b3-compile-done] label=%s elapsed=%dms" label sw.ElapsedMilliseconds
                result
            with ex ->
                eprintfn "[b3-compile-failed] label=%s elapsed=%dms error=%s" label sw.ElapsedMilliseconds ex.Message
                reraise ()
        finally
            b3CompileTimerDepth <- b3CompileTimerDepth - 1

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
    let ptr = shapeTableMmap(nativeint 0, unativeint shapeTableReservationSize, 1 ||| 2, 0x02 ||| 0x20, -1, 0L) // PROT_READ|WRITE, MAP_PRIVATE|ANONYMOUS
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
    // Shape descriptors are indexed by shapeId >>> 8, not by registry cardinality.
    // Reserve shape-table space above the highest allocated/reserved shape index, then
    // place compile-time overflow blocks after that reserved prefix.
    let baseEntries = max nextCounter currentCount
    // First pass: count total entries needed (reserved shape slots + overflow blocks)
    let mutable totalEntries = baseEntries
    for shape in allShapes do
        let propCount = shape.PropertyMap |> Seq.length
        if propCount > MaxPropsPerBlock then
            // Need (propCount - 1) / MaxPropsPerBlock overflow blocks
            totalEntries <- totalEntries + (propCount - 1) / MaxPropsPerBlock
    ensureShapeCapacity totalEntries
    // Track the next free overflow entry index (starts after reserved shape entries)
    let mutable overflowIdx = baseEntries
    for shape in allShapes do
        let tableIndex = shape.Id >>> 8
        // Registry-owned shapes may occupy low table indexes that already exist
        // after runtime allocation. Rewrite them so name strings/flags stay in
        // sync with the JIT-side shape table.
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
                // Write header on main block
                Marshal.WriteInt32(mainAddr, propCount)
                let rawSize = 8 + shape.SlotCount * 4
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

/// Legacy signature for compatibility (no heap)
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
let private compileModuleToCps (prog: HL.Module) : CpsConvert.CpsProgram =
    Js.IR.FrameState.clear()
    Pipeline.compile prog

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
let mutable lastCodeBase : int64 = 0L
let mutable lastLabelOffsets : Map<string, int> = Map.empty
let allCodeBlocks = System.Collections.Generic.List<int64 * int * Map<string,int>>()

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
    lastCodeBase <- codeBase
    lastLabelOffsets <- labelOffsets
    allCodeBlocks.Add(codeBase, codeSize, labelOffsets)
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

let private dumpLinearityAwaitResumeMap (phase: string) (linearProg: Linearity.LProgram) =
    let infos = Linearity.collectAwaitResumeInfos linearProg
    if not infos.IsEmpty then
        let line (info: Linearity.AwaitResumeInfo) =
            let fmtOpt = function Some id -> Id.toLabel id | None -> "-"
            let fmtList xs = xs |> List.map Id.toLabel |> String.concat ","
            let fmtEnv xs = xs |> List.map (fun (id, slot) -> sprintf "%s:%d" (Id.toLabel id) slot) |> String.concat ","
            let fmtOrigin = Js.Compile.JsIRFrameState.formatOrigin
            let fmtOrigins xs = xs |> List.map fmtOrigin |> String.concat ","
            let fmtOriginOpt = function Some o -> fmtOrigin o | None -> "-"
            sprintf "phase=%s enclosing=%s cont=%s params=[%s] result=%s resultUsed=%b promise=%s pendingOrigin=%s resumeOrigin=%s controlOrigins=[%s] rejectedCont=%s asyncPromise=%s resumeCont=%s env=%b envBindings=[%s] captures=[%s] captureOrigins=[%s] free=[%s] resumeFree=[%s]"
                phase
                (fmtOpt info.EnclosingFunction)
                (Id.toLabel info.ContName)
                (fmtList info.ContParams)
                (fmtOpt info.AwaitResultVar)
                info.AwaitResultUsed
                (fmtOpt info.AwaitPromiseVar)
                (fmtOriginOpt info.AwaitPendingOrigin)
                (fmtOriginOpt info.AwaitResumeOrigin)
                (fmtOrigins info.AwaitControlStack)
                (fmtOpt info.RejectedContName)
                (fmtOpt info.AsyncPromise)
                (fmtOpt info.ResumeCont)
                info.HasEnvParam
                (fmtEnv info.EnvBindings)
                (fmtList info.ClosureCaptures)
                (fmtOrigins info.ClosureCaptureOrigins)
                (fmtList info.FreeVars)
                (fmtList info.ResumeBodyFreeVars)
        match System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_OSR_DUMP_AWAIT_MAP") with
        | null | "" ->
            if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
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
    for (codeBase, codeSize, labels) in allCodeBlocks do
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
    for (codeBase, codeSize, labels) in allCodeBlocks do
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

let mutable private indirectCallValidatorDelegate: IndirectCallValidatorDelegate = null
let mutable private indirectCallGCHandle: System.Runtime.InteropServices.GCHandle = Unchecked.defaultof<_>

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

/// Compile HL.Expr through full pipeline to machine code
let compileIRToMachineCode (backend: IBackend) (jit: JitCompiler) (ir: HL.Expr) : nativeint =
    runWithLargeStack (fun () ->
        configureIndirectCallSafety jit
        LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
        LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
        LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
        LowerToLowIR.heapBaseAddr <- readCtx64 (int ContextOffsets.HeapBase)
        let allocPermString = allocInternedStringLiteral
        LowerToLowIR.allocPermanentString <- allocPermString
        Js.IR.CpsEmit.allocPermanentString <- allocPermString
        LowerToLowIR.lookupFuncExprJsName <- Js.Compile.JsToHL.getFuncExprJsName
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let prog: HL.Module = { Main = ir }
        eprintfn "[compile-ir] stage=cps"
        let cpsProg = compileModuleToCps prog
        let t1 = sw.ElapsedMilliseconds
        eprintfn "[compile-ir] stage=linearity"
        let linearProg = Linearity.linearizeProgram cpsProg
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
        let lowProg = LowerToLowIR.lowerProgram linearProg true false
        let t3 = sw.ElapsedMilliseconds
        match System.Environment.GetEnvironmentVariable("JS_DUMP_IR_LOWIR") with
        | null | "" -> ()
        | path ->
            try
                System.IO.File.WriteAllText(path, sprintf "%A" lowProg)
            with ex ->
                eprintfn "[dump-ir-lowir] failed: %s" ex.Message
        eprintfn "[compile-ir] stage=codegen"
        let (code, labelOffsets) = compileProgramToBytesWithLabels backend (getBuiltinRegistry()) lowProg true
        let t4 = sw.ElapsedMilliseconds
        compileCount <- compileCount + 1
        timeCps <- timeCps + t1; timeLinearity <- timeLinearity + (t2-t1)
        timeLower <- timeLower + (t3-t2); timeCodegen <- timeCodegen + (t4-t3)
        timeTotal <- timeTotal + t4
        let codeBase = jit.WriteCode(code)
        registerCodeBlock (int64 codeBase) code.Length labelOffsets
        for KeyValue(funcName, ftIdx) in LowerToLowIR.getLinearityFuncTableIndices() do
            match Map.tryFind funcName labelOffsets with
            | Some byteOffset ->
                Js.Runtime.FuncTable.patch ftIdx (int64 codeBase + int64 byteOffset)
            | None ->
                eprintfn "WARNING: Linearity funcTable entry '%s' (idx=%d) not found in compileIRToMachineCode labels" funcName ftIdx
        codeBase
    )

/// Debug flag: when true, dump LowIR for the next compilation
let mutable dumpLowIR = false

/// Compile Module (with functions) through full pipeline to machine code
let compileProgramToMachineCode (backend: IBackend) (jit: JitCompiler) (prog: HL.Module) : nativeint =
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
        let linearProg = Linearity.linearizeProgram cpsProg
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
        let lowProg = LowerToLowIR.lowerProgram linearProg true false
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
        let (code, labelOffsets) = compileProgramToBytesWithLabels backend (getBuiltinRegistry()) lowProg true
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
        let codeBase = jit.WriteCode(code)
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

// ============================================================================
// Baseline JIT Compilation
// ============================================================================

/// Tier-up delegate type: returns optimized code address (0 on failure)
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type TierUpDelegate = delegate of int32 -> int64

/// Prevent GC from collecting the tier-up delegate
let mutable private tierUpCallbackDelegate: TierUpDelegate = null

/// JIT reference for tier-up
let mutable private tierUpJit: JitCompiler option = None

/// Mutable reference to compileMiniModule (set later to break forward dependency)
let mutable private tierUpCompileMiniModule: (JitCompiler -> HL.Module -> nativeint * Map<string, int> * int) option = None

/// Saved baseline code addresses for deoptimization (ftIdx → baseline addr)
let private baselineAddresses = System.Collections.Generic.Dictionary<int, int64>()

/// Extra preseed entries for tier-up compilations (consumed by compileMiniModule)
let mutable private tierUpPreseed: (string * int) list = []
let private baselineTierUpEnabled = System.Environment.GetEnvironmentVariable("BL_ENABLE_TIERUP") = "1"

/// Deopt callback: called when a guard fails in optimized code
/// Patches FuncTable back to baseline and returns the baseline address
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type DeoptDelegate = delegate of int32 -> int64

let mutable private deoptDelegate: DeoptDelegate = null
let mutable private deoptCallbackAddr: nativeint = 0n

let private deoptFunction (ftIdx: int32) : int64 =
    let idx = int ftIdx
    match baselineAddresses.TryGetValue(idx) with
    | true, baselineAddr ->
        Js.Runtime.FuncTable.patch idx baselineAddr
        Js.Compile.BaselineJIT3.markTieredUp idx |> ignore  // prevent re-tier-up
        eprintfn "[deopt] ftIdx=%d: guard failed, falling back to baseline 0x%X" idx baselineAddr
        baselineAddr
    | false, _ ->
        eprintfn "[deopt] WARNING: no baseline address for ftIdx=%d" idx
        0L

/// Emit a Smi type-guard trampoline that wraps optimized code
/// If first arg is a Smi, tail-jump to optimized code
/// Otherwise, call deopt callback (patches FuncTable to baseline) and tail-jump to baseline
let private emitGuardTrampoline (jit: JitCompiler) (ftIdx: int) (optimizedAddr: int64) (deoptAddr: nativeint) : nativeint =
    let code = ResizeArray<byte>()
    let funcTableSlotAddr = int64 (Js.Runtime.FuncTable.baseAddress()) + int64 (ftIdx * 8)
    // At entry: [rsp]=retaddr, [rsp+8]=this, [rsp+16]=argCount, [rsp+24]=env, [rsp+32]=arg0
    // Check argCount >= 2 (has at least one user arg besides env)
    code.AddRange([| 0x48uy; 0x8Buy; 0x44uy; 0x24uy; 0x10uy |])  // mov rax, [rsp+16]
    code.AddRange([| 0x48uy; 0x83uy; 0xF8uy; 0x02uy |])          // cmp rax, 2
    code.Add(0x72uy)  // jb pass (short jump)
    let jbPatchPos = code.Count
    code.Add(0x00uy)  // placeholder offset
    // Has args: check first user arg is Smi (tag bit 0 == 1)
    code.AddRange([| 0x48uy; 0x8Buy; 0x4Cuy; 0x24uy; 0x20uy |])  // mov rcx, [rsp+32]
    code.AddRange([| 0xF6uy; 0xC1uy; 0x01uy |])                   // test cl, 1
    code.Add(0x74uy)  // jz deopt (short jump)
    let jzPatchPos = code.Count
    code.Add(0x00uy)  // placeholder offset
    // Pass: tail-jump to optimized code
    let passOffset = code.Count
    code.[jbPatchPos] <- byte (passOffset - jbPatchPos - 1)
    code.AddRange([| 0x48uy; 0xB8uy |])  // movabs rax, <optimizedAddr>
    code.AddRange(System.BitConverter.GetBytes(optimizedAddr))
    code.AddRange([| 0xFFuy; 0xE0uy |])  // jmp rax
    // Deopt: call deopt callback, then tail-jump to returned baseline addr
    let deoptOffset = code.Count
    code.[jzPatchPos] <- byte (deoptOffset - jzPatchPos - 1)
    // Save callee state for managed call
    code.AddRange([| 0x53uy |])  // push rbx
    code.AddRange([| 0x41uy; 0x54uy |])  // push r12
    code.AddRange([| 0x41uy; 0x56uy |])  // push r14
    code.AddRange([| 0x48uy; 0x89uy; 0xE3uy |])  // mov rbx, rsp
    code.AddRange([| 0x48uy; 0x83uy; 0xE4uy; 0xF0uy |])  // and rsp, -16
    // Pass ftIdx in EDI
    code.AddRange([| 0xBFuy |])  // mov edi, <ftIdx>
    code.AddRange(System.BitConverter.GetBytes(int32 ftIdx))
    // Call deopt callback
    code.AddRange([| 0x48uy; 0xB8uy |])  // movabs rax, <deoptAddr>
    code.AddRange(System.BitConverter.GetBytes(int64 deoptAddr))
    code.AddRange([| 0xFFuy; 0xD0uy |])  // call rax
    // RAX = baseline address
    code.AddRange([| 0x48uy; 0x89uy; 0xDCuy |])  // mov rsp, rbx
    code.AddRange([| 0x41uy; 0x5Euy |])  // pop r14
    code.AddRange([| 0x41uy; 0x5Cuy |])  // pop r12
    code.AddRange([| 0x5Buy |])  // pop rbx
    // Tail-jump to baseline
    code.AddRange([| 0xFFuy; 0xE0uy |])  // jmp rax
    jit.WriteCode(code.ToArray())

/// Tier-up callback: recompile a baseline function through the optimizing pipeline
/// Returns the optimized code address (for OSR tail-jump), or 0 on failure
let private buildBaselineV3TierUpProgram (info: Js.Compile.BaselineJIT3.TierUpFunctionInfo) : Js.Lang.Ast.Program =
    let expr =
        match info.FunctionKind with
        | Js.Compile.BaselineJIT3.OrdinaryFunction ->
            Js.Lang.Ast.EFunction(info.NameOpt, info.Parameters, info.Body)
        | Js.Compile.BaselineJIT3.ArrowFunction ->
            Js.Lang.Ast.EArrowFunction(info.Parameters, info.Body)
        | Js.Compile.BaselineJIT3.AsyncFunction ->
            Js.Lang.Ast.EAsyncFunction(info.NameOpt, info.Parameters, info.Body)
        | Js.Compile.BaselineJIT3.GeneratorFunction ->
            Js.Lang.Ast.EGeneratorFunction(info.NameOpt, info.Parameters, info.Body)
    [Js.Lang.Ast.SExpr expr]

let private collectDirectMainBindingRefs (expr: HL.Expr) : Set<string> =
    let rec loop (acc: Set<string>) (expr: HL.Expr) =
        match expr with
        | HL.Var name -> Set.add (Id.toLabel name) acc
        | HL.Let(_, value, body) -> loop (loop acc value) body
        | HL.Set(name, value) -> loop (Set.add (Id.toLabel name) acc) value
        | HL.LetRec(_, body) -> loop acc body
        | HL.Seq(a, b) -> loop (loop acc a) b
        | HL.If(cond, thn, els) -> loop (loop (loop acc cond) thn) els
        | HL.Block body
        | HL.Loop body -> loop acc body
        | HL.Try(body, catches, catchAll) ->
            let withBody = loop acc body
            let withCatches =
                catches |> List.fold (fun s (_, _, handler) -> loop s handler) withBody
            match catchAll with
            | Some handler -> loop withCatches handler
            | None -> withCatches
        | HL.Op(_, args)
        | HL.JsOp(_, args)
        | HL.Call(_, args)
        | HL.Builtin(_, args)
        | HL.Intrinsic(_, args) ->
            args |> List.fold loop acc
        | HL.Load(_, ptr) -> loop acc ptr
        | HL.Store(_, ptr, value) -> loop (loop acc ptr) value
        | HL.JsPropGet(obj, _) -> loop acc obj
        | HL.JsPropSet(obj, _, value) -> loop (loop acc obj) value
        | HL.JsPropGetDyn(obj, key) -> loop (loop acc obj) key
        | HL.JsPropSetDyn(obj, key, value) -> loop (loop (loop acc obj) key) value
        | HL.JsArrayGet(arr, idx) -> loop (loop acc arr) idx
        | HL.JsArraySet(arr, idx, value) -> loop (loop (loop acc arr) idx) value
        | HL.JsNewArray elems -> elems |> List.fold loop acc
        | HL.JsNewObject props -> props |> List.fold (fun s (_, v) -> loop s v) acc
        | HL.Throw(_, payload)
        | HL.Return payload -> payload |> List.fold loop acc
        | HL.Await(promise, asyncPromise) -> loop (Set.add (Id.toLabel asyncPromise) acc) promise
        | HL.Yield(value, generatorState) -> loop (Set.add (Id.toLabel generatorState) acc) value
        | HL.Break(_, values) -> values |> List.fold loop acc
        | HL.Continue _
        | HL.Rethrow _
        | HL.Lambda _
        | HL.Lit _ -> acc
    loop Set.empty expr

let private collectLetRecBindingNames (expr: HL.Expr) : Set<string> =
    let rec loop (acc: Set<string>) (expr: HL.Expr) =
        match expr with
        | HL.Let(_, value, body) -> loop (loop acc value) body
        | HL.Set(_, value) -> loop acc value
        | HL.LetRec(bindings, body) ->
            let withBindings =
                bindings
                |> List.fold (fun s (name, _, _, bindingBody) ->
                    loop (Set.add (Id.toLabel name) s) bindingBody) acc
            loop withBindings body
        | HL.Seq(a, b) -> loop (loop acc a) b
        | HL.If(cond, thn, els) -> loop (loop (loop acc cond) thn) els
        | HL.Block body
        | HL.Loop body -> loop acc body
        | HL.Try(body, catches, catchAll) ->
            let withBody = loop acc body
            let withCatches =
                catches |> List.fold (fun s (_, _, handler) -> loop s handler) withBody
            match catchAll with
            | Some handler -> loop withCatches handler
            | None -> withCatches
        | HL.Op(_, args)
        | HL.JsOp(_, args)
        | HL.Call(_, args)
        | HL.Builtin(_, args)
        | HL.Intrinsic(_, args) ->
            args |> List.fold loop acc
        | HL.Load(_, ptr) -> loop acc ptr
        | HL.Store(_, ptr, value) -> loop (loop acc ptr) value
        | HL.JsPropGet(obj, _) -> loop acc obj
        | HL.JsPropSet(obj, _, value) -> loop acc value
        | HL.JsPropGetDyn(obj, key) -> loop (loop acc obj) key
        | HL.JsPropSetDyn(obj, key, value) -> loop (loop (loop acc obj) key) value
        | HL.JsArrayGet(arr, idx) -> loop (loop acc arr) idx
        | HL.JsArraySet(arr, idx, value) -> loop (loop (loop acc arr) idx) value
        | HL.JsNewArray elems -> elems |> List.fold loop acc
        | HL.JsNewObject props -> props |> List.fold (fun s (_, v) -> loop s v) acc
        | HL.Throw(_, payload)
        | HL.Return payload -> payload |> List.fold loop acc
        | HL.Await(promise, _) -> loop acc promise
        | HL.Yield(value, _) -> loop acc value
        | HL.Break(_, values) -> values |> List.fold loop acc
        | HL.Continue _
        | HL.Rethrow _
        | HL.Lambda _
        | HL.Lit _
        | HL.Var _ -> acc
    loop Set.empty expr

let private tryResolveBaselineV3TierUpLabel (prog: HL.Module) (info: Js.Compile.BaselineJIT3.TierUpFunctionInfo) : string option =
    let topLevelBindingNames = collectLetRecBindingNames prog.Main
    let directMainDeps =
        collectDirectMainBindingRefs prog.Main
        |> Set.filter (fun name -> Set.contains name topLevelBindingNames)
        |> Set.toList
    let resolved =
        match info.NameOpt with
        | Some name when List.contains name directMainDeps -> Some name
        | Some name ->
            let prefixMatches =
                topLevelBindingNames
                |> Seq.filter (fun candidate ->
                    candidate = name ||
                    candidate.StartsWith(name + "$", StringComparison.Ordinal) ||
                    candidate.StartsWith(name + "_", StringComparison.Ordinal))
                |> Seq.toList
            match prefixMatches with
            | [candidate] -> Some candidate
            | _ ->
                match directMainDeps with
                | [candidate] -> Some candidate
                | _ -> None
        | _ ->
            match directMainDeps with
            | [name] -> Some name
            | _ -> None
    resolved

let private compileBaselineV3TierUpSlot (idx: int) (allowClosure: bool) : int64 =
    match Js.Compile.BaselineJIT3.tryGetTierUpFunctionInfo idx with
    | None ->
        eprintfn "[tier-up] WARNING: no BaselineJIT3 tier-up metadata for ftIdx=%d" idx
        0L
    | Some info ->
        let hasClosure = info.HasClosure
        let baselineAddr = Js.Runtime.FuncTable.lookup idx
        baselineAddresses.[idx] <- baselineAddr
        match tierUpJit, tierUpCompileMiniModule with
        | Some jit, Some compile ->
            try
                let sw = System.Diagnostics.Stopwatch.StartNew()
                if hasClosure && not allowClosure then
                    eprintfn "[tier-up] %s (ftIdx=%d): skipped (closure env handoff not implemented yet)" info.Name idx
                    0L
                else
                    let astProgram = buildBaselineV3TierUpProgram info
                    let miniProg = Js.Compile.JsToHL.compileProgramToIR astProgram
                    match tryResolveBaselineV3TierUpLabel miniProg info with
                    | None ->
                        eprintfn "[tier-up] WARNING: could not resolve outer function label for %s (ftIdx=%d)" info.Name idx
                        0L
                    | Some targetLabel ->
                        Js.Compile.BaselineJIT3.markTieredUp idx
                        tierUpPreseed <- [(targetLabel, idx)]
                        let (_codeBase, _labelOffsets, codeSize) = compile jit miniProg
                        let optimizedAddr = Js.Runtime.FuncTable.lookup idx
                        let t = sw.ElapsedMilliseconds
                        if optimizedAddr = 0L || optimizedAddr = baselineAddr then
                            eprintfn "[tier-up] WARNING: %s (ftIdx=%d) did not produce a distinct optimized target" info.Name idx
                            0L
                        else
                            eprintfn "[tier-up] %s (ftIdx=%d): %dms, %d bytes → opt=0x%X base=0x%X" info.Name idx t codeSize optimizedAddr baselineAddr
                            optimizedAddr
            with ex ->
                eprintfn "[tier-up] ERROR compiling %s (ftIdx=%d): %s" info.Name idx ex.Message
                0L
        | _ ->
            eprintfn "[tier-up] WARNING: tier-up not fully initialized for ftIdx=%d" idx
            0L

let private tierUpFunction (ftIdx: int32) : int64 =
    let idx = int ftIdx
    if Js.Compile.BaselineJIT3.isAlreadyTieredUp idx then
        Js.Runtime.FuncTable.lookup idx  // already compiled, return existing address
    else
        compileBaselineV3TierUpSlot idx false

let private ensureBaselineV3FunctionCompiled (ftIdx: int) (allowClosure: bool) : int64 =
    if Js.Compile.BaselineJIT3.isAlreadyTieredUp ftIdx then
        Js.Runtime.FuncTable.lookup ftIdx
    else
        compileBaselineV3TierUpSlot ftIdx allowClosure

/// Initialize tier-up: set up callback and wire address into BaselineJIT
let private initTierUp (jit: JitCompiler) =
    tierUpJit <- Some jit
    if baselineTierUpEnabled then
        tierUpCallbackDelegate <- TierUpDelegate(tierUpFunction)
        let callbackPtr = Marshal.GetFunctionPointerForDelegate(tierUpCallbackDelegate)
        Js.Compile.BaselineJIT.tierUpCallbackAddr <- callbackPtr
        deoptDelegate <- DeoptDelegate(deoptFunction)
        deoptCallbackAddr <- Marshal.GetFunctionPointerForDelegate(deoptDelegate)
    else
        Js.Compile.BaselineJIT.tierUpCallbackAddr <- 0n
        deoptCallbackAddr <- 0n

/// Compile using baseline JIT (single-pass, no optimization)
let compileBaselineToMachineCode (jit: JitCompiler) (prog: HL.Module) : nativeint =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    // Initialize tier-up before baseline compilation so counter prologues are emitted
    initTierUp jit
    let builtins = getBuiltinRegistry()
    let (code, labelOffsets) = Js.Compile.BaselineJIT.compileProgram builtins prog
    let codeBase = jit.WriteCode(code)
    registerCodeBlock (int64 codeBase) code.Length labelOffsets
    match baselineDebugTraceFtIdx (), baselineDebugTraceTargetLocalOffset () with
    | Some traceFtIdx, Some targetLocalOffset ->
        let uniqueLabel = sprintf "anon_1$1@ft%d" traceFtIdx
        match Map.tryFind uniqueLabel labelOffsets with
        | Some byteOffset ->
            let targetAbsOffset = byteOffset + targetLocalOffset
            let nearby =
                labelOffsets
                |> Map.toSeq
                |> Seq.filter (fun (_, off) -> off >= targetAbsOffset - 256 && off <= targetAbsOffset + 256)
                |> Seq.sortBy snd
                |> Seq.map (fun (label, off) -> sprintf "%s@+%d(local=%d)" label off (off - byteOffset))
                |> Seq.toList
            let prevLabel =
                labelOffsets
                |> Map.toSeq
                |> Seq.filter (fun (_, off) -> off <= targetAbsOffset)
                |> Seq.sortBy snd
                |> Seq.tryLast
                |> Option.map fst
            let nextLabel =
                labelOffsets
                |> Map.toSeq
                |> Seq.filter (fun (_, off) -> off >= targetAbsOffset)
                |> Seq.sortBy snd
                |> Seq.tryHead
                |> Option.map fst
            eprintfn "[baseline-trace] ftIdx=%d entry=%d codeSize=%d targetLocal=%d prev=%A next=%A nearby=%A"
                traceFtIdx byteOffset code.Length targetLocalOffset prevLabel nextLabel nearby
        | None ->
            eprintfn "[baseline-trace] ftIdx=%d label not found" traceFtIdx
    | _ -> ()
    // Patch FuncTable entries
    Js.Compile.BaselineJIT.patchFuncTable (int64 codeBase) labelOffsets
    // Also patch JsToHL funcTable entries
    let funcTableIndices = Js.Compile.JsToHL.getLastFuncTableIndices()
    for KeyValue(funcName, ftIdx) in funcTableIndices do
        match Map.tryFind funcName labelOffsets with
        | Some byteOffset ->
            Js.Runtime.FuncTable.patch ftIdx (int64 codeBase + int64 byteOffset)
        | None -> ()
    let t = sw.ElapsedMilliseconds
    let (totalFuncs, tieredUp) = Js.Compile.BaselineJIT.getTierUpStats()
    eprintfn "[compile-baseline] total=%dms code=%d bytes (tier-up: %d/%d functions)" t code.Length tieredUp totalFuncs
    codeBase

let private compileBaselineMainOnlyToMachineCode (jit: JitCompiler) (prog: HL.Module) :
    nativeint * Js.Compile.BaselineJIT.PendingFunctionInfo list =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    initTierUp jit
    let builtins = getBuiltinRegistry()
    let (code, labelOffsets, pending) = Js.Compile.BaselineJIT.compileProgramMainOnly builtins prog
    let codeBase = jit.WriteCode(code)
    registerCodeBlock (int64 codeBase) code.Length labelOffsets
    let t = sw.ElapsedMilliseconds
    eprintfn "[compile-baseline-main-only] total=%dms code=%d bytes pending=%d" t code.Length pending.Length
    (codeBase, pending)

let private compileBaselineDeferredFunctions (jit: JitCompiler) (funcs: Js.Compile.BaselineJIT.PendingFunctionInfo list) :
    nativeint * Map<string, int> * int * Js.Compile.BaselineJIT.PendingFunctionInfo list =
    let builtins = getBuiltinRegistry()
    let (code, labelOffsets, discovered) = Js.Compile.BaselineJIT.compilePendingFunctionsOnly builtins funcs
    match lazyDebugDumpPrefix (), funcs with
    | Some prefix, (name, ftIdx, _, _, _, _) :: _ ->
        try
            let codePath = sprintf "%s-ft%d-%s.bin" prefix ftIdx name
            let labelsPath = sprintf "%s-ft%d-%s.labels" prefix ftIdx name
            System.IO.File.WriteAllBytes(codePath, code)
            let lines =
                labelOffsets
                |> Map.toList
                |> List.sortBy snd
                |> List.map (fun (label, off) -> sprintf "%08X %s" off label)
            System.IO.File.WriteAllLines(labelsPath, lines)
            eprintfn "[lazy-dump] wrote %s (%d bytes) and %s (%d labels)" codePath code.Length labelsPath lines.Length
        with ex ->
            eprintfn "[lazy-dump] failed: %s" ex.Message
    | _ -> ()
    let codeBase = jit.WriteCode(code)
    registerCodeBlock (int64 codeBase) code.Length labelOffsets
    (codeBase, labelOffsets, code.Length, discovered)

// ============================================================================
// Separate Compilation for Escaping Functions
// ============================================================================

/// Maps function name -> FuncTable index (for escaping functions)
let private funcNameToFtIdx = System.Collections.Generic.Dictionary<string, int>()

/// Reverse mapping: FuncTable index -> function name (for lazy compilation callback)
let private ftIdxToName = System.Collections.Generic.Dictionary<int, string>()

/// Last patched absolute address for each FuncTable slot.
let private ftIdxToPatchedAddr = System.Collections.Generic.Dictionary<int, int64>()
let private lazyStubAddrByFtIdx = System.Collections.Generic.Dictionary<int, int64>()
let mutable private activeLazyJit : JitCompiler option = None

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
/// When true, giant-source lazy callbacks prefer compiling precise HL subsets
/// through compileMiniModule instead of monolithic baseline-deferred bodies.
let mutable private preferHlSubsetDeferredLazy = false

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
/// Baseline-discovered deferred functions keyed by source label.
let private savedDeferredBaselineFunctionsByName =
    System.Collections.Generic.Dictionary<string, Js.Compile.BaselineJIT.PendingFunctionInfo>()
/// Baseline-discovered deferred functions keyed by FuncTable index.
let private savedDeferredBaselineFunctionsByFtIdx =
    System.Collections.Generic.Dictionary<int, Js.Compile.BaselineJIT.PendingFunctionInfo>()
let private deferredFunctionNames = System.Collections.Generic.HashSet<string>()
let mutable private installDeferredBaselineFunctionsImpl : (JitCompiler -> Js.Compile.BaselineJIT.PendingFunctionInfo list -> unit) =
    fun _ _ -> failwith "baseline deferred installer not initialized"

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
            | Low.LetJsNewArray(_, _, b) | Low.LetJsNewObject(_, _, b)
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
            | Low.Case(_, thn, els) ->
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
            | Low.Return _ | Low.Goto _ | Low.Throw _ | Low.ThrowWithUnwind _ ->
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
            | Low.LetJsNewArray(_, _, b) | Low.LetJsNewObject(_, _, b)
            | Low.LetICGet(_, _, _, _, b) | Low.CallIndirect(_, _, _, b)
            | Low.CallDirect(_, _, _, b) | Low.JsCallIndirect(_, _, _, _, b)
            | Low.PushCatch(_, b) | Low.PopCatch(b) | Low.Label(_, b) | Low.LetFuncAddr(_, _, b) ->
                cur <- b
            | Low.Call(_, fn, _, b) | Low.JsCall(_, fn, _, _, b) ->
                calls.Add(fn) |> ignore
                cur <- b
            | Low.Case(_, thn, els) ->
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
            | Low.Return _ | Low.Goto _ | Low.Throw _ | Low.ThrowWithUnwind _ ->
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
            | Low.LetJsNewArray(_, _, b) | Low.LetJsNewObject(_, _, b)
            | Low.LetICGet(_, _, _, _, b) | Low.CallIndirect(_, _, _, b)
            | Low.CallDirect(_, _, _, b) | Low.JsCallIndirect(_, _, _, _, b)
            | Low.Call(_, _, _, b) | Low.JsCall(_, _, _, _, b)
            | Low.PushCatch(_, b) | Low.PopCatch(b) | Low.Label(_, b) | Low.LetFuncAddr(_, _, b) ->
                cur <- b
            | Low.Case(_, thn, els) ->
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
            | Low.Return _ | Low.Goto _ | Low.Throw _ | Low.ThrowWithUnwind _ ->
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
            | Low.LetJsNewArray(_, _, b) | Low.LetJsNewObject(_, _, b)
            | Low.LetICGet(_, _, _, _, b)
            | Low.CallDirect(_, _, _, b) | Low.Call(_, _, _, b) | Low.JsCall(_, _, _, _, b)
            | Low.PushCatch(_, b) | Low.PopCatch(b) | Low.Label(_, b) | Low.LetFuncAddr(_, _, b) ->
                cur <- b
            | Low.Case(_, thn, els) ->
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
            | Low.Return _ | Low.Goto _ | Low.Throw _ | Low.ThrowWithUnwind _ ->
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
            | Low.LetJsNewArray(_, _, b) | Low.LetJsNewObject(_, _, b)
            | Low.LetICGet(_, _, _, _, b) | Low.CallIndirect(_, _, _, b)
            | Low.CallDirect(_, _, _, b) | Low.Call(_, _, _, b) | Low.JsCall(_, _, _, _, b)
            | Low.PushCatch(_, b) | Low.PopCatch(b) | Low.Label(_, b) | Low.LetFuncAddr(_, _, b) ->
                cur <- b
            | Low.Case(_, thn, els) ->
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
            | Low.Return _ | Low.Goto _ | Low.Throw _ | Low.ThrowWithUnwind _ ->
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
            | Cfg.SClosureCall(_, Cfg.AVar fnVar, _)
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
        | HL.Call(HL.Var fn, args) ->
            calls.Add(Id.toLabel fn) |> ignore
            for a in args do work.Push(a)
        | HL.Call(fnExpr, args) ->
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
        | HL.If(c, t, e) ->
            work.Push(e); work.Push(t); work.Push(c)
        | HL.Block(b) | HL.Loop(b) ->
            work.Push(b)
        | HL.Break(_, vs) | HL.Return vs ->
            for v in vs do work.Push(v)
        | HL.Op(_, args) | HL.JsOp(_, args) | HL.Builtin(_, args) | HL.Intrinsic(_, args) ->
            for a in args do work.Push(a)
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
        | HL.Call(fnExpr, args) ->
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
        | HL.If(c, t, e) ->
            work.Push(e); work.Push(t); work.Push(c)
        | HL.Block(b) | HL.Loop(b) ->
            work.Push(b)
        | HL.Break(_, vs) | HL.Return vs ->
            for v in vs do work.Push(v)
        | HL.Op(_, args) | HL.JsOp(_, args) | HL.Builtin(_, args) | HL.Intrinsic(_, args) ->
            for a in args do work.Push(a)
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
            | HL.Call(HL.Var fn, args) -> sprintf "Call(%s,%d)" (Id.toLabel fn) args.Length
            | HL.Call(_, args) -> sprintf "Call(<expr>,%d)" args.Length
            | HL.Let(vs, _, body) -> sprintf "Let(%d,%s)" vs.Length (go (depth - 1) body)
            | HL.Set(v, _) -> sprintf "Set(%s)" (Id.toLabel v)
            | HL.LetRec(bindings, body) -> sprintf "LetRec(%d,%s)" bindings.Length (go (depth - 1) body)
            | HL.Lambda(ps, rest, body) -> sprintf "Lambda(%d,%b,%s)" ps.Length rest.IsSome (go (depth - 1) body)
            | HL.Seq(_, b) -> sprintf "Seq(%s)" (go (depth - 1) b)
            | HL.If(_, t, e2) -> sprintf "If(%s,%s)" (go (depth - 1) t) (go (depth - 1) e2)
            | HL.Block b -> sprintf "Block(%s)" (go (depth - 1) b)
            | HL.Loop b -> sprintf "Loop(%s)" (go (depth - 1) b)
            | HL.Break(depth, vs) -> sprintf "Break(%d,%d)" depth vs.Length
            | HL.Continue depth -> sprintf "Continue(%d)" depth
            | HL.Return vs -> sprintf "Return(%d)" vs.Length
            | HL.Op(_, args) -> sprintf "Op(%d)" args.Length
            | HL.JsOp(_, args) -> sprintf "JsOp(%d)" args.Length
            | HL.Builtin(name, args) -> sprintf "Builtin(%s,%d)" name args.Length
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
        | HL.If(a, b, c) ->
            work.Push(c)
            work.Push(b)
            work.Push(a)
        | HL.Break(_, values)
        | HL.Return values
        | HL.Op(_, values)
        | HL.JsOp(_, values)
        | HL.Call(_, values)
        | HL.Builtin(_, values)
        | HL.Intrinsic(_, values)
        | HL.Throw(_, values) ->
            for v in values do work.Push(v)
        | HL.Try(body, catches, catchAll) ->
            work.Push(body)
            for (_, _, handler) in catches do work.Push(handler)
            Option.iter work.Push catchAll
        | HL.JsPropSetDyn(a, b, c)
        | HL.JsArraySet(a, b, c) ->
            work.Push(c)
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
        | HL.If _ -> "If"
        | HL.Block _ -> "Block"
        | HL.Loop _ -> "Loop"
        | HL.Return _ -> "Return"
        | HL.Op _ -> "Op"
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
        | HL.Call _ -> "Call"
        | HL.Builtin _ -> "Builtin"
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
            | HL.If(a, b, c) ->
                work.Push(c)
                work.Push(b)
                work.Push(a)
            | HL.Break(_, values)
            | HL.Return values
            | HL.Op(_, values)
            | HL.JsOp(_, values)
            | HL.Call(_, values)
            | HL.Builtin(_, values)
            | HL.Intrinsic(_, values)
            | HL.Throw(_, values) ->
                for v in values do work.Push(v)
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
    let builtins = System.Collections.Generic.Dictionary<string, int>(System.StringComparer.Ordinal)
    let directCalls = System.Collections.Generic.Dictionary<string, int>(System.StringComparer.Ordinal)
    let inline bump (dict: System.Collections.Generic.Dictionary<string, int>) key =
        match dict.TryGetValue(key) with
        | true, n -> dict.[key] <- n + 1
        | _ -> dict.[key] <- 1
    let work = System.Collections.Generic.Stack<HL.Expr>()
    work.Push(expr)
    while work.Count > 0 do
        let e = work.Pop()
        match e with
        | HL.Builtin(name, values) ->
            bump builtins name
            for v in values do work.Push(v)
        | HL.Call(HL.Var fn, values) ->
            bump directCalls (Id.toLabel fn)
            for v in values do work.Push(v)
        | HL.Call(fn, values) ->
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
        | HL.Seq(a, b)
        | HL.Store(_, a, b)
        | HL.JsPropSet(a, _, b)
        | HL.JsPropGetDyn(a, b)
        | HL.JsArrayGet(a, b) ->
            work.Push(b)
            work.Push(a)
        | HL.If(a, b, c) ->
            work.Push(c)
            work.Push(b)
            work.Push(a)
        | HL.Break(_, values)
        | HL.Return values
        | HL.Op(_, values)
        | HL.JsOp(_, values)
        | HL.Intrinsic(_, values)
        | HL.Throw(_, values) ->
            for v in values do work.Push(v)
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
    sprintf "builtins=[%s] directCalls=[%s]" (top builtins) (top directCalls)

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
        let extraPreseed = tierUpPreseed
        tierUpPreseed <- []
        LowerToLowIR.preseedIndices <- (funcNameToFtIdx |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Seq.toList) @ extraPreseed
        LowerToLowIR.heapBaseAddr <- readCtx64 (int ContextOffsets.HeapBase)
        let allocPermString = allocInternedStringLiteral
        LowerToLowIR.allocPermanentString <- allocPermString
        Js.IR.CpsEmit.allocPermanentString <- allocPermString
        let backend = X64Backend() :> IBackend
        let cpsProg = compileModuleToCps prog
        let tCps = mark()
        let linearProg = Linearity.linearizeProgram cpsProg
        dumpLinearityAwaitResumeMap "mini" linearProg
        let tLin = mark()
        let lowProg = LowerToLowIR.lowerProgram linearProg true false
        let tLow = mark()
        let (code, labelOffsets) = compileProgramToBytesWithLabels backend (getBuiltinRegistry()) lowProg true
        let tCode = mark()
        let codeBase = jit.WriteCode(code)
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

// Wire up tier-up to use compileMiniModule (breaks forward reference)
do tierUpCompileMiniModule <- Some compileMiniModule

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
        let (code, labelOffsets) = compileProgramToBytesWithLabels backend (getBuiltinRegistry()) prog true
        let codeBase = jit.WriteCode(code)
        (codeBase, labelOffsets, code.Length)
    )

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
                match savedDeferredBaselineFunctionsByFtIdx.TryGetValue(idx) with
                | true, (name, _, _, _, _, _) -> Some name
                | _ ->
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
                            | None ->
                                match savedDeferredBaselineFunctionsByFtIdx.TryGetValue(idx) with
                                | true, (_, _, _, _, _, _) -> 1
                                | _ -> 0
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
                                    savedDeferredBaselineFunctionsByName.Remove(name) |> ignore
                                    match funcNameToFtIdx.TryGetValue(name) with
                                    | true, ftIdx -> savedDeferredBaselineFunctionsByFtIdx.Remove(ftIdx) |> ignore
                                    | _ -> ()
                                eprintfn "[lazy-callback] hl-fallback compiled=%d codeSize=%d" toCompile.Length codeSize

                    let compileAllRemainingHl () =
                        let toCompile =
                            savedAllBindingsByName.Keys
                            |> Seq.filter (fun name -> not (compiledFunctions.Contains(name)))
                            |> Seq.toList
                        compileHlByNameSet toCompile

                    let eagerCompileDiscoveredBaseline (initial: Js.Compile.BaselineJIT.PendingFunctionInfo list) =
                        let eagerPrefix = getBaselineLazyCallbackDiscoveredPrefix ()
                        if eagerPrefix <= 0 then
                            initial
                        else
                            let mutable deferredAcc =
                                initial
                                |> List.distinctBy (fun (_, ftIdx, _, _, _, _) -> ftIdx)
                            let mutable eagerQueue = deferredAcc |> List.truncate eagerPrefix
                            let mutable eagerSet = eagerQueue |> List.map (fun (_, ftIdx, _, _, _, _) -> ftIdx) |> Set.ofList
                            deferredAcc <- deferredAcc |> List.filter (fun (_, ftIdx, _, _, _, _) -> not (Set.contains ftIdx eagerSet))
                            while not eagerQueue.IsEmpty do
                                let (codeBase, labelOffsets, codeSize, discoveredMore) = compileBaselineDeferredFunctions jit eagerQueue
                                lazyDeferredBytes <- lazyDeferredBytes + codeSize
                                lazyDeferredModules <- lazyDeferredModules + 1
                                for (name, ftIdx, _, _, _, _) in eagerQueue do
                                    let uniqueLabel = sprintf "%s@ft%d" name ftIdx
                                    match Map.tryFind uniqueLabel labelOffsets with
                                    | Some byteOffset ->
                                        patchFuncTable ftIdx (int64 codeBase + int64 byteOffset)
                                        compiledFtIndices.Add(ftIdx) |> ignore
                                        compiledFunctions.Add(name) |> ignore
                                        savedDeferredBaselineFunctionsByName.Remove(name) |> ignore
                                        savedDeferredBaselineFunctionsByFtIdx.Remove(ftIdx) |> ignore
                                    | None -> ()
                                let newDeferred =
                                    discoveredMore
                                    |> List.distinctBy (fun (_, ftIdx, _, _, _, _) -> ftIdx)
                                    |> List.filter (fun (_, ftIdx, _, _, _, _) ->
                                        not (compiledFtIndices.Contains(ftIdx)) &&
                                        not (Set.contains ftIdx eagerSet))
                                let eagerMore = newDeferred |> List.truncate eagerPrefix
                                let eagerMoreSet = eagerMore |> List.map (fun (_, ftIdx, _, _, _, _) -> ftIdx) |> Set.ofList
                                eagerSet <- Set.union eagerSet eagerMoreSet
                                deferredAcc <- deferredAcc @ (newDeferred |> List.filter (fun (_, ftIdx, _, _, _, _) -> not (Set.contains ftIdx eagerMoreSet)))
                                eagerQueue <- eagerMore
                            deferredAcc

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
                        match savedDeferredBaselineFunctionsByFtIdx.TryGetValue(idx) with
                        | true, rootFn ->
                            let (rootTraceName, _, parms, rest, body, captures) = rootFn
                            match body with
                            | Js.Compile.BaselineJIT.PendingHL hlBody ->
                                eprintfn "[lazy-callback] baseline-root name=%s params=%d rest=%b captures=%d shape=%s lead=%s seq=%s"
                                    rootTraceName parms.Length rest.IsSome captures.Length (hlExprShape hlBody) (hlExprLeadStats hlBody) (hlExprSeqPreview hlBody)
                            | Js.Compile.BaselineJIT.PendingJsIR(stmts, _) ->
                                eprintfn "[lazy-callback] baseline-root name=%s params=%d rest=%b captures=%d shape=JsIR(%d stmts) lead=jsir seq=jsir"
                                    rootTraceName parms.Length rest.IsSome captures.Length stmts.Length
                            match lazyDebugTraceFtIdx () with
                            | Some traceIdx when traceIdx = idx ->
                                match body with
                                | Js.Compile.BaselineJIT.PendingHL hlBody ->
                                    eprintfn "[lazy-callback] baseline-root-deep ftIdx=%d %s"
                                        idx (hlExprSeqDeepPreview hlBody)
                                    match hlExprFocusedTryTailPreview hlBody with
                                    | Some preview ->
                                        eprintfn "[lazy-callback] baseline-root-focus ftIdx=%d %s"
                                            idx preview
                                        match hlExprTopLevelSeqNth hlBody 1 with
                                        | Some (HL.Try(tryBody, _, _)) ->
                                            eprintfn "[lazy-callback] baseline-root-content ftIdx=%d %s"
                                                idx (hlExprContentSummary tryBody)
                                        | _ -> ()
                                    | None -> ()
                                | Js.Compile.BaselineJIT.PendingJsIR(stmts, _) ->
                                    eprintfn "[lazy-callback] baseline-root-deep ftIdx=%d JsIR(%d stmts)" idx stmts.Length
                            | _ -> ()
                            if preferHlSubsetDeferredLazy then
                                let hlClosure = collectDeferredHlCompileClosure [rootLowName] |> Seq.toList
                                if not (List.isEmpty hlClosure) then
                                    compileHlByNameSet hlClosure
                            match lazyDebugTraceFtIdx () with
                            | Some traceIdx when traceIdx = idx ->
                                let (traceName, _, parms, rest, body, captures) = rootFn
                                match body with
                                | Js.Compile.BaselineJIT.PendingHL hlBody ->
                                    let directCallees = collectDirectCalleesInHLExpr hlBody |> Seq.truncate 24 |> Seq.toList
                                    let varRefs = collectVarRefsInHLExpr hlBody |> Seq.truncate 24 |> Seq.toList
                                    eprintfn "[lazy-trace] ftIdx=%d name=%s params=%d rest=%b captures=%A directCallees=%A varRefs=%A"
                                        idx traceName parms.Length rest.IsSome captures directCallees varRefs
                                | Js.Compile.BaselineJIT.PendingJsIR(stmts, _) ->
                                    eprintfn "[lazy-trace] ftIdx=%d name=%s params=%d rest=%b captures=%A jsirStmts=%d"
                                        idx traceName parms.Length rest.IsSome captures stmts.Length
                                match lazyDebugDumpBodyPrefix () with
                                | Some prefix ->
                                    try
                                        let bodyPath =
                                            match body with
                                            | Js.Compile.BaselineJIT.PendingHL _ -> sprintf "%s-ft%d-%s.hl.txt" prefix idx traceName
                                            | Js.Compile.BaselineJIT.PendingJsIR _ -> sprintf "%s-ft%d-%s.jsir.txt" prefix idx traceName
                                        System.IO.File.WriteAllText(bodyPath, sprintf "%A" body)
                                        eprintfn "[lazy-dump-body] wrote %s" bodyPath
                                    with ex ->
                                        eprintfn "[lazy-dump-body] failed: %s" ex.Message
                                | None -> ()
                            | _ -> ()
                            if not (compiledFtIndices.Contains(idx)) then
                                let (codeBase, labelOffsets, codeSize, discovered) = compileBaselineDeferredFunctions jit [rootFn]
                                lazyDeferredBytes <- lazyDeferredBytes + codeSize
                                lazyDeferredModules <- lazyDeferredModules + 1
                                let mutable patchCount = 0
                                let mutable missCount = 0
                                let (name, ftIdx, _, _, _, _) = rootFn
                                let uniqueLabel = sprintf "%s@ft%d" name ftIdx
                                match Map.tryFind uniqueLabel labelOffsets with
                                | Some byteOffset ->
                                    match lazyDebugTraceFtIdx () with
                                    | Some traceIdx when traceIdx = idx ->
                                        match lazyDebugTraceTargetLocalOffset () with
                                        | Some targetLocalOffset ->
                                            let targetAbsOffset = byteOffset + targetLocalOffset
                                            let nearby =
                                                labelOffsets
                                                |> Map.toSeq
                                                |> Seq.filter (fun (_, off) -> off >= targetAbsOffset - 256 && off <= targetAbsOffset + 256)
                                                |> Seq.sortBy snd
                                                |> Seq.map (fun (label, off) -> sprintf "%s@+%d(local=%d)" label off (off - byteOffset))
                                                |> Seq.toList
                                            let prevLabel =
                                                labelOffsets
                                                |> Map.toSeq
                                                |> Seq.filter (fun (_, off) -> off <= targetAbsOffset)
                                                |> Seq.sortBy snd
                                                |> Seq.tryLast
                                            let nextLabel =
                                                labelOffsets
                                                |> Map.toSeq
                                                |> Seq.filter (fun (_, off) -> off > targetAbsOffset)
                                                |> Seq.sortBy snd
                                                |> Seq.tryHead
                                            eprintfn "[lazy-trace] ftIdx=%d funcOffset=%d codeSize=%d targetLocal=%d prev=%A next=%A nearby=%A"
                                                idx byteOffset codeSize targetLocalOffset prevLabel nextLabel nearby
                                        | None -> ()
                                    | _ -> ()
                                    patchFuncTable ftIdx (int64 codeBase + int64 byteOffset)
                                    compiledFtIndices.Add(ftIdx) |> ignore
                                    compiledFunctions.Add(name) |> ignore
                                    savedDeferredBaselineFunctionsByName.Remove(name) |> ignore
                                    savedDeferredBaselineFunctionsByFtIdx.Remove(ftIdx) |> ignore
                                    patchCount <- 1
                                | None ->
                                    missCount <- 1
                                match lazyDebugTraceFtIdx () with
                                | Some traceIdx when traceIdx = idx ->
                                    let discoveredInfo =
                                        discovered
                                        |> List.map (fun (n, ft, ps, rest, _, caps) -> sprintf "%s#%d(p=%d,r=%b,c=%d)" n ft ps.Length rest.IsSome caps.Length)
                                        |> List.truncate 24
                                    eprintfn "[lazy-trace] ftIdx=%d discovered=%A" idx discoveredInfo
                                | _ -> ()
                                let deferredToInstall =
                                    if preferHlSubsetDeferredLazy then discovered
                                    else eagerCompileDiscoveredBaseline discovered
                                installDeferredBaselineFunctionsImpl jit deferredToInstall
                                eprintfn "[lazy-callback] baseline-compiled root=%s patched=%d misses=%d codeSize=%d"
                                    rootLowName patchCount missCount codeSize
                        | false, _ ->
                            // Fallback path (small modules / explicitly disabled low snapshot).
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

let private registerDeferredBaselineFunctions (jit: JitCompiler) (funcs: Js.Compile.BaselineJIT.PendingFunctionInfo list) =
    let fresh =
        funcs
        |> List.distinctBy (fun (_, ftIdx, _, _, _, _) -> ftIdx)
        |> List.filter (fun (_, ftIdx, _, _, _, _) ->
            not (compiledFtIndices.Contains(ftIdx)) &&
            not (savedDeferredBaselineFunctionsByFtIdx.ContainsKey(ftIdx)))
    for (name, ftIdx, _, _, _, _) as f in fresh do
        deferredFunctionNames.Add(name) |> ignore
        ftIdxToName.[ftIdx] <- name
        savedDeferredBaselineFunctionsByName.[name] <- f
        savedDeferredBaselineFunctionsByFtIdx.[ftIdx] <- f
    if not fresh.IsEmpty then
        let deferrableIndices = fresh |> List.map (fun (name, ftIdx, _, _, _, _) -> (name, ftIdx))
        compileLazyStubs jit deferrableIndices |> ignore

do installDeferredBaselineFunctionsImpl <- registerDeferredBaselineFunctions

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
    // Include BaselineJIT3 activation stubs. Those stubs patch an already-emitted
    // direct function-table slot on first call, which is the b-v3 equivalent of
    // the lazy reachability event observed by this test builtin.
    buf.Emit(X64.movImm64 Reg.RDX (uint64 (Js.Runtime.FuncTable.activationCountAddress())))
    buf.Emit(movRegMem Reg.RDX Reg.RDX)
    buf.Emit(X64.addRegReg Reg.RAX Reg.RDX)
    // shl rax, 3                  — SMI shift
    buf.Emit(X64.shlImm Reg.RAX 3)
    // or rax, 1                   — SMI tag
    buf.Emit(X64.orImm32 Reg.RAX 1)
    // ret
    buf.Emit(X64.ret ())
    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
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

/// Delegate type for the dyn_compile callback from JIT
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type DynCompileDelegate = delegate of int64 -> int64

/// JIT reference for dynamic compilation callback
let mutable private dynCompileJit: JitCompiler option = None

/// Prevent GC from collecting the delegate
let mutable private dynCompileDelegate: DynCompileDelegate = null

/// Mutable reference to the compilation function (set after compileWithFunctions is defined)
let mutable private dynCompileFunc: (JitCompiler -> string -> CompiledFuncWithHeap) option = None

/// Cache compiled dynamic-source modules to avoid recompiling identical Function(...) bodies.
let mutable private dynCompileCache = System.Collections.Generic.Dictionary<string, CompiledFuncWithHeap>()
let mutable private dynCompileNoopFactory: CompiledFuncWithHeap option = None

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

/// Universal delegate for JsCall-convention trampolines.
/// Receives the stack frame pointer (nativeint); handler reads this/args via MethodFrame.
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type MethodDelegate = delegate of nativeint -> int64

let mutable private domBridgeInitialized = false
let mutable domNullaryDelegates: DomNullaryDelegate list = []
let mutable domUnaryDelegates: DomUnaryDelegate list = []
let mutable domBinaryDelegates: DomBinaryDelegate list = []
let mutable domTernaryDelegates: DomTernaryDelegate list = []
/// GC roots for MethodDelegate instances (prevent collection)
let mutable methodDelegates: MethodDelegate list = []

let mutable private domSetAttrByIdHandler: (string -> string -> string -> bool) option = None
let mutable private domGetElementByIdHandler: (string -> int) option = None
let mutable private domGetBodyHandler: (unit -> int) option = None
let mutable private domCreateElementHandler: (string -> int) option = None
let mutable private domCreateTextNodeHandler: (string -> int) option = None
let mutable private domCreateCommentHandler: (string -> int) option = None
let mutable private domCreateDocumentFragmentHandler: (unit -> int) option = None
let mutable private domCreateShadowRootHandler: (int -> string -> int) option = None
let mutable private domAppendChildHandler: (int -> int -> bool) option = None
let mutable private domRemoveChildHandler: (int -> int -> bool) option = None
let mutable private domInsertBeforeHandler: (int -> int -> int -> bool) option = None
let mutable private domReplaceChildHandler: (int -> int -> int -> bool) option = None
let mutable private domContainsHandler: (int -> int -> bool) option = None
let mutable private domGetNextSiblingHandler: (int -> int) option = None
let mutable private domGetPreviousSiblingHandler: (int -> int) option = None
let mutable private domGetParentNodeHandler: (int -> int) option = None
let mutable private domGetFirstChildHandler: (int -> int) option = None
let mutable private domGetLastChildHandler: (int -> int) option = None
let mutable private domIsElementHandler: (int -> bool) option = None
let mutable private domGetNodeTypeHandler: (int -> int) option = None
let mutable private domGetTagNameHandler: (int -> string option) option = None
let mutable private domSetAttributeHandler: (int -> string -> string -> bool) option = None
let mutable private domGetAttributeHandler: (int -> string -> string option) option = None
let mutable private domHasAttributeHandler: (int -> string -> bool) option = None
let mutable private domRemoveAttributeHandler: (int -> string -> bool) option = None
let mutable private domAddClassHandler: (int -> string -> bool) option = None
let mutable private domHasClassHandler: (int -> string -> bool) option = None
let mutable private domRemoveClassHandler: (int -> string -> bool) option = None
let mutable private domToggleClassHandler: (int -> string -> bool) option = None
let mutable private domSetClassNameHandler: (int -> string -> bool) option = None
let mutable private domGetClassNameHandler: (int -> string) option = None
let mutable private domGetTextContentHandler: (int -> string) option = None
let mutable private domSetStyleHandler: (int -> string -> string -> bool) option = None
let mutable private domSetTextContentHandler: (int -> string -> bool) option = None
let mutable private domSetInnerHtmlHandler: (int -> string -> bool) option = None
let mutable private domQuerySelectorHandler: (string -> int) option = None
let mutable private domMatchesHandler: (int -> string -> bool) option = None
let mutable private domQuerySelectorAllNthHandler: (int -> string -> int -> int) option = None
let mutable private domInsertAdjacentHtmlHandler: (int -> string -> string -> bool) option = None
let mutable private domGetAttributeNamesHandler: (int -> string) option = None

/// Host hooks used by DOM bridge builtins.
let setDomSetAttrByIdHandler (handler: (string -> string -> string -> bool) option) =
    domSetAttrByIdHandler <- handler
let setDomGetElementByIdHandler (handler: (string -> int) option) =
    domGetElementByIdHandler <- handler
    Js.Runtime.HostInteropRegistry.getDomHooks().GetElementById <- handler
let setDomGetBodyHandler (handler: (unit -> int) option) =
    domGetBodyHandler <- handler
    Js.Runtime.HostInteropRegistry.getDomHooks().GetBody <- handler
let setDomCreateElementHandler (handler: (string -> int) option) =
    domCreateElementHandler <- handler
let setDomCreateTextNodeHandler (handler: (string -> int) option) =
    domCreateTextNodeHandler <- handler
let setDomCreateCommentHandler (handler: (string -> int) option) =
    domCreateCommentHandler <- handler
let setDomCreateDocumentFragmentHandler (handler: (unit -> int) option) =
    domCreateDocumentFragmentHandler <- handler
let setDomCreateShadowRootHandler (handler: (int -> string -> int) option) =
    domCreateShadowRootHandler <- handler
let setDomAppendChildHandler (handler: (int -> int -> bool) option) =
    domAppendChildHandler <- handler
let setDomRemoveChildHandler (handler: (int -> int -> bool) option) =
    domRemoveChildHandler <- handler
let setDomInsertBeforeHandler (handler: (int -> int -> int -> bool) option) =
    domInsertBeforeHandler <- handler
let setDomReplaceChildHandler (handler: (int -> int -> int -> bool) option) =
    domReplaceChildHandler <- handler
let setDomContainsHandler (handler: (int -> int -> bool) option) =
    domContainsHandler <- handler
let setDomGetNextSiblingHandler (handler: (int -> int) option) =
    domGetNextSiblingHandler <- handler
let setDomGetPreviousSiblingHandler (handler: (int -> int) option) =
    domGetPreviousSiblingHandler <- handler
let setDomGetParentNodeHandler (handler: (int -> int) option) =
    domGetParentNodeHandler <- handler
let setDomGetFirstChildHandler (handler: (int -> int) option) =
    domGetFirstChildHandler <- handler
let setDomGetLastChildHandler (handler: (int -> int) option) =
    domGetLastChildHandler <- handler
let setDomIsElementHandler (handler: (int -> bool) option) =
    domIsElementHandler <- handler
let setDomGetNodeTypeHandler (handler: (int -> int) option) =
    domGetNodeTypeHandler <- handler
let setDomGetTagNameHandler (handler: (int -> string option) option) =
    domGetTagNameHandler <- handler
let setDomSetAttributeHandler (handler: (int -> string -> string -> bool) option) =
    domSetAttributeHandler <- handler
    Js.Runtime.HostInteropRegistry.getDomHooks().SetAttribute <- handler
let setDomGetAttributeHandler (handler: (int -> string -> string option) option) =
    domGetAttributeHandler <- handler
    Js.Runtime.HostInteropRegistry.getDomHooks().GetAttribute <- handler
let setDomHasAttributeHandler (handler: (int -> string -> bool) option) =
    domHasAttributeHandler <- handler
let setDomRemoveAttributeHandler (handler: (int -> string -> bool) option) =
    domRemoveAttributeHandler <- handler
let setDomAddClassHandler (handler: (int -> string -> bool) option) =
    domAddClassHandler <- handler
let setDomHasClassHandler (handler: (int -> string -> bool) option) =
    domHasClassHandler <- handler
let setDomRemoveClassHandler (handler: (int -> string -> bool) option) =
    domRemoveClassHandler <- handler
let setDomToggleClassHandler (handler: (int -> string -> bool) option) =
    domToggleClassHandler <- handler
let setDomSetClassNameHandler (handler: (int -> string -> bool) option) =
    domSetClassNameHandler <- handler
let setDomGetClassNameHandler (handler: (int -> string) option) =
    domGetClassNameHandler <- handler
let setDomGetTextContentHandler (handler: (int -> string) option) =
    domGetTextContentHandler <- handler
    Js.Runtime.HostInteropRegistry.getDomHooks().GetTextContent <- handler
let setDomSetStyleHandler (handler: (int -> string -> string -> bool) option) =
    domSetStyleHandler <- handler
let setDomSetTextContentHandler (handler: (int -> string -> bool) option) =
    domSetTextContentHandler <- handler
    Js.Runtime.HostInteropRegistry.getDomHooks().SetTextContent <- handler
let setDomSetInnerHtmlHandler (handler: (int -> string -> bool) option) =
    domSetInnerHtmlHandler <- handler
let setDomQuerySelectorHandler (handler: (string -> int) option) =
    domQuerySelectorHandler <- handler
    Js.Runtime.HostInteropRegistry.getDomHooks().QuerySelector <- handler
let setDomQuerySelectorAllCountHandler (handler: (int -> string -> int) option) =
    Js.Runtime.HostInteropRegistry.getDomHooks().QuerySelectorAllCount <- handler
let setDomMatchesHandler (handler: (int -> string -> bool) option) =
    domMatchesHandler <- handler
    Js.Runtime.HostInteropRegistry.getDomHooks().Matches <- handler
let setDomComputedStyleHandler (handler: (int -> string -> string option) option) =
    Js.Runtime.HostInteropRegistry.getDomHooks().GetComputedStyle <- handler
let setDomQuerySelectorAllNthHandler (handler: (int -> string -> int -> int) option) =
    domQuerySelectorAllNthHandler <- handler
    Js.Runtime.HostInteropRegistry.getDomHooks().QuerySelectorAllNth <- handler
let setDomInsertAdjacentHtmlHandler (handler: (int -> string -> string -> bool) option) =
    domInsertAdjacentHtmlHandler <- handler
let setDomGetAttributeNamesHandler (handler: (int -> string) option) =
    domGetAttributeNamesHandler <- handler

let domValueToString (raw: int64) =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.domValueToString"
    Js.Runtime.LegacyManagedRuntime.valueToString (Js.Value.Tagged.JsValue.FromBits(int32 raw))

let private domTryGetHeapTag (raw32: int32) : byte option =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.domTryGetHeapTag"
    if not (Js.Value.Tagged.isHeap raw32) || raw32 = 0 then None
    else
        let abs = nativeint (Js.Value.Tagged.heapAbsolute raw32)
        let heap = Js.Runtime.Heap.get()
        let fromBase = heap.FromSpaceBase()
        let fromLimit = heap.FromSpaceLimit()
        let toBase = heap.ToSpaceBase()
        let toLimit = toBase + nativeint heap.SpaceSize
        let oldBase = heap.OldGenBase()
        let oldLimit = heap.OldGenEnd()
        let inManagedHeap =
            (abs >= fromBase && abs < fromLimit)
            || (abs >= toBase && abs < toLimit)
            || (abs >= oldBase && abs < oldLimit)
        if inManagedHeap then
            Some (System.Runtime.InteropServices.Marshal.ReadByte(abs))
        else
            try Some (System.Runtime.InteropServices.Marshal.ReadByte(abs))
            with
            | :? System.AccessViolationException
            | :? System.NullReferenceException
            | :? System.ArgumentException -> None

let domValueToInt32 (raw: int64) : int option =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.domValueToInt32"
    let raw32 = int32 raw
    if Js.Value.Tagged.isSmi raw32 then
        Some (Js.Value.Tagged.smiValue raw32)
    else
        match domTryGetHeapTag raw32 with
        | Some tag when tag = byte Js.Value.Tagged.HeapTag.Number ->
            Some (int (Js.Value.Tagged.JsValue.FromBits(raw32).AsDouble))
        | Some tag when tag = byte Js.Value.Tagged.HeapTag.String ->
            let text = domValueToString raw
            match Int32.TryParse(text, System.Globalization.NumberStyles.Integer, System.Globalization.CultureInfo.InvariantCulture) with
            | true, n -> Some n
            | _ ->
                match Double.TryParse(text, System.Globalization.NumberStyles.Float, System.Globalization.CultureInfo.InvariantCulture) with
                | true, d -> Some (int d)
                | _ -> None
        | _ -> None

let private domValueToNumberJs (raw: int64) : float =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.domValueToNumberJs"
    let bits = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue raw
    let raw32 = int32 bits
    if Js.Value.Tagged.isSmi raw32 then
        float (Js.Value.Tagged.smiValue raw32)
    elif raw32 = int Js.Value.Tagged.jsTrue then
        1.0
    elif raw32 = int Js.Value.Tagged.jsFalse || raw32 = int Js.Value.Tagged.jsNull then
        0.0
    elif raw32 = int Js.Value.Tagged.jsUndefined then
        Double.NaN
    else
        match domTryGetHeapTag raw32 with
        | Some tag when tag = byte Js.Value.Tagged.HeapTag.Number ->
            Js.Value.Tagged.JsValue.FromBits(raw32).AsDouble
        | Some tag when tag = byte Js.Value.Tagged.HeapTag.String ->
            let text = domValueToString bits
            if String.IsNullOrWhiteSpace text then
                0.0
            else
                match Double.TryParse(text, System.Globalization.NumberStyles.Float, System.Globalization.CultureInfo.InvariantCulture) with
                | true, n -> n
                | _ -> Double.NaN
        | _ ->
            Double.NaN

let domBool (ok: bool) =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.domBool"
    if ok then int64 Js.Value.Tagged.jsTrue else int64 Js.Value.Tagged.jsFalse
let domInt (n: int) =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.domInt"
    int64 (Js.Value.Tagged.ofInt32 n).Bits
let domFailBool () =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.domFailBool"
    int64 Js.Value.Tagged.jsFalse
let domFailInt () =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.domFailInt"
    int64 Js.Value.Tagged.jsNull
let domString (value: string) =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.domString"
    int64 (Js.Runtime.Heap.get().AllocPermanentStringValue(value).Bits)
let domUndefined () =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.domUndefined"
    int64 Js.Value.Tagged.jsUndefined
let domNull () =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.domNull"
    int64 Js.Value.Tagged.jsNull
let private domDebugEnabled = lazy (System.Environment.GetEnvironmentVariable("JS_BRIDGE_DEBUG") = "1")
let private domDebug (msg: string) =
    if domDebugEnabled.Value then eprintfn "[js-bridge] %s" msg
let private microtaskDebugEnabled = lazy (System.Environment.GetEnvironmentVariable("JS_MICROTASK_DEBUG") = "1")
let private regexLinearFlagBit = 0x80

type private LinearRegexState = { Pc: int; Caps: int[] }

let private regexDecodeUtf8 (bc: byte[]) (pc: int) : int * int =
    let b0 = int bc.[pc]
    if b0 < 0x80 then b0, 1
    elif b0 < 0xE0 then
        (((b0 &&& 0x1F) <<< 6) ||| (int bc.[pc + 1] &&& 0x3F)), 2
    elif b0 < 0xF0 then
        (((b0 &&& 0x0F) <<< 12) ||| ((int bc.[pc + 1] &&& 0x3F) <<< 6) ||| (int bc.[pc + 2] &&& 0x3F)), 3
    else
        (((b0 &&& 0x07) <<< 18) ||| ((int bc.[pc + 1] &&& 0x3F) <<< 12) ||| ((int bc.[pc + 2] &&& 0x3F) <<< 6) ||| (int bc.[pc + 3] &&& 0x3F)), 4

let private regexLowerAscii (cp: int) =
    if cp >= int 'A' && cp <= int 'Z' then cp + 32 else cp

let private regexIsWordChar (cp: int) =
    (cp >= int '0' && cp <= int '9')
    || (cp >= int 'A' && cp <= int 'Z')
    || (cp >= int 'a' && cp <= int 'z')
    || cp = int '_'

let private regexReadCodeUnit (text: string) (pos: int) =
    int text.[pos]

let private regexReadBytecode (reAbs: nativeint) =
    let bcLen = Marshal.ReadInt32(reAbs + 8n)
    let bc = Array.zeroCreate<byte> bcLen
    Marshal.Copy(reAbs + 16n, bc, 0, bcLen)
    bc

let private allocRegexResultArray (elements: int32[]) : int64 =
    let len = elements.Length
    let cap = max 8 len
    let newAbs = Js.Runtime.Context.readCtx (int ContextOffsets.AllocPtr)
    let header = int32 (4L ||| (0x42L <<< 8) ||| (int64 len <<< 16))
    Marshal.WriteInt32(newAbs, header)
    Marshal.WriteInt32(newAbs + 4n, 0)
    for i in 0 .. cap - 1 do
        let v = if i < len then elements.[i] else Js.Value.Tagged.jsUndefined
        Marshal.WriteInt32(newAbs + nativeint (8 + i * 4), v)
    let sizeBytes = ((8 + cap * 4 + 7) / 8) * 8
    let newAlloc = newAbs + nativeint sizeBytes
    Js.Runtime.Context.writeCtx (int ContextOffsets.AllocPtr) newAlloc
    Js.Runtime.Heap.syncWithJitAllocPtr newAlloc
    int64 (int32 (int64 newAbs - int64 Js.Value.Tagged.heapBase))

let private tryRunLinearRegex (reAbs: nativeint) (text: string) (startPos: int) : int[] option =
    let flags = Marshal.ReadByte(reAbs + 1n) |> int
    let groupCount = (int (Marshal.ReadByte(reAbs + 2n))) ||| ((int (Marshal.ReadByte(reAbs + 3n))) <<< 8)
    let numSlots = (groupCount + 1) * 2
    let bc = regexReadBytecode reAbs
    let bcLen = bc.Length
    let caseInsensitive = (flags &&& 2) <> 0
    let textLen = text.Length

    let addState (states: ResizeArray<LinearRegexState>) (seen: bool[]) =
        let rec go (pc: int) (pos: int) (caps: int[]) =
            if pc < 0 || pc >= bcLen || seen.[pc] then ()
            else
                seen.[pc] <- true
                let op = int bc.[pc]
                let inst = op / 4
                let opFlags = op &&& 3
                match inst with
                | 1 ->
                    let target = ((int bc.[pc + 1]) <<< 8) ||| int bc.[pc + 2]
                    go target pos caps
                | 2 ->
                    let t1 = ((int bc.[pc + 1]) <<< 8) ||| int bc.[pc + 2]
                    let t2 = ((int bc.[pc + 3]) <<< 8) ||| int bc.[pc + 4]
                    go t1 pos caps
                    go t2 pos (Array.copy caps)
                | 3 ->
                    let slot = ((int bc.[pc + 1]) <<< 8) ||| int bc.[pc + 2]
                    let caps' = Array.copy caps
                    if slot >= 0 && slot < caps'.Length then caps'.[slot] <- pos
                    go (pc + 3) pos caps'
                | 5 ->
                    let ok = pos = textLen || (((flags &&& 4) <> 0) && pos < textLen && regexReadCodeUnit text pos = 10)
                    if ok then go (pc + 1) pos caps
                | 6 ->
                    let ok = pos = 0 || (((flags &&& 4) <> 0) && pos > 0 && regexReadCodeUnit text (pos - 1) = 10)
                    if ok then go (pc + 1) pos caps
                | 7 ->
                    states.Add({ Pc = pc; Caps = caps })
                | 8 ->
                    states.Add({ Pc = pc; Caps = caps })
                | 10 ->
                    let leftWord = pos > 0 && regexIsWordChar (regexReadCodeUnit text (pos - 1))
                    let rightWord = pos < textLen && regexIsWordChar (regexReadCodeUnit text pos)
                    let isBound = leftWord <> rightWord
                    let wanted = opFlags = 0
                    if isBound = wanted then go (pc + 1) pos caps
                | 0
                | 4 ->
                    states.Add({ Pc = pc; Caps = caps })
                | _ -> ()
        go

    let consumeStates (cur: ResizeArray<LinearRegexState>) (pos: int) =
        let next = ResizeArray<LinearRegexState>()
        let seenNext = Array.zeroCreate<bool> bcLen
        let addNext = addState next seenNext
        let mutable matchedCaps: int[] option = None
        for st in cur do
            if matchedCaps.IsNone then
                let op = int bc.[st.Pc]
                let inst = op / 4
                let opFlags = op &&& 3
                match inst with
                | 7 ->
                    let caps = Array.copy st.Caps
                    if caps.Length > 1 then caps.[1] <- pos
                    matchedCaps <- Some caps
                | 0 when pos < textLen ->
                    let ch = regexReadCodeUnit text pos
                    let lit, width = regexDecodeUtf8 bc (st.Pc + 1)
                    let left = if caseInsensitive then regexLowerAscii ch else ch
                    let right = if caseInsensitive then regexLowerAscii lit else lit
                    if left = right then addNext (st.Pc + 1 + width) (pos + 1) st.Caps
                | 4 when pos < textLen ->
                    let ch = regexReadCodeUnit text pos
                    if ((flags &&& 8) <> 0) || ch <> 10 then addNext (st.Pc + 1) (pos + 1) st.Caps
                | 8 when pos < textLen ->
                    let count = ((int bc.[st.Pc + 1]) <<< 8) ||| int bc.[st.Pc + 2]
                    let mutable found = false
                    let mutable cp = regexReadCodeUnit text pos
                    if caseInsensitive then cp <- regexLowerAscii cp
                    let mutable ri = 0
                    let rangeStart = st.Pc + 3
                    while ri < count && not found do
                        let mutable lo = int bc.[rangeStart + ri * 2]
                        let mutable hi = int bc.[rangeStart + ri * 2 + 1]
                        if caseInsensitive then
                            lo <- regexLowerAscii lo
                            hi <- regexLowerAscii hi
                        if cp >= lo && cp <= hi then found <- true
                        ri <- ri + 1
                    let matched = if (opFlags &&& 1) <> 0 then not found else found
                    if matched then addNext (rangeStart + count * 2) (pos + 1) st.Caps
                | _ -> ()
        matchedCaps, next

    let runFromPos (pos0: int) =
        let initCaps = Array.create numSlots -1
        if initCaps.Length > 0 then initCaps.[0] <- pos0
        let current = ResizeArray<LinearRegexState>()
        let seen = Array.zeroCreate<bool> bcLen
        let addCurrent = addState current seen
        addCurrent 0 pos0 initCaps
        let mutable pos = pos0
        let mutable cur = current
        let mutable result: int[] option = None
        let mutable done_ = false
        while not done_ do
            let matched, next = consumeStates cur pos
            match matched with
            | Some caps ->
                result <- Some caps
                done_ <- true
            | None when next.Count = 0 -> done_ <- true
            | None ->
                pos <- pos + 1
                cur <- next
        result

    let mutable found: int[] option = None
    let mutable pos = startPos
    while found.IsNone && pos <= textLen do
        found <- runFromPos pos
        if found.IsNone then pos <- pos + 1
    found

let regexLinearExecCallback (reBits: int64) (strBits: int64) (fromPosBits: int64) : int64 =
    try
        let reVal = int32 reBits
        let strVal = int32 strBits
        let fromPos =
            if Js.Value.Tagged.isSmi (int32 fromPosBits) then
                Js.Value.Tagged.smiValue (int32 fromPosBits)
            else 0
        if not (Js.Value.Tagged.isHeap reVal) || Js.Value.Tagged.readHeapTagVal reVal <> Js.Value.Tagged.HeapTag.RegExp then
            int64 Js.Value.Tagged.jsNull
        elif not (Js.Value.Tagged.isHeap strVal) || Js.Value.Tagged.readHeapTagVal strVal <> Js.Value.Tagged.HeapTag.String then
            int64 Js.Value.Tagged.jsNull
        else
            Js.Runtime.Heap.syncWithJitAllocPtr (readCtx (int ContextOffsets.AllocPtr))
            let reAbs = nativeint (Js.Value.Tagged.heapAbsolute reVal)
            let text = domValueToString strBits
            let flags = int (Marshal.ReadByte(reAbs + 1n))
            match tryRunLinearRegex reAbs text (max 0 fromPos) with
            | None ->
                writeCtx (int ContextOffsets.AllocPtr) (Js.Runtime.Heap.get().FreePtr())
                int64 Js.Value.Tagged.jsNull
            | Some caps ->
                if (flags &&& 1) <> 0 && caps.Length > 1 then
                    Marshal.WriteInt32(reAbs + 4n, caps.[1])
                let groupCount = ((int (Marshal.ReadByte(reAbs + 2n))) ||| ((int (Marshal.ReadByte(reAbs + 3n))) <<< 8))
                let elems = Array.create (groupCount + 1) Js.Value.Tagged.jsUndefined
                let heap = Js.Runtime.Heap.get()
                for gi in 0 .. groupCount do
                    let si = gi * 2
                    let ei = si + 1
                    if ei < caps.Length && caps.[si] >= 0 && caps.[ei] >= caps.[si] && caps.[ei] <= text.Length then
                        let piece = text.Substring(caps.[si], caps.[ei] - caps.[si])
                        elems.[gi] <- heap.AllocStringValue(piece).Bits
                writeCtx (int ContextOffsets.AllocPtr) (heap.FreePtr())
                let arrBits = allocRegexResultArray elems
                int64 arrBits
    with _ ->
        int64 Js.Value.Tagged.jsNull

let private domSetAttrByIdCallback (idVal: int64) (nameVal: int64) (valueVal: int64) : int64 =
    try
        let id = domValueToString idVal
        let name = domValueToString nameVal
        let value = domValueToString valueVal
        domDebug (sprintf "builtin bridge_setAttrById id=%s name=%s value=%s" id name value)
        match domSetAttrByIdHandler with
        | Some handler -> domBool (handler id name value)
        | None -> domFailBool()
    with _ ->
        domFailBool()

let private domGetElementByIdCallback (idVal: int64) : int64 =
    try
        let id = domValueToString idVal
        let handle =
            match domGetElementByIdHandler with
            | Some handler -> handler id
            | None -> 0
        domDebug (sprintf "builtin bridge_getElementById id=%s -> %d" id handle)
        domInt handle
    with _ ->
        domFailInt()

let private domGetBodyCallback () : int64 =
    try
        let handle =
            match domGetBodyHandler with
            | Some handler -> handler ()
            | None -> 0
        domDebug (sprintf "builtin bridge_getBody -> %d" handle)
        domInt handle
    with _ ->
        domFailInt()

let private domCreateElementCallback (tagVal: int64) : int64 =
    try
        let tag = domValueToString tagVal
        let handle =
            match domCreateElementHandler with
            | Some handler -> handler tag
            | None -> 0
        domDebug (sprintf "builtin bridge_createElement tag=%s -> %d" tag handle)
        domInt handle
    with _ ->
        domFailInt()

let private domCreateTextNodeCallback (textVal: int64) : int64 =
    try
        let text = domValueToString textVal
        let handle =
            match domCreateTextNodeHandler with
            | Some handler -> handler text
            | None -> 0
        domDebug (sprintf "builtin bridge_createTextNode -> %d" handle)
        domInt handle
    with _ ->
        domFailInt()

let private domCreateCommentCallback (textVal: int64) : int64 =
    try
        let text = domValueToString textVal
        let handle =
            match domCreateCommentHandler with
            | Some handler -> handler text
            | None -> 0
        domDebug (sprintf "builtin bridge_createComment -> %d" handle)
        domInt handle
    with _ ->
        domFailInt()

let private domCreateDocumentFragmentCallback () : int64 =
    try
        let handle =
            match domCreateDocumentFragmentHandler with
            | Some handler -> handler ()
            | None -> 0
        domDebug (sprintf "builtin bridge_createDocumentFragment -> %d" handle)
        domInt handle
    with _ ->
        domFailInt()

let private domCreateShadowRootCallback (hostVal: int64) (modeVal: int64) : int64 =
    try
        match domValueToInt32 hostVal with
        | Some hostHandle ->
            let mode = domValueToString modeVal
            let handle =
                match domCreateShadowRootHandler with
                | Some handler -> handler hostHandle mode
                | None -> 0
            domDebug (sprintf "builtin bridge_createShadowRoot host=%d mode=%s -> %d" hostHandle mode handle)
            domInt handle
        | None -> domFailInt()
    with _ ->
        domFailInt()

let private domAppendChildCallback (parentVal: int64) (childVal: int64) : int64 =
    try
        match domValueToInt32 parentVal, domValueToInt32 childVal with
        | Some parentHandle, Some childHandle ->
            let ok =
                match domAppendChildHandler with
                | Some handler -> handler parentHandle childHandle
                | None -> false
            domDebug (sprintf "builtin bridge_appendChild parent=%d child=%d ok=%b" parentHandle childHandle ok)
            domBool ok
        | _ -> domFailBool()
    with _ ->
        domFailBool()

let private domRemoveChildCallback (parentVal: int64) (childVal: int64) : int64 =
    try
        match domValueToInt32 parentVal, domValueToInt32 childVal with
        | Some parentHandle, Some childHandle ->
            let ok =
                match domRemoveChildHandler with
                | Some handler -> handler parentHandle childHandle
                | None -> false
            domDebug (sprintf "builtin bridge_removeChild parent=%d child=%d ok=%b" parentHandle childHandle ok)
            domBool ok
        | _ -> domFailBool()
    with _ ->
        domFailBool()

let private domInsertBeforeCallback (parentVal: int64) (newChildVal: int64) (refChildVal: int64) : int64 =
    try
        match domValueToInt32 parentVal, domValueToInt32 newChildVal, domValueToInt32 refChildVal with
        | Some parentHandle, Some newChildHandle, Some refChildHandle ->
            let ok =
                match domInsertBeforeHandler with
                | Some handler -> handler parentHandle newChildHandle refChildHandle
                | None -> false
            domDebug (sprintf "builtin bridge_insertBefore parent=%d new=%d ref=%d ok=%b" parentHandle newChildHandle refChildHandle ok)
            domBool ok
        | _ -> domFailBool()
    with _ ->
        domFailBool()

let private domReplaceChildCallback (parentVal: int64) (newChildVal: int64) (oldChildVal: int64) : int64 =
    try
        match domValueToInt32 parentVal, domValueToInt32 newChildVal, domValueToInt32 oldChildVal with
        | Some parentHandle, Some newChildHandle, Some oldChildHandle ->
            let ok =
                match domReplaceChildHandler with
                | Some handler -> handler parentHandle newChildHandle oldChildHandle
                | None -> false
            domDebug (sprintf "builtin bridge_replaceChild parent=%d new=%d old=%d ok=%b" parentHandle newChildHandle oldChildHandle ok)
            domBool ok
        | _ -> domFailBool()
    with _ ->
        domFailBool()

let private domContainsCallback (parentVal: int64) (childVal: int64) : int64 =
    try
        match domValueToInt32 parentVal, domValueToInt32 childVal with
        | Some parentHandle, Some childHandle ->
            let ok =
                match domContainsHandler with
                | Some handler -> handler parentHandle childHandle
                | None -> false
            domDebug (sprintf "builtin bridge_contains parent=%d child=%d ok=%b" parentHandle childHandle ok)
            domBool ok
        | _ -> domFailBool()
    with _ ->
        domFailBool()

let private domGetNextSiblingCallback (handleVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let sibHandle =
                match domGetNextSiblingHandler with
                | Some handler -> handler handle
                | None -> 0
            domDebug (sprintf "builtin bridge_nextSibling handle=%d -> %d" handle sibHandle)
            domInt sibHandle
        | None -> domFailInt()
    with _ ->
        domFailInt()

let private domGetPreviousSiblingCallback (handleVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let sibHandle =
                match domGetPreviousSiblingHandler with
                | Some handler -> handler handle
                | None -> 0
            domDebug (sprintf "builtin bridge_previousSibling handle=%d -> %d" handle sibHandle)
            domInt sibHandle
        | None -> domFailInt()
    with _ ->
        domFailInt()

let private domGetParentNodeCallback (handleVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let parentHandle =
                match domGetParentNodeHandler with
                | Some handler -> handler handle
                | None -> 0
            domDebug (sprintf "builtin bridge_parentNode handle=%d -> %d" handle parentHandle)
            domInt parentHandle
        | None -> domFailInt()
    with _ ->
        domFailInt()

let private domGetFirstChildCallback (handleVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let childHandle =
                match domGetFirstChildHandler with
                | Some handler -> handler handle
                | None -> 0
            domDebug (sprintf "builtin bridge_firstChild handle=%d -> %d" handle childHandle)
            domInt childHandle
        | None -> domFailInt()
    with _ ->
        domFailInt()

let private domGetLastChildCallback (handleVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let childHandle =
                match domGetLastChildHandler with
                | Some handler -> handler handle
                | None -> 0
            domDebug (sprintf "builtin bridge_lastChild handle=%d -> %d" handle childHandle)
            domInt childHandle
        | None -> domFailInt()
    with _ ->
        domFailInt()

let private domIsElementCallback (handleVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let ok =
                match domIsElementHandler with
                | Some handler -> handler handle
                | None -> false
            domBool ok
        | None -> domFailBool()
    with _ ->
        domFailBool()

let private domGetNodeTypeCallback (handleVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let nodeType =
                match domGetNodeTypeHandler with
                | Some handler -> handler handle
                | None -> 0
            domInt nodeType
        | None -> domFailInt()
    with _ ->
        domFailInt()

let private domGetTagNameCallback (handleVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            match domGetTagNameHandler with
            | Some handler ->
                match handler handle with
                | Some tag -> domString tag
                | None -> domFailInt()
            | None -> domFailInt()
        | None -> domFailInt()
    with _ ->
        domFailInt()

let private domSetAttributeCallback (handleVal: int64) (nameVal: int64) (valueVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let name = domValueToString nameVal
            let value = domValueToString valueVal
            let ok =
                match domSetAttributeHandler with
                | Some handler -> handler handle name value
                | None -> false
            domDebug (sprintf "builtin bridge_setAttribute handle=%d %s=%s ok=%b" handle name value ok)
            domBool ok
        | None -> domFailBool()
    with _ ->
        domFailBool()

let private domGetAttributeCallback (handleVal: int64) (nameVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let name = domValueToString nameVal
            let value =
                match domGetAttributeHandler with
                | Some handler -> handler handle name
                | None -> None
            match value with
            | Some text ->
                domDebug (sprintf "builtin bridge_getAttribute handle=%d name=%s -> value" handle name)
                domString text
            | None ->
                domDebug (sprintf "builtin bridge_getAttribute handle=%d name=%s -> null" handle name)
                domFailInt()
        | None -> domFailInt()
    with _ ->
        domFailInt()

let private domHasAttributeCallback (handleVal: int64) (nameVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let name = domValueToString nameVal
            let ok =
                match domHasAttributeHandler with
                | Some handler -> handler handle name
                | None -> false
            domDebug (sprintf "builtin bridge_hasAttribute handle=%d name=%s ok=%b" handle name ok)
            domBool ok
        | None -> domFailBool()
    with _ ->
        domFailBool()

let private domRemoveAttributeCallback (handleVal: int64) (nameVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let name = domValueToString nameVal
            let ok =
                match domRemoveAttributeHandler with
                | Some handler -> handler handle name
                | None -> false
            domDebug (sprintf "builtin bridge_removeAttribute handle=%d name=%s ok=%b" handle name ok)
            domBool ok
        | None -> domFailBool()
    with _ ->
        domFailBool()

let private domAddClassCallback (handleVal: int64) (classVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let className = domValueToString classVal
            let ok =
                match domAddClassHandler with
                | Some handler -> handler handle className
                | None -> false
            domDebug (sprintf "builtin bridge_addClass handle=%d class=%s ok=%b" handle className ok)
            domBool ok
        | None -> domFailBool()
    with _ ->
        domFailBool()

let private domHasClassCallback (handleVal: int64) (classVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let className = domValueToString classVal
            let ok =
                match domHasClassHandler with
                | Some handler -> handler handle className
                | None -> false
            domDebug (sprintf "builtin bridge_hasClass handle=%d class=%s ok=%b" handle className ok)
            domBool ok
        | None -> domFailBool()
    with _ ->
        domFailBool()

let private domRemoveClassCallback (handleVal: int64) (classVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let className = domValueToString classVal
            let ok =
                match domRemoveClassHandler with
                | Some handler -> handler handle className
                | None -> false
            domDebug (sprintf "builtin bridge_removeClass handle=%d class=%s ok=%b" handle className ok)
            domBool ok
        | None -> domFailBool()
    with _ ->
        domFailBool()

let private domToggleClassCallback (handleVal: int64) (classVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let className = domValueToString classVal
            let added =
                match domToggleClassHandler with
                | Some handler -> handler handle className
                | None -> false
            domDebug (sprintf "builtin bridge_toggleClass handle=%d class=%s added=%b" handle className added)
            domBool added
        | None -> domFailBool()
    with _ ->
        domFailBool()

let private domSetClassNameCallback (handleVal: int64) (classVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let className = domValueToString classVal
            let ok =
                match domSetClassNameHandler with
                | Some handler -> handler handle className
                | None -> false
            domDebug (sprintf "builtin bridge_setClassName handle=%d class=%s ok=%b" handle className ok)
            domBool ok
        | None -> domFailBool()
    with _ ->
        domFailBool()

let private domGetClassNameCallback (handleVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let className =
                match domGetClassNameHandler with
                | Some handler -> handler handle
                | None -> ""
            domDebug (sprintf "builtin bridge_getClassName handle=%d" handle)
            domString className
        | None -> domFailInt()
    with _ ->
        domFailInt()

let private domGetTextContentCallback (handleVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let text =
                match domGetTextContentHandler with
                | Some handler -> handler handle
                | None -> ""
            domDebug (sprintf "builtin bridge_getTextContent handle=%d" handle)
            domString text
        | None -> domFailInt()
    with _ ->
        domFailInt()

let private domSetStyleCallback (handleVal: int64) (nameVal: int64) (valueVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let name = domValueToString nameVal
            let value = domValueToString valueVal
            let ok =
                match domSetStyleHandler with
                | Some handler -> handler handle name value
                | None -> false
            domDebug (sprintf "builtin bridge_setStyle handle=%d %s=%s ok=%b" handle name value ok)
            domBool ok
        | None -> domFailBool()
    with _ ->
        domFailBool()

let private domSetTextContentCallback (handleVal: int64) (textVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let text = domValueToString textVal
            let ok =
                match domSetTextContentHandler with
                | Some handler -> handler handle text
                | None -> false
            domDebug (sprintf "builtin bridge_setTextContent handle=%d ok=%b" handle ok)
            domBool ok
        | None -> domFailBool()
    with _ ->
        domFailBool()

let private domSetInnerHtmlCallback (handleVal: int64) (htmlVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let html = domValueToString htmlVal
            let ok =
                match domSetInnerHtmlHandler with
                | Some handler -> handler handle html
                | None -> false
            domDebug (sprintf "builtin bridge_setInnerHTML handle=%d ok=%b" handle ok)
            domBool ok
        | None -> domFailBool()
    with _ ->
        domFailBool()


let private domQuerySelectorCallback (selectorVal: int64) : int64 =
    try
        let selector = domValueToString selectorVal
        let handle =
            match domQuerySelectorHandler with
            | Some handler -> handler selector
            | None -> 0
        domDebug (sprintf "builtin bridge_querySelector selector=%s -> %d" selector handle)
        domInt handle
    with _ ->
        domFailInt()

let private domMatchesCallback (handleVal: int64) (selectorVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let selector = domValueToString selectorVal
            let ok =
                match domMatchesHandler with
                | Some handler -> handler handle selector
                | None -> false
            domBool ok
        | None -> domFailBool()
    with _ ->
        domFailBool()

let private domQuerySelectorAllNthCallback (rootHandleVal: int64) (selectorVal: int64) (indexVal: int64) : int64 =
    try
        match domValueToInt32 rootHandleVal, domValueToInt32 indexVal with
        | Some rootHandle, Some index ->
            let selector = domValueToString selectorVal
            let handle =
                match domQuerySelectorAllNthHandler with
                | Some handler -> handler rootHandle selector index
                | None -> 0
            domInt handle
        | _ -> domFailInt()
    with _ ->
        domFailInt()

let private domInsertAdjacentHtmlCallback (handleVal: int64) (positionVal: int64) (htmlVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let position = domValueToString positionVal
            let html = domValueToString htmlVal
            let ok =
                match domInsertAdjacentHtmlHandler with
                | Some handler -> handler handle position html
                | None -> false
            domBool ok
        | None -> domFailBool()
    with _ ->
        domFailBool()

let private domGetAttributeNamesCallback (handleVal: int64) : int64 =
    try
        match domValueToInt32 handleVal with
        | Some handle ->
            let names =
                match domGetAttributeNamesHandler with
                | Some handler -> handler handle
                | None -> ""
            domString names
        | None -> domString ""
    with _ ->
        domString ""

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
    // Snapshot-loaded DOM-builtin trampolines bake the OLD callbackPtr (stale
    // managed-delegate address from the saving process) into a `movabs rax,
    // imm64; call rax` sequence.  Other saved builtins call that old address
    // directly.  After we emit a FRESH trampoline at a new address, patch the
    // saved trampoline with a `jmp rel32` to the new one so existing baked
    // call sites land in working code.
    let priorAddr =
        match Js.Runtime.BuiltinRegistry.tryGet name with
        | Some b when b.IsManaged -> Some b.Address
        | _ -> None
    let addr = jit.WriteCode(buf.ToArray())
    let funcAddr = int64 addr
    match priorAddr with
    | Some oldAddr when oldAddr <> funcAddr ->
        // 5-byte near jump: E9 <rel32>.  rel32 = newAddr - (oldAddr + 5).
        let rel = funcAddr - (oldAddr + 5L)
        if rel >= int64 System.Int32.MinValue && rel <= int64 System.Int32.MaxValue then
            let patch = Array.zeroCreate<byte> 5
            patch.[0] <- 0xE9uy
            let relBytes = System.BitConverter.GetBytes(int32 rel)
            System.Array.Copy(relBytes, 0, patch, 1, 4)
            jit.TryPatchExecAddress(oldAddr, patch) |> ignore
    | _ -> ()
    Js.Runtime.BuiltinRegistry.registerManagedCallbackByAddress name funcAddr arity
    eprintfn "  registered %s(%d params) @ 0x%X" name arity funcAddr
    funcAddr

let registerManagedPrimitiveBuiltin (jit: JitCompiler) (name: string) (arity: int) (callbackPtr: nativeint) : int64 =
    registerManagedCallbackBuiltin Js.Runtime.ManagedBoundary.PrimitiveCallback jit name arity callbackPtr

let private registerPrimitiveGeneratedBuiltin (jit: JitCompiler) (name: string) (arity: int) (code: byte[]) : int64 =
    Js.Runtime.ManagedBoundary.registerManagedCallbackSurface
        name
        Js.Runtime.ManagedBoundary.PrimitiveCallback
        arity
    |> ignore
    let funcAddr = int64 (jit.WriteCode(code))
    Js.Runtime.BuiltinRegistry.registerManagedCallbackByAddress name funcAddr arity
    eprintfn "  registered primitive %s(%d params) @ 0x%X" name arity funcAddr
    funcAddr

let private registerNativeUndefinedBuiltin (jit: JitCompiler) (name: string) (arity: int) : int64 =
    let buf = CodeBuffer()
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    buf.Emit(X64.ret ())
    let funcAddr = int64 (jit.WriteCode(buf.ToArray()))
    Js.Runtime.BuiltinRegistry.registerByAddress name funcAddr arity
    eprintfn "  registered native undefined %s(%d params) @ 0x%X" name arity funcAddr
    funcAddr

/// Register a JS-callable builtin whose managed callback returns an untagged
/// int64. The generated stub tags that primitive as an Smi before returning to JS.
let registerManagedPrimitiveSmiResultBuiltin0 (jit: JitCompiler) (name: string) (callback: DomNullaryDelegate) =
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
let registerManagedPrimitiveSmiArgUnitBuiltin1 (jit: JitCompiler) (name: string) (callback: DomUnaryDelegate) =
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
let registerManagedPrimitiveSmiArgUnitBuiltin2 (jit: JitCompiler) (name: string) (callback: DomBinaryDelegate) =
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
let registerManagedPrimitiveSmiArgSmiResultBuiltin1 (jit: JitCompiler) (name: string) (callback: DomUnaryDelegate) =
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
let registerManagedPrimitiveSmiArgSmiResultBuiltin2 (jit: JitCompiler) (name: string) (callback: DomBinaryDelegate) =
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
let registerManagedPrimitiveSmiArgSmiResultBuiltin3 (jit: JitCompiler) (name: string) (callback: DomTernaryDelegate) =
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

let registerManagedPrimitiveBuiltin0 (jit: JitCompiler) (name: string) (callback: DomNullaryDelegate) =
    domNullaryDelegates <- callback :: domNullaryDelegates
    registerManagedPrimitiveBuiltin jit name 0 (Marshal.GetFunctionPointerForDelegate(callback)) |> ignore
let registerManagedPrimitiveBuiltin1 (jit: JitCompiler) (name: string) (callback: DomUnaryDelegate) =
    domUnaryDelegates <- callback :: domUnaryDelegates
    registerManagedPrimitiveBuiltin jit name 1 (Marshal.GetFunctionPointerForDelegate(callback)) |> ignore
let registerManagedPrimitiveBuiltin2 (jit: JitCompiler) (name: string) (callback: DomBinaryDelegate) =
    domBinaryDelegates <- callback :: domBinaryDelegates
    registerManagedPrimitiveBuiltin jit name 2 (Marshal.GetFunctionPointerForDelegate(callback)) |> ignore
let registerManagedPrimitiveBuiltin3 (jit: JitCompiler) (name: string) (callback: DomTernaryDelegate) =
    domTernaryDelegates <- callback :: domTernaryDelegates
    registerManagedPrimitiveBuiltin jit name 3 (Marshal.GetFunctionPointerForDelegate(callback)) |> ignore

let registerDomBuiltin (jit: JitCompiler) (name: string) (arity: int) (callbackPtr: nativeint) : int64 =
    registerManagedCallbackBuiltin Js.Runtime.ManagedBoundary.LegacyRawJsValueCompatibility jit name arity callbackPtr

let registerDomBuiltin0 (jit: JitCompiler) (name: string) (callback: DomNullaryDelegate) =
    domNullaryDelegates <- callback :: domNullaryDelegates
    registerDomBuiltin jit name 0 (Marshal.GetFunctionPointerForDelegate(callback)) |> ignore
let registerDomBuiltin1 (jit: JitCompiler) (name: string) (callback: DomUnaryDelegate) =
    domUnaryDelegates <- callback :: domUnaryDelegates
    registerDomBuiltin jit name 1 (Marshal.GetFunctionPointerForDelegate(callback)) |> ignore
let registerDomBuiltin2 (jit: JitCompiler) (name: string) (callback: DomBinaryDelegate) =
    domBinaryDelegates <- callback :: domBinaryDelegates
    registerDomBuiltin jit name 2 (Marshal.GetFunctionPointerForDelegate(callback)) |> ignore
let registerDomBuiltin3 (jit: JitCompiler) (name: string) (callback: DomTernaryDelegate) =
    domTernaryDelegates <- callback :: domTernaryDelegates
    registerDomBuiltin jit name 3 (Marshal.GetFunctionPointerForDelegate(callback)) |> ignore

let registerDomBuiltin3WithAddress (jit: JitCompiler) (name: string) (callback: DomTernaryDelegate) =
    domTernaryDelegates <- callback :: domTernaryDelegates
    registerDomBuiltin jit name 3 (Marshal.GetFunctionPointerForDelegate(callback))

let private tryResolveHeapObjectForBuiltin (bits: int32) : struct (nativeint * byte) option =
    if not (Js.Value.Tagged.isHeap bits) || bits <= 0 then
        None
    else
        let mutable curBits = bits
        let mutable absPtr = nativeint (Js.Value.Tagged.heapAbsolute curBits)
        let mutable heapTag = Marshal.ReadByte(absPtr)
        let mutable hops = 0
        while heapTag = 7uy && hops < 16 do
            let fwd = Marshal.ReadInt32(absPtr + 4n)
            if fwd <= 0 || (fwd &&& 7) <> 0 then
                hops <- 16
            else
                curBits <- fwd
                absPtr <- nativeint (Js.Value.Tagged.heapAbsolute curBits)
                heapTag <- Marshal.ReadByte(absPtr)
                hops <- hops + 1
        if hops >= 16 || heapTag = 7uy then None
        else Some (struct (absPtr, heapTag))

let private tryDecodeArrayIndexForBuiltin (bits: int32) : int option =
    if Js.Value.Tagged.isSmi bits then
        Some (Js.Value.Tagged.smiValue bits)
    else
        match tryResolveHeapObjectForBuiltin bits with
        | Some (struct (absPtr, heapTag)) when heapTag = Js.Value.Tagged.HeapTag.Number ->
            let d = Js.Value.Tagged.readHeapNumber (int64 absPtr)
            if Double.IsFinite(d) && d >= 0.0 && d = Math.Truncate(d) then Some (int d) else None
        | _ ->
            None

let private formatBuiltinHotName (bits: int64) (count: int64) =
    if bits = 0L || count = 0L then
        "<empty>"
    else
        let name =
            match Js.Runtime.Builtins.tryDecodeTaggedString bits with
            | Some s when s.Length <= 40 -> s
            | Some s -> s.Substring(0, 40) + "..."
            | None -> sprintf "0x%X" bits
        sprintf "%s:%d" name count

let mutable private invokeArrGetManagedRef : (JitCompiler -> int64 -> int -> int64) option = None
let mutable private invokeArrSetManagedRef : (JitCompiler -> int64 -> int -> int64 -> int64) option = None
let mutable private invokeArrAllocManagedRef : (JitCompiler -> int -> int64) option = None
let mutable private invokeFnApplyManagedRef : (JitCompiler -> int64 -> int64 -> int64 -> int64) option = None
let mutable private invokeMethodArrPushManagedRef : (JitCompiler -> int64 -> int64 -> int64) option = None
let mutable private invokeObjSetByValManagedRef : (JitCompiler -> int64 -> int64 -> int64 -> int64) option = None
let mutable createGeneratorIteratorObjectRef : (int64 -> int64 -> int64 -> int64) option = None
let mutable definePropertyDirectRef : (int64 -> int64 -> int64 -> int64) option = None
let mutable invokeAccessorGetterManagedRef : (JitCompiler -> int64) option = None
let mutable invokeClosureCallManaged0Ref : (JitCompiler -> int64 -> int64 -> int64) option = None
let mutable invokeClosureCallManaged1Ref : (JitCompiler -> int64 -> int64 -> int64 -> int64) option = None
let mutable private rawArrGetBuiltinAddr : int64 option = None
let mutable private rawArrSetBuiltinAddr : int64 option = None
let mutable private rawArrLenBuiltinAddr : int64 option = None

let private getArrayAbsAndLenForBuiltin (arrBits: int32) : nativeint * int =
    match tryResolveHeapObjectForBuiltin arrBits with
    | Some (struct (absPtr, heapTag)) when heapTag = Js.Value.Tagged.HeapTag.Array ->
        let header = Marshal.ReadInt32(absPtr)
        let len = (header >>> 16) &&& 0xFFFF
        absPtr, len
    | _ ->
        0n, 0

let private allocExtendedArrayForBuiltin (oldAbs: nativeint) (oldLen: int) (newIndex: int) (valueBits: int32) : unit =
    let newLen = newIndex + 1
    let newCap = max 8 (newLen * 2)
    let newAbs = Js.Runtime.Context.readCtx(int Js.Runtime.Context.ContextOffsets.AllocPtr)
    let header = int32 (4L ||| (0x42L <<< 8) ||| (int64 newLen <<< 16))
    Marshal.WriteInt32(newAbs, header)
    let oldCompanion =
        if oldAbs <> 0n then Marshal.ReadInt32(oldAbs + 4n) else 0
    Marshal.WriteInt32(newAbs + 4n, oldCompanion)
    for i in 0 .. newCap - 1 do
        Marshal.WriteInt32(newAbs + nativeint (8 + i * 4), Js.Value.Tagged.jsUndefined)
    for i in 0 .. oldLen - 1 do
        let v = Marshal.ReadInt32(oldAbs + nativeint (8 + i * 4))
        Marshal.WriteInt32(newAbs + nativeint (8 + i * 4), v)
    Marshal.WriteInt32(newAbs + nativeint (8 + newIndex * 4), valueBits)
    let sizeBytes = ((8 + newCap * 4 + 7) / 8) * 8
    let newAlloc = newAbs + nativeint sizeBytes
    Js.Runtime.Context.writeCtx (int Js.Runtime.Context.ContextOffsets.AllocPtr) newAlloc
    Js.Runtime.Heap.syncWithJitAllocPtr newAlloc
    if oldAbs <> 0n then
        Marshal.WriteByte(oldAbs, 7uy)
        let newOff = int32 (int64 newAbs - int64 Js.Value.Tagged.heapBase)
        Marshal.WriteInt32(oldAbs + 4n, newOff)

let registerArrayAccessBuiltins (jit: JitCompiler) =
    if rawArrGetBuiltinAddr.IsNone then
        rawArrGetBuiltinAddr <- Some (Js.Runtime.BuiltinRegistry.getAddress "arr_get")
    if rawArrSetBuiltinAddr.IsNone then
        rawArrSetBuiltinAddr <- Some (Js.Runtime.BuiltinRegistry.getAddress "arr_set")
    if rawArrLenBuiltinAddr.IsNone then
        rawArrLenBuiltinAddr <- Some (Js.Runtime.BuiltinRegistry.getAddress "arr_len_smi")
    // Native arr_get/arr_set are compiled builtins. Do not override them with
    // managed callbacks; array element semantics must not cross the barrier.
    ()

// ============================================================================
// Float-to-String Managed Trampoline (ECMA-262 Number::toString)
// ============================================================================

/// Format a float64 as a JS number string per ECMA-262 §7.1.12.1
let jsDoubleToString (d: float) : string =
    if Double.IsNaN(d) then "NaN"
    elif Double.IsPositiveInfinity(d) then "Infinity"
    elif Double.IsNegativeInfinity(d) then "-Infinity"
    elif d = 0.0 then "0"
    else
        let isNeg = d < 0.0
        let absVal = abs d
        // Get shortest round-trip representation from .NET (Grisu3/Ryu on .NET 5+)
        let repr = absVal.ToString("R", System.Globalization.CultureInfo.InvariantCulture)
        // Parse .NET representation to extract digits and decimal position
        let mutable digits = ""
        let mutable n = 0 // decimal position (ECMA-262 'n')
        let eIdx = repr.IndexOf('E')
        if eIdx >= 0 then
            let mantissa = repr.Substring(0, eIdx)
            let expPart = repr.Substring(eIdx + 1)
            let exp = Int32.Parse(expPart)
            let dotIdx = mantissa.IndexOf('.')
            if dotIdx >= 0 then
                digits <- mantissa.Replace(".", "")
                n <- dotIdx + exp
            else
                digits <- mantissa
                n <- mantissa.Length + exp
        else
            let dotIdx = repr.IndexOf('.')
            if dotIdx >= 0 then
                digits <- repr.Replace(".", "")
                n <- dotIdx
            else
                digits <- repr
                n <- repr.Length
        // Strip leading zeros (adjusting n)
        let mutable startIdx = 0
        while startIdx < digits.Length - 1 && digits.[startIdx] = '0' do
            startIdx <- startIdx + 1
        if startIdx > 0 then
            digits <- digits.Substring(startIdx)
            n <- n - startIdx
        // Strip trailing zeros
        let mutable endIdx = digits.Length
        while endIdx > 1 && digits.[endIdx - 1] = '0' do
            endIdx <- endIdx - 1
        if endIdx < digits.Length then
            digits <- digits.Substring(0, endIdx)
        let k = digits.Length
        // Apply ECMA-262 formatting rules
        let result =
            if k <= n && n <= 21 then
                // Integer with trailing zeros
                digits + String('0', n - k)
            elif 0 < n && n < k then
                // Decimal point within digits
                digits.Substring(0, n) + "." + digits.Substring(n)
            elif 0 < n && n <= 21 then
                // n = k, just the digits (integer, no trailing zeros needed beyond k<=n case)
                digits
            elif -6 < n && n <= 0 then
                // 0.000...digits
                "0." + String('0', -n) + digits
            elif k = 1 then
                // Single digit with exponent
                digits + "e" + (if n - 1 >= 0 then "+" else "") + string (n - 1)
            else
                // Multiple digits with exponent
                string digits.[0] + "." + digits.Substring(1) + "e" + (if n - 1 >= 0 then "+" else "") + string (n - 1)
        if isNeg then "-" + result else result

/// Managed callback for float-to-string. Receives absolute pointer to a HeapNumber,
/// returns absolute pointer to a JIT heap string allocated in the young-gen heap.
/// The trampoline saves R12 (alloc ptr) to context before calling this, and reloads after.
let private numToStrCallback (absFloatPtr: int64) : int64 =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.numToStrCallback"
    try
        // Read float64 bits from offset 4 (after packed header)
        let bits = Marshal.ReadInt64(nativeint absFloatPtr + 4n)
        let d = BitConverter.Int64BitsToDouble(bits)
        let s = jsDoubleToString d
        // Allocate in young-gen heap via context's AllocPtr (synced from R12 by trampoline)
        let allocPtr = Js.Runtime.Context.readCtx (int ContextOffsets.AllocPtr)
        let numCodeUnits = s.Length
        let headerSize = 4  // uniform header
        let dataSize = numCodeUnits * 2  // UTF-16
        let totalSize = headerSize + dataSize
        let aligned = (totalSize + 7) &&& ~~~7
        // Write string header: [tag:8=1][magic:8=0x42][length:16=numCodeUnits]
        let header = 1 ||| 0x4200 ||| (numCodeUnits <<< 16)
        Marshal.WriteInt32(allocPtr, header)
        // Write UTF-16 code units at offset 4
        for i = 0 to numCodeUnits - 1 do
            Marshal.WriteInt16(allocPtr + nativeint (4 + i * 2), int16 s.[i])
        // Bump alloc ptr in context (trampoline will reload R12 from this)
        let newAllocPtr = allocPtr + nativeint aligned
        Js.Runtime.Context.writeCtx (int ContextOffsets.AllocPtr) newAllocPtr
        int64 allocPtr
    with ex ->
        eprintfn "[numToStr] ERROR: %s\n%s" ex.Message ex.StackTrace
        // Fallback: return "NaN" allocated in permanent space
        int64 (Js.Runtime.Heap.get().AllocPermanentString("NaN"))

/// Keep delegate alive to prevent GC collection
let mutable private numToStrDelegate: DomUnaryDelegate = null

/// Address of the native trampoline for float-to-string
let mutable numToStrTrampolineAddr: int64 = 0L

/// Create native trampoline for float-to-string.
/// Adapts from JIT calling convention (arg on stack) to managed (arg in rdi).
let initNumToStrTrampoline (jit: JitCompiler) =
    if Js.Runtime.ManagedBoundary.strictBoundaryEnabled() then
        // Modern paths use the JIT-compiled num_to_str builtin. Do not publish
        // a managed raw-JS-value compatibility surface in strict mode.
        numToStrTrampolineAddr <- 0L
    else
        Js.Runtime.ManagedBoundary.registerManagedCallbackSurface
            "num_to_string"
            Js.Runtime.ManagedBoundary.LegacyRawJsValueCompatibility
            1
        |> ignore
        numToStrDelegate <- DomUnaryDelegate(numToStrCallback)
        let callbackPtr = Marshal.GetFunctionPointerForDelegate(numToStrDelegate)
        let buf = CodeBuffer()
        // Entry: [rsp+0] = return address, [rsp+8] = arg1 (absFloatPtr)
        buf.Emit(X64.push Reg.RBX)
        buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
        // Read arg from stack: [rbx+16] = arg1 (skip saved rbx + return addr)
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBX 16y)
        // Save alloc ptr (R12) to context so managed code can read/update it
        let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
        buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
        // Align stack for managed call
        buf.Emit(andImm32 Reg.RSP -16)
        // Call managed delegate
        buf.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
        buf.Emit(X64.callReg Reg.RAX)
        // Reload alloc ptr from context (managed code may have bumped it)
        buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
        // Restore stack and return
        buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
        buf.Emit(X64.pop Reg.RBX)
        buf.Emit(X64.ret ())
        let addr = jit.WriteCode(buf.ToArray())
        numToStrTrampolineAddr <- int64 addr

// ============================================================================
// JsCall-Convention Trampolines (for BridgeClass methods called as closures)
// ============================================================================

/// Helper module for reading JsCall-convention args from a stack frame pointer.
/// Frame layout after `push rbx; mov rbx, rsp`:
///   [frame+0]  = saved RBX
///   [frame+8]  = return address
///   [frame+16] = thisArg
///   [frame+24] = argCount
///   [frame+32] = user arg 0
///   [frame+40] = user arg 1
///   [frame+48] = user arg 2
///   ...
module MethodFrame =
    let thisArg (frame: nativeint) : int64 =
        Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.MethodFrame.thisArg"
        Marshal.ReadInt64(frame + 16n)
        |> int32
        |> int64
        |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
    let argCount (frame: nativeint) : int64 =
        Marshal.ReadInt64(frame + 24n)
    let closure (frame: nativeint) : int64 =
        Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.MethodFrame.closure"
        Marshal.ReadInt64(frame + 32n)
        |> int32
        |> int64
        |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
    let arg (frame: nativeint) (i: int) : int64 =
        Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.MethodFrame.arg"
        Marshal.ReadInt64(frame + nativeint (32 + i * 8))
        |> int32
        |> int64
        |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue

/// Convert a JIT compressed value (int64) to float64.
/// Handles SMI, HeapNumber, true, false, null, undefined.
let domValueToFloat64 (raw: int64) : float =
    Js.Value.Tagged.toNumber (int32 raw)

/// Convert an F# float to a JIT value (SMI for integers, HeapNumber otherwise).
let domFloat (d: float) : int64 =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.domFloat"
    if not (System.Double.IsNaN d) && not (System.Double.IsInfinity d) &&
       d = System.Math.Floor(d) && d >= -268435456.0 && d <= 268435455.0 then
        domInt (int d)
    else
        // Sync heap from JIT context before allocating (JIT may have bumped R12 past heap.nextFree)
        let heap = Js.Runtime.Heap.get()
        let jitAllocPtr = Marshal.ReadInt64(Js.Runtime.Context.contextPtr)
        if jitAllocPtr > 0L then
            heap.SyncWithJitAllocPtr(nativeint jitAllocPtr)
        let ptr = heap.AllocRaw(12)
        let header = 0 ||| (0x42 <<< 8) ||| (2 <<< 16)
        Marshal.WriteInt32(ptr, header)
        Marshal.WriteInt64(ptr + 4n, System.BitConverter.DoubleToInt64Bits d)
        // Sync context from heap so JIT's R12 picks up the new position
        Marshal.WriteInt64(Js.Runtime.Context.contextPtr, int64 (heap.FreePtr()))
        int64 (int32 (int64 ptr - int64 Js.Value.Tagged.heapBase))

/// Register a JsCall-convention trampoline for BridgeClass methods.
/// The handler receives a frame pointer (nativeint) and reads this/args via MethodFrame.
/// Does NOT register in BuiltinRegistry — only writes JIT code and returns the code address.
let registerJsCallTrampoline (jit: JitCompiler) (name: string) (handler: nativeint -> int64) : int64 =
    Js.Runtime.ManagedBoundary.registerManagedCallbackSurface
        name
        Js.Runtime.ManagedBoundary.LegacyRawJsValueCompatibility
        -1
    |> ignore
    let del = MethodDelegate(fun frame ->
        let traceManagedJsCall = System.Environment.GetEnvironmentVariable("JS_CALL_TRAMPOLINE_TRACE") = "1"
        let fatalManagedJsCall = System.Environment.GetEnvironmentVariable("JS_CALL_TRAMPOLINE_FATAL") = "1"
        if traceManagedJsCall || fatalManagedJsCall then
            eprintfn "[js-call-trampoline] enter %s argc=%d" name (MethodFrame.argCount frame)
        if fatalManagedJsCall then
            failwithf "Managed JS-call trampoline reached: %s" name
        handler frame)
    methodDelegates <- del :: methodDelegates
    let callbackPtr = Marshal.GetFunctionPointerForDelegate(del)
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    buf.Emit(X64.movRegReg Reg.RDI Reg.RBX)                  // rdi = frame pointer
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(andImm32 Reg.RSP -16)                            // align stack
    buf.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
    buf.Emit(X64.callReg Reg.RAX)
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)   // pick up post-callback alloc ptr
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    let addr = jit.WriteCode(buf.ToArray())
    let funcAddr = int64 addr
    eprintfn "  registered JsCall trampoline %s @ 0x%X" name funcAddr
    funcAddr

/// Register DOM bridge builtins as JIT builtins.
let initDomBridge (jit: JitCompiler) =
    if domBridgeInitialized then ()
    else
        domBridgeInitialized <- true
        registerDomBuiltin3 jit "bridge_setAttrById" (DomTernaryDelegate(domSetAttrByIdCallback))
        registerDomBuiltin1 jit "bridge_getElementById" (DomUnaryDelegate(domGetElementByIdCallback))
        registerDomBuiltin0 jit "bridge_getBody" (DomNullaryDelegate(domGetBodyCallback))
        registerDomBuiltin1 jit "bridge_createElement" (DomUnaryDelegate(domCreateElementCallback))
        registerDomBuiltin1 jit "bridge_createTextNode" (DomUnaryDelegate(domCreateTextNodeCallback))
        registerDomBuiltin1 jit "bridge_createComment" (DomUnaryDelegate(domCreateCommentCallback))
        registerDomBuiltin0 jit "bridge_createDocumentFragment" (DomNullaryDelegate(domCreateDocumentFragmentCallback))
        registerDomBuiltin2 jit "bridge_createShadowRoot" (DomBinaryDelegate(domCreateShadowRootCallback))
        registerDomBuiltin2 jit "bridge_appendChild" (DomBinaryDelegate(domAppendChildCallback))
        registerDomBuiltin2 jit "bridge_removeChild" (DomBinaryDelegate(domRemoveChildCallback))
        registerDomBuiltin3 jit "bridge_insertBefore" (DomTernaryDelegate(domInsertBeforeCallback))
        registerDomBuiltin3 jit "bridge_replaceChild" (DomTernaryDelegate(domReplaceChildCallback))
        registerDomBuiltin2 jit "bridge_contains" (DomBinaryDelegate(domContainsCallback))
        registerDomBuiltin1 jit "bridge_nextSibling" (DomUnaryDelegate(domGetNextSiblingCallback))
        registerDomBuiltin1 jit "bridge_previousSibling" (DomUnaryDelegate(domGetPreviousSiblingCallback))
        registerDomBuiltin1 jit "bridge_parentNode" (DomUnaryDelegate(domGetParentNodeCallback))
        registerDomBuiltin1 jit "bridge_firstChild" (DomUnaryDelegate(domGetFirstChildCallback))
        registerDomBuiltin1 jit "bridge_lastChild" (DomUnaryDelegate(domGetLastChildCallback))
        registerDomBuiltin1 jit "bridge_isElement" (DomUnaryDelegate(domIsElementCallback))
        registerDomBuiltin1 jit "bridge_getNodeType" (DomUnaryDelegate(domGetNodeTypeCallback))
        registerDomBuiltin1 jit "bridge_getTagName" (DomUnaryDelegate(domGetTagNameCallback))
        registerDomBuiltin3 jit "bridge_setAttribute" (DomTernaryDelegate(domSetAttributeCallback))
        registerDomBuiltin2 jit "bridge_getAttribute" (DomBinaryDelegate(domGetAttributeCallback))
        registerDomBuiltin2 jit "bridge_hasAttribute" (DomBinaryDelegate(domHasAttributeCallback))
        registerDomBuiltin2 jit "bridge_removeAttribute" (DomBinaryDelegate(domRemoveAttributeCallback))
        registerDomBuiltin2 jit "bridge_addClass" (DomBinaryDelegate(domAddClassCallback))
        registerDomBuiltin2 jit "bridge_hasClass" (DomBinaryDelegate(domHasClassCallback))
        registerDomBuiltin2 jit "bridge_removeClass" (DomBinaryDelegate(domRemoveClassCallback))
        registerDomBuiltin2 jit "bridge_toggleClass" (DomBinaryDelegate(domToggleClassCallback))
        registerDomBuiltin2 jit "bridge_setClassName" (DomBinaryDelegate(domSetClassNameCallback))
        registerDomBuiltin1 jit "bridge_getClassName" (DomUnaryDelegate(domGetClassNameCallback))
        registerDomBuiltin1 jit "bridge_getTextContent" (DomUnaryDelegate(domGetTextContentCallback))
        registerDomBuiltin3 jit "bridge_setStyle" (DomTernaryDelegate(domSetStyleCallback))
        registerDomBuiltin2 jit "bridge_setTextContent" (DomBinaryDelegate(domSetTextContentCallback))
        registerDomBuiltin2 jit "bridge_setInnerHTML" (DomBinaryDelegate(domSetInnerHtmlCallback))
        registerDomBuiltin1 jit "bridge_querySelector" (DomUnaryDelegate(domQuerySelectorCallback))
        registerDomBuiltin2 jit "bridge_matches" (DomBinaryDelegate(domMatchesCallback))
        registerDomBuiltin3 jit "bridge_querySelectorAllNth" (DomTernaryDelegate(domQuerySelectorAllNthCallback))
        registerDomBuiltin3 jit "bridge_insertAdjacentHTML" (DomTernaryDelegate(domInsertAdjacentHtmlCallback))
        registerDomBuiltin1 jit "bridge_getAttributeNames" (DomUnaryDelegate(domGetAttributeNamesCallback))
        // Ordinary JS semantics stay native; managed fallback registrations are intentionally absent.
let private dynCompileCacheEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_DYN_COMPILE_CACHE") with
    | "0" -> false
    | _ -> true

let private getOrCompileDynamic (jit: JitCompiler) (compile: JitCompiler -> string -> CompiledFuncWithHeap) (source: string) =
    if dynCompileCacheEnabled() then
        match dynCompileCache.TryGetValue(source) with
        | true, cached ->
            eprintfn "[dyn_compile] cache hit srcLen=%d" source.Length
            cached
        | false, _ ->
            let compiled = compile jit source
            dynCompileCache.[source] <- compiled
            eprintfn "[dyn_compile] cache miss srcLen=%d" source.Length
            compiled
    else
        compile jit source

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
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let cpsProg = compileModuleToCps prog
        let t1 = sw.ElapsedMilliseconds
        let linearProg = Linearity.linearizeProgram cpsProg
        let t2 = sw.ElapsedMilliseconds
        let lowProg = LowerToLowIR.lowerProgram linearProg true false
        let t3 = sw.ElapsedMilliseconds
        let (code, labelOffsets) = compileProgramToBytesWithLabels backend (getBuiltinRegistry()) lowProg true
        let t4 = sw.ElapsedMilliseconds
        compileCount <- compileCount + 1
        timeCps <- timeCps + t1; timeLinearity <- timeLinearity + (t2-t1)
        timeLower <- timeLower + (t3-t2); timeCodegen <- timeCodegen + (t4-t3)
        timeTotal <- timeTotal + t4
        lastMainModuleCodeSize <- code.Length
        let codeBase = jit.WriteCode(code)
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

/// Compile JS source to executable function (legacy, no heap support)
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

let private baselineUseJsIr () =
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_USE_JSIR") with
    | "1" -> true
    | _ -> false

let private compileProgramViaJsIrIfEnabled (_allowGlobalConstFold: bool) (source: string) (ast: Js.Lang.Ast.Program) =
    if baselineUseJsIr () && useBaselineJIT then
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
let private baselineV3AwaitOsrScaffoldEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_AWAIT_OSR_SCAFFOLD") <> "0"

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

let private desugarThrowingConstructorsForBaselineV3 (program: Js.Lang.Ast.Program) =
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

let private desugarSimpleGeneratorsForBaselineV3 (program: Js.Lang.Ast.Program) =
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
                let yieldName = freshLocal "blv3GenYield" 0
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
                    let stateName = freshLocal "blv3GenState" 0
                    let yieldName = freshLocal "blv3GenYield" 0
                    let returnName = freshLocal "blv3GenReturnValue" 0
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
                let stateName = freshLocal "blv3GenState" 0
                let inputName = freshLocal "blv3GenInput" 0
                let returnName = freshLocal "blv3GenReturnValue" 0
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
                let stateName = freshLocal "blv3GenState" 0
                let returnName = freshLocal "blv3GenReturnValue" 0
                let throwName = freshLocal "blv3GenThrowValue" 0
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
                    let stateName = freshLocal "blv3GenState" 0
                    let throwName = freshLocal "blv3GenThrowValue" 0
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
                    let inputName = freshLocal "blv3GenInput" 0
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

let private preserveFinalTryCompletionForBaselineV3 (program: Js.Lang.Ast.Program) =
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
        let candidate = sprintf "blv3TryResult_%d" attempt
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
    syncShapeTable compileShapes
    let addr = compileProgramToMachineCode backend jit prog
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

/// Compile JS source with functions to executable
/// Escaping functions are deferred (lazy stubs installed) when above threshold; otherwise compiled eagerly.
let private compileWithFunctionsCoreLegacy (allowGlobalConstFold: bool) (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    activeLazyJit <- Some jit
    let swTotal = System.Diagnostics.Stopwatch.StartNew()
    let logLegacyStage (stage: string) =
        eprintfn "[legacy-compile] %s at %dms (len=%d)" stage swTotal.ElapsedMilliseconds source.Length
    let compileShapes = createCompileShapeRegistry ()
    let backend = X64Backend() :> IBackend
    logLegacyStage "before-parse"
    let ast = parse source
    logLegacyStage "after-parse"
    let directOptimizing = (not useBaselineJIT) && directOptimizingEntryEnabled ()
    let preferBuiltinNamedGet = directOptimizing
    logLegacyStage "before-jsir-probe"
    let jsIrProgOpt = compileProgramViaJsIrIfEnabled allowGlobalConstFold source ast
    logLegacyStage (sprintf "after-jsir-probe jsir=%b" jsIrProgOpt.IsSome)
    if jsIrProgOpt.IsSome then
        let preview =
            if source.Length <= 220 then source
            else source.Substring(0, 220) + "..."
        eprintfn "[jsir] source=%s" (preview.Replace("\n", "\\n").Replace("\r", "\\r"))
    let prog = lazy (
        match jsIrProgOpt with
        | Some jsIr ->
            jsIr |> Js.Compile.JsIRToHL.compileProgram
        | None ->
            Js.Compile.JsToHL.compileProgramToIRWithRegistryWithOptions
                allowGlobalConstFold
                preferBuiltinNamedGet
                compileShapes
                ast)
    syncShapeTable compileShapes

    funcNameToFtIdx.Clear()
    ftIdxToName.Clear()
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
    preferHlSubsetDeferredLazy <- false
    savedDeferredLinearityFtIndices.Clear()
    savedDeferredCfgFtIndices.Clear()
    savedDeferredBaselineFunctionsByName.Clear()
    savedDeferredBaselineFunctionsByFtIdx.Clear()
    osrContinuationCache.Clear()
    deferredFunctionNames.Clear()
    lazyStubAddrByFtIdx.Clear()
    lazyCallCount <- 0
    if lazyCompileCounterAddr <> 0n then
        Marshal.WriteInt64(lazyCompileCounterAddr, 0L)

    logLegacyStage "before-ft-indices"
    let ftIndices = Js.Compile.JsToHL.getLastFuncTableIndices()
    logLegacyStage (sprintf "after-ft-indices count=%d" ftIndices.Count)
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
        ftIdxToName.[idx] <- name

    lazyCompilations <- lazyCompilations + 1

    logLegacyStage "before-prog-force-main"
    let forcedProg = prog.Force()
    logLegacyStage "after-prog-force-main"

    // Identify top-level IR function bindings and the subset with FuncTable entries (escaping).
    let allBindings =
        match forcedProg.Main with
        | HL.LetRec(bindings, _) -> bindings
        | _ -> []
    let allBindingNames = allBindings |> List.map (fun (name, _, _, _) -> Id.toLabel name) |> Set.ofList
    let totalIrFunctions = allBindings.Length
    let largeSource = source.Length >= 500_000
    let directOptimizing = (not useBaselineJIT) && directOptimizingEntryEnabled ()
    let useBaselineForThisSource =
        if baselineV3Enabled() then
            useBaselineJIT
        elif not (baselineLegacyAvailable ()) then
            // Old BaselineJIT is a stub; fall through to optimizing path
            false
        else
            (not directOptimizing) || largeSource
    let lazyThreshold = if largeSource then 0 else getLazyThreshold ()
    let lowSnapshotRequested = useLowSnapshotLazy ()
    let strictInitReachable = useStrictInitReachable ()
    let preseedAll = ftIndexList
    preferHlSubsetDeferredLazy <- useBaselineForThisSource && largeSource && totalIrFunctions > 0
    let lowSnapshotLazy =
        if totalIrFunctions = 0 then largeSource || lazyThreshold = 0 || ftIndexList.Length > 256
        elif lowSnapshotRequested then true
        else totalIrFunctions > 256
    if not lowSnapshotRequested && lowSnapshotLazy then
        eprintfn "[lazy] forcing lowSnapshot for large module (bindings=%d ft=%d)" totalIrFunctions ftIndexList.Length
    if largeSource && directOptimizing then
        eprintfn "[lazy] forcing baseline mode for large source (%d chars)" source.Length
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
    logLegacyStage (sprintf "after-binding-metadata bindings=%d" totalIrFunctions)
    let hlMainReachable = collectHLReachableFromMain forcedProg.Main bindingDeps allBindingNames
    logLegacyStage (sprintf "after-hl-main-reachable count=%d" hlMainReachable.Count)
    let baselineNeedsSmallReachability = useBaselineForThisSource && lowSnapshotLazy && not largeSource
    let deferredLowSnapshotOpt, deferredLinearityFtOpt, deferredCfgSnapshotOpt, deferredCfgFtOpt, directCallReachable =
        if preferHlSubsetDeferredLazy then
            (None, None, None, None, hlMainReachable)
        elif lowSnapshotLazy then
            let swSnapshot = System.Diagnostics.Stopwatch.StartNew()
            if totalIrFunctions = 0 && not largeSource then
                eprintfn "[lazy] building cfg snapshot..."
                let (deferredCfgSnapshot, deferredCfgFt) = buildDeferredCfgSnapshot forcedProg preseedAll
                eprintfn "[lazy] cfg snapshot built in %dms (functions=%d)"
                    swSnapshot.ElapsedMilliseconds deferredCfgSnapshot.Functions.Length
                (None, None, Some deferredCfgSnapshot, Some deferredCfgFt, collectActuallyCalledCfgFromMain deferredCfgSnapshot)
            elif not useBaselineForThisSource || baselineNeedsSmallReachability then
                eprintfn "[lazy] building low snapshot..."
                let (deferredLowSnapshot, deferredLinearityFt) = buildDeferredLowSnapshot jit forcedProg preseedAll
                eprintfn "[lazy] low snapshot built in %dms (functions=%d)" swSnapshot.ElapsedMilliseconds deferredLowSnapshot.Functions.Length
                (Some deferredLowSnapshot, Some deferredLinearityFt, None, None, collectDirectCallReachableFromMain deferredLowSnapshot)
            else
                (None, None, None, None, hlMainReachable)
        else
            (None, None, None, None, hlMainReachable)
    logLegacyStage (sprintf "after-deferred-snapshot direct=%d" directCallReachable.Count)
    let initReachable =
        if strictInitReachable then Set.union directCallReachable hlMainReachable
        else directCallReachable
    let normalizeReachabilityName (name: string) =
        let idx = name.LastIndexOf('$')
        if idx > 0 && idx + 1 < name.Length then
            let suffix = name.Substring(idx + 1)
            if suffix |> Seq.forall System.Char.IsDigit then name.Substring(0, idx) else name
        else
            name
    let initReachableNormalized = initReachable |> Set.map normalizeReachabilityName
    let isInitReachableName (name: string) =
        Set.contains name initReachable ||
        Set.contains (normalizeReachabilityName name) initReachableNormalized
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
    let forceAllBaselineStartupDiscoveredEager = baselineNeedsSmallReachability && deferrableCount = 0
    let baselineStartupPendingPrefix =
        if useBaselineForThisSource && largeSource && totalIrFunctions = 0 then
            getBaselineStartupPendingPrefix ()
        else
            0
    let baselineStartupDiscoveredPrefix =
        if useBaselineForThisSource && largeSource && totalIrFunctions = 0 then
            getBaselineStartupDiscoveredPrefix ()
        else
            0

    lazyTotalIRFunctions <- totalIrFunctions
    lazyEagerCount <- eagerCount
    lazyDeferrableCount <- deferrableCount
    eprintfn "[lazy] threshold=%d total=%d eager=%d deferrable=%d lowReachable=%d hlReachable=%d initReachable=%d strictInit=%b (funcTable=%d)"
        lazyThreshold totalIrFunctions eagerCount deferrableCount directCallReachable.Count hlMainReachable.Count initReachable.Count strictInitReachable ftIndices.Count

    if useBaselineForThisSource && lowSnapshotLazy then
        registerArrayAccessBuiltins jit
        let (codeBase, pending) =
            match jsIrProgOpt with
            | Some jsIr ->
                let sw = System.Diagnostics.Stopwatch.StartNew()
                initTierUp jit
                let builtins = getBuiltinRegistry()
                let (code, labelOffsets, pending) = Js.Compile.BaselineJIT.compileProgramMainOnlyFromJsIR builtins jsIr
                let codeBase = jit.WriteCode(code)
                registerCodeBlock (int64 codeBase) code.Length labelOffsets
                eprintfn "[compile-baseline-main-only-jsir] total=%dms code=%d bytes pending=%d" sw.ElapsedMilliseconds code.Length pending.Length
                (codeBase, pending)
            | None ->
                compileBaselineMainOnlyToMachineCode jit forcedProg
        lazyEagerBytes <- 0
        lazyDeferredBytes <- 0
        lazyDeferredModules <- 0
        let startupCompiled = System.Collections.Generic.HashSet<int>()
        let eagerPending, deferredPending =
            if baselineNeedsSmallReachability then
                pending |> List.partition (fun (name, _, _, _, _, _) -> isInitReachableName name)
            elif baselineStartupPendingPrefix > 0 then
                let eager = pending |> List.truncate baselineStartupPendingPrefix
                let eagerSet = eager |> List.map (fun (_, ftIdx, _, _, _, _) -> ftIdx) |> Set.ofList
                let deferred = pending |> List.filter (fun (_, ftIdx, _, _, _, _) -> not (Set.contains ftIdx eagerSet))
                eprintfn "[lazy] eagerly compiling %d startup pending baseline functions" eager.Length
                (eager, deferred)
            else
                ([], pending)
        let mutable eagerQueue = eagerPending
        let mutable allDeferred = deferredPending
        while not eagerQueue.IsEmpty do
            let (eagerCodeBase, eagerLabelOffsets, eagerCodeSize, newlyDiscovered) = compileBaselineDeferredFunctions jit eagerQueue
            lazyEagerBytes <- lazyEagerBytes + eagerCodeSize
            for (name, ftIdx, _, _, _, _) in eagerQueue do
                let uniqueLabel = sprintf "%s@ft%d" name ftIdx
                startupCompiled.Add(ftIdx) |> ignore
                match Map.tryFind uniqueLabel eagerLabelOffsets with
                | Some byteOffset ->
                    let absAddr = int64 eagerCodeBase + int64 byteOffset
                    patchFuncTable ftIdx absAddr
                    compiledFtIndices.Add(ftIdx) |> ignore
                    compiledFunctions.Add(name) |> ignore
                | None -> ()
            let eagerMore, deferredMore =
                let deduped =
                    newlyDiscovered
                    |> List.distinctBy (fun (_, ftIdx, _, _, _, _) -> ftIdx)
                    |> List.filter (fun (_, ftIdx, _, _, _, _) -> not (startupCompiled.Contains(ftIdx)))
                if baselineStartupDiscoveredPrefix > 0 then
                    let eager = deduped |> List.truncate baselineStartupDiscoveredPrefix
                    let eagerSet = eager |> List.map (fun (_, ftIdx, _, _, _, _) -> ftIdx) |> Set.ofList
                    let deferred = deduped |> List.filter (fun (_, ftIdx, _, _, _, _) -> not (Set.contains ftIdx eagerSet))
                    (eager, deferred)
                else
                    deduped
                    |> List.partition (fun (name, ftIdx, _, _, _, _) ->
                        (forceAllBaselineStartupDiscoveredEager || isInitReachableName name) &&
                        not (startupCompiled.Contains(ftIdx)))
            allDeferred <- allDeferred @ deferredMore
            eagerQueue <- eagerMore
        lazyTotalIRFunctions <- pending.Length
        lazyEagerCount <- startupCompiled.Count
        let allDeferred =
            allDeferred
            |> List.distinctBy (fun (_, ftIdx, _, _, _, _) -> ftIdx)
            |> List.filter (fun (_, ftIdx, _, _, _, _) -> not (startupCompiled.Contains(ftIdx)))
        lazyDeferrableCount <- allDeferred.Length
        installDeferredBaselineFunctionsImpl jit allDeferred
        lazyJit <- Some jit
        Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(codeBase)
    elif deferrableCount < lazyThreshold then
        if useBaselineForThisSource then
            let addr =
                match jsIrProgOpt with
                | Some jsIr ->
                    let sw = System.Diagnostics.Stopwatch.StartNew()
                    initTierUp jit
                    let builtins = getBuiltinRegistry()
                    let (code, labelOffsets) = Js.Compile.BaselineJIT.compileProgramFromJsIR builtins jsIr
                    let addr = jit.WriteCode(code)
                    registerCodeBlock (int64 addr) code.Length labelOffsets
                    eprintfn "[compile-baseline-jsir] total=%dms code=%d bytes" sw.ElapsedMilliseconds code.Length
                    addr
                | None ->
                    compileBaselineToMachineCode jit (prog.Force())
            if System.Environment.GetEnvironmentVariable("JS_TRACE_RUNTIME_SOURCE_FUNCS") = "1" then
                let preview =
                    if source.Length <= 180 then source
                    else source.Substring(0, 180) + "..."
                eprintfn "[runtime-funcs] source=%s" (preview.Replace("\n", "\\n").Replace("\r", "\\r"))
                for (name, ftIdx, _, _, _, _) in Js.Compile.BaselineJIT.getPendingFunctionsSnapshot() |> List.sortBy (fun (_, idx, _, _, _, _) -> idx) do
                    eprintfn "[runtime-funcs]   ftIdx=%d name=%s" ftIdx name
            lazyEagerBytes <- 0
            lazyDeferredBytes <- 0
            lazyDeferredModules <- 0
            Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)
        else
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
    preferHlSubsetDeferredLazy <- false
    savedDeferredLinearityFtIndices.Clear()
    savedDeferredCfgFtIndices.Clear()
    savedDeferredBaselineFunctionsByName.Clear()
    savedDeferredBaselineFunctionsByFtIdx.Clear()
    deferredFunctionNames.Clear()
    lazyStubAddrByFtIdx.Clear()
    lazyCallCount <- 0
    if lazyCompileCounterAddr <> 0n then
        Marshal.WriteInt64(lazyCompileCounterAddr, 0L)

let resetLazyCompilationForTesting () =
    resetCompileWithFunctionsState ()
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

let private compileBaselineJsIrDirect
    (jit: JitCompiler)
    (compileShapes: Js.Object.Shape.ShapeRegistry)
    (largeSource: bool)
    (jsIr: Js.Compile.JsIR.Program)
    : CompiledFuncWithHeap =
    if not (baselineLegacyAvailable ()) then
        failwith "compileBaselineJsIrDirect requires JS_BASELINE_LEGACY=1; old BaselineJIT is archived"
    eprintfn "[jsir-wrapper] branch=%s baseline=%b large=%b"
        (if largeSource then "large-direct" else "direct")
        useBaselineJIT
        largeSource
    syncShapeTable compileShapes
    resetCompileWithFunctionsState ()
    if largeSource then
        registerArrayAccessBuiltins jit
    lazyCompilations <- lazyCompilations + 1
    initTierUp jit
    lazyJit <- Some jit
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let builtins = getBuiltinRegistry()
    let (addr, pendingFns) =
        if largeSource then
            let (code, labelOffsets, pending) = Js.Compile.BaselineJIT.compileProgramMainOnlyFromJsIR builtins jsIr
            let addr = jit.WriteCode(code)
            registerCodeBlock (int64 addr) code.Length labelOffsets
            installDeferredBaselineFunctionsImpl jit pending
            eprintfn "[compile-baseline-main-only-jsir-direct] total=%dms code=%d bytes pending=%d"
                sw.ElapsedMilliseconds code.Length pending.Length
            (addr, pending)
        else
            let (code, labelOffsets) = Js.Compile.BaselineJIT.compileProgramFromJsIR builtins jsIr
            let addr = jit.WriteCode(code)
            Js.Compile.BaselineJIT.patchFuncTable (int64 addr) labelOffsets
            registerCodeBlock (int64 addr) code.Length labelOffsets
            let pending = Js.Compile.BaselineJIT.getPendingFunctionsSnapshot()
            (addr, pending)
    let pendingFns = pendingFns |> List.sortBy (fun (_, idx, _, _, _, _) -> idx)
    if System.Environment.GetEnvironmentVariable("JS_TRACE_RUNTIME_SOURCE_FUNCS") = "1" then
        for (name, ftIdx, _, _, _, _) in pendingFns do
            eprintfn "[runtime-funcs]   ftIdx=%d name=%s" ftIdx name
    match System.Environment.GetEnvironmentVariable("JS_TRACE_RUNTIME_SOURCE_BODY_FTIDX"), System.Environment.GetEnvironmentVariable("JS_TRACE_RUNTIME_SOURCE_BODY_PREFIX") with
    | rawIdx, bodyPrefix when not (System.String.IsNullOrWhiteSpace rawIdx) && not (System.String.IsNullOrWhiteSpace bodyPrefix) ->
        match System.Int32.TryParse(rawIdx) with
        | true, targetFtIdx ->
            match pendingFns |> List.tryFind (fun (_, ftIdx, _, _, _, _) -> ftIdx = targetFtIdx) with
            | Some (name, ftIdx, _, _, body, _) ->
                let suffix =
                    match body with
                    | Js.Compile.BaselineJIT.PendingHL _ -> "hl"
                    | Js.Compile.BaselineJIT.PendingJsIR _ -> "jsir"
                let bodyPath = sprintf "%s-ft%d-%s.%s.txt" bodyPrefix ftIdx name suffix
                System.IO.File.WriteAllText(bodyPath, sprintf "%A" body)
                eprintfn "[runtime-funcs] wrote body %s" bodyPath
            | None -> ()
        | _ -> ()
    | _ -> ()
    lazyTotalIRFunctions <- 0
    lazyEagerCount <- 0
    lazyDeferrableCount <- 0
    lazyEagerBytes <- 0
    lazyDeferredBytes <- 0
    lazyDeferredModules <- 0
    if not largeSource then
        eprintfn "[compile-baseline-jsir-direct] total=%dms" sw.ElapsedMilliseconds
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

let private compileBaselineAstDirect
    (jit: JitCompiler)
    (compileShapes: Js.Object.Shape.ShapeRegistry)
    (entryKind: Js.Compile.BaselineJIT3.EntryKind)
    (program: Js.Lang.Ast.Program)
    : CompiledFuncWithHeap =
    eprintfn "[ast-v3-wrapper] entry=%A baseline=%b" entryKind useBaselineJIT
    syncShapeTable compileShapes
    resetCompileWithFunctionsState ()
    lazyCompilations <- lazyCompilations + 1
    initTierUp jit
    lazyJit <- Some jit
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let builtins = getBuiltinRegistry()
    let result =
        match entryKind with
        | Js.Compile.BaselineJIT3.Script ->
            withB3CompileTimer "baseline-v3.script" (fun () ->
                Js.Compile.BaselineJIT3.compileScriptAst jit builtins program)
        | Js.Compile.BaselineJIT3.FunctionBody ->
            withB3CompileTimer "baseline-v3.function-body" (fun () ->
                Js.Compile.BaselineJIT3.compileScriptAst jit builtins program)
        | Js.Compile.BaselineJIT3.Module ->
            withB3CompileTimer "baseline-v3.module" (fun () ->
                Js.Compile.BaselineJIT3.compileModuleAst jit builtins program)
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_DUMP_PATH") with
    | null
    | "" -> ()
    | dumpPath ->
        try
            System.IO.File.WriteAllBytes(dumpPath, result.Code)
        with _ ->
            ()
    let addr =
        match result.AddrPatches with
        | [] -> jit.WriteCode(result.Code)
        | patches -> jit.WriteCodeWithPatches(result.Code, patches)
    registerCodeBlock (int64 addr) result.Code.Length result.LabelOffsets
    eprintfn "[compile-baseline-v3] total=%dms code=%d bytes base=0x%X" sw.ElapsedMilliseconds result.Code.Length addr
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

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

type private BaselineV4TierUpAstFunction = {
    Name: string
    NameOpt: string option
    Parameters: string list
    Body: Js.Lang.Ast.Stmt list
    FunctionKind: Js.Compile.BaselineJIT3.TierUpFunctionKind
}

let private cleanBaselineV4TierUpParameter (name: string) =
    if name.StartsWith("...", StringComparison.Ordinal) then name.Substring(3) else name

let private collectBaselineV4TierUpFunctions (program: Js.Lang.Ast.Program) =
    let functions = System.Collections.Generic.Queue<BaselineV4TierUpAstFunction>()
    let enqueue nameOpt parameters body functionKind =
        let name =
            match nameOpt with
            | Some name when not (String.IsNullOrWhiteSpace name) -> name
            | _ -> ""
        functions.Enqueue {
            Name = name
            NameOpt = nameOpt
            Parameters = parameters |> List.map cleanBaselineV4TierUpParameter
            Body = body
            FunctionKind = functionKind
        }
    let rec visitExpr expr =
        match expr with
        | Js.Lang.Ast.EFunction(nameOpt, parameters, body) ->
            enqueue nameOpt parameters body Js.Compile.BaselineJIT3.OrdinaryFunction
            visitStmtList body
        | Js.Lang.Ast.EArrowFunction(parameters, body) ->
            enqueue None parameters body Js.Compile.BaselineJIT3.ArrowFunction
            visitStmtList body
        | Js.Lang.Ast.EAsyncFunction(nameOpt, parameters, body) ->
            enqueue nameOpt parameters body Js.Compile.BaselineJIT3.AsyncFunction
            visitStmtList body
        | Js.Lang.Ast.EGeneratorFunction(nameOpt, parameters, body) ->
            enqueue nameOpt parameters body Js.Compile.BaselineJIT3.GeneratorFunction
            visitStmtList body
        | Js.Lang.Ast.EBinary(_, a, b)
        | Js.Lang.Ast.ECompoundAssign(_, a, b)
        | Js.Lang.Ast.EAssign(a, b)
        | Js.Lang.Ast.EIndex(a, b) ->
            visitExpr a
            visitExpr b
        | Js.Lang.Ast.EUnary(_, inner)
        | Js.Lang.Ast.EProperty(inner, _)
        | Js.Lang.Ast.EAwait inner
        | Js.Lang.Ast.EYield inner
        | Js.Lang.Ast.EYieldStar inner
        | Js.Lang.Ast.ESpread inner ->
            visitExpr inner
        | Js.Lang.Ast.ECall(fn, args)
        | Js.Lang.Ast.ENew(fn, args) ->
            visitExpr fn
            args |> List.iter visitExpr
        | Js.Lang.Ast.EObject props ->
            props |> List.iter (fun (key, value) ->
                match key with
                | Js.Lang.Ast.PropExpr keyExpr -> visitExpr keyExpr
                | _ -> ()
                visitExpr value)
        | Js.Lang.Ast.EArray items
        | Js.Lang.Ast.EComma items ->
            items |> List.iter visitExpr
        | Js.Lang.Ast.ETernary(cond, thn, els) ->
            visitExpr cond
            visitExpr thn
            visitExpr els
        | Js.Lang.Ast.ETemplateLiteral(_, exprs) ->
            exprs |> List.iter visitExpr
        | Js.Lang.Ast.EBuiltinCall(_, args) ->
            args |> List.iter visitExpr
        | Js.Lang.Ast.ENumber _
        | Js.Lang.Ast.EString _
        | Js.Lang.Ast.EBool _
        | Js.Lang.Ast.ENull
        | Js.Lang.Ast.EUndefined
        | Js.Lang.Ast.EThis
        | Js.Lang.Ast.EVar _
        | Js.Lang.Ast.ERegex _
        | Js.Lang.Ast.EPrivateSymbol _ -> ()
    and visitStmt stmt =
        match stmt with
        | Js.Lang.Ast.SFunction(name, parameters, body) ->
            enqueue (Some name) parameters body Js.Compile.BaselineJIT3.OrdinaryFunction
            visitStmtList body
        | Js.Lang.Ast.SAsyncFunction(name, parameters, body) ->
            enqueue (Some name) parameters body Js.Compile.BaselineJIT3.AsyncFunction
            visitStmtList body
        | Js.Lang.Ast.SGeneratorFunction(name, parameters, body) ->
            enqueue (Some name) parameters body Js.Compile.BaselineJIT3.GeneratorFunction
            visitStmtList body
        | Js.Lang.Ast.SVar(_, init)
        | Js.Lang.Ast.SLet(_, init) -> init |> Option.iter visitExpr
        | Js.Lang.Ast.SConst(_, init)
        | Js.Lang.Ast.SExpr init
        | Js.Lang.Ast.SThrow init
        | Js.Lang.Ast.SExportDefault init -> visitExpr init
        | Js.Lang.Ast.SBlock body
        | Js.Lang.Ast.SSeq body -> visitStmtList body
        | Js.Lang.Ast.SWith(expr, body) ->
            visitExpr expr
            visitStmtList body
        | Js.Lang.Ast.SIf(cond, thn, els) ->
            visitExpr cond
            visitStmt thn
            els |> Option.iter visitStmt
        | Js.Lang.Ast.SWhile(cond, body)
        | Js.Lang.Ast.SDoWhile(body, cond) ->
            visitExpr cond
            visitStmt body
        | Js.Lang.Ast.SFor(init, cond, step, body) ->
            init |> Option.iter visitStmt
            cond |> Option.iter visitExpr
            step |> Option.iter visitExpr
            visitStmt body
        | Js.Lang.Ast.SForIn(_, obj, body)
        | Js.Lang.Ast.SForOf(_, obj, body) ->
            visitExpr obj
            visitStmt body
        | Js.Lang.Ast.SReturn value -> value |> Option.iter visitExpr
        | Js.Lang.Ast.SLabel(_, body) -> visitStmt body
        | Js.Lang.Ast.STry(body, _, catchBody, finallyBody) ->
            visitStmtList body
            visitStmtList catchBody
            finallyBody |> Option.iter visitStmtList
        | Js.Lang.Ast.SSwitch(expr, cases) ->
            visitExpr expr
            cases |> List.iter (fun c ->
                c.Test |> Option.iter visitExpr
                visitStmtList c.Body)
        | Js.Lang.Ast.SExport(Js.Lang.Ast.ExportDecl decl) -> visitStmt decl
        | Js.Lang.Ast.SBreak _
        | Js.Lang.Ast.SContinue _
        | Js.Lang.Ast.SEmpty
        | Js.Lang.Ast.SImport _
        | Js.Lang.Ast.SExport _
        | Js.Lang.Ast.SPrivateSymbolDecl _ -> ()
    and visitStmtList stmts =
        stmts |> List.iter visitStmt
    visitStmtList program
    functions

let private compileBaselineV4
    (jit: JitCompiler)
    (compileShapes: Js.Object.Shape.ShapeRegistry)
    (program: Js.Lang.Ast.Program)
    : CompiledFuncWithHeap =
    withB3CompileTimer "baseline-v4.script" (fun () ->
        let profileEnabled = baselineV4ProfileEnabled()
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let initTicks =
            measureCompileUnitTicks profileEnabled (fun () ->
                resetCompileWithFunctionsState ()
                lazyCompilations <- lazyCompilations + 1
                initTierUp jit
                lazyJit <- Some jit)
        let hasAwaitOrAsync, awaitScanTicks =
            measureCompileTicks profileEnabled (fun () -> programContainsAwaitOrAsync program)
        let osrSeedTicks =
            measureCompileUnitTicks profileEnabled (fun () ->
                if hasAwaitOrAsync then
                    Js.Compile.BaselineOsr.seedJsIrFrameSafepoints program
                else
                    Js.Compile.BaselineOsr.clearJsIrFrameSafepoints())
        let tierUpFunctions, tierCollectTicks =
            measureCompileTicks profileEnabled (fun () -> collectBaselineV4TierUpFunctions program)
        let jsir, jsirTicks =
            measureCompileTicks profileEnabled (fun () -> Js.Compile.JsAstToJsIR.compileProgram program)
        let jsirNodes, nodeCountTicks =
            measureCompileTicks profileEnabled (fun () -> Js.Compile.JsIR.Analysis.stmtListNodeCount jsir.Body)
        let lowerMs = sw.ElapsedMilliseconds
        let registerTierUpInfo funcIdx (fn: Js.Compile.JsIR.FuncDef) hasClosure =
            if tierUpFunctions.Count > 0 then
                let astFn = tierUpFunctions.Dequeue()
                let tierName =
                    match astFn.NameOpt, fn.Name with
                    | Some name, _ when not (String.IsNullOrWhiteSpace name) -> name
                    | _, Some name when not (String.IsNullOrWhiteSpace name) -> name
                    | _ -> sprintf "__blv4_ft_%d" funcIdx
                Js.Compile.BaselineJIT3.registerExternalTierUpFunctionInfo funcIdx {
                    Name = tierName
                    NameOpt = if astFn.NameOpt.IsSome then astFn.NameOpt else fn.Name
                    Parameters = astFn.Parameters
                    Body = astFn.Body
                    FunctionKind = astFn.FunctionKind
                    HasClosure = hasClosure
                }
        let result, b4CompileTicks =
            measureCompileTicks profileEnabled (fun () ->
                Js.Compile.BaselineV4.compileProgramWithTierUpRegistration jit (Some registerTierUpInfo) (Some compileShapes) jsir)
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
                registerCodeBlock (int64 addr) result.Code.Length Map.empty)
        let bytesPerNode = if jsirNodes = 0 then 0.0 else float result.Code.Length / float jsirNodes
        let totalMs = sw.ElapsedMilliseconds
        match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_DUMP_PATH") with
        | null | "" -> ()
        | dumpPath ->
            try System.IO.File.WriteAllBytes(dumpPath, result.Code) with _ -> ()
        eprintfn
            "[compile-baseline-v4] lower=%dms emit=%dms total=%dms code=%d nodes=%d bytesPerNode=%.2f words=%d unsupported=%d base=0x%X"
            lowerMs
            emitMs
            totalMs
            result.Code.Length
            jsirNodes
            bytesPerNode
            result.WordCount
            result.UnsupportedCount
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

let private compileBaselineAstDirectOrCps
    (allowGlobalConstFold: bool)
    (jit: JitCompiler)
    (compileShapes: Js.Object.Shape.ShapeRegistry)
    (entryKind: Js.Compile.BaselineJIT3.EntryKind)
    (program: Js.Lang.Ast.Program)
    : CompiledFuncWithHeap =
    try
        if programContainsCpsOnlyFeatures program then
            eprintfn "[baseline-v3] bailout=cps-only async/generator"
            compileAstViaHlPath allowGlobalConstFold true jit compileShapes program
        elif baselineV4JsIrEnabled () && entryKind = Js.Compile.BaselineJIT3.Script then
            compileBaselineV4 jit compileShapes program
        else
            compileBaselineAstDirect jit compileShapes entryKind program
    with
    | :? Js.Compile.BaselineJIT3.BaselineV3NotYetImplemented as ex ->
        eprintfn "[baseline-v3] bailout=%s" ex.Message
        compileAstViaHlPath allowGlobalConstFold true jit compileShapes program

let private compileWithFunctionsCore (allowGlobalConstFold: bool) (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    let compile () =
        activeLazyJit <- Some jit
        let compileShapes = createCompileShapeRegistry ()
        let ast = parse source
        if useBaselineJIT && baselineCompilerEnabled() then
            let baselineAst =
                ast
                |> desugarSimpleGeneratorsForBaselineV3
                |> desugarThrowingConstructorsForBaselineV3
                |> preserveFinalTryCompletionForBaselineV3
            compileBaselineAstDirectOrCps allowGlobalConstFold jit compileShapes Js.Compile.BaselineJIT3.Script baselineAst
        else
            let jsIrProgOpt = compileProgramViaJsIrIfEnabled allowGlobalConstFold source ast
            if jsIrProgOpt.IsSome then
                let preview =
                    if source.Length <= 220 then source
                    else source.Substring(0, 220) + "..."
                eprintfn "[jsir] source=%s" (preview.Replace("\n", "\\n").Replace("\r", "\\r"))
            let largeSource = source.Length >= 500_000
            match jsIrProgOpt with
            | Some jsIr when useBaselineJIT ->
                compileBaselineJsIrDirect jit compileShapes largeSource jsIr
            | _ ->
                eprintfn "[jsir-wrapper] branch=legacy baseline=%b large=%b jsir=%b" useBaselineJIT largeSource jsIrProgOpt.IsSome
                if useBaselineJIT then
                    let savedBaseline = useBaselineJIT
                    useBaselineJIT <- false
                    try
                        compileWithFunctionsCoreLegacy allowGlobalConstFold jit source
                    finally
                        useBaselineJIT <- savedBaseline
                else
                    compileWithFunctionsCoreLegacy allowGlobalConstFold jit source
    if useBaselineJIT && baselineCompilerEnabled() then
        withB3CompileTimer (sprintf "%s.source len=%d" (if baselineV4Enabled() then "baseline-v4" else "baseline-v3") source.Length) compile
    else
        compile ()

// Wire up the dynamic compilation function reference now that the core compiler is defined.
do dynCompileFunc <- Some (compileWithFunctionsCore true)

/// Read a .NET string from a tagged 32-bit JS string value
let private readJsString (v: int32) : string =
    let absPtr = Js.Value.Tagged.heapAbsolute v
    Js.Runtime.Heap.readString (nativeint absPtr)

/// Invoke a dynamically compiled function with proper context isolation.
/// Saves/clears ExceptionHandlerChain and EntryRBP so that if the inner
/// code throws, it takes the abort path instead of unwinding through the
/// managed callback frame to the outer JIT code's exception handlers.
let private invokeDynCompiled (func: CompiledFuncWithHeap) : int64 =
    let savedChain = readCtx64 (int ContextOffsets.ExceptionHandlerChain)
    let savedEntryRBP = readCtx64 (int ContextOffsets.EntryRBP)
    let savedGcRootSpillBase = readCtx64 (int ContextOffsets.GcRootSpillBase)
    let savedGcRootSpillCount = readCtx64 (int ContextOffsets.GcRootSpillCount)
    writeCtx64 (int ContextOffsets.ExceptionHandlerChain) 0L
    writeCtx64 (int ContextOffsets.EntryRBP) 0L
    writeCtx64 (int ContextOffsets.GcRootSpillBase) 0L
    writeCtx64 (int ContextOffsets.GcRootSpillCount) 0L
    writeCtx64 (int ContextOffsets.ExceptionValue) 0L
    let result = func.Invoke(contextPtr)
    Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
    writeCtx64 (int ContextOffsets.ExceptionHandlerChain) savedChain
    writeCtx64 (int ContextOffsets.EntryRBP) savedEntryRBP
    writeCtx64 (int ContextOffsets.GcRootSpillBase) savedGcRootSpillBase
    writeCtx64 (int ContextOffsets.GcRootSpillCount) savedGcRootSpillCount
    // If inner code threw (abort path sets ExceptionValue), clear it —
    // dyn_compile is a builtin call, it returns a value, not an exception
    let exnVal = readCtx64 (int ContextOffsets.ExceptionValue)
    if exnVal <> 0L then
        eprintfn "[dyn_compile] inner code threw (exnVal=0x%X), returning undefined" (uint64 exnVal)
        writeCtx64 (int ContextOffsets.ExceptionValue) 0L
        int64 Js.Value.Tagged.jsUndefined
    else
        result

/// Dynamic compilation callback — called from JIT stub
/// argsVal is a 32-bit tagged heap offset (the args array) zero-extended to int64.
/// Reads string elements, builds "(function(p1,...){body})", compiles+runs, returns closure.
let private dynCompileCallback (argsVal: int64) : int64 =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.dynCompileCallback"
    try
        let mutable v = int32 argsVal
        let tag = v &&& 7
        if tag <> 0 || v = 0 then
            int64 Js.Value.Tagged.jsUndefined
        else
        let mutable absPtr = nativeint (Js.Value.Tagged.heapAbsolute v)
        let mutable heapTag = Marshal.ReadByte(absPtr)
        // Follow GC forwarding pointers (heap tag 7) so dyn_compile sees the
        // current to-space args object after collections.
        while heapTag = 7uy do
            let fwd = Marshal.ReadInt32(absPtr + 4n)
            if fwd = 0 || (fwd &&& 7) <> 0 then
                raise (System.Exception("dyn_compile forwarding pointer was not a heap offset"))
            v <- fwd
            absPtr <- nativeint (Js.Value.Tagged.heapAbsolute v)
            heapTag <- Marshal.ReadByte(absPtr)
        if heapTag <> 4uy then // HeapTag.Array = 4
            if heapTag = 1uy then // Single string → body only
                let body = readJsString v
                let source = sprintf "(function() { %s })" body
                eprintfn "[dyn_compile] compile single-string bodyLen=%d srcLen=%d" body.Length source.Length
                eprintfn "[dyn_compile] body: %s" body
                match dynCompileJit, dynCompileFunc with
                | Some jit, Some compile ->
                    Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
                    let func = getOrCompileDynamic jit compile source
                    Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
                    ensureShapeCapacity (int (readCtx64 (int ContextOffsets.ShapeCount)) + 512)
                    let result = invokeDynCompiled func
                    result
                | _ -> int64 Js.Value.Tagged.jsUndefined
            else
                int64 Js.Value.Tagged.jsUndefined
        else
        // Array: header is 4 bytes [heapTag:16|length:16], elements at offset 8 (skip companion)
        let header = Marshal.ReadInt32(absPtr)
        let arrLen = (header >>> 16) &&& 0xFFFF
        let strings = Array.zeroCreate arrLen
        for i = 0 to arrLen - 1 do
            let elemVal = Marshal.ReadInt32(absPtr + nativeint (8 + i * 4))
            if elemVal &&& 7 = 0 && elemVal <> 0 then
                let elemAbs = nativeint (Js.Value.Tagged.heapAbsolute elemVal)
                let elemTag = Marshal.ReadByte(elemAbs)
                if elemTag = 1uy then strings.[i] <- readJsString elemVal
                else strings.[i] <- ""
            else
                strings.[i] <- ""
        let paramNames =
            if arrLen <= 1 then ""
            else strings.[0..arrLen-2] |> String.concat ", "
        let body = if arrLen > 0 then strings.[arrLen-1] else ""
        let source = sprintf "(function(%s) { %s })" paramNames body
        eprintfn "[dyn_compile] compile array argc=%d bodyLen=%d srcLen=%d" arrLen body.Length source.Length
        eprintfn "[dyn_compile-source] %s" (source.Replace('\n', ' ').Replace('\r', ' '))
        match dynCompileJit, dynCompileFunc with
        | Some jit, Some compile ->
            Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
            let func = getOrCompileDynamic jit compile source
            Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
            ensureShapeCapacity (int (readCtx64 (int ContextOffsets.ShapeCount)) + 512)
            let result = invokeDynCompiled func
            result
        | _ -> int64 Js.Value.Tagged.jsUndefined
    with ex ->
        eprintfn "[dyn_compile] EXCEPTION: %s" ex.Message
        int64 Js.Value.Tagged.jsUndefined

let compileDynamicFunctionFromArgsArray (argsArrayBits: int64) : int64 =
    dynCompileCallback argsArrayBits

/// Initialize dynamic compilation infrastructure
/// Creates the callback delegate, assembles a thin trampoline, registers builtin
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type BaselineV3OsrEnterDelegate = delegate of int64 -> int64

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type BaselineV3AwaitTraceDelegate = delegate of int64 * int64 -> int64

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type BaselineV3PromiseStateDelegate = delegate of int64 -> int64

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type BaselineV3OsrMicrotaskDelegate = delegate of int64 -> int64

let mutable private baselineV3OsrEnterDelegate: BaselineV3OsrEnterDelegate = null
let mutable private baselineV3AwaitTraceDelegate: BaselineV3AwaitTraceDelegate = null
let mutable private baselineV3PromiseStateDelegate: BaselineV3PromiseStateDelegate = null
let mutable private baselineV3PromiseCreateDelegate: BaselineV3PromiseStateDelegate = null
let mutable private baselineV3OsrMicrotaskDelegate: BaselineV3OsrMicrotaskDelegate = null
let mutable private baselineV3OsrJit: JitCompiler option = None
let mutable private baselineV3OsrMicrotaskFuncIdx: int option = None
let mutable private baselineV3OsrEnterCallbackRef : (int64 -> int64) = fun _ -> int64 Js.Value.Tagged.jsUndefined
let mutable private baselineV3SetPromiseContinuationRef : (int64 -> int64 -> bool) = fun _ _ -> false
let mutable private baselineV3ResolveRawPromiseRef : (int64 -> int64 -> bool) = fun _ _ -> false
let mutable private baselineV3RejectRawPromiseRef : (int64 -> int64 -> bool) = fun _ _ -> false
let mutable private baselineV3NotifyResolvedPromiseRef : (int64 -> int64 -> bool) = fun _ _ -> false
let mutable private baselineV3NotifyRejectedPromiseRef : (int64 -> int64 -> bool) = fun _ _ -> false
let mutable private baselineV3PromiseStateRef : (int64 -> int64) = fun _ -> int64 Js.Runtime.Promise.StateResolved
let private baselineV3OsrThrowCompletionMarker = -424242

let mutable private osrEnterCount = 0L

let private baselineV3OsrInvokeScaffoldEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_OSR_INVOKE_SCAFFOLD") = "1"

let private baselineV3OsrPromiseResumeScaffoldEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_OSR_PROMISE_RESUME_SCAFFOLD") = "1"

let private osrCaptureAtomFromSnapshot boxCache pointInfo snapshotBits awaitedValue plan atom =
    Js.Compile.BaselineV3OsrSnapshot.captureAtomFromSnapshot
        Js.Compile.BaselineV3OsrMaterialize.createClosureWithCaptures
        boxCache
        Js.Compile.BaselineV3OsrMaterialize.createBoxWithValue
        pointInfo
        snapshotBits
        awaitedValue
        plan
        atom

let private tryCompileRealBaselineV3AwaitContinuation (jit: JitCompiler) (awaitOutcome: BaselineV3OsrAwaitOutcome) (fnInfo: Js.Compile.BaselineJIT3.TierUpFunctionInfo) (pointInfo: Js.Compile.BaselineJIT3.OsrPointInfo) : BaselineV3OsrCompiledContinuation option =
    let env : Js.Compile.BaselineV3OsrContinuation.ContinuationCompileEnv = {
        CompileModuleToCps = compileModuleToCps
        ConfigureIndirectCallSafety = configureIndirectCallSafety
        PreseedIndices = fun () -> funcNameToFtIdx |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Seq.toList
        ReadHeapBase = fun () -> readCtx64 (int ContextOffsets.HeapBase)
        PatchFuncTable = patchFuncTable
        BuiltinRegistry = getBuiltinRegistry
        ThrowCompletionMarker = baselineV3OsrThrowCompletionMarker
    }
    Js.Compile.BaselineV3OsrContinuation.tryCompileRealAwaitContinuation env jit awaitOutcome fnInfo pointInfo

let private compileBaselineV3OsrContinuation (awaitOutcome: BaselineV3OsrAwaitOutcome) (ftIdx: int) (osrPointId: int) : BaselineV3OsrCompiledContinuation =
    let resumeMode = resumeModeOfAwaitOutcome awaitOutcome
    let key = (ftIdx, osrPointId, resumeMode)
    let cacheEmptyContinuation () =
        osrContinuationCache.[key] <- emptyCompiledContinuation
        emptyCompiledContinuation
    match osrContinuationCache.TryGetValue key with
    | true, plan -> plan
    | _ ->
        match tierUpJit, tierUpCompileMiniModule, Js.Compile.BaselineJIT3.tryGetTierUpFunctionInfo ftIdx, Js.Compile.BaselineJIT3.tryGetOsrPointInfo osrPointId with
        | Some jit, Some _, Some fnInfo, Some pointInfo ->
            let metadataMatches =
                fnInfo.Name = pointInfo.FunctionName
                || fnInfo.NameOpt = Some pointInfo.FunctionName
                || (fnInfo.Name = "<script>" && pointInfo.FunctionName = "<script>")
            if not metadataMatches then
                if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                    eprintfn "[blv3-osr-compile] metadata mismatch ft=%d point=%d fn=%s pointFn=%s"
                        ftIdx osrPointId fnInfo.Name pointInfo.FunctionName
                cacheEmptyContinuation ()
            else
                match tryCompileRealBaselineV3AwaitContinuation jit awaitOutcome fnInfo pointInfo with
                | Some realPlan ->
                    osrContinuationCache.[key] <- realPlan
                    if Js.Compile.BaselineV3OsrRuntime.traceEnabled() && realPlan.Address <> 0L then
                        let captureSummary =
                            (realPlan.CaptureAtoms, realPlan.CaptureLabels)
                            ||> List.map2 (fun atom label -> sprintf "%s/%s" label (formatOsrCaptureAtom atom))
                            |> String.concat ","
                        eprintfn "[blv3-osr-real-compile] ft=%d point=%d fn=%s wrapper=0x%X inner=0x%X captures=[%s]"
                            ftIdx osrPointId fnInfo.Name realPlan.Address (uint64 (defaultArg realPlan.InnerContinuationAddress 0L)) captureSummary
                    realPlan
                | None ->
                    if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                        eprintfn "[blv3-osr-real-compile] missing AwaitResume metadata ft=%d point=%d fn=%s" ftIdx osrPointId fnInfo.Name
                    cacheEmptyContinuation ()
        | _ ->
            if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                eprintfn "[blv3-osr-compile] missing metadata ft=%d point=%d" ftIdx osrPointId
            cacheEmptyContinuation ()

let private baselineV3AwaitOutcomeFromPromise hasPointInfo awaitedBits =
    let awaitedState = baselineV3PromiseStateRef awaitedBits
    if awaitedState = int64 Js.Runtime.Promise.StatePending then OsrAwaitPending awaitedBits
    else
        let awaitedValue = Js.Compile.BaselineV3OsrPromise.valueFromPromiseBitsOr awaitedBits awaitedBits
        if awaitedState = int64 Js.Runtime.Promise.StateRejected && hasPointInfo then OsrAwaitRejected awaitedValue
        else OsrAwaitFulfilled awaitedValue

let private baselineV3TryQueuePendingAwaitResume snapshotBits pointId ftIdx resumeDecision awaitedBitsForResume continuationAddr =
    if resumeDecision.SuspendPendingAwait && continuationAddr <> 0L then
        match baselineV3OsrMicrotaskFuncIdx with
        | Some contIdx ->
            try
                let closureBits = Js.Compile.BaselineV3OsrMaterialize.createFunctionValueWithCompanion contIdx snapshotBits
                let ok = baselineV3SetPromiseContinuationRef awaitedBitsForResume closureBits
                if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                    eprintfn "[blv3-osr-resume-queue] point=%d ft=%d ok=%b awaited=0x%X closure=0x%X" pointId ftIdx ok (uint64 awaitedBitsForResume) (uint64 closureBits)
                ok
            with ex ->
                eprintfn "[blv3-osr-resume-queue] ERROR ft=%d point=%d: %s" ftIdx pointId ex.Message
                false
        | None -> false
    else false

let private baselineV3AwaitedValueForContinuation completionKind awaitedOutcome =
    let awaitedValue = valueOfAwaitOutcome awaitedOutcome
    match awaitedOutcome, completionKind with
    | OsrAwaitRejected _, Some Js.IR.FrameState.CompletionReturn ->
        let markerBits = int64 (Js.Value.Tagged.mkSmi baselineV3OsrThrowCompletionMarker)
        Js.Compile.BaselineV3OsrMaterialize.createArgsArray [| markerBits; awaitedValue |]
    | _ -> awaitedValue

let private baselineV3MaterializeOsrContinuation snapshotBits pointInfoOpt awaitedValue awaitedValueForContinuation continuationPlan continuationAddr =
    if continuationPlan.RealAwaitResume then
        let innerAddr = defaultArg continuationPlan.InnerContinuationAddress continuationAddr
        let innerFtIdx = Js.Runtime.FuncTable.register innerAddr
        match pointInfoOpt with
        | Some pointInfo ->
            let boxCache = Collections.Generic.Dictionary<string, int64>()
            let captures = continuationPlan.CaptureAtoms |> List.map (osrCaptureAtomFromSnapshot boxCache pointInfo snapshotBits awaitedValue continuationPlan) |> List.toArray
            if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                let pairs =
                    continuationPlan.CaptureLabels
                    |> List.zip (captures |> Array.toList)
                    |> List.zip continuationPlan.CaptureAtoms
                    |> List.map (fun (atom, (bits, label)) -> sprintf "%s/%s=0x%X" label (formatOsrCaptureAtom atom) (uint64 bits))
                    |> String.concat ","
                eprintfn "[blv3-osr-real-captures] %s awaitedValue=0x%X contAwaited=0x%X" pairs (uint64 awaitedValue) (uint64 awaitedValueForContinuation)
            innerFtIdx, Js.Compile.BaselineV3OsrMaterialize.createClosureWithCaptures innerFtIdx captures
        | None -> innerFtIdx, Js.Compile.BaselineV3OsrMaterialize.createClosureWithCaptures innerFtIdx [||]
    else
        let idx = Js.Runtime.FuncTable.register continuationAddr
        idx, Js.Compile.BaselineV3OsrMaterialize.createFunctionValueWithCompanion idx snapshotBits

let private baselineV3InvokeMaterializedOsrContinuation jit invokeApply awaitedOutcome awaitedValueForContinuation continuationPlan continuationAddr contFnBits =
    if continuationPlan.RealAwaitResume then
        let wrapperFtIdx = Js.Runtime.FuncTable.register continuationAddr
        let wrapperFnBits = Js.Compile.BaselineV3OsrMaterialize.createFunctionValueFromIndex wrapperFtIdx
        let outcomeTagBits = tagBitsOfAwaitOutcome awaitedOutcome
        let argsBits = Js.Compile.BaselineV3OsrMaterialize.createArgsArray [| contFnBits; outcomeTagBits; awaitedValueForContinuation |]
        invokeApply jit wrapperFnBits (int64 Js.Value.Tagged.jsUndefined) argsBits
    else
        let argsBits = Js.Compile.BaselineV3OsrMaterialize.createArgsArray [||]
        invokeApply jit contFnBits (int64 Js.Value.Tagged.jsUndefined) argsBits

let private baselineV3InvokeOsrContinuation snapshotBits pointId ftIdx pointInfoOpt completionKind awaitedOutcome continuationPlan continuationAddr shouldInvokeContinuation =
    if shouldInvokeContinuation && continuationAddr <> 0L then
        match tierUpJit, invokeFnApplyManagedRef with
        | Some jit, Some invokeApply ->
            try
                let awaitedValue = valueOfAwaitOutcome awaitedOutcome
                let awaitedValueForContinuation = baselineV3AwaitedValueForContinuation completionKind awaitedOutcome
                let contFtIdx, contFnBits =
                    baselineV3MaterializeOsrContinuation snapshotBits pointInfoOpt awaitedValue awaitedValueForContinuation continuationPlan continuationAddr
                let result =
                    baselineV3InvokeMaterializedOsrContinuation jit invokeApply awaitedOutcome awaitedValueForContinuation continuationPlan continuationAddr contFnBits
                if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
                    let resultInfo = Js.Compile.BaselineV3OsrRuntime.describeValueBits result
                    eprintfn "[blv3-osr-invoke] ft=%d point=%d contFt=%d result=0x%X %s" ftIdx pointId contFtIdx (uint64 result) resultInfo
                result
            with ex ->
                eprintfn "[blv3-osr-invoke] ERROR ft=%d point=%d: %s" ftIdx pointId ex.Message
                snapshotBits
        | _ -> snapshotBits
    else
        snapshotBits

let private baselineV3InvokeOsrContinuationPreservingOuterChildren snapshotBits pointId ftIdx pointInfoOpt completionKind awaitedOutcome continuationPlan continuationAddr resumeDecision =
    let suppressedOuterChildren =
        if resumeDecision.SuppressRejectedOuterChildren then
            let outerPromiseBits = Js.Compile.BaselineV3OsrRuntime.snapshotOuterPromiseBits snapshotBits
            Js.Compile.BaselineV3OsrPromise.detachChildren outerPromiseBits
        else None
    let resultBits =
        baselineV3InvokeOsrContinuation snapshotBits pointId ftIdx pointInfoOpt completionKind awaitedOutcome continuationPlan continuationAddr resumeDecision.InvokeContinuation
    suppressedOuterChildren
    |> Option.iter Js.Compile.BaselineV3OsrPromise.restoreChildren
    resultBits

let private baselineV3TraceOsrEnter snapshotBits pointId ftIdx continuationAddr continuationPlan resumeQueued resultBits =
    if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
        let localsLen = Js.Compile.BaselineV3OsrRuntime.snapshotLocalsLength snapshotBits
        let argsLen = Js.Compile.BaselineV3OsrRuntime.snapshotArrayLength snapshotBits 6
        let controlLen = Js.Compile.BaselineV3OsrRuntime.snapshotArrayLength snapshotBits 7
        let evalLen = Js.Compile.BaselineV3OsrRuntime.snapshotArrayLength snapshotBits 8
        let captureLen = Js.Compile.BaselineV3OsrRuntime.snapshotArrayLength snapshotBits 9
        let evalSummary = Js.Compile.BaselineV3OsrRuntime.snapshotArraySummary 4 snapshotBits 8
        let controlSummary = Js.Compile.BaselineV3OsrRuntime.snapshotArraySummary 4 snapshotBits 7
        eprintfn "[blv3-osr-enter] count=%d point=%d ft=%d cont=0x%X real=%b snapshot=0x%X localsLen=%d argsLen=%d controlLen=%d control=[%s] evalLen=%d eval=[%s] captureLen=%d queued=%b cacheEntries=%d result=0x%X"
            osrEnterCount pointId ftIdx continuationAddr continuationPlan.RealAwaitResume (uint64 snapshotBits) localsLen argsLen controlLen controlSummary evalLen evalSummary captureLen resumeQueued osrContinuationCache.Count (uint64 resultBits)

let private baselineV3OsrEnterCallback (snapshotBits: int64) : int64 =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.baselineV3OsrEnterCallback"
    osrEnterCount <- osrEnterCount + 1L
    let snapshotBits = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue snapshotBits
    let pointId = Js.Compile.BaselineV3OsrRuntime.snapshotPointId snapshotBits
    let ftIdx = Js.Compile.BaselineV3OsrRuntime.snapshotFtIdx snapshotBits
    let pointInfoOpt = if pointId >= 0 then Js.Compile.BaselineJIT3.tryGetOsrPointInfo pointId else None
    let completionKind =
        pointInfoOpt
        |> Option.bind (fun pointInfo -> (Js.Compile.BaselineV3OsrCompletion.completionState pointInfo.CanonicalControlStack).Kind)
    let isThrowCompletionOsrPoint =
        pointInfoOpt
        |> Option.bind (fun pointInfo -> Js.Compile.BaselineV3OsrCompletion.tryThrowCompletionState pointInfo.CanonicalControlStack)
        |> Option.isSome
    let awaitedBitsForResume = Js.Compile.BaselineV3OsrRuntime.snapshotAwaitedBits snapshotBits
    let awaitedOutcome = baselineV3AwaitOutcomeFromPromise pointInfoOpt.IsSome awaitedBitsForResume
    let continuationPlan =
        if ftIdx >= 0 && pointId >= 0 then compileBaselineV3OsrContinuation awaitedOutcome ftIdx pointId
        else emptyCompiledContinuation
    let continuationAddr = continuationPlan.Address
    let promiseResumeEnabled = baselineV3OsrPromiseResumeScaffoldEnabled()
    let resumeDecision =
        decideBaselineV3OsrResume promiseResumeEnabled (baselineV3OsrInvokeScaffoldEnabled()) awaitedOutcome completionKind continuationPlan
    let resumeQueued =
        baselineV3TryQueuePendingAwaitResume snapshotBits pointId ftIdx resumeDecision awaitedBitsForResume continuationAddr
    let resultBits =
        baselineV3InvokeOsrContinuationPreservingOuterChildren snapshotBits pointId ftIdx pointInfoOpt completionKind awaitedOutcome continuationPlan continuationAddr resumeDecision
    let resultBits =
        if resumeDecision.SuspendPendingAwait then
            Js.Compile.BaselineV3OsrRuntime.snapshotOuterPromiseBits snapshotBits
        else resultBits
    let resultBits = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue resultBits
    Js.Compile.BaselineV3OsrSettlement.settleOuterPromiseFromOsrResult {
        AwaitOutcome = awaitedOutcome
        CompletionKind = completionKind
        IsThrowCompletionOsrPoint = isThrowCompletionOsrPoint
        ContinuationPlan = continuationPlan
        PromiseResumeEnabled = promiseResumeEnabled
        ThrowCompletionMarker = baselineV3OsrThrowCompletionMarker
        ResolveRawPromise = baselineV3ResolveRawPromiseRef
        RejectRawPromise = baselineV3RejectRawPromiseRef
        NotifyResolvedPromise = baselineV3NotifyResolvedPromiseRef
        NotifyRejectedPromise = baselineV3NotifyRejectedPromiseRef
        SnapshotBits = snapshotBits
        ResultBits = resultBits
        PointId = pointId
        FtIdx = ftIdx
    }
    baselineV3TraceOsrEnter snapshotBits pointId ftIdx continuationAddr continuationPlan resumeQueued resultBits
    resultBits

do baselineV3SetPromiseContinuationRef <- Js.Compile.BaselineV3OsrPromise.trySetContinuation

let private baselineV3OsrMicrotaskCallback (closureBits: int64) : int64 =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.baselineV3OsrMicrotaskCallback"
    match Js.Compile.BaselineV3OsrRuntime.trySnapshotFromMicrotaskClosure closureBits with
    | Some snapshotBits -> baselineV3OsrEnterCallbackRef snapshotBits
    | None -> int64 Js.Value.Tagged.jsUndefined

let private trySettleRawBaselineV3Promise settledState promiseBits settledBits =
    Js.Compile.BaselineV3OsrPromise.settleRaw tierUpJit invokeFnApplyManagedRef settledState promiseBits settledBits

let private tryNotifySettledRawBaselineV3Promise settledState promiseBits valueBits =
    Js.Compile.BaselineV3OsrPromise.notifySettled tierUpJit invokeFnApplyManagedRef settledState promiseBits valueBits

let private tryResolveRawBaselineV3Promise (promiseBits: int64) (valueBits: int64) : bool =
    trySettleRawBaselineV3Promise Js.Runtime.Promise.StateResolved promiseBits valueBits

let private tryRejectRawBaselineV3Promise (promiseBits: int64) (reasonBits: int64) : bool =
    trySettleRawBaselineV3Promise Js.Runtime.Promise.StateRejected promiseBits reasonBits

do baselineV3ResolveRawPromiseRef <- tryResolveRawBaselineV3Promise
do baselineV3RejectRawPromiseRef <- tryRejectRawBaselineV3Promise
do baselineV3NotifyResolvedPromiseRef <- tryNotifySettledRawBaselineV3Promise Js.Runtime.Promise.StateResolved
do baselineV3NotifyRejectedPromiseRef <- tryNotifySettledRawBaselineV3Promise Js.Runtime.Promise.StateRejected

let private baselineV3PromiseCreateCallback (_dummy: int64) : int64 =
    Js.Runtime.ManagedBoundary.recordLegacyManagedToJitUse "Compile.baselineV3PromiseCreateCallback"
    match baselineV3OsrJit, invokeFnApplyManagedRef with
    | Some jit, Some invokeApply ->
        let ctorBits = Js.Runtime.LegacyManagedRuntime.getGlobalProperty "Promise" |> Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
        let argsBits = Js.Compile.BaselineV3OsrMaterialize.createArgsArray [||]
        invokeApply jit ctorBits (int64 Js.Value.Tagged.jsUndefined) argsBits
    | _ -> int64 Js.Value.Tagged.jsUndefined

let private baselineV3PromiseStateCallback (promiseBits: int64) : int64 =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.baselineV3PromiseStateCallback"
    Js.Compile.BaselineV3OsrPromise.stateFromPromiseBitsOrResolved promiseBits

let private baselineV3AwaitTraceCallback (stateBits: int64) (awaitedBits: int64) : int64 =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.baselineV3AwaitTraceCallback"
    if Js.Compile.BaselineV3OsrRuntime.traceEnabled() then
        let desc =
            try
                let raw = int32 awaitedBits
                if raw = int32 Js.Value.Tagged.jsUndefined then "undefined"
                elif raw = int32 Js.Value.Tagged.jsNull then "null"
                elif Js.Value.Tagged.isSmi raw then sprintf "smi(%d)" (raw >>> 3)
                elif Js.Value.Tagged.isHeap raw then
                    let tag = int (Js.Value.Tagged.readHeapTagVal raw)
                    let ptr = nativeint (int64 Js.Value.Tagged.heapBase + int64 raw)
                    let header = Marshal.ReadInt32(ptr)
                    let slots = header >>> 16
                    let s0 = if slots > 0 then Marshal.ReadInt32(ptr + 8n) else -999
                    let s6 = if slots > 6 then Marshal.ReadInt32(ptr + 32n) else -999
                    sprintf "heapTag(%d) slots=%d slot0=0x%X slot6=0x%X marker=0x%X" tag slots s0 s6 Js.Runtime.Promise.PromiseMarkerVal
                else sprintf "raw(%d)" raw
            with _ -> sprintf "bits=0x%X" (uint64 awaitedBits)
        eprintfn "[blv3-await-state] state=%d awaited=0x%X %s" stateBits (uint64 awaitedBits) desc
    stateBits

let initBaselineV3OsrEnter (jit: JitCompiler) =
    baselineV3OsrJit <- Some jit
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    let writeUnaryTrampoline (callbackPtr: nativeint) (argDisp: sbyte) =
        let buf = CodeBuffer()
        buf.Emit(X64.push Reg.RBX)
        buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
        buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBX argDisp)
        buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
        buf.Emit(andImm32 Reg.RSP -16)
        buf.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
        buf.Emit(X64.callReg Reg.RAX)
        buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
        buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
        buf.Emit(X64.pop Reg.RBX)
        buf.Emit(X64.ret ())
        int64 (jit.WriteCode(buf.ToArray()))

    let writeBinaryTrampoline (callbackPtr: nativeint) =
        let buf = CodeBuffer()
        buf.Emit(X64.push Reg.RBX)
        buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
        buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBX 16y)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBX 24y)
        buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
        buf.Emit(andImm32 Reg.RSP -16)
        buf.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
        buf.Emit(X64.callReg Reg.RAX)
        buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
        buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
        buf.Emit(X64.pop Reg.RBX)
        buf.Emit(X64.ret ())
        int64 (jit.WriteCode(buf.ToArray()))

    let registerLegacyRawSurface name arity =
        Js.Runtime.ManagedBoundary.registerManagedCallbackSurface
            name
            Js.Runtime.ManagedBoundary.LegacyRawJsValueCompatibility
            arity
        |> ignore

    if Js.Runtime.ManagedBoundary.strictBoundaryEnabled() then
        baselineV3PromiseStateRef <- fun _ -> int64 Js.Runtime.Promise.StateResolved
        baselineV3OsrEnterCallbackRef <- fun snapshotBits -> snapshotBits
        baselineV3OsrMicrotaskFuncIdx <- None
    else
        baselineV3PromiseStateRef <- baselineV3PromiseStateCallback
        baselineV3OsrEnterCallbackRef <- baselineV3OsrEnterCallback

        registerLegacyRawSurface "BaselineV3OSR.enterSnapshot" 1
        baselineV3OsrEnterDelegate <- BaselineV3OsrEnterDelegate(baselineV3OsrEnterCallback)
        let funcAddr = writeUnaryTrampoline (Marshal.GetFunctionPointerForDelegate(baselineV3OsrEnterDelegate)) 16y
        Js.Runtime.BuiltinRegistry.registerManagedCallbackByAddress "blv3_osr_enter_snapshot" funcAddr 1

        registerLegacyRawSurface "BaselineV3OSR.traceAwaitState" 2
        baselineV3AwaitTraceDelegate <- BaselineV3AwaitTraceDelegate(baselineV3AwaitTraceCallback)
        let traceAddr = writeBinaryTrampoline (Marshal.GetFunctionPointerForDelegate(baselineV3AwaitTraceDelegate))
        Js.Runtime.BuiltinRegistry.registerManagedCallbackByAddress "blv3_trace_await_state" traceAddr 2

        registerLegacyRawSurface "BaselineV3OSR.promiseGetState" 1
        baselineV3PromiseStateDelegate <- BaselineV3PromiseStateDelegate(baselineV3PromiseStateCallback)
        let stateAddr = writeUnaryTrampoline (Marshal.GetFunctionPointerForDelegate(baselineV3PromiseStateDelegate)) 16y
        Js.Runtime.BuiltinRegistry.registerManagedCallbackByAddress "blv3_promise_get_state_managed" stateAddr 1

        registerLegacyRawSurface "BaselineV3OSR.promiseCreate" 1
        baselineV3PromiseCreateDelegate <- BaselineV3PromiseStateDelegate(baselineV3PromiseCreateCallback)
        let createAddr = writeUnaryTrampoline (Marshal.GetFunctionPointerForDelegate(baselineV3PromiseCreateDelegate)) 16y
        Js.Runtime.BuiltinRegistry.registerManagedCallbackByAddress "blv3_promise_create_managed" createAddr 1

        registerLegacyRawSurface "BaselineV3OSR.microtaskResume" 1
        baselineV3OsrMicrotaskDelegate <- BaselineV3OsrMicrotaskDelegate(baselineV3OsrMicrotaskCallback)
        let microAddr = writeUnaryTrampoline (Marshal.GetFunctionPointerForDelegate(baselineV3OsrMicrotaskDelegate)) 32y
        baselineV3OsrMicrotaskFuncIdx <- Some (Js.Runtime.FuncTable.register microAddr)

        Js.Compile.BaselineJIT3.clearBuiltinAddrCache()
        eprintfn "  registered blv3_osr_enter_snapshot(1 params) @ 0x%X" funcAddr

let initDynCompile (jit: JitCompiler) =
    dynCompileJit <- Some jit
    dynCompileCache <- System.Collections.Generic.Dictionary<string, CompiledFuncWithHeap>()
    dynCompileNoopFactory <- None
    if Js.Runtime.ManagedBoundary.strictBoundaryEnabled() then
        registerNativeUndefinedBuiltin jit "dyn_compile" 1 |> ignore
    else
        if not (baselineV3Enabled()) then
            match dynCompileFunc with
            | Some compile ->
                try
                    dynCompileNoopFactory <- Some (getOrCompileDynamic jit compile "(function(){})")
                    eprintfn "[dyn_compile] noop factory ready"
                with ex ->
                    eprintfn "[dyn_compile] noop factory init failed: %s" ex.Message
            | None -> ()
        dynCompileDelegate <- DynCompileDelegate(dynCompileCallback)
        let callbackPtr = Marshal.GetFunctionPointerForDelegate(dynCompileDelegate)

        // Assemble thin trampoline stub:
        // Called as a 1-param builtin: [RSP+8] = argsArray (pushed by caller)
        // Must sync R12 (allocPtr) to context before calling managed code,
        // and reload R12 after (managed code may allocate).
        let buf = CodeBuffer()
        // Save callee-saved registers we use
        buf.Emit(X64.push Reg.RBX)
        // Save RSP for easy restore
        buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
        let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
        // Store R12 (allocPtr) to context: mov [R14 + allocPtrDisp], R12
        buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
        // Load arg from [RBX+16] (RBX=RSP after push; [RBX]=saved RBX, [RBX+8]=retaddr, [RBX+16]=arg1)
        // Note: can't use RSP directly as base register (x64 SIB encoding issue)
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBX 16y)
        // Force call-site alignment for managed callback entry regardless of caller state.
        buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
        buf.Emit(andImm32 Reg.RSP -16)
        // Call managed callback
        buf.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
        buf.Emit(X64.callReg Reg.RAX)
        // Result is in RAX
        // Reload R12 from context: mov R12, [R14 + allocPtrDisp]
        buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
        // Restore RSP and RBX
        buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
        buf.Emit(X64.pop Reg.RBX)
        // Return
        buf.Emit(X64.ret ())
        let code = buf.ToArray()
        let addr = jit.WriteCode(code)
        let funcAddr = int64 addr
        Js.Runtime.BuiltinRegistry.registerManagedCallbackByAddress "dyn_compile" funcAddr 1
        eprintfn "  registered dyn_compile(1 params) @ 0x%X" funcAddr

// ============================================================================
// Dynamic Import (import() expression support)
// ============================================================================

/// Delegate type for dynamic_import callback from JIT
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type DynImportDelegate = delegate of int64 -> int64

/// Module fetcher callback — set by browser bridge to enable HTTP fetching
let mutable dynamicImportFetcher: (string -> string) option = None

/// Module compile callback — set after compileModuleGraph is defined
let mutable private dynImportCompileFunc: (JitCompiler -> Js.Compile.ModuleLoader.ResolvedModule list -> CompiledFuncWithHeap) option = None

/// Prevent GC from collecting the delegate
let mutable private dynImportDelegate: DynImportDelegate = null

/// Cache of already-imported module namespace objects (URL → JS value).
/// Ensures that `import('react')` called twice returns the same namespace.
let private moduleCache = System.Collections.Generic.Dictionary<string, int64>()

/// Clear module cache (called on navigation reset)
let clearModuleCache () = moduleCache.Clear()

/// Pinned buffer for saving ExceptionHandlerChain across dynamic import calls
let private dynImportChainSaveBuf = Marshal.AllocHGlobal(8)
do Marshal.WriteInt64(dynImportChainSaveBuf, 0L)

/// Dynamic import callback — called from JIT trampoline
/// Takes a URL string from JIT, fetches+compiles+executes the module graph,
/// returns the module namespace object.
let private dynImportCallback (urlVal: int64) : int64 =
    Js.Runtime.ManagedBoundary.recordLegacyRawJsValueUse "Compile.dynImportCallback"
    try
        let v = int32 urlVal
        let tag = v &&& 7
        if tag <> 0 || v = 0 then
            eprintfn "[dynamic_import] arg is not a heap object (tag=%d)" tag
            int64 Js.Value.Tagged.jsUndefined
        else
        let absPtr = nativeint (Js.Value.Tagged.heapAbsolute v)
        let heapTag = Marshal.ReadByte(absPtr)
        if heapTag <> 1uy then // not a string
            eprintfn "[dynamic_import] arg is not a string (heapTag=%d)" heapTag
            int64 Js.Value.Tagged.jsUndefined
        else
        let url = readJsString v
        eprintfn "[dynamic_import] importing: %s" url
        // Return cached namespace if already imported
        match moduleCache.TryGetValue(url) with
        | true, cached ->
            eprintfn "[dynamic_import] returning cached module for %s" url
            cached
        | _ ->
        match dynamicImportFetcher, dynCompileJit, dynImportCompileFunc with
        | Some fetcher, Some jit, Some compileGraph ->
            Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
            let source = fetcher url
            let modules = Js.Compile.ModuleLoader.resolveModulesFromUrl url source fetcher
            eprintfn "[dynamic_import] resolved %d modules:" modules.Length
            for i in 0 .. modules.Length - 1 do
                let m = modules.[i]
                eprintfn "  [mod %d] %s" i m.Path
                eprintfn "    exports: %s" (m.Exports |> Map.toList |> List.map fst |> String.concat ",")
                eprintfn "    imports: %d  reExportStar: %d  reExportFrom: %d" m.Imports.Length m.ReExportStar.Length m.ReExportFrom.Length
            let func = compileGraph jit modules
            Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
            ensureShapeCapacity (int (readCtx64 (int ContextOffsets.ShapeCount)) + 2048)
            eprintfn "[dynamic_import] invoking compiled module..."
            // Save and clear EntryRBP so module gets its own entry frame.
            // Without this, abort path would unwind to the OUTER JIT activation,
            // skipping the managed dynImportCallback frame entirely.
            let savedEntryRBP = readCtx64 (int ContextOffsets.EntryRBP)
            writeCtx64 (int ContextOffsets.EntryRBP) 0L
            let result = func.Invoke(contextPtr)
            // Restore EntryRBP
            writeCtx64 (int ContextOffsets.EntryRBP) savedEntryRBP
            eprintfn "[dynamic_import] invoke returned, result=0x%X" (uint64 result)
            Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
            // Check if module execution threw (abort path sets ExceptionValue)
            let exnVal = readCtx64 (int ContextOffsets.ExceptionValue)
            eprintfn "[dynamic_import] exnVal=0x%X chain=0x%X" (uint64 exnVal) (uint64 (readCtx64 (int ContextOffsets.ExceptionHandlerChain)))
            if exnVal <> 0L then
                eprintfn "[dynamic_import] module threw during execution (exnVal=0x%X)" (uint64 exnVal)
                // Don't cache; trampoline will re-throw
                result
            else
                moduleCache.[url] <- result
                result
        | _ ->
            eprintfn "[dynamic_import] not configured (fetcher=%b jit=%b compile=%b)" dynamicImportFetcher.IsSome dynCompileJit.IsSome dynImportCompileFunc.IsSome
            int64 Js.Value.Tagged.jsUndefined
    with ex ->
        eprintfn "[dynamic_import] EXCEPTION: %s" ex.Message
        int64 Js.Value.Tagged.jsUndefined

/// Initialize dynamic import infrastructure
let initDynImport (jit: JitCompiler) =
    if Js.Runtime.ManagedBoundary.strictBoundaryEnabled() then
        registerNativeUndefinedBuiltin jit "dynamic_import" 1 |> ignore
    else
        dynImportDelegate <- DynImportDelegate(dynImportCallback)
        let callbackPtr = Marshal.GetFunctionPointerForDelegate(dynImportDelegate)

        // Trampoline: sync R12, save/clear ExceptionHandlerChain,
        // call managed callback, restore chain, check for thrown exception.
        // If module code threw (abort path), re-throw to caller's handler.
        let buf = CodeBuffer()
        buf.Emit(X64.push Reg.RBX)
        buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
        let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
        let exnChainDisp = int ContextOffsets.ExceptionHandlerChain - ContextSize
        let exnValueDisp = int ContextOffsets.ExceptionValue - ContextSize
        let chainSaveAddr = uint64 (int64 dynImportChainSaveBuf)
        // Sync alloc ptr
        buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
        // Save ExceptionHandlerChain to pinned buffer (survives managed calls + JIT abort)
        buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 exnChainDisp)
        buf.Emit(X64.movImm64 Reg.RDX chainSaveAddr)
        buf.Emit(movMemReg Reg.RDX Reg.RCX)
        // Clear ExceptionHandlerChain so throws in module code take abort path
        buf.Emit(X64.movImm64 Reg.RCX 0UL)
        buf.Emit(movMemDisp32Reg Reg.R14 exnChainDisp Reg.RCX)
        // Clear ExceptionValue so we can detect if module threw
        buf.Emit(movMemDisp32Reg Reg.R14 exnValueDisp Reg.RCX)
        // Load argument (specifier) from stack
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBX 16y)
        // Align stack for managed call
        buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
        buf.Emit(andImm32 Reg.RSP -16)
        buf.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
        buf.Emit(X64.callReg Reg.RAX)
        // Reload alloc ptr
        buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
        // Restore ExceptionHandlerChain from pinned buffer
        buf.Emit(X64.movImm64 Reg.RDX chainSaveAddr)
        buf.Emit(movRegMem Reg.RCX Reg.RDX)
        buf.Emit(movMemDisp32Reg Reg.R14 exnChainDisp Reg.RCX)
        // Check if module code threw an exception (ExceptionValue != 0)
        buf.Emit(X64.push Reg.RAX)  // save return value
        buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 exnValueDisp)
        buf.Emit(X64.testRegReg Reg.RCX Reg.RCX)
        buf.Emit(X64.jneRel32 0)
        let jneThrowPatch = buf.Position - 4
        // No exception — normal return
        buf.Emit(X64.pop Reg.RAX)
        buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
        buf.Emit(X64.pop Reg.RBX)
        buf.Emit(X64.ret ())
        // Exception path: re-throw to caller's handler via ThrowWithUnwind
        let throwPos = buf.Position
        buf.PatchInt32(jneThrowPatch, throwPos - (jneThrowPatch + 4))
        buf.Emit(X64.pop Reg.RAX)  // discard saved return value
        // RAX = exception value from context
        buf.Emit(X64.movRegReg Reg.RAX Reg.RCX)
        // Clear ExceptionValue (consumed)
        buf.Emit(X64.push Reg.RCX)
        buf.Emit(X64.movImm64 Reg.RCX 0UL)
        buf.Emit(movMemDisp32Reg Reg.R14 exnValueDisp Reg.RCX)
        buf.Emit(X64.pop Reg.RCX)
        // Load handler chain (restored above)
        buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 exnChainDisp)
        buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
        buf.Emit(X64.jeRel32 0)
        let jeAbortPatch = buf.Position - 4
        // Unwind to caller's catch handler
        buf.Emit(movRegMemDisp8 Reg.R8 Reg.RDX 8y)    // handler address
        buf.Emit(movRegMemDisp8 Reg.RBP Reg.RDX 16y)   // saved RBP
        buf.Emit(movRegMem Reg.R9 Reg.RDX)              // prev handler
        buf.Emit(movMemDisp32Reg Reg.R14 exnChainDisp Reg.R9)  // unlink handler
        buf.Emit(movMemDisp32Reg Reg.R14 exnValueDisp Reg.RAX) // store exception value
        buf.Emit(X64.movRegReg Reg.RSP Reg.RDX)         // RSP = handler frame
        buf.Emit(jmpReg Reg.R8)                          // jump to catch handler
        // Abort path (no handler) — return undefined, exception stays in context
        let abortPos = buf.Position
        buf.PatchInt32(jeAbortPatch, abortPos - (jeAbortPatch + 4))
        buf.Emit(movMemDisp32Reg Reg.R14 exnValueDisp Reg.RAX) // keep exception in context
        buf.Emit(X64.movImm64 Reg.RAX 3UL)              // return undefined
        buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
        buf.Emit(X64.pop Reg.RBX)
        buf.Emit(X64.ret ())
        let code = buf.ToArray()
        let addr = jit.WriteCode(code)
        let funcAddr = int64 addr
        Js.Runtime.BuiltinRegistry.registerManagedCallbackByAddress "dynamic_import" funcAddr 1
        eprintfn "  registered dynamic_import(1 params) @ 0x%X" funcAddr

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
    let diagBufAddr = uint64 (int64 Js.IR.LowCodeGen.typeErrorDiagBuf)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 8y)  // RCX = return address
    buf.Emit(X64.movImm64 Reg.RDX diagBufAddr)
    buf.Emit(movMemReg Reg.RDX Reg.RCX)           // *diagBuf = return address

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
    buf.Emit(X64.movRegReg Reg.RSP Reg.RDX)          // RSP = handler frame
    buf.Emit(jmpReg Reg.R8)                           // jump to catch handler
    // Abort path: no handler found.
    // In non-fatal mode, do not bounce back into managed code here: very large bundles
    // like YouTube's player can hit this path often enough that reverse P/Invoke
    // diagnostics become the failure instead of the underlying JS/runtime bug.
    let abortPos = buf.Position
    buf.PatchInt32(patchOffset, abortPos - (patchOffset + 4))
    if Js.IR.LowCodeGen.typeErrorAbortIsFatal then
        // Call managed abort function that throws .NET exception (unwinds to managed caller)
        buf.Emit(X64.movImm64 Reg.RDI 0UL)
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.IR.LowCodeGen.typeErrorAbortCallbackAddr))
        buf.Emit(X64.callReg Reg.RAX)
    // Non-fatal path: restore and return directly.
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    Js.IR.LowCodeGen.setTypeErrorThrow funcAddr
    Js.IR.LowCodeGen.findLabelForAddressHook <- Some findLabelForAddress
    Js.IR.LowCodeGen.findFuncLabelForAddressHook <- Some findFuncLabelForAddress
    eprintfn "  registered typeErrorThrow @ 0x%X (throw-from-trampoline)" funcAddr

let compileWithFunctions (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    if System.Environment.GetEnvironmentVariable("JS_TRACE_COMPILE_SOURCE") = "1" then
        let preview =
            if source.Length <= 180 then source
            else source.Substring(0, 180) + "..."
        eprintfn "[compile-source] len=%d baselineV3=%s baselineV4=%s baselineGeneral=%s preview=%s"
            source.Length
            (string (baselineV3Enabled()))
            (string (baselineV4Enabled()))
            (string (baselineV3GeneralEnabled()))
            (preview.Replace("\n", "\\n").Replace("\r", "\\r"))
    let prev = useBaselineJIT
    useBaselineJIT <-
        if baselineV4Enabled() then
            true
        elif baselineV3Enabled() then
            prev || baselineV3GeneralEnabled()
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
    syncShapeTable compileShapes
    let addr = compileProgramToMachineCode backend jit prog
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

/// Compile JS source (convenience wrapper)
let compileSource (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    compileWithFunctions jit source

/// Compile user code with functions (legacy name, alias for compileWithFunctions)
let compileUserWithFunctions (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    compileWithFunctions jit source

/// Compile source with builtin-call rewrite enabled ($name(...) -> EBuiltinCall("name", ...)).
/// Intended for privileged runtime shims (e.g. DOM bridge adapters), not untrusted user code.
let compileWithBuiltinAccess (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    let prev = useBaselineJIT
    let directOptimizing = directOptimizingEntryEnabled ()
    let forceV3BuiltinAccess =
        System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_BUILTIN_ACCESS") = "1"
        && not (baselineV4Enabled())
    let useBaselineBuiltinAccess =
        baselineV4Enabled()
        || forceV3BuiltinAccess
        || (baselineV3Enabled() && System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_BUILTIN_ACCESS") <> "0")
    useBaselineJIT <- useBaselineBuiltinAccess
    try
        let compile () =
            let sw0 = System.Diagnostics.Stopwatch.StartNew()
            let ast = parse source |> Js.Lang.Ast.rewriteBuiltins
            let tParse = sw0.ElapsedMilliseconds
            if useBaselineJIT then
                let compileShapes = createCompileShapeRegistry ()
                if forceV3BuiltinAccess then
                    eprintfn "[compileWithBuiltinAccess] parse=%dms baseline=v3" tParse
                    compileBaselineAstDirectOrCps true jit compileShapes Js.Compile.BaselineJIT3.Script ast
                else
                    let jsIr =
                        try
                            ast |> Js.Compile.JsAstToJsIR.compileProgram
                        with
                        | :? Js.Compile.JsAstToJsIR.UnsupportedJsIrLowering as ex ->
                            failwithf "baseline builtin-access compile requires direct AST->JsIR lowering; unsupported construct: %s" ex.Message
                    let tIR = sw0.ElapsedMilliseconds
                    eprintfn "[compileWithBuiltinAccess] parse=%dms JsIR=%dms" tParse (tIR - tParse)
                    let largeSource = source.Length >= 500_000
                    compileBaselineJsIrDirect jit compileShapes largeSource jsIr
            else
                let compileShapes = createCompileShapeRegistry ()
                let prog =
                    Js.Compile.JsToHL.compileProgramToIRWithRegistryWithOptions
                        true
                        directOptimizing
                        compileShapes
                        ast
                let tIR = sw0.ElapsedMilliseconds
                eprintfn "[compileWithBuiltinAccess] parse=%dms IR=%dms" tParse (tIR - tParse)
                let backend = X64Backend() :> IBackend
                syncShapeTable compileShapes
                let addr = compileProgramToMachineCode backend jit prog
                Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)
        if useBaselineJIT && forceV3BuiltinAccess then
            withB3CompileTimer (sprintf "baseline-v3.builtin-source len=%d" source.Length) compile
        else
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
            let compileShapes = createCompileShapeRegistry ()
            let ast = parse source
            if baselineV3Enabled() then
                let preview =
                    if source.Length <= 220 then source
                    else source.Substring(0, 220) + "..."
                eprintfn "[page-ast-v3] source=%s" (preview.Replace("\n", "\\n").Replace("\r", "\\r"))
                compileBaselineAstDirectOrCps allowGlobalConstFold jit compileShapes Js.Compile.BaselineJIT3.Script ast
            elif baselineV4JsIrEnabled () then
                let preview =
                    if source.Length <= 220 then source
                    else source.Substring(0, 220) + "..."
                eprintfn "[page-jsir-v4] source=%s" (preview.Replace("\n", "\\n").Replace("\r", "\\r"))
                compileBaselineAstDirectOrCps allowGlobalConstFold jit compileShapes Js.Compile.BaselineJIT3.Script ast
            elif not (baselineLegacyAvailable ()) then
                let preview =
                    if source.Length <= 220 then source
                    else source.Substring(0, 220) + "..."
                eprintfn "[page-ast-v3-fallback] legacy unavailable, using v3 for source=%s" (preview.Replace("\n", "\\n").Replace("\r", "\\r"))
                compileBaselineAstDirectOrCps allowGlobalConstFold jit compileShapes Js.Compile.BaselineJIT3.Script ast
            else
                let jsIr =
                    try
                        ast |> Js.Compile.JsAstToJsIR.compileProgram
                    with
                    | :? Js.Compile.JsAstToJsIR.UnsupportedJsIrLowering as ex ->
                        failwithf "baseline page-script compile requires direct AST->JsIR lowering; unsupported construct: %s" ex.Message
                let preview =
                    if source.Length <= 220 then source
                    else source.Substring(0, 220) + "..."
                eprintfn "[page-jsir] source=%s" (preview.Replace("\n", "\\n").Replace("\r", "\\r"))
                let largeSource = source.Length >= 500_000
                compileBaselineJsIrDirect jit compileShapes largeSource jsIr
        if baselineV3Enabled() || (not (baselineLegacyAvailable ()) && not (baselineV4JsIrEnabled ())) then
            withB3CompileTimer (sprintf "baseline-v3.page-source len=%d" source.Length) compile
        else
            compile ()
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
        let jsIr =
            buildDirectBaselineModuleProgram modules
            |> Js.Compile.JsAstToJsIR.compileProgram
        compileBaselineJsIrDirect jit compileShapes false jsIr
    finally
        useBaselineJIT <- prev

/// Compile a pre-resolved module graph (from URL-based resolution)
let compileModuleGraph (jit: JitCompiler) (modules: Js.Compile.ModuleLoader.ResolvedModule list) : CompiledFuncWithHeap =
    let prev = useBaselineJIT
    useBaselineJIT <- true
    try
        activeLazyJit <- Some jit
        let compileShapes = createCompileShapeRegistry ()
        let jsIr =
            buildDirectBaselineModuleProgram modules
            |> Js.Compile.JsAstToJsIR.compileProgram
        compileBaselineJsIrDirect jit compileShapes false jsIr
    finally
        useBaselineJIT <- prev

// Wire up the dynamic import compilation function reference
do dynImportCompileFunc <- Some compileModuleGraph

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
    buf.Emit(X64.movImm64 Reg.RAX (uint64 getAddr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 16)

    // Keep the caller-visible alloc pointer in sync with the shared builtin.
    buf.Emit(movMemDisp32Reg Reg.R14 allocDisp Reg.R12)

    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    int64 (jit.WriteCode(buf.ToArray()))

/// Compile the IC slow path intrinsic to native code
/// Must be called before compiling any code that uses ICs
/// The slow path scans shape descriptors to find property by hash
let compileICSlowPath (jit: JitCompiler) (ctxAddr: int64) : int64 =
    let backend = X64Backend() :> IBackend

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
    let (code, labels) = compileProgramToBytesWithLabels backend builtins lowProg false
    eprintfn "[ic-slow-path] code size = %d bytes, %d labels, %d functions" code.Length labels.Count lowProg.Functions.Length
    for f in lowProg.Functions do
        eprintfn "[ic-func] name='%s' params=%d" f.Name f.Params
    let baseAddr = jit.WriteCode(code)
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
    let intrinsic = createObjSetPropBuiltin ctxAddr
    let prog : HL.Module = {
        Main = HL.LetRec([(Id.gen "obj_set_prop", intrinsic.Parameters |> List.map Id.gen, None, intrinsic.Body)],
                         HL.Return [HL.Const 0L])
    }
    let cpsProg = Pipeline.compile prog
    let linearProg = Linearity.linearizeProgram cpsProg
    let lowProg = LowerToLowIR.lowerProgram linearProg false false
    let builtins = getBuiltinRegistry()
    let (code, labels) = compileProgramToBytesWithLabels backend builtins lowProg false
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
    let baseAddr = jit.WriteCode(code)
    eprintfn "[obj_set_prop] baseAddr = 0x%X, size = %d" baseAddr code.Length
    match labels |> Map.tryFind (Id.toLabel (Id.gen "obj_set_prop")) with
    | Some offset ->
        let funcAddr = int64 baseAddr + int64 offset
        // Register as a builtin so HL.Builtin("obj_set_prop", ...) can call it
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
        HL.If(
            HL.Op(ICmp(W64, Eq), [HL.Var(s "n"); HL.Lit(HL.LInt 0L)]),
            HL.Lit(HL.LInt 1L),
            HL.Op(IMul W64, [HL.Var(s "n"); HL.Call(HL.Var(s "fact"), [HL.Op(ISub W64, [HL.Var(s "n"); HL.Lit(HL.LInt 1L)])])])
        )
    testCase "simple-fact" {
        Main = HL.LetRec([(s "test1", [s "x"], None,
                    HL.LetRec([(s "fact", [s "n"], None, factBody)], HL.Call(HL.Var(s "fact"), [HL.Var(s "x")])))],
                  HL.Return [HL.Const 0L]) }

    // Test 2: Two mutually recursive functions (isEven/isOdd)
    let isEvenBody = HL.If(HL.Op(ICmp(W64, Eq), [HL.Var(s "n"); HL.Lit(HL.LInt 0L)]), HL.Lit(HL.LInt 1L),
                           HL.Call(HL.Var(s "isOdd"), [HL.Op(ISub W64, [HL.Var(s "n"); HL.Lit(HL.LInt 1L)])]))
    let isOddBody = HL.If(HL.Op(ICmp(W64, Eq), [HL.Var(s "n"); HL.Lit(HL.LInt 0L)]), HL.Lit(HL.LInt 0L),
                          HL.Call(HL.Var(s "isEven"), [HL.Op(ISub W64, [HL.Var(s "n"); HL.Lit(HL.LInt 1L)])]))
    testCase "mutual-rec" {
        Main = HL.LetRec([(s "test2", [s "x"], None,
                    HL.LetRec([(s "isEven", [s "n"], None, isEvenBody); (s "isOdd", [s "n"], None, isOddBody)],
                              HL.Call(HL.Var(s "isEven"), [HL.Var(s "x")])))],
                  HL.Return [HL.Const 0L]) }

    // Test 3: Recursive function with while loop in body
    let sumBody =
        HL.Let([s "acc"], HL.Lit(HL.LInt 0L),
            HL.Let([s "i"], HL.Lit(HL.LInt 0L),
                HL.Seq(HL.Loop(HL.If(
                    HL.Op(ICmp(W64, Lt), [HL.Var(s "i"); HL.Var(s "n")]),
                    HL.Seq(HL.Set(s "acc", HL.Op(IAdd W64, [HL.Var(s "acc"); HL.Var(s "i")])),
                           HL.Seq(HL.Set(s "i", HL.Op(IAdd W64, [HL.Var(s "i"); HL.Lit(HL.LInt 1L)])), HL.Continue 0)),
                    HL.Break(0, []))), HL.Var(s "acc"))))
    testCase "rec-with-loop" {
        Main = HL.LetRec([(s "test3", [s "x"], None,
                    HL.LetRec([(s "sum", [s "n"], None, sumBody)], HL.Call(HL.Var(s "sum"), [HL.Var(s "x")])))],
                  HL.Return [HL.Const 0L]) }

    // Test 4: Multiple calls to same letrec function (multiple call sites)
    testCase "multi-callsite" {
        Main = HL.LetRec([(s "test4", [s "x"], None,
                    HL.LetRec([(s "fact", [s "n"], None, factBody)],
                              HL.Op(IAdd W64, [HL.Call(HL.Var(s "fact"), [HL.Var(s "x")]);
                                               HL.Call(HL.Var(s "fact"), [HL.Op(IAdd W64, [HL.Var(s "x"); HL.Lit(HL.LInt 1L)])])])))],
                  HL.Return [HL.Const 0L]) }

    // Test 5: Complex mutual recursion with loops + cross-calls (mimics JSON stringify)
    let writeValBody =
        HL.If(HL.Op(ICmp(W64, Eq), [HL.Var(s "v"); HL.Lit(HL.LInt 0L)]), HL.Lit(HL.LInt 1L),
            HL.If(HL.Op(ICmp(W64, Eq), [HL.Var(s "v"); HL.Lit(HL.LInt 1L)]), HL.Lit(HL.LInt 2L),
                HL.Call(HL.Var(s "writeArr"), [HL.Var(s "v")])))
    let writeArrBody =
        HL.Let([s "i"], HL.Lit(HL.LInt 0L),
            HL.Seq(HL.Loop(HL.If(
                HL.Op(ICmp(W64, Lt), [HL.Var(s "i"); HL.Var(s "arr")]),
                HL.Seq(HL.Call(HL.Var(s "writeVal"), [HL.Var(s "i")]),
                       HL.Seq(HL.Set(s "i", HL.Op(IAdd W64, [HL.Var(s "i"); HL.Lit(HL.LInt 1L)])), HL.Continue 0)),
                HL.Break(0, []))), HL.Var(s "arr")))
    testCase "complex-mutual" {
        Main = HL.LetRec([(s "test5", [s "x"], None,
                    HL.LetRec([(s "writeVal", [s "v"], None, writeValBody); (s "writeArr", [s "arr"], None, writeArrBody)],
                              HL.Call(HL.Var(s "writeVal"), [HL.Var(s "x")])))],
                  HL.Return [HL.Const 0L]) }

    // Test 6: 4 mutually recursive functions
    let mkBody next retVal =
        HL.If(HL.Op(ICmp(W64, Eq), [HL.Var(s "n"); HL.Lit(HL.LInt 0L)]), HL.Lit(HL.LInt retVal),
              HL.Call(HL.Var(s next), [HL.Op(ISub W64, [HL.Var(s "n"); HL.Lit(HL.LInt 1L)])]))
    testCase "4-way-mutual" {
        Main = HL.LetRec([(s "test6", [s "x"], None,
                    HL.LetRec([(s "fA", [s "n"], None, mkBody "fB" 0L); (s "fB", [s "n"], None, mkBody "fC" 1L);
                               (s "fC", [s "n"], None, mkBody "fD" 2L); (s "fD", [s "n"], None, mkBody "fA" 3L)],
                              HL.Call(HL.Var(s "fA"), [HL.Var(s "x")])))],
                  HL.Return [HL.Const 0L]) }

    printfn "  [letrec-test] %d/%d passed" passed (passed + failed)

/// Helper: compile a Builtins.Builtin to native code and register it
let private compileSingleBuiltin (jit: JitCompiler) (builtin: Js.Runtime.Builtins.Builtin) (paramCount: int) : int64 =
    let backend = X64Backend() :> IBackend
    let prog : HL.Module = {
        Main = HL.LetRec([(Id.gen builtin.Name, builtin.Parameters |> List.map Id.gen, None, builtin.Body)],
                         HL.Return [HL.Const 0L])
    }
    let cpsProg = Pipeline.compile prog
    let linearProg = Linearity.linearizeProgram cpsProg
    let lowProg = LowerToLowIR.lowerProgram linearProg false false
    let registry = getBuiltinRegistry()
    let (code, labels) = compileProgramToBytesWithLabels backend registry lowProg false
    let codeBase = jit.WriteCode(code)
    registerCodeBlock (int64 codeBase) code.Length labels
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

/// Helper: compile multiple builtins as a single module (enables cross-calling via HL.Call)
/// Builtins can call each other by emitting HL.Builtin("name", args) which gets
/// rewritten to HL.Call(HL.Var "name", args) for builtins in the same batch.
let private compileBatchBuiltins (jit: JitCompiler) (builtins: (Js.Runtime.Builtins.Builtin * int) list) =
    let backend = X64Backend() :> IBackend
    let nameSet = builtins |> List.map (fun (b, _) -> b.Name) |> Set.ofList
    let letrecBindings = builtins |> List.map (fun (b, _) ->
        (Id.gen b.Name, b.Parameters |> List.map Id.gen, None, Js.Runtime.BuiltinRegistry.rewriteBuiltinCallsPublic nameSet b.Body))
    let prog : HL.Module = {
        Main = HL.LetRec(letrecBindings, HL.Return [HL.Const 0L])
    }
    let cpsProg = Pipeline.compile prog
    let linearProg = Linearity.linearizeProgram cpsProg
    let lowProg = LowerToLowIR.lowerProgram linearProg false false
    let registry = getBuiltinRegistry()
    let (code, labelOffsets) = Js.IR.LowCodeGen.compileProgramToBytesWithLabels backend registry lowProg false
    let codeBase = jit.WriteCode(code)
    printfn "[batch-builtins] base=0x%X size=%d funcs=%d first=%s" codeBase code.Length builtins.Length (builtins |> List.tryHead |> Option.map (fun (b, _) -> b.Name) |> Option.defaultValue "<none>")
    registerCodeBlock (int64 codeBase) code.Length labelOffsets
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
        let offset = Map.tryFind (Id.toLabel (Id.gen b.Name)) labelOffsets |> Option.defaultValue 0
        let addr = int64 codeBase + int64 offset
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
    buf.Emit(X64.movImm64 Reg.RAX (uint64 addr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.truncate32 Reg.RAX)
    if argBytes > 0 then
        buf.Emit(X64.addImm32 Reg.RSP argBytes)
    emitPublishAllocPtrFromAdapter buf

let private emitAdapterSaveR13BeforeRawArgs (buf: CodeBuffer) (argCount: int) =
    if (argCount &&& 1) = 1 then
        buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.R13)

let private emitAdapterRawCallAfterArgs (buf: CodeBuffer) (addr: int64) (argCount: int) =
    emitReloadAllocPtrForAdapter buf
    buf.Emit(X64.movImm64 Reg.RAX (uint64 addr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.truncate32 Reg.RAX)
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
    int64 (jit.WriteCode(buf.ToArray()))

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
    int64 (jit.WriteCode(buf.ToArray()))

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
    int64 (jit.WriteCode(buf.ToArray()))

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
    int64 (jit.WriteCode(buf.ToArray()))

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
    int64 (jit.WriteCode(buf.ToArray()))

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
    int64 (jit.WriteCode(buf.ToArray()))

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
    int64 (jit.WriteCode(buf.ToArray()))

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
    int64 (jit.WriteCode(buf.ToArray()))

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
    int64 (jit.WriteCode(buf.ToArray()))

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
    int64 (jit.WriteCode(buf.ToArray()))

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
    int64 (jit.WriteCode(buf.ToArray()))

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
    int64 (jit.WriteCode(buf.ToArray()))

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
    int64 (jit.WriteCode(buf.ToArray()))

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
    int64 (jit.WriteCode(buf.ToArray()))

let compileJsFunctionCallMethodAdapter (jit: JitCompiler) : int64 =
    let fnApplyAddr = Js.Runtime.BuiltinRegistry.getAddress "fn_apply"
    let undefinedValue = uint64 (int64 Js.Value.Tagged.jsUndefined)
    let allocEndDisp = int ContextOffsets.AllocEnd - ContextSize
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)          // RBX = JsCall frame ptr
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)

    emitReloadAllocPtrForAdapter buf

    buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBX 16y)     // target function = method thisArg
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 24y)     // Function.prototype.call user argc

    // call() uses its first user argument as the target thisArg.
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    let jleNoThisPos = buf.Position
    buf.Emit(X64.jleRel32 0)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBX 32y)
    let jmpThisReadyPos = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let noThisPos = buf.Position
    patchRel32At buf (jleNoThisPos + 2) noThisPos
    buf.Emit(X64.movImm64 Reg.RSI undefinedValue)
    let thisReadyPos = buf.Position
    patchRel32At buf (jmpThisReadyPos + 1) thisReadyPos

    // Remaining user arguments become the fn_apply args array.
    buf.Emit(X64.movRegReg Reg.R8 Reg.RCX)
    buf.Emit(X64.subImm32 Reg.R8 1)
    buf.Emit(X64.cmpImm32 Reg.R8 0)
    let jleNoArgsPos = buf.Position
    buf.Emit(X64.jleRel32 0)

    // Inline dense array allocation: [header][capacity smi][arg0...].
    buf.Emit(X64.movRegReg Reg.R9 Reg.R12)           // R9 = array abs
    buf.Emit(X64.movRegReg Reg.R10 Reg.R8)
    buf.Emit(X64.shlImm Reg.R10 2)
    buf.Emit(X64.addImm32 Reg.R10 15)
    buf.Emit(andImm32 Reg.R10 -8)                    // R10 = align8(8 + argc * 4)
    buf.Emit(X64.movRegReg Reg.RAX Reg.R12)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R10)
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 allocEndDisp)
    buf.Emit(X64.cmpRegReg Reg.RAX Reg.R11)
    let jleAllocOkPos = buf.Position
    buf.Emit(X64.jleRel32 0)
    buf.Emit(X64.movImm64 Reg.RDX undefinedValue)
    let jmpArgsReadyFromAllocFailPos = buf.Position
    buf.Emit(X64.jmpRel32 0)

    let allocOkPos = buf.Position
    patchRel32At buf (jleAllocOkPos + 2) allocOkPos
    buf.Emit(X64.movRegReg Reg.RAX Reg.R8)
    buf.Emit(X64.shlImm Reg.RAX 16)
    buf.Emit(X64.orImm32 Reg.RAX 0x4204)
    buf.Emit(movMemDisp32Reg32 Reg.R9 0 Reg.RAX)
    buf.Emit(X64.movRegReg Reg.RAX Reg.R8)
    buf.Emit(X64.shlImm Reg.RAX 3)
    buf.Emit(X64.orImm32 Reg.RAX 1)
    buf.Emit(movMemDisp32Reg32 Reg.R9 4 Reg.RAX)

    buf.Emit(X64.xorRegReg Reg.R11 Reg.R11)          // i = 0
    let copyLoopPos = buf.Position
    buf.Emit(X64.cmpRegReg Reg.R8 Reg.R11)
    let jleCopyDonePos = buf.Position
    buf.Emit(X64.jleRel32 0)
    buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.RBX Reg.R11 8 40y) // source user arg i + 1
    buf.Emit(movMemSibDisp8Reg32 Reg.R9 Reg.R11 4 8y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R11 1)
    buf.Emit(X64.jmpRel32 (copyLoopPos - (buf.Position + 5)))
    let copyDonePos = buf.Position
    patchRel32At buf (jleCopyDonePos + 2) copyDonePos

    buf.Emit(X64.addRegReg Reg.R12 Reg.R10)
    emitPublishAllocPtrFromAdapter buf
    buf.Emit(X64.movRegReg Reg.RDX Reg.R9)
    buf.Emit(subRegReg Reg.RDX Reg.R14)              // args array heap offset
    let jmpArgsReadyFromBuiltPos = buf.Position
    buf.Emit(X64.jmpRel32 0)

    let noArgsPos = buf.Position
    patchRel32At buf (jleNoArgsPos + 2) noArgsPos
    buf.Emit(X64.movImm64 Reg.RDX undefinedValue)

    let argsReadyPos = buf.Position
    patchRel32At buf (jmpArgsReadyFromAllocFailPos + 1) argsReadyPos
    patchRel32At buf (jmpArgsReadyFromBuiltPos + 1) argsReadyPos

    emitPublishAllocPtrFromAdapter buf
    emitAdapterSaveR13BeforeRawArgs buf 3
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitAdapterRawCallAfterArgs buf fnApplyAddr 3
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    int64 (jit.WriteCode(buf.ToArray()))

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
    int64 (jit.WriteCode(buf.ToArray()))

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
    int64 (jit.WriteCode(buf.ToArray()))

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

    int64 (jit.WriteCode(buf.ToArray()))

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

        let codeAddr = int64 (jit.WriteCode(buf.ToArray()))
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

    let codeAddr = int64 (jit.WriteCode(buf.ToArray()))
    printfn "  compiled js_bind_adapter @ 0x%X" codeAddr
    codeAddr

/// Hand-assembled __fn_apply(fn, thisArg, argsArray) trampoline
/// Calls fn with thisArg as the JsCall 'this' slot and argsArray elements as arguments
/// Supports arbitrary argument count (dynamic JsCall frame setup)
let private compileFnApply (jit: JitCompiler) : int64 =
    let buf = CodeBuffer()
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    let entryRBPDisp = int ContextOffsets.EntryRBP - ContextSize
    let allowTransientNonCallable =
        System.Environment.GetEnvironmentVariable("JS_BASELINE_V3") = "1"
    let diagBadFnSentinel =
        System.Environment.GetEnvironmentVariable("JS_FN_APPLY_BADFN_SENTINEL") = "1"
    let diagOkSentinel =
        System.Environment.GetEnvironmentVariable("JS_FN_APPLY_OK_SENTINEL") = "1"
    let diagExceptionSentinel =
        System.Environment.GetEnvironmentVariable("JS_FN_APPLY_EXCEPTION_SENTINEL") = "1"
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
    // (`prototype`, etc.). Legacy positive companion Smis keep the old
    // convention: pass the closure as args[0].
    buf.Emit(X64.movImm64 Reg.R15 1UL)               // default legacy env arg = closure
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
    buf.Emit(X64.shrImm Reg.RAX 16)                  // slot count
    buf.Emit(X64.cmpImm32 Reg.RAX 4)
    let jbNoCallMetaPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x82uy; 0uy; 0uy; 0uy; 0uy |]) // JB .no_call_meta
    buf.Emit([| 0x48uy; 0x63uy; 0x46uy; 0x10uy |])   // movsxd rax, [rsi+16] call metadata
    emitDecodeClosureMetaFromRax ()
    let noCallMetaPos = buf.Position
    buf.PatchInt32(jbNoCallMetaPos + 2, noCallMetaPos - (jbNoCallMetaPos + 6))
    // Compatibility for closures produced before the call-metadata slot existed.
    buf.Emit([| 0x48uy; 0x63uy; 0x46uy; 0x08uy |])   // movsxd rax, [rsi+8] legacy companion metadata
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
    // Do not chase forwarded args arrays here for the same reason as closures above.
    buf.Emit([| 0x80uy; 0x38uy; 0x07uy |])            // cmp byte ptr [rax], 7
    let jeNoArgsForwardedPos = buf.Position
    buf.Emit(X64.jeRel32 0)                            // JE .no_args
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
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(callReg Reg.RSI)
    buf.Emit(X64.truncate32 Reg.RAX)
    if diagExceptionSentinel then
        let exceptionValueDisp = int ContextOffsets.ExceptionValue - ContextSize
        buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 exceptionValueDisp)
        buf.Emit(X64.truncate32 Reg.R11)
        buf.Emit(X64.cmpImm32 Reg.R11 0)
        let jeNoExceptionPos = buf.Position
        buf.Emit(X64.jeRel32 0)
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 999)))
        let noExceptionPos = buf.Position
        buf.PatchInt32(jeNoExceptionPos + 2, noExceptionPos - (jeNoExceptionPos + 6))
    if diagOkSentinel then
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 555)))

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
    buf.PatchInt32(jeNoArgsForwardedPos + 2, noArgsPos - (jeNoArgsForwardedPos + 6))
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
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(callReg Reg.RSI)
    buf.Emit(X64.truncate32 Reg.RAX)
    if diagExceptionSentinel then
        let exceptionValueDisp = int ContextOffsets.ExceptionValue - ContextSize
        buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 exceptionValueDisp)
        buf.Emit(X64.truncate32 Reg.R11)
        buf.Emit(X64.cmpImm32 Reg.R11 0)
        let jeNoExceptionPos = buf.Position
        buf.Emit(X64.jeRel32 0)
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 999)))
        let noExceptionPos = buf.Position
        buf.PatchInt32(jeNoExceptionPos + 2, noExceptionPos - (jeNoExceptionPos + 6))
    if diagOkSentinel then
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 555)))
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.subImm32 Reg.RSP 24)
    // See main call path above: refresh caller R12 from the authoritative context value.
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    // Jump to epilogue. Keep this rel32: fn_apply is hand-sized and grows as
    // guard paths are added, so a short jump can silently wrap into later code.
    buf.Emit(X64.jmpRel32 (epiloguePos - (buf.Position + 5)))

    // .bad_fn: non-callable/invalid fn input.
    // Baseline-v2 YouTube bring-up tolerated some transient bootstrap-time
    // non-callable values here by collapsing them to undefined rather than
    // aborting immediately. Keep that behavior on the v3 path so the page can
    // advance to the later real frontier.
    let badFnDefaultPos = buf.Position
    if diagBadFnSentinel then
        for (patchPos, sentinel) in badFnJumps do
            let labelPos = buf.Position
            buf.PatchInt32(patchPos + 2, labelPos - (patchPos + 6))
            buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi sentinel)))
            buf.Emit(X64.addImm32 Reg.RSP 8)
            buf.Emit(X64.pop Reg.R15)
            buf.Emit(X64.pop Reg.RBX)
            buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
            buf.Emit(X64.pop Reg.RBP)
            buf.Emit(X64.ret ())
    else
        for (patchPos, _) in badFnJumps do
            buf.PatchInt32(patchPos + 2, badFnDefaultPos - (patchPos + 6))
    if not diagBadFnSentinel && allowTransientNonCallable then
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    elif not diagBadFnSentinel then
        // Call typeErrorThrow trampoline with the non-callable value on the stack.
        let teAddr = Js.IR.LowCodeGen.getTypeErrorThrow()
        if teAddr <> 0L then
            let diagReasonAddr = uint64 (int64 Js.IR.LowCodeGen.typeErrorDiagBuf + 16L)
            let diagAuxAddr = uint64 (int64 Js.IR.LowCodeGen.typeErrorDiagBuf + 24L)
            buf.Emit(X64.movImm64 Reg.RDX diagReasonAddr)
            buf.Emit(X64.movImm64 Reg.RAX 3UL)
            buf.Emit(movMemReg Reg.RDX Reg.RAX)
            buf.Emit(X64.movImm64 Reg.RDX diagAuxAddr)
            buf.Emit(movMemReg Reg.RDX Reg.RBX)
            buf.Emit(X64.push Reg.RBX)  // push the fn value as argument
            buf.Emit(X64.movImm64 Reg.RAX (uint64 teAddr))
            buf.Emit(X64.callReg Reg.RAX)
            buf.Emit(X64.addImm32 Reg.RSP 8)
        buf.Emit(X64.movImm64 Reg.RAX 3UL)
    if not diagBadFnSentinel then
        buf.Emit(X64.jmpRel32 (epiloguePos - (buf.Position + 5)))

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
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
    buf.Emit(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
    buf.Emit(X64.callReg Reg.RAX)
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

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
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
    buf.Emit(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
    buf.Emit(X64.callReg Reg.RAX)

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

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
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
    buf.Emit(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
    buf.Emit(X64.callReg Reg.RAX)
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
    buf.Emit(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
    buf.Emit(X64.callReg Reg.RAX)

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

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    Js.Runtime.BuiltinRegistry.registerByAddress "invoke_accessor_getter" funcAddr 1
    printfn "  compiled invoke_accessor_getter (%d bytes) @ 0x%X" code.Length funcAddr
    funcAddr

/// Cached delegate for calling microtask closures from managed code
let mutable private microtaskCallerDelegate: CompiledFuncWithHeap option = None
let mutable private managedFnApplyCallerDelegate: CompiledFuncWithHeap option = None
let mutable private managedClosureCaller0Delegate: CompiledFuncWithHeap option = None
let mutable private managedClosureCaller1Delegate: CompiledFuncWithHeap option = None
let mutable private managedClosureCaller2Delegate: CompiledFuncWithHeap option = None
let mutable private managedMethodArrPushCallerDelegate: CompiledFuncWithHeap option = None
let mutable private managedMethodArrPopCallerDelegate: CompiledFuncWithHeap option = None
let mutable private managedMethodArrShiftCallerDelegate: CompiledFuncWithHeap option = None
let mutable private managedMethodArrUnshiftCallerDelegate: CompiledFuncWithHeap option = None
let mutable private managedMethodStrSplitCallerDelegate: CompiledFuncWithHeap option = None
let mutable private managedObjGetByNameCallerDelegate: CompiledFuncWithHeap option = None
let mutable private managedObjSetPropCallerDelegate: CompiledFuncWithHeap option = None
let mutable private managedObjSetByValCallerDelegate: CompiledFuncWithHeap option = None
let mutable private managedArrAllocCallerDelegate: CompiledFuncWithHeap option = None
let mutable private managedArrGetCallerDelegate: CompiledFuncWithHeap option = None
let mutable private managedArrSetCallerDelegate: CompiledFuncWithHeap option = None
let mutable private managedArrLenCallerDelegate: CompiledFuncWithHeap option = None
let mutable private managedInvokeAccessorGetterDelegate: CompiledFuncWithHeap option = None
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
    buf.Emit(callReg Reg.RSI)            // call closure

    // .skip (for invalid closure)
    let skipPos = buf.Position
    buf.PatchInt32(jnzSkipPos + 2, skipPos - (jnzSkipPos + 6))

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

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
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
    let patchCond (pos: int) (target: int) =
        buf.PatchInt32(pos + 2, target - (pos + 6))
    let patchJmp (pos: int) (target: int) =
        buf.PatchInt32(pos + 1, target - (pos + 5))
    let loopBackCondPatches = ResizeArray<int>()
    let loopBackJmpPatches = ResizeArray<int>()
    let doneCondPatches = ResizeArray<int>()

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

    buf.Emit(movRegMem Reg.RBX Reg.RDX)                 // callback heap offset
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RDX 16y)        // next node absolute pointer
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
    buf.Emit(X64.push Reg.RAX)                        // argsArray = undefined => no user args
    buf.Emit(X64.push Reg.RAX)                        // thisArg = undefined
    buf.Emit(X64.push Reg.RBX)                        // fn
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocDisp)
    buf.Emit(X64.movImm64 Reg.RAX fnApplyAddr)
    buf.Emit(callReg Reg.RAX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.subImm32 Reg.RSP baseStackBytes)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocDisp)
    let jmpLoopAfterCall = buf.Position
    buf.Emit(X64.jmpRel32 0)
    loopBackJmpPatches.Add(jmpLoopAfterCall)

    let donePos = buf.Position
    for pos in doneCondPatches do patchCond pos donePos
    for pos in loopBackCondPatches do patchCond pos loopPos
    for pos in loopBackJmpPatches do patchJmp pos loopPos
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

let private compileManagedClosureCaller (jit: JitCompiler) (arity: int) : int64 =
    let buf = CodeBuffer()
    let ctxSize = ContextSize
    let fnDisp = int ContextOffsets.AccessorGetterFn - ctxSize
    let thisDisp = int ContextOffsets.AccessorThisObj - ctxSize
    let arg0Disp = int ContextOffsets.AccessorSetterValue - ctxSize
    let arg1Disp = int ContextOffsets.AccessorSetterFn - ctxSize
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize
    let funcTableBase = uint64 (Js.Runtime.FuncTable.baseAddress())

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)

    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)
    buf.Emit(movRegMemDisp32 Reg.RBX Reg.R14 fnDisp)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 thisDisp)
    if arity >= 1 then buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 arg0Disp)
    if arity >= 2 then buf.Emit(movRegMemDisp32 Reg.R8 Reg.R14 arg1Disp)

    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)

    buf.Emit(X64.movRegReg Reg.RAX Reg.RBX)
    buf.Emit(andImm32 Reg.RAX 7)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jnzSkipPos = buf.Position
    buf.Emit(X64.jneRel32 0)
    buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)
    buf.Emit([| 0x80uy; 0x3Euy; 0x07uy |])
    buf.Emit([| 0x75uy; 0x0Buy |])
    buf.Emit(movReg32MemDisp8 Reg.RBX Reg.RSI 4y)
    buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)
    buf.Emit([| 0xEBuy; 0xF0uy |])
    buf.Emit([| 0x48uy; 0x63uy; 0x76uy; 0x04uy |])
    buf.Emit(andImm32 Reg.RSI -8)
    buf.Emit(X64.movImm64 Reg.RAX funcTableBase)
    buf.Emit(X64.addRegReg Reg.RSI Reg.RAX)
    buf.Emit(movRegMem Reg.RSI Reg.RSI)

    let pushBytes = (arity + 3) * 8
    buf.Emit(X64.movRegReg Reg.RAX Reg.R15)
    buf.Emit(X64.subImm32 Reg.RAX pushBytes)
    buf.Emit(andImm32 Reg.RAX 0xF)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jzPadPos = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.push Reg.RAX)
    let noPadPos = buf.Position
    buf.PatchInt32(jzPadPos + 2, noPadPos - (jzPadPos + 6))

    // JS values are 32-bit tagged payloads in 64-bit stack slots. Ensure the
    // high half is not stale when the callee reloads stack params as 64-bit.
    buf.Emit(X64.truncate32 Reg.RBX)
    buf.Emit(X64.truncate32 Reg.RCX)
    if arity >= 1 then buf.Emit(X64.truncate32 Reg.RDX)
    if arity >= 2 then buf.Emit(X64.truncate32 Reg.R8)
    if arity >= 2 then buf.Emit(X64.push Reg.R8)
    if arity >= 1 then buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (arity + 1)))
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(callReg Reg.RSI)
    buf.Emit(X64.truncate32 Reg.RAX)

    let skipPos = buf.Position
    buf.PatchInt32(jnzSkipPos + 2, skipPos - (jnzSkipPos + 6))

    // Do not rely on the callee preserving R15: JIT code uses its own internal
    // convention. Restore this trampoline's post-save stack position from RBP.
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.subImm32 Reg.RSP 40)

    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.pop Reg.RBX)
    // Callee may have advanced context[0]; reload authoritative alloc ptr.
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocDisp)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    let del = Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint funcAddr)
    match arity with
    | 0 -> managedClosureCaller0Delegate <- Some del
    | 1 -> managedClosureCaller1Delegate <- Some del
    | 2 -> managedClosureCaller2Delegate <- Some del
    | _ -> failwithf "Unsupported managed closure caller arity: %d" arity
    printfn "  compiled managed_closure_caller$arity=%d (%d bytes) @ 0x%X" arity code.Length funcAddr
    funcAddr

/// Managed-callable helper that reads fn/thisArg/argsArray from context and invokes fn_apply.
/// Uses AccessorGetterFn=this function, AccessorThisObj=thisArg, AccessorSetterValue=argsArray.
let private compileManagedFnApplyCaller (jit: JitCompiler) : int64 =
    let fnApplyAddr = Js.Runtime.BuiltinRegistry.getAddress "fn_apply"
    let buf = CodeBuffer()
    let ctxSize = ContextSize

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)

    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)

    let fnDisp = int ContextOffsets.AccessorGetterFn - ctxSize
    let thisDisp = int ContextOffsets.AccessorThisObj - ctxSize
    let argsDisp = int ContextOffsets.AccessorSetterValue - ctxSize
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize

    buf.Emit(movRegMemDisp32 Reg.RBX Reg.R14 fnDisp)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 thisDisp)
    buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 argsDisp)

    // Push builtin args for fn_apply: fn, thisArg, argsArray.
    // SysV requires RSP to be 16-byte aligned before CALL.  Entry RSP is
    // 8 mod 16 (post-CALL).  The 6 callee-saved pushes (48 bytes = 0 mod 16)
    // leave RSP at 8 mod 16; the 3 arg pushes (24 bytes = 8 mod 16) bring it
    // back to 0 mod 16 — exactly what SysV requires before the CALL.  An
    // earlier "pad push" was added under the mistaken belief that the
    // prologue ended 16-aligned; it actually misaligned RSP by 8 bytes,
    // which crashed libcoreclr's caller-saved XMM-spill thunk under deeper
    // recursive call chains (the MOVDQA at the helper expects RSP & 0xF = 0).
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 fnApplyAddr))
    buf.Emit(X64.callReg Reg.RAX)

    // Restore to the post-prologue stack shape directly from RBP instead of R15.
    // The downstream JS call path is not a safe place to depend on R15 preservation.
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.subImm32 Reg.RSP 40)
    // fn_apply may refresh the authoritative allocPtr in context while preserving
    // the caller's callee-saved R12. Reload it here instead of writing stale R12 back.
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocDisp)

    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    managedFnApplyCallerDelegate <- Some (Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint funcAddr))
    printfn "  compiled managed_fn_apply_caller (%d bytes) @ 0x%X" code.Length funcAddr
    funcAddr

let invokeFnApplyManaged (jit: JitCompiler) (fnBits: int64) (thisArgBits: int64) (argsArrayBits: int64) : int64 =
    Js.Runtime.ManagedBoundary.recordLegacyManagedToJitUse "Compile.invokeFnApplyManaged"
    let traceManagedToJit = System.Environment.GetEnvironmentVariable("JS_MANAGED_TO_JIT_TRACE") = "1"
    let fatalManagedToJit = System.Environment.GetEnvironmentVariable("JS_MANAGED_TO_JIT_FATAL") = "1"
    if traceManagedToJit || fatalManagedToJit then
        eprintfn "[managed-to-jit] invokeFnApplyManaged fn=0x%X this=0x%X args=0x%X" (uint64 fnBits) (uint64 thisArgBits) (uint64 argsArrayBits)
    if fatalManagedToJit then
        failwith "Managed-to-JIT invokeFnApplyManaged reached"
    let caller =
        match managedFnApplyCallerDelegate with
        | Some d -> d
        | None ->
            compileManagedFnApplyCaller jit |> ignore
            managedFnApplyCallerDelegate.Value
    let ftIdxNameHint (idx: int) =
        match ftIdxToName.TryGetValue(idx) with
        | true, n -> n
        | _ ->
            match savedDeferredLowNameByFtIdx.TryGetValue(idx) with
            | true, n -> n
            | _ ->
                match savedDeferredCfgNameByFtIdx.TryGetValue(idx) with
                | true, n -> n
                | _ ->
                    match Js.Compile.BaselineJIT3.tryGetTierUpFunctionInfo idx with
                    | Some info -> info.Name
                    | None -> "<unknown>"
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_APPLY") = "1" then
        let mutable traced = false
        if Js.Value.Tagged.isHeap (int32 fnBits) then
            let tag = int (Js.Value.Tagged.readHeapTagVal (int32 fnBits))
            if tag = 3 then
                let absPtr = nativeint (int64 (Js.Value.Tagged.heapBase) + fnBits)
                let funcIdxSmi = Marshal.ReadInt32(absPtr + 4n)
                let funcIdx = funcIdxSmi >>> 3
                let companionBits = int64 (Marshal.ReadInt32(absPtr + 8n))
                let nameBits = int64 (Marshal.ReadInt32(absPtr + 12n))
                let codeAddr = Js.Runtime.FuncTable.lookup funcIdx
                let codeLabel =
                    match findFuncLabelForAddress codeAddr with
                    | Some (label, _, _, _) -> label
                    | None -> "<nolabel>"
                let codeBytes =
                    try
                        [0..11]
                        |> List.map (fun i -> Marshal.ReadByte(nativeint codeAddr + nativeint i) |> int |> sprintf "%02X")
                        |> String.concat " "
                    with _ ->
                        "<byte-read-failed>"
                let describeBits (bits: int64) =
                    let raw = int32 bits
                    if raw = int32 Js.Value.Tagged.jsUndefined then "undefined"
                    elif raw = int32 Js.Value.Tagged.jsNull then "null"
                    elif Js.Value.Tagged.isSmi raw then sprintf "smi(%d)" (raw >>> 3)
                    elif Js.Value.Tagged.isHeap raw then
                        let htag = int (Js.Value.Tagged.readHeapTagVal raw)
                        if htag = 1 || htag = 2 then
                            try
                                sprintf "str(%s)" (Js.Runtime.LegacyManagedRuntime.valueToString (Js.Value.Tagged.JsValue.FromBits raw))
                            with _ -> sprintf "heap(tag=%d,bits=%d)" htag bits
                        else
                            sprintf "heap(tag=%d,bits=%d)" htag bits
                    else sprintf "raw(%d)" bits
                let describeArray (bits: int64) =
                    let raw = int32 bits
                    if Js.Value.Tagged.isHeap raw then
                        try
                            let abs = nativeint (int64 Js.Value.Tagged.heapBase + int64 raw)
                            let header = Marshal.ReadInt32(abs)
                            let htag = header &&& 0xFF
                            let len = (header >>> 16) &&& 0xFFFF
                            sprintf "tag=%d len=%d header=0x%X" htag len header
                        with _ -> "array-read-failed"
                    else "nonheap"
                eprintfn "[bre-apply] fn=%d funcIdx=%d name=%s label=%s code=0x%X bytes=%s this=%d args=%d argsMeta=%s companion=%s nameVal=%s"
                    fnBits funcIdx (ftIdxNameHint funcIdx) codeLabel codeAddr codeBytes thisArgBits argsArrayBits
                    (describeArray argsArrayBits) (describeBits companionBits) (describeBits nameBits)
                traced <- true
        if not traced then
            eprintfn "[bre-apply] fn=%d nonclosure this=%d args=%d" fnBits thisArgBits argsArrayBits
    let savedFn = readCtx64 (int ContextOffsets.AccessorGetterFn)
    let savedThis = readCtx64 (int ContextOffsets.AccessorThisObj)
    let savedArgs = readCtx64 (int ContextOffsets.AccessorSetterValue)
    let savedEntryRBP = readCtx64 (int ContextOffsets.EntryRBP)
    try
        writeCtx64 (int ContextOffsets.AccessorGetterFn) fnBits
        writeCtx64 (int ContextOffsets.AccessorThisObj) thisArgBits
        writeCtx64 (int ContextOffsets.AccessorSetterValue) argsArrayBits
        writeCtx64 (int ContextOffsets.ExceptionValue) 0L
        writeCtx64 (int ContextOffsets.EntryRBP) 0L
        let result = caller.Invoke(contextPtr)
        Js.Runtime.Heap.syncWithJitAllocPtr (readCtx (int ContextOffsets.AllocPtr))
        let exnVal = readCtx64 (int ContextOffsets.ExceptionValue)
        writeCtx64 (int ContextOffsets.EntryRBP) savedEntryRBP
        if exnVal <> 0L then int64 Js.Value.Tagged.jsUndefined else result
    finally
        writeCtx64 (int ContextOffsets.EntryRBP) savedEntryRBP
        writeCtx64 (int ContextOffsets.AccessorGetterFn) savedFn
        writeCtx64 (int ContextOffsets.AccessorThisObj) savedThis
        writeCtx64 (int ContextOffsets.AccessorSetterValue) savedArgs

let private createManagedArrayValue (items: int64 array) : int64 =
    let rootStart = Js.Runtime.Roots.pushTemporaryRoots items
    try
        let heap = Js.Runtime.Heap.get()
        let jitAllocPtr = Marshal.ReadInt64(Js.Runtime.Context.contextPtr)
        if jitAllocPtr > 0L then
            heap.SyncWithJitAllocPtr(nativeint jitAllocPtr)
        let rootedItems = Js.Runtime.Roots.readTemporaryRoots rootStart items.Length
        let ptr = heap.AllocRaw(8 + items.Length * 4)
        Marshal.WriteInt32(ptr, int32 (4L ||| (0x42L <<< 8) ||| (int64 items.Length <<< 16)))
        Marshal.WriteInt32(ptr + 4n, 0)
        for i = 0 to rootedItems.Length - 1 do
            Marshal.WriteInt32(ptr + nativeint (8 + i * 4), int32 rootedItems.[i])
        Marshal.WriteInt64(Js.Runtime.Context.contextPtr, int64 (heap.FreePtr()))
        int64 (int32 (int64 ptr - int64 Js.Value.Tagged.heapBase))
    finally
        Js.Runtime.Roots.popTemporaryRoots rootStart

let createManagedBoundFunctionValue
    (jit: JitCompiler)
    (fnBits: int64)
    (boundThisBits: int64)
    (boundArgs: int64 array)
    : int64 =
    let capturedFn = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue fnBits
    let capturedThis = Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue boundThisBits
    let capturedArgs = boundArgs |> Array.map Js.Runtime.LegacyManagedRuntime.normalizeForwardedHeapValue
    let codeAddr =
        registerJsCallTrampoline jit "bound" (fun frame ->
            let incomingCount = int (MethodFrame.argCount frame)
            let callArgs = Array.zeroCreate<int64> (capturedArgs.Length + incomingCount)
            Array.Copy(capturedArgs, callArgs, capturedArgs.Length)
            for i = 0 to incomingCount - 1 do
                callArgs.[capturedArgs.Length + i] <- MethodFrame.arg frame i
            let argsArrayBits = createManagedArrayValue callArgs
            invokeFnApplyManaged jit capturedFn capturedThis argsArrayBits)
    let funcIdx = Js.Runtime.FuncTable.register codeAddr
    let heap = Js.Runtime.Heap.get()
    let jitAllocPtr = Marshal.ReadInt64(Js.Runtime.Context.contextPtr)
    if jitAllocPtr > 0L then
        heap.SyncWithJitAllocPtr(nativeint jitAllocPtr)
    let ptr = heap.AllocRaw(16)
    Marshal.WriteInt32(ptr, int32 (3L ||| (0x42L <<< 8) ||| (3L <<< 16)))
    Marshal.WriteInt32(ptr + 4n, (funcIdx <<< 3) ||| 1)
    Marshal.WriteInt32(ptr + 8n, int32 Js.Value.Tagged.jsUndefined)
    Marshal.WriteInt32(ptr + 12n, 0)
    Marshal.WriteInt64(Js.Runtime.Context.contextPtr, int64 (heap.FreePtr()))
    int64 (int32 (int64 ptr - int64 Js.Value.Tagged.heapBase))

let invokeClosureCallManaged0 (jit: JitCompiler) (fnBits: int64) (thisArgBits: int64) : int64 =
    let caller =
        match managedClosureCaller0Delegate with
        | Some d -> d
        | None ->
            compileManagedClosureCaller jit 0 |> ignore
            managedClosureCaller0Delegate.Value
    let savedFn = readCtx64 (int ContextOffsets.AccessorGetterFn)
    let savedThis = readCtx64 (int ContextOffsets.AccessorThisObj)
    try
        writeCtx64 (int ContextOffsets.AccessorGetterFn) fnBits
        writeCtx64 (int ContextOffsets.AccessorThisObj) thisArgBits
        caller.Invoke(contextPtr)
    finally
        writeCtx64 (int ContextOffsets.AccessorGetterFn) savedFn
        writeCtx64 (int ContextOffsets.AccessorThisObj) savedThis

let invokeClosureCallManaged1 (jit: JitCompiler) (fnBits: int64) (thisArgBits: int64) (arg0Bits: int64) : int64 =
    let caller =
        match managedClosureCaller1Delegate with
        | Some d -> d
        | None ->
            compileManagedClosureCaller jit 1 |> ignore
            managedClosureCaller1Delegate.Value
    let savedFn = readCtx64 (int ContextOffsets.AccessorGetterFn)
    let savedThis = readCtx64 (int ContextOffsets.AccessorThisObj)
    let savedArg0 = readCtx64 (int ContextOffsets.AccessorSetterValue)
    try
        writeCtx64 (int ContextOffsets.AccessorGetterFn) fnBits
        writeCtx64 (int ContextOffsets.AccessorThisObj) thisArgBits
        writeCtx64 (int ContextOffsets.AccessorSetterValue) arg0Bits
        caller.Invoke(contextPtr)
    finally
        writeCtx64 (int ContextOffsets.AccessorGetterFn) savedFn
        writeCtx64 (int ContextOffsets.AccessorThisObj) savedThis
        writeCtx64 (int ContextOffsets.AccessorSetterValue) savedArg0

let invokeClosureCallManaged2 (jit: JitCompiler) (fnBits: int64) (thisArgBits: int64) (arg0Bits: int64) (arg1Bits: int64) : int64 =
    let caller =
        match managedClosureCaller2Delegate with
        | Some d -> d
        | None ->
            compileManagedClosureCaller jit 2 |> ignore
            managedClosureCaller2Delegate.Value
    let savedFn = readCtx64 (int ContextOffsets.AccessorGetterFn)
    let savedThis = readCtx64 (int ContextOffsets.AccessorThisObj)
    let savedArg0 = readCtx64 (int ContextOffsets.AccessorSetterValue)
    let savedArg1 = readCtx64 (int ContextOffsets.AccessorSetterFn)
    try
        writeCtx64 (int ContextOffsets.AccessorGetterFn) fnBits
        writeCtx64 (int ContextOffsets.AccessorThisObj) thisArgBits
        writeCtx64 (int ContextOffsets.AccessorSetterValue) arg0Bits
        writeCtx64 (int ContextOffsets.AccessorSetterFn) arg1Bits
        caller.Invoke(contextPtr)
    finally
        writeCtx64 (int ContextOffsets.AccessorGetterFn) savedFn
        writeCtx64 (int ContextOffsets.AccessorThisObj) savedThis
        writeCtx64 (int ContextOffsets.AccessorSetterValue) savedArg0
        writeCtx64 (int ContextOffsets.AccessorSetterFn) savedArg1

let invokeAccessorGetterManaged (jit: JitCompiler) : int64 =
    let caller =
        match managedInvokeAccessorGetterDelegate with
        | Some d -> d
        | None ->
            compileInvokeAccessorGetter jit |> ignore
            let addr = Js.Runtime.BuiltinRegistry.getAddress "invoke_accessor_getter"
            let d = Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint addr)
            managedInvokeAccessorGetterDelegate <- Some d
            d
    caller.Invoke(contextPtr)

do invokeAccessorGetterManagedRef <- Some invokeAccessorGetterManaged
do invokeClosureCallManaged0Ref <- Some invokeClosureCallManaged0
do invokeFnApplyManagedRef <- Some invokeFnApplyManaged
do invokeClosureCallManaged0Ref <- Some invokeClosureCallManaged0
do invokeClosureCallManaged1Ref <- Some invokeClosureCallManaged1

let invokeBridgeAddClassManaged (_jit: JitCompiler) (handleBits: int64) (classBits: int64) : int64 =
    domAddClassCallback handleBits classBits

let invokeBridgeHasClassManaged (_jit: JitCompiler) (handleBits: int64) (classBits: int64) : int64 =
    domHasClassCallback handleBits classBits

let invokeBridgeRemoveClassManaged (_jit: JitCompiler) (handleBits: int64) (classBits: int64) : int64 =
    domRemoveClassCallback handleBits classBits

let invokeBridgeToggleClassManaged (_jit: JitCompiler) (handleBits: int64) (classBits: int64) : int64 =
    domToggleClassCallback handleBits classBits

let invokeBridgeSetStyleManaged (_jit: JitCompiler) (handleBits: int64) (nameBits: int64) (valueBits: int64) : int64 =
    domSetStyleCallback handleBits nameBits valueBits

let invokeBridgeGetClassNameManaged (_jit: JitCompiler) (handleBits: int64) : int64 =
    domGetClassNameCallback handleBits

let invokeBridgeSetClassNameManaged (_jit: JitCompiler) (handleBits: int64) (classBits: int64) : int64 =
    domSetClassNameCallback handleBits classBits

let invokeBridgeGetTextContentManaged (_jit: JitCompiler) (handleBits: int64) : int64 =
    domGetTextContentCallback handleBits

let invokeBridgeSetTextContentManaged (_jit: JitCompiler) (handleBits: int64) (textBits: int64) : int64 =
    domSetTextContentCallback handleBits textBits

let invokeBridgeFirstChildManaged (_jit: JitCompiler) (handleBits: int64) : int64 =
    domGetFirstChildCallback handleBits

let invokeBridgeNextSiblingManaged (_jit: JitCompiler) (handleBits: int64) : int64 =
    domGetNextSiblingCallback handleBits

let invokeBridgeIsElementManaged (_jit: JitCompiler) (handleBits: int64) : int64 =
    domIsElementCallback handleBits

/// Managed-callable helper that reads arr/value from context and invokes method_arr_push.
/// Uses AccessorGetterFn=arr, AccessorThisObj=value.
let private compileManagedMethodArrPushCaller (jit: JitCompiler) : int64 =
    let pushAddr = Js.Runtime.BuiltinRegistry.getAddress "method_arr_push"
    let buf = CodeBuffer()
    let ctxSize = ContextSize

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)

    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)

    let arrDisp = int ContextOffsets.AccessorGetterFn - ctxSize
    let valueDisp = int ContextOffsets.AccessorThisObj - ctxSize
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize

    buf.Emit(movRegMemDisp32 Reg.R8 Reg.R14 arrDisp)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 valueDisp)

    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.push Reg.R8)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 pushAddr))
    buf.Emit(X64.callReg Reg.RAX)

    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocDisp)

    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    managedMethodArrPushCallerDelegate <- Some (Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint funcAddr))
    funcAddr

let invokeMethodArrPushManaged (jit: JitCompiler) (arrBits: int64) (valueBits: int64) : int64 =
    let caller =
        match managedMethodArrPushCallerDelegate with
        | Some d -> d
        | None ->
            compileManagedMethodArrPushCaller jit |> ignore
            managedMethodArrPushCallerDelegate.Value
    let savedArr = readCtx64 (int ContextOffsets.AccessorGetterFn)
    let savedValue = readCtx64 (int ContextOffsets.AccessorThisObj)
    try
        writeCtx64 (int ContextOffsets.AccessorGetterFn) arrBits
        writeCtx64 (int ContextOffsets.AccessorThisObj) valueBits
        caller.Invoke(contextPtr)
    finally
        writeCtx64 (int ContextOffsets.AccessorGetterFn) savedArr
        writeCtx64 (int ContextOffsets.AccessorThisObj) savedValue

do invokeMethodArrPushManagedRef <- Some invokeMethodArrPushManaged

/// Managed-callable helper that reads arr from context and invokes method_arr_pop.
let private compileManagedMethodArrPopCaller (jit: JitCompiler) : int64 =
    let popAddr = Js.Runtime.BuiltinRegistry.getAddress "method_arr_pop"
    let buf = CodeBuffer()
    let ctxSize = ContextSize

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)

    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)

    let arrDisp = int ContextOffsets.AccessorGetterFn - ctxSize
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize

    buf.Emit(movRegMemDisp32 Reg.R8 Reg.R14 arrDisp)

    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(X64.push Reg.R8)
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 popAddr))
    buf.Emit(X64.callReg Reg.RAX)

    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocDisp)

    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    managedMethodArrPopCallerDelegate <- Some (Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint funcAddr))
    funcAddr

let invokeMethodArrPopManaged (jit: JitCompiler) (arrBits: int64) : int64 =
    let caller =
        match managedMethodArrPopCallerDelegate with
        | Some d -> d
        | None ->
            compileManagedMethodArrPopCaller jit |> ignore
            managedMethodArrPopCallerDelegate.Value
    let savedArr = readCtx64 (int ContextOffsets.AccessorGetterFn)
    try
        writeCtx64 (int ContextOffsets.AccessorGetterFn) arrBits
        caller.Invoke(contextPtr)
    finally
        writeCtx64 (int ContextOffsets.AccessorGetterFn) savedArr

/// Managed-callable helper that reads arr from context and invokes method_arr_shift.
let private compileManagedMethodArrShiftCaller (jit: JitCompiler) : int64 =
    let shiftAddr = Js.Runtime.BuiltinRegistry.getAddress "method_arr_shift"
    let buf = CodeBuffer()
    let ctxSize = ContextSize

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)

    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)

    let arrDisp = int ContextOffsets.AccessorGetterFn - ctxSize
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize

    buf.Emit(movRegMemDisp32 Reg.R8 Reg.R14 arrDisp)

    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(X64.push Reg.R8)
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 shiftAddr))
    buf.Emit(X64.callReg Reg.RAX)

    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocDisp)

    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    managedMethodArrShiftCallerDelegate <- Some (Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint funcAddr))
    funcAddr

let invokeMethodArrShiftManaged (jit: JitCompiler) (arrBits: int64) : int64 =
    let caller =
        match managedMethodArrShiftCallerDelegate with
        | Some d -> d
        | None ->
            compileManagedMethodArrShiftCaller jit |> ignore
            managedMethodArrShiftCallerDelegate.Value
    let savedArr = readCtx64 (int ContextOffsets.AccessorGetterFn)
    try
        writeCtx64 (int ContextOffsets.AccessorGetterFn) arrBits
        caller.Invoke(contextPtr)
    finally
        writeCtx64 (int ContextOffsets.AccessorGetterFn) savedArr

/// Managed-callable helper that reads str/sep from context and invokes method_str_split.
let private compileManagedMethodStrSplitCaller (jit: JitCompiler) : int64 =
    let splitAddr = Js.Runtime.BuiltinRegistry.getAddress "method_str_split"
    let buf = CodeBuffer()
    let ctxSize = ContextSize

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)

    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)

    let strDisp = int ContextOffsets.AccessorGetterFn - ctxSize
    let sepDisp = int ContextOffsets.AccessorThisObj - ctxSize
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize

    buf.Emit(movRegMemDisp32 Reg.R8 Reg.R14 strDisp)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 sepDisp)

    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.push Reg.R8)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 splitAddr))
    buf.Emit(X64.callReg Reg.RAX)

    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)
    buf.Emit(movMemDisp32Reg Reg.R14 allocDisp Reg.R12)

    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    managedMethodStrSplitCallerDelegate <- Some (Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint funcAddr))
    funcAddr

let invokeMethodStrSplitManaged (jit: JitCompiler) (strBits: int64) (sepBits: int64) : int64 =
    let caller =
        match managedMethodStrSplitCallerDelegate with
        | Some d -> d
        | None ->
            compileManagedMethodStrSplitCaller jit |> ignore
            managedMethodStrSplitCallerDelegate.Value
    let savedStr = readCtx64 (int ContextOffsets.AccessorGetterFn)
    let savedSep = readCtx64 (int ContextOffsets.AccessorThisObj)
    try
        writeCtx64 (int ContextOffsets.AccessorGetterFn) strBits
        writeCtx64 (int ContextOffsets.AccessorThisObj) sepBits
        caller.Invoke(contextPtr)
    finally
        writeCtx64 (int ContextOffsets.AccessorGetterFn) savedStr
        writeCtx64 (int ContextOffsets.AccessorThisObj) savedSep

/// Managed-callable helper that reads arr/value from context and invokes method_arr_unshift.
let private compileManagedMethodArrUnshiftCaller (jit: JitCompiler) : int64 =
    let unshiftAddr = Js.Runtime.BuiltinRegistry.getAddress "method_arr_unshift"
    let buf = CodeBuffer()
    let ctxSize = ContextSize

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)

    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)

    let arrDisp = int ContextOffsets.AccessorGetterFn - ctxSize
    let valueDisp = int ContextOffsets.AccessorThisObj - ctxSize
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize

    buf.Emit(movRegMemDisp32 Reg.R8 Reg.R14 arrDisp)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 valueDisp)

    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.push Reg.R8)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 unshiftAddr))
    buf.Emit(X64.callReg Reg.RAX)

    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)
    buf.Emit(movMemDisp32Reg Reg.R14 allocDisp Reg.R12)

    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    managedMethodArrUnshiftCallerDelegate <- Some (Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint funcAddr))
    funcAddr

let invokeMethodArrUnshiftManaged (jit: JitCompiler) (arrBits: int64) (valueBits: int64) : int64 =
    let caller =
        match managedMethodArrUnshiftCallerDelegate with
        | Some d -> d
        | None ->
            compileManagedMethodArrUnshiftCaller jit |> ignore
            managedMethodArrUnshiftCallerDelegate.Value
    let savedArr = readCtx64 (int ContextOffsets.AccessorGetterFn)
    let savedValue = readCtx64 (int ContextOffsets.AccessorThisObj)
    try
        writeCtx64 (int ContextOffsets.AccessorGetterFn) arrBits
        writeCtx64 (int ContextOffsets.AccessorThisObj) valueBits
        caller.Invoke(contextPtr)
    finally
        writeCtx64 (int ContextOffsets.AccessorGetterFn) savedArr
        writeCtx64 (int ContextOffsets.AccessorThisObj) savedValue

let private compileManagedObjGetByNameCaller (jit: JitCompiler) : int64 =
    let getAddr = Js.Runtime.BuiltinRegistry.getAddress "obj_get_by_name"
    let buf = CodeBuffer()
    let ctxSize = ContextSize

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)

    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)

    let objDisp = int ContextOffsets.AccessorGetterFn - ctxSize
    let nameDisp = int ContextOffsets.AccessorThisObj - ctxSize
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize

    buf.Emit(movRegMemDisp32 Reg.R8 Reg.R14 objDisp)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 nameDisp)

    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.push Reg.R8)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 getAddr))
    buf.Emit(X64.callReg Reg.RAX)

    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)
    buf.Emit(movMemDisp32Reg Reg.R14 allocDisp Reg.R12)

    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    managedObjGetByNameCallerDelegate <- Some (Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint funcAddr))
    funcAddr

let invokeObjGetByNameManaged (jit: JitCompiler) (objBits: int64) (nameBits: int64) : int64 =
    let caller =
        match managedObjGetByNameCallerDelegate with
        | Some d -> d
        | None ->
            compileManagedObjGetByNameCaller jit |> ignore
            managedObjGetByNameCallerDelegate.Value
    let savedObj = readCtx64 (int ContextOffsets.AccessorGetterFn)
    let savedName = readCtx64 (int ContextOffsets.AccessorThisObj)
    try
        writeCtx64 (int ContextOffsets.AccessorGetterFn) objBits
        writeCtx64 (int ContextOffsets.AccessorThisObj) nameBits
        caller.Invoke(contextPtr)
    finally
        writeCtx64 (int ContextOffsets.AccessorGetterFn) savedObj
        writeCtx64 (int ContextOffsets.AccessorThisObj) savedName

let mutable private managedObjGetByValCallerDelegate: CompiledFuncWithHeap option = None

let private compileManagedObjGetByValCaller (jit: JitCompiler) : int64 =
    let getAddr = Js.Runtime.BuiltinRegistry.getAddress "obj_get_by_val"
    let buf = CodeBuffer()
    let ctxSize = ContextSize

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)

    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)

    let objDisp = int ContextOffsets.AccessorGetterFn - ctxSize
    let keyDisp = int ContextOffsets.AccessorThisObj - ctxSize
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize

    buf.Emit(movRegMemDisp32 Reg.R8 Reg.R14 objDisp)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 keyDisp)

    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.push Reg.R8)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 getAddr))
    buf.Emit(X64.callReg Reg.RAX)

    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)
    buf.Emit(movMemDisp32Reg Reg.R14 allocDisp Reg.R12)

    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    managedObjGetByValCallerDelegate <- Some (Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint funcAddr))
    funcAddr

let invokeObjGetByValManaged (jit: JitCompiler) (objBits: int64) (keyBits: int64) : int64 =
    let caller =
        match managedObjGetByValCallerDelegate with
        | Some d -> d
        | None ->
            compileManagedObjGetByValCaller jit |> ignore
            managedObjGetByValCallerDelegate.Value
    let savedObj = readCtx64 (int ContextOffsets.AccessorGetterFn)
    let savedKey = readCtx64 (int ContextOffsets.AccessorThisObj)
    try
        writeCtx64 (int ContextOffsets.AccessorGetterFn) objBits
        writeCtx64 (int ContextOffsets.AccessorThisObj) keyBits
        caller.Invoke(contextPtr)
    finally
        writeCtx64 (int ContextOffsets.AccessorGetterFn) savedObj
        writeCtx64 (int ContextOffsets.AccessorThisObj) savedKey

let private compileManagedObjSetPropCaller (jit: JitCompiler) : int64 =
    let setAddr = Js.Runtime.BuiltinRegistry.getAddress "obj_set_prop"
    let buf = CodeBuffer()
    let ctxSize = ContextSize

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)

    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)

    let objDisp = int ContextOffsets.AccessorGetterFn - ctxSize
    let nameDisp = int ContextOffsets.AccessorThisObj - ctxSize
    let valueDisp = int ContextOffsets.AccessorSetterValue - ctxSize
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize

    buf.Emit(movRegMemDisp32 Reg.R8 Reg.R14 objDisp)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 nameDisp)
    buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 valueDisp)

    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.push Reg.R8)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 setAddr))
    buf.Emit(X64.callReg Reg.RAX)

    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)
    buf.Emit(movMemDisp32Reg Reg.R14 allocDisp Reg.R12)

    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    managedObjSetPropCallerDelegate <- Some (Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint funcAddr))
    funcAddr

let invokeObjSetPropManaged (jit: JitCompiler) (objBits: int64) (nameBits: int64) (valueBits: int64) : int64 =
    let caller =
        match managedObjSetPropCallerDelegate with
        | Some d -> d
        | None ->
            compileManagedObjSetPropCaller jit |> ignore
            managedObjSetPropCallerDelegate.Value
    let savedObj = readCtx64 (int ContextOffsets.AccessorGetterFn)
    let savedName = readCtx64 (int ContextOffsets.AccessorThisObj)
    let savedValue = readCtx64 (int ContextOffsets.AccessorSetterValue)
    try
        writeCtx64 (int ContextOffsets.AccessorGetterFn) objBits
        writeCtx64 (int ContextOffsets.AccessorThisObj) nameBits
        writeCtx64 (int ContextOffsets.AccessorSetterValue) valueBits
        caller.Invoke(contextPtr)
    finally
        writeCtx64 (int ContextOffsets.AccessorGetterFn) savedObj
        writeCtx64 (int ContextOffsets.AccessorThisObj) savedName
        writeCtx64 (int ContextOffsets.AccessorSetterValue) savedValue

let private compileManagedObjSetByValCaller (jit: JitCompiler) : int64 =
    let setAddr = Js.Runtime.BuiltinRegistry.getAddress "obj_set_by_val"
    let buf = CodeBuffer()
    let ctxSize = ContextSize

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)

    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)

    let objDisp = int ContextOffsets.AccessorGetterFn - ctxSize
    let keyDisp = int ContextOffsets.AccessorThisObj - ctxSize
    let valueDisp = int ContextOffsets.AccessorSetterValue - ctxSize
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize

    buf.Emit(movRegMemDisp32 Reg.R8 Reg.R14 objDisp)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 keyDisp)
    buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 valueDisp)

    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.push Reg.R8)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 setAddr))
    buf.Emit(X64.callReg Reg.RAX)

    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)
    buf.Emit(movMemDisp32Reg Reg.R14 allocDisp Reg.R12)

    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    managedObjSetByValCallerDelegate <- Some (Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint funcAddr))
    funcAddr

let invokeObjSetByValManaged (jit: JitCompiler) (objBits: int64) (keyBits: int64) (valueBits: int64) : int64 =
    let caller =
        match managedObjSetByValCallerDelegate with
        | Some d -> d
        | None ->
            compileManagedObjSetByValCaller jit |> ignore
            managedObjSetByValCallerDelegate.Value
    let savedObj = readCtx64 (int ContextOffsets.AccessorGetterFn)
    let savedKey = readCtx64 (int ContextOffsets.AccessorThisObj)
    let savedValue = readCtx64 (int ContextOffsets.AccessorSetterValue)
    try
        writeCtx64 (int ContextOffsets.AccessorGetterFn) objBits
        writeCtx64 (int ContextOffsets.AccessorThisObj) keyBits
        writeCtx64 (int ContextOffsets.AccessorSetterValue) valueBits
        caller.Invoke(contextPtr)
    finally
        writeCtx64 (int ContextOffsets.AccessorGetterFn) savedObj
        writeCtx64 (int ContextOffsets.AccessorThisObj) savedKey
        writeCtx64 (int ContextOffsets.AccessorSetterValue) savedValue

do invokeObjSetByValManagedRef <- Some invokeObjSetByValManaged

let private compileManagedArrAllocCaller (jit: JitCompiler) : int64 =
    let allocAddr = Js.Runtime.BuiltinRegistry.getAddress "arr_alloc"
    let buf = CodeBuffer()
    let ctxSize = ContextSize

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)

    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)

    let lenDisp = int ContextOffsets.AccessorGetterFn - ctxSize
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize

    buf.Emit(movRegMemDisp32 Reg.R8 Reg.R14 lenDisp)

    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.push Reg.R8)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 allocAddr))
    buf.Emit(X64.callReg Reg.RAX)

    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)
    buf.Emit(movMemDisp32Reg Reg.R14 allocDisp Reg.R12)

    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    managedArrAllocCallerDelegate <- Some (Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint funcAddr))
    funcAddr

let invokeArrAllocManaged (jit: JitCompiler) (length: int) : int64 =
    let caller =
        match managedArrAllocCallerDelegate with
        | Some d -> d
        | None ->
            compileManagedArrAllocCaller jit |> ignore
            managedArrAllocCallerDelegate.Value
    let savedLen = readCtx64 (int ContextOffsets.AccessorGetterFn)
    let lenBits = int64 (Js.Value.Tagged.mkSmi length)
    try
        writeCtx64 (int ContextOffsets.AccessorGetterFn) lenBits
        caller.Invoke(contextPtr)
    finally
        writeCtx64 (int ContextOffsets.AccessorGetterFn) savedLen

let private compileManagedArrGetCaller (jit: JitCompiler) : int64 =
    let getAddr =
        match rawArrGetBuiltinAddr with
        | Some addr -> addr
        | None -> Js.Runtime.BuiltinRegistry.getAddress "arr_get"
    let buf = CodeBuffer()
    let ctxSize = ContextSize

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)

    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)

    let arrDisp = int ContextOffsets.AccessorGetterFn - ctxSize
    let idxDisp = int ContextOffsets.AccessorThisObj - ctxSize
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize

    buf.Emit(movRegMemDisp32 Reg.R8 Reg.R14 arrDisp)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 idxDisp)

    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.push Reg.R8)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 getAddr))
    buf.Emit(X64.callReg Reg.RAX)

    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)
    buf.Emit(movMemDisp32Reg Reg.R14 allocDisp Reg.R12)

    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    managedArrGetCallerDelegate <- Some (Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint funcAddr))
    funcAddr

let invokeArrGetManaged (jit: JitCompiler) (arrBits: int64) (index: int) : int64 =
    let caller =
        match managedArrGetCallerDelegate with
        | Some d -> d
        | None ->
            compileManagedArrGetCaller jit |> ignore
            managedArrGetCallerDelegate.Value
    let savedArr = readCtx64 (int ContextOffsets.AccessorGetterFn)
    let savedIdx = readCtx64 (int ContextOffsets.AccessorThisObj)
    let idxBits = int64 (Js.Value.Tagged.mkSmi index)
    try
        writeCtx64 (int ContextOffsets.AccessorGetterFn) arrBits
        writeCtx64 (int ContextOffsets.AccessorThisObj) idxBits
        caller.Invoke(contextPtr)
    finally
        writeCtx64 (int ContextOffsets.AccessorGetterFn) savedArr
        writeCtx64 (int ContextOffsets.AccessorThisObj) savedIdx
do invokeArrGetManagedRef <- Some invokeArrGetManaged
do invokeArrAllocManagedRef <- Some invokeArrAllocManaged

let private compileManagedArrSetCaller (jit: JitCompiler) : int64 =
    let setAddr =
        match rawArrSetBuiltinAddr with
        | Some addr -> addr
        | None -> Js.Runtime.BuiltinRegistry.getAddress "arr_set"
    let buf = CodeBuffer()
    let ctxSize = ContextSize

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)

    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)

    let arrDisp = int ContextOffsets.AccessorGetterFn - ctxSize
    let idxDisp = int ContextOffsets.AccessorThisObj - ctxSize
    let valueDisp = int ContextOffsets.AccessorSetterValue - ctxSize
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize

    buf.Emit(movRegMemDisp32 Reg.R8 Reg.R14 arrDisp)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 idxDisp)
    buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 valueDisp)

    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.push Reg.R8)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 setAddr))
    buf.Emit(X64.callReg Reg.RAX)

    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)
    buf.Emit(movMemDisp32Reg Reg.R14 allocDisp Reg.R12)

    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    managedArrSetCallerDelegate <- Some (Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint funcAddr))
    funcAddr

let invokeArrSetManaged (jit: JitCompiler) (arrBits: int64) (index: int) (valueBits: int64) : int64 =
    let caller =
        match managedArrSetCallerDelegate with
        | Some d -> d
        | None ->
            compileManagedArrSetCaller jit |> ignore
            managedArrSetCallerDelegate.Value
    let savedArr = readCtx64 (int ContextOffsets.AccessorGetterFn)
    let savedIdx = readCtx64 (int ContextOffsets.AccessorThisObj)
    let savedValue = readCtx64 (int ContextOffsets.AccessorSetterValue)
    let idxBits = int64 (Js.Value.Tagged.mkSmi index)
    try
        writeCtx64 (int ContextOffsets.AccessorGetterFn) arrBits
        writeCtx64 (int ContextOffsets.AccessorThisObj) idxBits
        writeCtx64 (int ContextOffsets.AccessorSetterValue) valueBits
        caller.Invoke(contextPtr)
    finally
        writeCtx64 (int ContextOffsets.AccessorGetterFn) savedArr
        writeCtx64 (int ContextOffsets.AccessorThisObj) savedIdx
        writeCtx64 (int ContextOffsets.AccessorSetterValue) savedValue
do invokeArrSetManagedRef <- Some invokeArrSetManaged

let private compileManagedArrLenCaller (jit: JitCompiler) : int64 =
    let lengthAddr =
        match rawArrLenBuiltinAddr with
        | Some addr -> addr
        | None -> Js.Runtime.BuiltinRegistry.getAddress "arr_len_smi"
    let buf = CodeBuffer()
    let ctxSize = ContextSize

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)

    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)

    let valueDisp = int ContextOffsets.AccessorGetterFn - ctxSize
    let allocDisp = int ContextOffsets.AllocPtr - ctxSize

    buf.Emit(movRegMemDisp32 Reg.R8 Reg.R14 valueDisp)

    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.push Reg.R8)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 lengthAddr))
    buf.Emit(X64.callReg Reg.RAX)

    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)
    buf.Emit(movMemDisp32Reg Reg.R14 allocDisp Reg.R12)

    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    managedArrLenCallerDelegate <- Some (Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint funcAddr))
    funcAddr

let invokeArrLenManaged (jit: JitCompiler) (valueBits: int64) : int64 =
    let caller =
        match managedArrLenCallerDelegate with
        | Some d -> d
        | None ->
            compileManagedArrLenCaller jit |> ignore
            managedArrLenCallerDelegate.Value
    let savedValue = readCtx64 (int ContextOffsets.AccessorGetterFn)
    try
        writeCtx64 (int ContextOffsets.AccessorGetterFn) valueBits
        caller.Invoke(contextPtr)
    finally
        writeCtx64 (int ContextOffsets.AccessorGetterFn) savedValue

let resetProcessLocalRuntimeAdaptersForTesting () =
    rawArrGetBuiltinAddr <- None
    rawArrSetBuiltinAddr <- None
    rawArrLenBuiltinAddr <- None
    numToStrDelegate <- null
    numToStrTrampolineAddr <- 0L
    dynCompileJit <- None
    dynCompileDelegate <- null
    dynCompileCache <- System.Collections.Generic.Dictionary<string, CompiledFuncWithHeap>()
    dynCompileNoopFactory <- None
    dynImportDelegate <- null
    moduleCache.Clear()
    baselineV3OsrEnterDelegate <- null
    baselineV3AwaitTraceDelegate <- null
    baselineV3PromiseStateDelegate <- null
    baselineV3PromiseCreateDelegate <- null
    baselineV3OsrMicrotaskDelegate <- null
    baselineV3OsrJit <- None
    baselineV3OsrMicrotaskFuncIdx <- None
    osrEnterCount <- 0L
    microtaskCallerDelegate <- None
    managedFnApplyCallerDelegate <- None
    managedClosureCaller0Delegate <- None
    managedClosureCaller1Delegate <- None
    managedClosureCaller2Delegate <- None
    managedMethodArrPushCallerDelegate <- None
    managedMethodArrPopCallerDelegate <- None
    managedMethodArrShiftCallerDelegate <- None
    managedMethodArrUnshiftCallerDelegate <- None
    managedMethodStrSplitCallerDelegate <- None
    managedObjGetByNameCallerDelegate <- None
    managedObjSetPropCallerDelegate <- None
    managedObjSetByValCallerDelegate <- None
    managedArrAllocCallerDelegate <- None
    managedArrGetCallerDelegate <- None
    managedArrSetCallerDelegate <- None
    managedArrLenCallerDelegate <- None
    managedInvokeAccessorGetterDelegate <- None
    nativeMicrotaskCheckpointDelegate <- None
    nativeMicrotaskCheckpointBuiltinAddr <- None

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
    buf.Emit(X64.movImm64 Reg.RAX (uint64 gcCollectAddr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    int64 (jit.WriteCode(buf.ToArray()))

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
    testLetRecPipeline () |> ignore
    compileSingleBuiltin jit (createStringHashValueBuiltin()) 1 |> ignore
    registerObjGetByNameMarkers()
    compileSingleBuiltin jit (createDynPropGetBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createDynPropSetDirectBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjGetShapeChainBuiltin ctxAddr) 4 |> ignore
    compileSingleBuiltin jit (createObjGetProtoByNameBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjGetArrayByNameBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropProtoWriteBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropExistingBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropProtoSetterBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropFrontBuiltin ctxAddr) 3 |> ignore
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
    compileSingleBuiltin jit (createObjSetNamedObjectPropBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjGetFunctionPrototypeBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createObjGetFunctionFallbackByHashBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjGetFunctionCompanionByHashBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjGetFunctionByNameBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjGetByHashBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createNameSymbolTryFindByStringBuiltin ctxAddr) 1 |> ignore
    let objGetByNameAddr = compileSingleBuiltin jit (createObjGetByNameBuiltin ctxAddr) 2
    compileSingleBuiltin jit (createDynPropSetBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjGetByValBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createJsInBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createJsInstanceOfBuiltin()) 2 |> ignore
    compileSingleBuiltin jit (createLookupPropertyDirectBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createHasOwnPropertyLookupBuiltin ctxAddr) 2 |> ignore
    compileICSlowPath jit ctxAddr |> ignore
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
    compileSingleBuiltin jit (createJsObjectAssignBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjValuesBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createObjEntriesBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createObjSymbolKeysBuiltin ctxAddr) 1 |> ignore
    let objSetPropFlagsAddr = compileSingleBuiltin jit (createObjSetPropFlagsBuiltin ctxAddr) 3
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
        for b in createBaselineV3NamedAccessBuiltins objGetByNameAddr objSetPropAddr proxyPrepareGetCallAddr proxyPrepareSetCallAddr fnApplyAddr invokeAccessorGetterAddr invokeAccessorSetterAddr do
            yield (b, List.length b.Parameters)
    ]
    compileManagedFnApplyCaller jit |> ignore
    initEventLoopBoundary jit
    // Compile to_primitive_string (walks prototype chain, returns toString closure or 0)
    let toPrimStrAddr = compileSingleBuiltin jit (createToPrimitiveStringBuiltin ctxAddr) 1
    // Set toPrimStr address in LowCodeGen for JsAdd slow path to call directly
    Js.IR.LowCodeGen.setToPrimStr toPrimStrAddr
    // Compile to_primitive_number (walks prototype chain, returns valueOf closure or 0)
    let toPrimNumAddr = compileSingleBuiltin jit (createToPrimitiveNumberBuiltin ctxAddr) 1
    Js.IR.LowCodeGen.setToPrimNum toPrimNumAddr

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

let initHeapState () =
    // Initialize the JS heap if not already done
    if Js.Runtime.Heap.globalHeap.IsNone then
        Js.Runtime.Heap.initDefault()
    let heap = Js.Runtime.Heap.get()
    // Migrate context to heap's context prefix (immediately before heap memory)
    // After this, contextPtr = heap.ContextBase = heapBase - 192
    migrateContextToHeap heap.ContextBase
    Js.Object.JsObject.contextBaseAddr <- heap.ContextBase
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
    // Float-to-string trampoline (may be 0 if not yet initialized; set by Program.fs after initNumToStrTrampoline)
    writeCtx64 (int ContextOffsets.NumToStrFuncPtr) numToStrTrampolineAddr
    Js.Runtime.Roots.registerGlobalStoreAsGcRoots()

/// Initialize heap state for a specific tab's heap and shape table.
/// Used by JsTabContext to set up a new tab's context without affecting global state.
let initHeapStateForTab (heap: Js.Runtime.Heap.Heap) (stBase: int64) =
    // Point context at this heap's context prefix
    migrateContextToHeap heap.ContextBase
    Js.Object.JsObject.contextBaseAddr <- heap.ContextBase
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
    writeCtx64 (int ContextOffsets.NumToStrFuncPtr) numToStrTrampolineAddr
    Js.Runtime.Roots.registerGlobalStoreAsGcRoots()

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
    // GC root spill frames also live on the JIT thread stack. Never let a new
    // JIT invocation inherit a pointer into a previous thread's dead stack.
    writeCtx64 (int ContextOffsets.GcRootSpillBase) 0L
    writeCtx64 (int ContextOffsets.GcRootSpillCount) 0L
    // Accessor/proxy dispatch state is scratch for the currently executing property
    // operation. It must not leak across top-level script invocations.
    writeCtx64 (int ContextOffsets.AccessorGetterFn) 0L
    writeCtx64 (int ContextOffsets.AccessorThisObj) 0L
    writeCtx64 (int ContextOffsets.AccessorSetterFn) 0L
    writeCtx64 (int ContextOffsets.AccessorSetterThisObj) 0L
    writeCtx64 (int ContextOffsets.AccessorSetterValue) 0L
    writeCtx64 (int ContextOffsets.ProxyTarget) 0L
    writeCtx64 (int ContextOffsets.ProxyPropKey) 0L
    writeCtx64 (int ContextOffsets.ProxyReceiver) 0L

    // Run JIT code on a thread with a large stack to avoid stack overflow
    // from deeply nested closure calls (bridge prelude has 1MB+ frame)
    let mutable result = 0L
    let mutable jitException : exn = null
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let traceJitExec =
        System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_JIT_EXEC") = "1"
    let perfStart =
        if traceJitExec then Js.Runtime.Builtins.readBuiltinPerfCounters ()
        else Unchecked.defaultof<Js.Runtime.Builtins.BuiltinPerfSnapshot>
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
                // Drain the microtask queue on THIS thread before exiting:
                // JS is single-threaded, so each Promise.then / queueMicrotask
                // callback runs via the existing managed→JIT trampoline on the
                // same JIT stack we just used.  No new threads, no thread.Join
                // hops — those caused the YT browse deadlock (unbounded join
                // per microtask).
                try
                    let drained = drainMicrotasksBounded 10000
                    if traceJitExec then eprintfn "[jit-thread] drained %d microtasks for %s after %dms" drained label sw.ElapsedMilliseconds
                with mtEx ->
                    eprintfn "[JIT-CRASH] Exception draining microtasks: %s (%s)" mtEx.Message (mtEx.GetType().Name)
                    eprintfn "[JIT-CRASH] %s" mtEx.StackTrace
                if traceJitExec then eprintfn "[jit-thread] exiting for %s at %dms" label sw.ElapsedMilliseconds
            with ex ->
                eprintfn "[JIT-CRASH] Exception in JIT thread: %s (%s)" ex.Message (ex.GetType().Name)
                eprintfn "[JIT-CRASH] %s" ex.StackTrace
                jitException <- ex),
        jitExecutionThreadStackSize)
    thread.Start()
    let mutable reportedLongRun = false
    while not (thread.Join(1000)) do
        reportedLongRun <- true
        if traceJitExec then
            let perfNow = Js.Runtime.Builtins.readBuiltinPerfCounters ()
            let dGet = perfNow.ObjGetByName - lastPerf.ObjGetByName
            let dSet = perfNow.ObjSetProp - lastPerf.ObjSetProp
            let dFlags = perfNow.ObjGetPropFlags - lastPerf.ObjGetPropFlags
            let dIc = perfNow.IcSlowGet - lastPerf.IcSlowGet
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
            let hot0 = formatBuiltinHotName perfNow.HotName0Bits perfNow.HotName0Count
            let hot1 = formatBuiltinHotName perfNow.HotName1Bits perfNow.HotName1Count
            let hot2 = formatBuiltinHotName perfNow.HotName2Bits perfNow.HotName2Count
            let hot3 = formatBuiltinHotName perfNow.HotName3Bits perfNow.HotName3Count
            let twuNow = Js.IR.LowCodeGen.getThrowWithUnwindCount()
            let abortNow = Js.IR.LowCodeGen.getTypeErrorAbortCountRaw()
            let dTwu = twuNow - lastTwu
            let dAbort = abortNow - lastAbort
            let activeScopeId, activeStmtIdx, activeStmtKind = Js.Runtime.LegacyManagedRuntime.getActiveBaselineExecPosition ()
            let activeFtIdx = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.CurrentBaselineFtIdx)
            lastPerf <- perfNow
            lastTwu <- twuNow
            lastAbort <- abortNow
            eprintfn "[jit-exec] still running after %dms: %s (active ft=%d scope=%d stmt=%d kind=%s; obj_get_by_name +%d, obj_set_prop +%d, obj_get_prop_flags +%d, ic_slow_get +%d, length g/s +%d/+%d, numeric g/s +%d/+%d, yt g/s +%d/+%d, scheduler g/s +%d/+%d, instance g/s +%d/+%d, initialized g/s +%d/+%d, Reflect +%d, construct +%d, prototype +%d, call +%d, apply +%d, setPrototypeOf +%d, create +%d, defineProperty +%d, defineProperties +%d, assign +%d, next +%d, value +%d, hot=[%s | %s | %s | %s], twu +%d, abort +%d)"
                sw.ElapsedMilliseconds label activeFtIdx activeScopeId activeStmtIdx activeStmtKind dGet dSet dFlags dIc dGetLength dSetLength dGetNumeric dSetNumeric dGetYt dSetYt dGetScheduler dSetScheduler dGetInstance dSetInstance dGetInitialized dSetInitialized dGetReflect dGetConstruct dGetPrototype dGetCall dGetApply dGetSetPrototypeOf dGetCreate dGetDefineProperty dGetDefineProperties dGetAssign dGetNext dGetValue hot0 hot1 hot2 hot3 dTwu dAbort
    if jitException <> null then
        eprintfn "[JIT-CRASH] JIT thread crashed, result defaulted to 0"
    let result = result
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
    // Callers use int32 truncation for JsValue.FromBits, or jitValueToAbsolute for pointers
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
