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

let private parseForBaseline (source: string) =
    parsePage (baselineV4DeferBodiesForSourceLength source.Length) source

/// Page scripts at least this long are parsed on a worker thread while earlier
/// scripts run.
let private preparseMinLength = 500_000

let private preparsedPageScripts =
    System.Collections.Concurrent.ConcurrentDictionary<string, System.Threading.Tasks.Task<Result<Js.Lang.Ast.Program, exn>>>()

let clearPreparsedPageScripts () =
    preparsedPageScripts.Clear()

let preparsePageScripts (sources: seq<string>) =
    for source in sources do
        if not (String.IsNullOrEmpty source) && source.Length >= preparseMinLength then
            preparsedPageScripts.GetOrAdd(
                source,
                fun src ->
                    System.Threading.Tasks.Task.Run(
                        System.Func<Result<Js.Lang.Ast.Program, exn>>(fun () ->
                            try Ok (parseForBaseline src)
                            with ex -> Error ex)))
            |> ignore

let private measurePreparseTicks enabled (work: unit -> 'T) =
    if enabled then
        let start = System.Diagnostics.Stopwatch.GetTimestamp()
        let result = work()
        result, System.Diagnostics.Stopwatch.GetTimestamp() - start
    else
        work(), 0L

/// Errors of a page script name the URL the host is executing it under
/// (FuncTable.currentSourceUrl): give it to the script's source.
let private bindSourceUrl (program: Js.Lang.Ast.Program) =
    let url = Js.Runtime.FuncTable.currentSourceUrl
    let importBase = Js.Runtime.FuncTable.currentSourceImportBase
    if url <> "" || importBase <> "" then
        program
        |> List.tryPick (fun stmt ->
            match Js.Lang.Ast.StatementPositions.tryFind stmt with
            | null -> None
            | position -> Some position.SourceId)
        |> Option.iter (fun sourceId ->
            Js.Runtime.FuncTable.setSourceUrl sourceId url
            Js.Runtime.FuncTable.setSourceImportBase sourceId importBase)

let private parseWithPreparseCache (profileEnabled: bool) (source: string) =
    let (program, ticks) as result =
        match preparsedPageScripts.TryRemove source with
        | true, task ->
            measurePreparseTicks profileEnabled (fun () ->
                match task.Result with
                | Ok ast -> ast
                | Error ex -> raise ex)
        | false, _ ->
            measurePreparseTicks profileEnabled (fun () -> parseForBaseline source)
    ignore ticks
    bindSourceUrl program
    result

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
            // Snapshot code embeds this address (engine code, 2026-11-17 inventory in
            // docs/SHARED-CODE-IMAGE.md): a table elsewhere would be read through it.
            failwithf "FATAL: the shape table cannot be mapped at its fixed address 0x%X (errno %d)"
                (int64 preferredBase) (Marshal.GetLastWin32Error())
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
    Js.Runtime.Builtins.shapeTableRewound ()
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
    let nextCounter = int shapeRegistry.NextCounter
    let currentCount = int (readCtx64 (int ContextOffsets.ShapeCount))
    let shapesToSync = shapeRegistry.ShapesFromCounter(int64 currentCount)
    // Shape descriptors are indexed by shapeId >>> 8, not by registry cardinality.
    // Reserve shape-table space above the highest allocated/reserved shape index, then
    // place compile-time overflow blocks after that reserved prefix.
    let baseEntries = max nextCounter currentCount
    if shapesToSync.Count = 0 && baseEntries <= currentCount then
        ()
    else
        let heap = Js.Runtime.Heap.get()
        // First pass: count total entries needed (reserved shape slots + overflow
        // blocks). Overflow blocks are native descriptor-table entries, not shape
        // IDs, so they must be assigned once per shape and then reused on later
        // syncs of the same registry.
        let mutable totalEntries = baseEntries
        for shape in shapesToSync do
            let propCount = shape.PropertyMap.Count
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
                let descriptor (kv: System.Collections.Generic.KeyValuePair<string,int>) =
                    let nameStr =
                        match propNameStringCache.TryGetValue(kv.Key) with
                        | true, cached -> cached
                        | false, _ ->
                            let v = heap.AllocPermanentStringValue(kv.Key).Bits
                            propNameStringCache.[kv.Key] <- v
                            v
                    Js.Runtime.Builtins.hashPropertyName kv.Key, kv.Value, nameStr, Js.Runtime.NameSymbols.internName kv.Key
                let flags =
                    (if shape.HasProto then 1 else 0)
                    ||| (if shape.IsProxy then 2 else 0)
                    ||| (if shape.PropertyMap.ContainsKey "__proto__" then 0x800 else 0)
                let propCount = shape.PropertyMap.Count
                if propCount <= MaxPropsPerBlock then
                    // Single block: write all descriptors
                    let propsWithHash = shape.PropertyMap |> Seq.map descriptor |> Seq.toList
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
                    for kv in shape.PropertyMap do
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
                        let (nameHash, slotIndex, nameStr, nameSymbol) = descriptor kv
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
        // Patch FuncProtoCompanionShape: a function's lazily made `prototype` is writable,
        // not enumerable, not configurable (flags 1, raw 0x81); slot 0.
        let funcProtoCompId = shapeRegistry.FuncProtoCompanionShape.Id
        let funcProtoCompTableIndex = funcProtoCompId >>> 8
        if funcProtoCompTableIndex >= int64 currentCount then
            let descAddr = nativeint (shapeTableBase + funcProtoCompTableIndex * int64 ShapeDescriptorSize)
            Marshal.WriteInt32(descAddr + 24n, 0 ||| (0x81 <<< 16))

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

/// JIT-executed browser scripts can generate multi-megabyte frames in large real-world bundles.
/// Give those worker threads more headroom than the old 64 MB default.
let private jitExecutionThreadStackSize = 256 * 1024 * 1024

[<DllImport("libc", EntryPoint = "pthread_self")>]
extern unativeint private stackGuardPthreadSelf()

[<DllImport("libc", EntryPoint = "pthread_getattr_np")>]
extern int private stackGuardGetAttr(unativeint thread, nativeint attr)

[<DllImport("libc", EntryPoint = "pthread_attr_getstack")>]
extern int private stackGuardAttrGetStack(nativeint attr, nativeint& stackAddr, unativeint& stackSize)

[<DllImport("libc", EntryPoint = "pthread_attr_destroy")>]
extern int private stackGuardAttrDestroy(nativeint attr)

/// JS stack depth (Context.StackLimit; BaselineV4 emitStackLimitCheck). A JS function entered
/// with RSP below the limit throws RangeError instead of running into the thread's guard page,
/// which .NET turns into a process abort. JS gets at most `jsStackBudget` below the outermost
/// entry and never the last `jsStackReserve` of the thread's stack: what runs below the last
/// checked JS frame (its own frame, which can be megabytes, builtins, managed callbacks) needs
/// that room.
let private jsStackBudget = 128L * 1024L * 1024L
let private jsStackReserve = 32L * 1024L * 1024L

/// The stack limit for JS entered on the current thread at about `entrySp`; 0 (no check) when
/// the thread's stack bounds are unknown or too small to leave the reserve. `current`, the limit
/// in force, stays when it lies in this thread's stack below the entry (an entry nested in JS
/// on the same thread).
let private stackLimitForCurrentThread (current: int64) (entrySp: int64) : int64 =
    if not (OperatingSystem.IsLinux()) || Environment.GetEnvironmentVariable "JS_STACK_LIMIT" = "0" then 0L
    else
        let attr = Marshal.AllocHGlobal 128
        try
            if stackGuardGetAttr(stackGuardPthreadSelf(), attr) <> 0 then 0L
            else
                try
                    let mutable low = 0n
                    let mutable size = 0un
                    if stackGuardAttrGetStack(attr, &low, &size) <> 0 then 0L
                    else
                        let floor = int64 low + jsStackReserve
                        if current >= floor && current < entrySp then current
                        else
                            let limit = max floor (entrySp - jsStackBudget)
                            if limit >= entrySp then 0L else limit
                finally stackGuardAttrDestroy attr |> ignore
        finally Marshal.FreeHGlobal attr

/// Compile HL.Module through pipeline to CpsProgram
let private compileModuleToCps (prog: HL.Module) : CpsConvert.CpsProgram =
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
let private codeBlocksLock = obj()
let allCodeBlocks = System.Collections.Generic.List<int64 * int * Map<string,int>>()
let private externalPerfMapCodeBlocks = System.Collections.Generic.List<int64 * int * Map<string,int>>()

let private externalPerfMapCodeBlockSnapshot () =
    lock codeBlocksLock (fun () -> externalPerfMapCodeBlocks.ToArray())

let private registerCodeBlock (codeBase: int64) (codeSize: int) (labelOffsets: Map<string, int>) =
    lock codeBlocksLock (fun () ->
        lastCodeBase <- codeBase
        lastLabelOffsets <- labelOffsets
        allCodeBlocks.Add(codeBase, codeSize, labelOffsets))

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
        eprintfn
            "[fn-apply-bad] fn=%s this=%s args=%s caller=0x%X"
            (describe fnValue)
            (describe thisArg)
            (describe argsArray)
            (uint64 envArgCount)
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

/// Import slot of the HL-tier lazy-compile callback (see installLazyTrampoline).
let private lazyCallbackImportKey = "compile:lazy_compile_callback"

/// This process's lazy-compile callback, once the lazy trampoline is installed.
let mutable private lazyCallbackImportTarget : unit -> int64 option = fun () -> None

/// This process's address of a process-local call target that compiled code reaches
/// through an import slot (Js.Asm.Memory.ImportSlots), by slot key. Managed
/// callbacks are not here: their slots are filled when they are registered.
let tryResolveSnapshotExternalCallTarget (key: string) : int64 option =
    if key = fnApplyBadTraceSnapshotKey then
        Some(getFnApplyBadTraceCallbackPtr ())
    elif key = lazyCallbackImportKey then
        lazyCallbackImportTarget ()
    elif key = Js.Compile.BaselineV4.baselineLazyCompileImportKey then
        Some(Js.Compile.BaselineV4.baselineLazyCompileCallbackPtr ())
    elif key = Js.Compile.BaselineV4.tierCompileImportKey then
        Some(Js.Compile.BaselineV4.tierCompileCallbackPtr ())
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
/// Hash code with native pointers in 64-bit mov immediates zeroed. Feed unchanged
/// spans directly to the hasher: copying a whole engine image for diagnostics can
/// exhaust the compiler's managed-memory cap.
let private hashWithMaskedNativeAddresses (code: byte[]) =
    use hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256)
    let zeros = Array.zeroCreate<byte> 8
    let mutable start = 0
    let mutable i = 0
    while i + 10 <= code.Length do
        if (code.[i] = 0x48uy || code.[i] = 0x49uy) && code.[i + 1] >= 0xB8uy && code.[i + 1] <= 0xBFuy then
            let value = BitConverter.ToUInt64(code, i + 2)
            if value >= 0x1_0000_0000UL && value < 0x8000_0000_0000UL then
                hash.AppendData(code, start, i + 2 - start)
                hash.AppendData(zeros)
                start <- i + 10
            i <- i + 10
        else
            i <- i + 1
    hash.AppendData(code, start, code.Length - start)
    hash.GetHashAndReset()

let private dumpLinearProgram (path: string) (program: Linearity.LProgram) =
    use writer = System.IO.File.CreateText(path)
    writer.Write("=== Functions ===\n")
    for f in program.Functions do
        fprintf writer "fun %s(%s) this=%b env=%b =\n" (Id.toLabel f.Name)
            (f.Params |> List.map Id.toLabel |> String.concat ", ") f.Conv.HasThis f.Conv.HasEnv
        Linearity.writePrettyExpr writer "  " f.Body
        writer.Write("\n\n")
    writer.Write("=== Main ===\n")
    Linearity.writePrettyExpr writer "" program.Main

// Keep each intermediate graph in a separate non-inlined frame. The caller
// still owns the HL expression.
[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let private compileIRToLinear optimizationContract (ir: HL.Expr) (sw: System.Diagnostics.Stopwatch) =
    let prog: HL.Module = { Main = ir }
    eprintfn "[compile-ir] stage=cps"
    let cpsProg = compileModuleToCps prog
    let t1 = sw.ElapsedMilliseconds
    eprintfn "[compile-ir] stage=linearity"
    let linearProg = Linearity.linearizeProgramWithOptimizationContract optimizationContract cpsProg
    let t2 = sw.ElapsedMilliseconds
    linearProg, t1, t2

[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let private compileIRToLow optimizationContract jsCallConvention (ir: HL.Expr) (sw: System.Diagnostics.Stopwatch) =
    let linearProg, t1, t2 = compileIRToLinear optimizationContract ir sw
    match System.Environment.GetEnvironmentVariable("JS_DUMP_IR_LINEARITY_PRETTY") with
    | null | "" -> ()
    | path ->
        try
            dumpLinearProgram path linearProg
        with ex ->
            eprintfn "[dump-ir-linearity-pretty] failed: %s" ex.Message
    eprintfn "[compile-ir] stage=lower"
    let lowProg = LowerToLowIR.lowerProgramWithOptimizationContract optimizationContract linearProg jsCallConvention false
    let t3 = sw.ElapsedMilliseconds
    lowProg, t1, t2, t3

[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let private compileIRToCode optimizationContract (backend: IBackend) jsCallConvention (ir: HL.Expr) (sw: System.Diagnostics.Stopwatch) =
    let lowProg, t1, t2, t3 = compileIRToLow optimizationContract jsCallConvention ir sw
    match System.Environment.GetEnvironmentVariable("JS_DUMP_IR_LOWIR") with
    | null | "" -> ()
    | path ->
        try
            System.IO.File.WriteAllText(path, sprintf "%A" lowProg)
        with ex ->
            eprintfn "[dump-ir-lowir] failed: %s" ex.Message
    eprintfn "[compile-ir] stage=codegen"
    let code, addrPatches, labelOffsets = compileProgramToBytesWithLabels backend (getBuiltinRegistry()) lowProg jsCallConvention
    code, addrPatches, labelOffsets, t1, t2, t3

let private configureJsLowering jit =
    configureIndirectCallSafety jit
    LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
    LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
    LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
    LowerToLowIR.funcTableSetMeta <- Js.Compile.JsIR.setFunctionMeta
    LowerToLowIR.heapBaseAddr <- readCtx64 (int ContextOffsets.HeapBase)
    LowerToLowIR.allocPermanentString <- allocInternedStringLiteral
    Js.IR.CpsEmit.allocPermanentString <- allocInternedStringLiteral
    Js.IR.CpsEmit.allocPermanentNumber <- allocPermanentNumberLiteral

let compileIRToMachineCodeWithOptimizationContractAndConvention
    (optimizationContract: ProgramOptimizationContract)
    (backend: IBackend)
    (jit: JitCompiler)
    (jsCallConvention: bool)
    (ir: HL.Expr)
    : nativeint =
    configureJsLowering jit
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let (code, addrPatches, labelOffsets, t1, t2, t3) =
        compileIRToCode optimizationContract backend jsCallConvention ir sw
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
    if t4 > 500L || System.Environment.GetEnvironmentVariable("JS_COMPILE_IR_TIMING") = "1" then
        eprintfn
            "[compile-ir] timing: cps=%dms linearity=%dms lower=%dms codegen=%dms total=%dms code=%d labels=%d codeHash=%s maskedHash=%s"
            t1
            (t2 - t1)
            (t3 - t2)
            (t4 - t3)
            t4
            code.Length
            labelOffsets.Count
            (BitConverter.ToString(SHA256.HashData(code)).Replace("-", "").Substring(0, 16))
            (BitConverter.ToString(hashWithMaskedNativeAddresses code).Replace("-", "").Substring(0, 16))
    compileCount <- compileCount + 1
    timeCps <- timeCps + t1; timeLinearity <- timeLinearity + (t2-t1)
    timeLower <- timeLower + (t3-t2); timeCodegen <- timeCodegen + (t4-t3)
    timeTotal <- timeTotal + t4
    let codeBase = writeCodeWithAddrPatches jit code addrPatches
    registerCodeBlock (int64 codeBase) code.Length labelOffsets
    // JS_PERFMAP=1: runtime thunks compiled after start-up (the DOM bridge's
    // QuoteLang installers) get symbols too, on disk as soon as they exist, so a
    // fault inside one can be named (tools/gc-trap.sh).
    if System.Environment.GetEnvironmentVariable("JS_PERFMAP") = "1" then
        registerExternalPerfMapCodeBlock (int64 codeBase) code.Length labelOffsets
        Js.Runtime.BuiltinRegistry.extraPerfMapSymbols <- perfMapSymbols
        Js.Runtime.BuiltinRegistry.dumpPerfMap()
    for KeyValue(funcName, ftIdx) in LowerToLowIR.getLinearityFuncTableIndices() do
        match Map.tryFind funcName labelOffsets with
        | Some byteOffset ->
            Js.Runtime.FuncTable.patch ftIdx (int64 codeBase + int64 byteOffset)
        | None ->
            eprintfn "WARNING: Linearity funcTable entry '%s' (idx=%d) not found in compileIRToMachineCode labels" funcName ftIdx
    codeBase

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

// CPS and linearized graphs are only inputs to lowering, not code emission.
// The non-inlined frame keeps those graphs out of the subsequent CFG/byte emitter.
[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let private compileModuleToLowWithOptimizationContract optimizationContract (prog: HL.Module) (sw: System.Diagnostics.Stopwatch) =
    let cpsCountBefore = Js.IR.CpsEmit.getCpsCounter()
    eprintfn "[compile-main] stage=cps (counter=%d)" cpsCountBefore
    let cpsProg = compileModuleToCps prog
    let cpsCountAfter = Js.IR.CpsEmit.getCpsCounter()
    let t1 = sw.ElapsedMilliseconds
    eprintfn "[compile-main] cps done (counter=%d, delta=%d)" cpsCountAfter (cpsCountAfter - cpsCountBefore)
    eprintfn "[compile-main] stage=linearity"
    let linearProg = Linearity.linearizeProgramWithOptimizationContract optimizationContract cpsProg
    let t2 = sw.ElapsedMilliseconds
    match System.Environment.GetEnvironmentVariable("JS_DUMP_MAIN_LINEARITY_PRETTY") with
    | null | "" -> ()
    | path ->
        try
            dumpLinearProgram path linearProg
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
    lowProg, t1, t2, t3

/// Compile Module (with functions) through full pipeline to machine code
let compileProgramToMachineCodeWithOptimizationContract
    (optimizationContract: ProgramOptimizationContract)
    (backend: IBackend)
    (jit: JitCompiler)
    (prog: HL.Module)
    : nativeint =
    configureJsLowering jit
    let gc0b = System.GC.CollectionCount(0)
    let gc1b = System.GC.CollectionCount(1)
    let gc2b = System.GC.CollectionCount(2)
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let lowProg, t1, t2, t3 = compileModuleToLowWithOptimizationContract optimizationContract prog sw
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

/// Compile Module (with functions) through full pipeline to machine code
let compileProgramToMachineCode (backend: IBackend) (jit: JitCompiler) (prog: HL.Module) : nativeint =
    compileProgramToMachineCodeWithOptimizationContract ProgramOptimizationContract.openWorld backend jit prog

// ============================================================================
// Separate Compilation for Escaping Functions
// ============================================================================

/// The lazy-compilation state of one HL/CPS program: its deferred bodies and snapshots, its
/// function-table slots and the names they stand for, what has been compiled. Each program
/// compiled on the HL tier gets its own (`lz` while it compiles), and a lazy stub compiles in
/// the state of the program that owns its function-table slot (`lazyPrograms`), so a script
/// compiled at run time (new Function, indirect eval) does not drop its caller's deferred functions.
type private LazyProgram() =
    /// Maps function name -> FuncTable index (for escaping functions)
    member val funcNameToFtIdx = System.Collections.Generic.Dictionary<string, int>() with get, set
    /// Reverse mapping for the current compilation: FuncTable index -> function name.
    member val ftIdxToName = System.Collections.Generic.Dictionary<int, string>() with get, set
    /// Last patched absolute address for each FuncTable slot.
    member val ftIdxToPatchedAddr = System.Collections.Generic.Dictionary<int, int64>() with get, set
    member val lazyStubAddrByFtIdx = System.Collections.Generic.Dictionary<int, int64>() with get, set
    /// Tracks which functions have already been compiled via compileMiniModule
    member val compiledFunctions = System.Collections.Generic.HashSet<string>() with get, set
    /// Tracks compiled deferred FuncTable slots (name-independent).
    member val compiledFtIndices = System.Collections.Generic.HashSet<int>() with get, set
    /// Saved deferred function bodies for lazy compilation
    /// Key = function name, Value = (name, params, rest, body) binding tuple
    member val savedDeferredBodies = System.Collections.Generic.Dictionary<string, Ident * HL.Params * Ident option * HL.Expr>() with get, set
    /// Saved non-escaping LetRec bindings (needed in mini-module for direct calls from deferred functions)
    member val savedNonEscapingBindings = ResizeArray<Ident * HL.Params * Ident option * HL.Expr>() with get, set
    /// All top-level LetRec bindings by name for the current module.
    member val savedAllBindingsByName = System.Collections.Generic.Dictionary<string, Ident * HL.Params * Ident option * HL.Expr>() with get, set
    /// Snapshot of lowered LowIR program captured before lazy stubbing.
    /// Lazy callback compiles from this snapshot to preserve closure/capture decisions.
    member val savedDeferredLowProgram : Low.Program option = None with get, set
    /// CFG snapshot captured before lazy lowering for giant wrapper/IIFE modules.
    member val savedDeferredCfgProgram : Cfg.CoreModule option = None with get, set
    /// Name-indexed view of deferred snapshot functions (for on-demand subset compilation).
    member val savedDeferredFunctionsByName : Map<string, Low.FunDef> = Map.empty with get, set
    /// Name-indexed view of deferred CFG snapshot functions.
    member val savedDeferredCfgFunctionsByName : Map<string, Cfg.CoreFunDef> = Map.empty with get, set
    /// FuncTable index -> lowered function name (when available).
    member val savedDeferredLowNameByFtIdx = System.Collections.Generic.Dictionary<int, string>() with get, set
    /// FuncTable index -> CFG snapshot function name (when available).
    member val savedDeferredCfgNameByFtIdx = System.Collections.Generic.Dictionary<int, string>() with get, set
    /// FuncTable-indexed view of deferred snapshot functions.
    member val savedDeferredFunctionsByFtIdx : Map<int, Low.FunDef> = Map.empty with get, set
    /// FuncTable-indexed view of deferred CFG snapshot functions.
    member val savedDeferredCfgFunctionsByFtIdx : Map<int, Cfg.CoreFunDef> = Map.empty with get, set
    /// Direct static-call graph for functions in savedDeferredLowProgram.
    member val savedDeferredDirectCallees : Map<string, Set<string>> = Map.empty with get, set
    /// Direct static-call graph for functions in savedDeferredCfgProgram.
    member val savedDeferredCfgDirectCallees : Map<string, Set<string>> = Map.empty with get, set
    /// FuncTable-indexed direct static-call graph for deferred snapshot functions.
    member val savedDeferredDirectCalleesByFtIdx : Map<int, Set<int>> = Map.empty with get, set
    /// FuncTable-indexed direct static-call graph for deferred CFG snapshot functions.
    member val savedDeferredCfgDirectCalleesByFtIdx : Map<int, Set<int>> = Map.empty with get, set
    /// Fallback HL-level direct-call graph for deferred functions (used when no Low snapshot is available).
    member val savedDeferredHlDirectCallees : Map<string, Set<string>> = Map.empty with get, set
    /// HL-level direct-call graph for all top-level LetRec bindings.
    member val savedAllHlDirectCallees : Map<string, Set<string>> = Map.empty with get, set
    /// HL-level dependency graph for all top-level LetRec bindings (calls + function-value refs).
    member val savedAllHlDeps : Map<string, Set<string>> = Map.empty with get, set
    /// Linearity FuncTable indices corresponding to savedDeferredLowProgram.
    member val savedDeferredLinearityFtIndices = System.Collections.Generic.Dictionary<string, int>() with get, set
    /// Preassigned FuncTable indices corresponding to savedDeferredCfgProgram.
    member val savedDeferredCfgFtIndices = System.Collections.Generic.Dictionary<string, int>() with get, set
    member val deferredFunctionNames = System.Collections.Generic.HashSet<string>() with get, set

/// The program whose lazy state the compiler works in.
let mutable private lz = LazyProgram()
/// The program that owns each function-table slot with lazy state.
let private lazyPrograms = System.Collections.Generic.Dictionary<int, LazyProgram>()

let mutable private activeLazyJit : JitCompiler option = None

let private patchLazyStubTarget (ftIdx: int) (absAddr: int64) =
    match lz.lazyStubAddrByFtIdx.TryGetValue(ftIdx) with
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
    lz.ftIdxToPatchedAddr.[ftIdx] <- absAddr
    patchLazyStubTarget ftIdx absAddr








// ============================================================================
// Lazy Compilation Infrastructure
// ============================================================================

/// Delegate type for the lazy compile callback from JIT stubs
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type LazyCompileDelegate = delegate of int32 * nativeint -> unit

/// JIT reference for lazy compilation callback
let mutable private lazyJit: JitCompiler option = None

/// Native int64 counter of lazily compiled functions (read by __compiledCount builtin)
/// The counter cell of `__compiledCount`, at a fixed address: the builtin embeds it,
/// and the builtin is part of the runtime snapshot.
let private lazyCompileCounterCell =
    lazy (Js.Asm.Memory.StableAlloc.allocFixed Js.Asm.Memory.StableAlloc.LazyCompileCounterAddress 8)
let mutable private lazyCompileCounterAddr: nativeint = 0n

/// Prevent GC from collecting the delegate
let mutable private lazyCallbackDelegate: LazyCompileDelegate = null

/// Whether lazy trampoline has been initialized
let mutable private lazyTrampolineInitialized = false
/// A tiny function returning JS undefined: the target of an unmapped lazy slot.
let mutable private lazyReturnUndefinedAddr = 0L

/// Build a full lowered LowIR snapshot from the original HL module.
/// This captures closure layout and direct-call structure once, up front.
let private buildDeferredLowSnapshot (jit: JitCompiler) (prog: HL.Module) (preseed: (string * int) list) =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let mark label =
        eprintfn "[lazy-snapshot] %s (%dms)" label sw.ElapsedMilliseconds
    configureIndirectCallSafety jit
    LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
    LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
    LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
    LowerToLowIR.funcTableSetMeta <- Js.Compile.JsIR.setFunctionMeta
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

let private buildDeferredCfgSnapshot (prog: HL.Module) (preseed: (string * int) list) =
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

let private lowerCfgModuleToLow (jit: JitCompiler) (cfgProg: Cfg.CoreModule) (preseed: (string * int) list) =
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
    LowerToLowIR.funcTableSetMeta <- Js.Compile.JsIR.setFunctionMeta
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
            | Low.LetArgCount(_, b) | Low.LetArgsBase(_, b)
            | Low.LetJsNewArray(_, _, b) | Low.LetHeapRecord(_, _, _, b)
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
            | Low.CaseTaggedBool(_, thn, els)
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
            | Low.LetArgCount(_, b) | Low.LetArgsBase(_, b)
            | Low.LetJsNewArray(_, _, b) | Low.LetHeapRecord(_, _, _, b)
            | Low.LetICGet(_, _, _, _, b) | Low.CallIndirect(_, _, _, b)
            | Low.CallDirect(_, _, _, b) | Low.JsCallIndirect(_, _, _, _, b)
            | Low.PushCatch(_, b) | Low.PopCatch(b) | Low.Label(_, b) | Low.LetFuncAddr(_, _, b) ->
                cur <- b
            | Low.Call(_, fn, _, b) | Low.JsCall(_, fn, _, _, b) ->
                calls.Add(fn) |> ignore
                cur <- b
            | Low.CaseTaggedBool(_, thn, els)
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
            | Low.LetArgCount(_, b) | Low.LetArgsBase(_, b)
            | Low.LetJsNewArray(_, _, b) | Low.LetHeapRecord(_, _, _, b)
            | Low.LetICGet(_, _, _, _, b) | Low.CallIndirect(_, _, _, b)
            | Low.CallDirect(_, _, _, b) | Low.JsCallIndirect(_, _, _, _, b)
            | Low.Call(_, _, _, b) | Low.JsCall(_, _, _, _, b)
            | Low.PushCatch(_, b) | Low.PopCatch(b) | Low.Label(_, b) | Low.LetFuncAddr(_, _, b) ->
                cur <- b
            | Low.CaseTaggedBool(_, thn, els)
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
            | Low.LetArgCount(_, b) | Low.LetArgsBase(_, b)
            | Low.LetJsNewArray(_, _, b) | Low.LetHeapRecord(_, _, _, b)
            | Low.LetICGet(_, _, _, _, b)
            | Low.CallDirect(_, _, _, b) | Low.Call(_, _, _, b) | Low.JsCall(_, _, _, _, b)
            | Low.PushCatch(_, b) | Low.PopCatch(b) | Low.Label(_, b) | Low.LetFuncAddr(_, _, b) ->
                cur <- b
            | Low.CaseTaggedBool(_, thn, els)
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
            | Low.LetArgCount(_, b) | Low.LetArgsBase(_, b)
            | Low.LetJsNewArray(_, _, b) | Low.LetHeapRecord(_, _, _, b)
            | Low.LetICGet(_, _, _, _, b) | Low.CallIndirect(_, _, _, b)
            | Low.CallDirect(_, _, _, b) | Low.Call(_, _, _, b) | Low.JsCall(_, _, _, _, b)
            | Low.PushCatch(_, b) | Low.PopCatch(b) | Low.Label(_, b) | Low.LetFuncAddr(_, _, b) ->
                cur <- b
            | Low.CaseTaggedBool(_, thn, els)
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
        if Map.containsKey r lz.savedDeferredFunctionsByName then
            q.Enqueue(r)
    while q.Count > 0 do
        let name = q.Dequeue()
        if visited.Add(name) then
            match Map.tryFind name lz.savedDeferredDirectCallees with
            | Some callees ->
                for callee in callees do
                    if Map.containsKey callee lz.savedDeferredFunctionsByName && not (visited.Contains(callee)) then
                        q.Enqueue(callee)
            | None -> ()
    visited |> Seq.toList |> Set.ofList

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
        if Map.containsKey r lz.savedDeferredCfgFunctionsByName then
            q.Enqueue(r)
    while q.Count > 0 do
        let name = q.Dequeue()
        if visited.Add(name) then
            match Map.tryFind name lz.savedDeferredCfgDirectCallees with
            | Some callees ->
                for callee in callees do
                    if Map.containsKey callee lz.savedDeferredCfgFunctionsByName && not (visited.Contains(callee)) then
                        q.Enqueue(callee)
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
        | HL.PlainClosureCall(HL.Var fn, args)
        | HL.WasmCall(HL.Var fn, args) ->
            calls.Add(Id.toLabel fn) |> ignore
            for a in args do work.Push(a)
        | HL.RuntimeCall(fnExpr, args)
        | HL.JsCall(fnExpr, args)
        | HL.PlainClosureCall(fnExpr, args)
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
        | HL.IfTaggedBool(c, t, e)
        | HL.IfRawBool(c, t, e) ->
            work.Push(e); work.Push(t); work.Push(c)
        | HL.Block(b) | HL.Loop(b) ->
            work.Push(b)
        | HL.Break(_, vs) | HL.Return vs ->
            for v in vs do work.Push(v)
        | HL.Op(_, args) | HL.JsOp(_, args) | HL.SemanticBuiltin(_, args) | HL.Intrinsic(_, args) ->
            for a in args do work.Push(a)
        | HL.Load(_, _, p) ->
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
        | HL.JsNewArray elems ->
            for e in elems do work.Push(e)
        | HL.Throw(_, payload) ->
            for p in payload do work.Push(p)
        | HL.Try(body, catches, catchAll) ->
            work.Push(body)
            for (_, _, h) in catches do work.Push(h)
            match catchAll with Some h -> work.Push(h) | None -> ()
        | HL.ICGet(obj, _, _) ->
            work.Push(obj)
        | HL.Var _ | HL.Lit _ | HL.Continue _ ->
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
        | HL.PlainClosureCall(fnExpr, args)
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
        | HL.IfTaggedBool(c, t, e)
        | HL.IfRawBool(c, t, e) ->
            work.Push(e); work.Push(t); work.Push(c)
        | HL.Block(b) | HL.Loop(b) ->
            work.Push(b)
        | HL.Break(_, vs) | HL.Return vs ->
            for v in vs do work.Push(v)
        | HL.Op(_, args) | HL.JsOp(_, args) | HL.SemanticBuiltin(_, args) | HL.Intrinsic(_, args) ->
            for a in args do work.Push(a)
        | HL.Load(_, _, p) ->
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
        | HL.JsNewArray elems ->
            for e in elems do work.Push(e)
        | HL.Throw(_, payload) ->
            for p in payload do work.Push(p)
        | HL.Try(body, catches, catchAll) ->
            work.Push(body)
            for (_, _, h) in catches do work.Push(h)
            match catchAll with Some h -> work.Push(h) | None -> ()
        | HL.ICGet(obj, _, _) ->
            work.Push(obj)
        | HL.Lit _ | HL.Continue _ ->
            ()
    refs |> Seq.toList |> Set.ofList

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
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let mark () =
        let t = sw.ElapsedMilliseconds
        sw.Restart()
        t
    configureIndirectCallSafety jit
    LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
    LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
    LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
    LowerToLowIR.funcTableSetMeta <- Js.Compile.JsIR.setFunctionMeta
    LowerToLowIR.preseedIndices <- lz.funcNameToFtIdx |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Seq.toList
    LowerToLowIR.heapBaseAddr <- readCtx64 (int ContextOffsets.HeapBase)
    let allocPermString = allocInternedStringLiteral
    LowerToLowIR.allocPermanentString <- allocPermString
    Js.IR.CpsEmit.allocPermanentString <- allocPermString
    Js.IR.CpsEmit.allocPermanentNumber <- allocPermanentNumberLiteral
    let backend = X64Backend() :> IBackend
    let cpsProg = compileModuleToCps prog
    let tCps = mark()
    let linearProg = Linearity.linearizeProgram cpsProg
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

/// Compile an already-lowered LowIR program as a standalone module.
let private compileLowProgramModule (jit: JitCompiler) (prog: Low.Program) =
    configureIndirectCallSafety jit
    let backend = X64Backend() :> IBackend
    let (code, addrPatches, labelOffsets) = compileProgramToBytesWithLabels backend (getBuiltinRegistry()) prog true
    let codeBase = writeCodeWithAddrPatches jit code addrPatches
    registerCodeBlock (int64 codeBase) code.Length labelOffsets
    (codeBase, labelOffsets, code.Length)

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

/// Starts the lazy state of a new program (an HL/CPS or a baseline compile); the programs
/// compiled before keep theirs, for their lazy stubs.
let private startLazyProgram () =
    lz <- LazyProgram()
    lazyCallCount <- 0
    if lazyCompileCounterAddr <> 0n then
        Marshal.WriteInt64(lazyCompileCounterAddr, 0L)

/// Records the function-table slots the current program owns.
let private registerLazyProgram () =
    let own (idx: int) = lazyPrograms.[idx] <- lz
    for kv in lz.funcNameToFtIdx do own kv.Value
    for kv in lz.ftIdxToName do own kv.Key
    for kv in lz.lazyStubAddrByFtIdx do own kv.Key
    for kv in lz.savedDeferredLowNameByFtIdx do own kv.Key
    for kv in lz.savedDeferredCfgNameByFtIdx do own kv.Key
    for kv in lz.savedDeferredLinearityFtIndices do own kv.Value
    for kv in lz.savedDeferredCfgFtIndices do own kv.Value

let private compileLazyFunction (ftIdx: int32) (framePtr: nativeint) =
    // The stub's slot belongs to a program: compile in that program's state.
    match lazyPrograms.TryGetValue(int ftIdx) with
    | true, owner -> lz <- owner
    | _ -> ()
    try
        lazyCallCount <- lazyCallCount + 1
        let idx = int ftIdx
        let nameHint =
            match lz.ftIdxToName.TryGetValue(idx) with
            | true, n -> n
            | _ ->
                match lz.savedDeferredLowNameByFtIdx.TryGetValue(idx) with
                | true, n -> n
                | _ ->
                    match lz.savedDeferredCfgNameByFtIdx.TryGetValue(idx) with
                    | true, n -> n
                    | _ -> "<unknown>"
        eprintfn "[lazy-callback] call=%d ftIdx=%d name=%s" lazyCallCount idx nameHint
        let rootName =
            match lz.savedDeferredLowNameByFtIdx.TryGetValue(idx) with
            | true, lowName when lz.deferredFunctionNames.Contains(lowName) && not (lz.compiledFtIndices.Contains(idx)) -> Some lowName
            | _ ->
                match lz.savedDeferredCfgNameByFtIdx.TryGetValue(idx) with
                | true, cfgName when lz.deferredFunctionNames.Contains(cfgName) && not (lz.compiledFtIndices.Contains(idx)) -> Some cfgName
                | _ ->
                    match lz.ftIdxToName.TryGetValue(idx) with
                    | true, name when lz.deferredFunctionNames.Contains(name) && not (lz.compiledFtIndices.Contains(idx)) -> Some name
                    | _ -> None
        match rootName with
        | None ->
            // Avoid trampoline spin when FT entry is not owned by deferred compilation.
            if lz.compiledFtIndices.Contains(idx) then
                match lz.ftIdxToPatchedAddr.TryGetValue(idx) with
                | true, absAddr ->
                    patchFuncTable idx absAddr
                    eprintfn "[lazy-callback] remapped compiled ftIdx=%d name=%s -> 0x%X" idx nameHint absAddr
                | _ ->
                    eprintfn "[lazy-callback] compiled but missing addr ftIdx=%d name=%s" idx nameHint
            else
                // Avoid trampoline spin when FT entry is not owned by deferred compilation.
                if lazyReturnUndefinedAddr <> 0L then
                    patchFuncTable idx lazyReturnUndefinedAddr
                eprintfn "[lazy-callback] unmapped ftIdx=%d name=%s -> patched undefined" idx nameHint
        | Some root ->
            match lazyJit with
            | None -> eprintfn "[lazy] ERROR: no JIT available"
            | Some jit ->
                let rootLowName =
                    match lz.savedDeferredLowNameByFtIdx.TryGetValue(idx) with
                    | true, lowName -> lowName
                    | _ ->
                        match lz.savedDeferredCfgNameByFtIdx.TryGetValue(idx) with
                        | true, cfgName -> cfgName
                        | _ -> root
                let rootNodes =
                    match Map.tryFind rootLowName lz.savedDeferredFunctionsByName with
                    | Some f -> lowExprNodeCount f.Body
                    | None ->
                        match Map.tryFind rootLowName lz.savedDeferredCfgFunctionsByName with
                        | Some f -> f.Blocks |> List.sumBy (fun b -> 1 + b.Stmts.Length)
                        | None -> 0
                let rootCallees =
                    match Map.tryFind rootLowName lz.savedDeferredDirectCallees with
                    | Some s -> s |> Seq.truncate 12 |> Seq.toList
                    | None ->
                        match Map.tryFind rootLowName lz.savedDeferredCfgDirectCallees with
                        | Some s -> s |> Seq.truncate 12 |> Seq.toList
                        | None -> []
                let rootJsCalliSamples =
                    match Map.tryFind rootLowName lz.savedDeferredFunctionsByName with
                    | Some f -> lowExprJsCalliSamples f.Body
                    | None -> []
                eprintfn "[lazy-callback] shape root=%s nodes=%d directCallees=%A jsCalli=%A"
                    root rootNodes rootCallees rootJsCalliSamples
                // Sync heap state (JS code may have allocated since startup)
                Js.Runtime.Heap.syncWithJitAllocPtr(readCtx(int ContextOffsets.AllocPtr))

                let compileHlByNameSet (targetNames: string list) =
                    let toCompile =
                        targetNames
                        |> List.filter (fun name -> not (lz.compiledFunctions.Contains(name)))
                        |> List.distinct
                    if not (List.isEmpty toCompile) then
                        let bindingList =
                            toCompile
                            |> List.choose (fun name ->
                                match lz.savedAllBindingsByName.TryGetValue(name) with
                                | true, b -> Some b
                                | _ -> None)
                        if not (List.isEmpty bindingList) then
                            let miniProg = { HL.Main = HL.LetRec(bindingList, HL.Lit(HL.LUndefined)) }
                            let (_, _, codeSize) = compileMiniModule jit miniProg
                            lazyDeferredBytes <- lazyDeferredBytes + codeSize
                            lazyDeferredModules <- lazyDeferredModules + 1
                            for name in toCompile do
                                lz.compiledFunctions.Add(name) |> ignore
                                match lz.funcNameToFtIdx.TryGetValue(name) with
                                | true, ftIdx -> lz.compiledFtIndices.Add(ftIdx) |> ignore
                                | _ -> ()
                            eprintfn "[lazy-callback] hl-fallback compiled=%d codeSize=%d" toCompile.Length codeSize

                let compileAllRemainingHl () =
                    let toCompile =
                        lz.savedAllBindingsByName.Keys
                        |> Seq.filter (fun name -> not (lz.compiledFunctions.Contains(name)))
                        |> Seq.toList
                    compileHlByNameSet toCompile

                match lz.savedDeferredLowProgram, lz.savedDeferredCfgProgram with
                | Some _, _ ->
                    match Map.tryFind rootLowName lz.savedDeferredFunctionsByName with
                    | Some f ->
                        let (calli, jscalli) = lowExprIndirectCallCounts f.Body
                        eprintfn "[lazy-callback] root=%s this=%b params=%d calli=%d jscalli=%d"
                            root f.ThisParam f.Params.Length calli jscalli
                    | None -> ()
                    let closure = collectDeferredCompileClosure [rootLowName]
                    if not (Set.isEmpty closure) then
                        // Compile only the requested function and its static closure (direct calls + function-label refs).
                        let moduleFunctions =
                            lz.savedDeferredFunctionsByName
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
                                let ftFromLow = lz.savedDeferredLinearityFtIndices.TryGetValue(name)
                                let ftFromJs = lz.funcNameToFtIdx.TryGetValue(name)
                                let hasFt, ftIdx =
                                    match ftFromLow, ftFromJs with
                                    | (true, x), _ -> (true, x)
                                    | _, (true, x) -> (true, x)
                                    | _ -> (false, -1)
                                hasFt && not (lz.compiledFtIndices.Contains(ftIdx)))
                            |> Seq.toList
                        for name in toPatchNames do
                            let ftInfo =
                                match lz.savedDeferredLinearityFtIndices.TryGetValue(name) with
                                | true, ft -> Some ft
                                | _ ->
                                    match lz.funcNameToFtIdx.TryGetValue(name) with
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
                                match lz.savedDeferredLinearityFtIndices.TryGetValue(name) with
                                | true, ft -> Some ft
                                | _ ->
                                    match lz.funcNameToFtIdx.TryGetValue(name) with
                                    | true, ft -> Some ft
                                    | _ -> None
                            match ftInfo with
                            | Some ftIdx ->
                                lz.compiledFtIndices.Add(ftIdx) |> ignore
                                match lz.ftIdxToName.TryGetValue(ftIdx) with
                                | true, canonical -> lz.compiledFunctions.Add(canonical) |> ignore
                                | _ ->
                                    match Map.tryFind ftIdx lz.savedDeferredFunctionsByFtIdx with
                                    | Some f -> lz.compiledFunctions.Add(f.Name) |> ignore
                                    | None -> ()
                            | None -> ()
                | None, Some _ ->
                    let closure = collectDeferredCfgCompileClosure [rootLowName]
                    if not (Set.isEmpty closure) then
                        let moduleFunctions =
                            lz.savedDeferredCfgFunctionsByName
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
                            lz.savedDeferredCfgFtIndices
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
                                match lz.savedDeferredCfgFtIndices.TryGetValue(name) with
                                | true, ftIdx -> not (lz.compiledFtIndices.Contains(ftIdx))
                                | _ -> false)
                            |> Seq.toList
                        for name in toPatchNames do
                            let ftInfo =
                                match Map.tryFind name loweredFtMap with
                                | Some ftIdx -> Some ftIdx
                                | None ->
                                    match lz.savedDeferredCfgFtIndices.TryGetValue(name) with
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
                            match lz.savedDeferredCfgFtIndices.TryGetValue(name) with
                            | true, ftIdx ->
                                lz.compiledFtIndices.Add(ftIdx) |> ignore
                                lz.compiledFunctions.Add(name) |> ignore
                            | _ -> ()
                | None, None ->
                    // Fallback path for small modules or explicitly disabled low snapshots.
                    compileAllRemainingHl ()

                // Sync heap back (compilation may have allocated)
                let newAllocPtr = Js.Runtime.Heap.get().FreePtr()
                writeCtx (int ContextOffsets.AllocPtr) newAllocPtr

                refreshJsCallFrameHeapPointers framePtr

                // Update native counter
                Marshal.WriteInt64(lazyCompileCounterAddr, int64 (max lz.compiledFunctions.Count lz.compiledFtIndices.Count))
        registerLazyProgram ()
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
    // The compile callback is a call that can collect: the allocation pointer goes
    // to the context before it and is read back after it (the saved R12 is the
    // pre-collection address; see the baseline stub in BaselineV4).
    let lazyStubAllocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    buf.Emit(movMemDisp32Reg Reg.R14 lazyStubAllocPtrDisp Reg.R12)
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
    buf.Emit(Js.Asm.Memory.ImportSlots.movRaxFromBoundSlot lazyCallbackImportKey (int64 callbackPtr))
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
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 lazyStubAllocPtrDisp)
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
        lz.lazyStubAddrByFtIdx.[ftIdx] <- stubAddr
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
    lazyCompileCounterAddr <- lazyCompileCounterCell.Force()
    Marshal.WriteInt64(lazyCompileCounterAddr, 0L)

    // Create the callback delegate (prevent GC collection)
    lazyCallbackDelegate <- LazyCompileDelegate(compileLazyFunction)
    Js.Asm.Memory.ImportSlots.set lazyCallbackImportKey (int64 (Marshal.GetFunctionPointerForDelegate(lazyCallbackDelegate)))
    lazyCallbackImportTarget <- fun () ->
        if obj.ReferenceEquals(lazyCallbackDelegate, null) then None
        else Some(int64 (Marshal.GetFunctionPointerForDelegate(lazyCallbackDelegate)))

    // Build __compiledCount builtin: hand-assembled 0-param function
    // Returns the counter value as SMI: (value << 3) | 1
    // It reads two fixed cells only, so the one a loaded snapshot registered (and the runtime
    // image's `compiledCountNative` calls) is this process's as it stands.
    if (Js.Runtime.BuiltinRegistry.tryGet "lazy_compiled_count").IsNone then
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
    lazyReturnUndefinedAddr <- int64 (jit.WriteCode(ubuf.ToArray()))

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
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type HostQuaternaryDelegate = delegate of int64 * int64 * int64 * int64 -> int64

let mutable domNullaryDelegates: DomNullaryDelegate list = []
let mutable domUnaryDelegates: DomUnaryDelegate list = []
let mutable domBinaryDelegates: DomBinaryDelegate list = []
let mutable domTernaryDelegates: DomTernaryDelegate list = []

/// `mov rax, [slot]` for the managed callback `name`: the stub's code holds the
/// address of the callback's import slot, the slot holds this process's delegate
/// entry point. A process that loads the stub from a snapshot fills the slot when
/// it registers the callback, and keeps the stub (registerManagedStubCode).
let private emitManagedCallbackTarget (buf: CodeBuffer) (name: string) (callbackPtr: nativeint) =
    buf.Emit(Js.Asm.Memory.ImportSlots.movRaxFromBoundSlot ("managed:" + name) (int64 callbackPtr))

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

/// Register the stub `code` of the managed callback `name`. A stub with the same
/// bytes already in the code (loaded from a snapshot, or registered before) is
/// kept: its import slot, already rebound by emitManagedCallbackTarget, makes it
/// call this process's delegate, and code in a shared image is never patched.
/// Different bytes get a new stub, and the old entry point is patched to jump to
/// it when it is in writable code.
let private registerManagedStubCode (jit: JitCompiler) (name: string) (arity: int) (code: byte[]) : int64 =
    let reusable =
        match Js.Runtime.BuiltinRegistry.tryGet name with
        | Some b when b.IsManaged
                      && jit.ContainsExecAddress b.Address
                      && jit.ContainsExecAddress (b.Address + int64 code.Length - 1L) ->
            let existing = Array.zeroCreate<byte> code.Length
            Marshal.Copy(nativeint b.Address, existing, 0, code.Length)
            if existing = code then Some b.Address else None
        | _ -> None
    match reusable with
    | Some funcAddr ->
        Js.Runtime.BuiltinRegistry.registerManagedCallbackByAddress name funcAddr arity
        funcAddr
    | None ->
        let funcAddr = int64 (jit.WriteCode(code))
        patchPriorManagedCallbackStub jit name funcAddr
        Js.Runtime.BuiltinRegistry.registerManagedCallbackByAddress name funcAddr arity
        funcAddr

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
    emitManagedCallbackTarget buf name callbackPtr
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    registerManagedStubCode jit name arity (buf.ToArray())

let private registerManagedPrimitiveBuiltin (jit: JitCompiler) (name: string) (arity: int) (callbackPtr: nativeint) : int64 =
    registerManagedCallbackBuiltin Js.Runtime.ManagedBoundary.PrimitiveCallback jit name arity callbackPtr

let private registerPrimitiveGeneratedBuiltin (jit: JitCompiler) (name: string) (arity: int) (code: byte[]) : int64 =
    Js.Runtime.ManagedBoundary.registerManagedCallbackSurface
        name
        Js.Runtime.ManagedBoundary.PrimitiveCallback
        arity
    |> ignore
    registerManagedStubCode jit name arity code

let private registerNativeUndefinedBuiltin (jit: JitCompiler) (name: string) (arity: int) : int64 =
    let buf = CodeBuffer()
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    buf.Emit(X64.ret ())
    let funcAddr = int64 (jit.WriteCode(buf.ToArray()))
    Js.Runtime.BuiltinRegistry.registerByAddress name funcAddr arity
    funcAddr

/// How the generated stub decodes one JS argument before calling managed code.
[<RequireQualifiedAccess>]
type HostArg =
    /// A Smi, untagged (sar 3): the callback sees the plain integer.
    | Smi
    /// A heap reference: the callback sees the absolute native address (heap base +
    /// the 32-bit offset), or 0 when the argument is not a reference (tag bits set)
    /// or is the null offset.
    | Ref
    /// The bits as they are.
    | Raw

/// How the generated stub encodes the callback's int64 result for JS.
[<RequireQualifiedAccess>]
type HostResult =
    /// Tagged as a Smi (shl 3; or 1).
    | Smi
    /// Ignored; JS receives undefined.
    | Unit
    /// Returned as it is.
    | Raw

let mutable private hostBuiltinDelegates: Delegate list = []

/// The one generator of host builtin stubs: each argument is decoded by its kind, the
/// managed callback (plain int64 parameters) is called, and its result is encoded by
/// the result kind. Callbacks never see a tag.
let private registerManagedHostBuiltinAddr
    (jit: JitCompiler) (name: string) (args: HostArg list) (result: HostResult) (callback: Delegate)
    : int64 =
    hostBuiltinDelegates <- callback :: hostBuiltinDelegates
    let callbackPtr = Marshal.GetFunctionPointerForDelegate(callback)
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    let heapBaseDisp = int ContextOffsets.HeapBase - ContextSize
    let argRegs = [| Reg.RDI; Reg.RSI; Reg.RDX; Reg.RCX; Reg.R8; Reg.R9 |]
    args |> List.iteri (fun i kind ->
        let dst = argRegs.[i]
        buf.Emit(movRegMemDisp8 dst Reg.RBX (sbyte (16 + 8 * i)))
        match kind with
        | HostArg.Raw -> ()
        | HostArg.Smi -> buf.Emit(X64.sarImm dst 3)
        | HostArg.Ref ->
            // dst = (tag = 0 && offset <> 0) ? heapBase + offset : 0, without branches.
            buf.Emit(X64.xorRegReg Reg.R10 Reg.R10)
            buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 heapBaseDisp)
            buf.Emit(X64.movRegReg Reg.RAX dst)
            buf.Emit(andImm32 Reg.RAX 7)
            buf.Emit(X64.truncate32 dst)
            buf.Emit(X64.cmovne dst Reg.R10)
            buf.Emit(X64.addRegReg Reg.R11 dst)
            buf.Emit(X64.testRegReg dst dst)
            buf.Emit(X64.cmovne dst Reg.R11))
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(andImm32 Reg.RSP -16)
    emitManagedCallbackTarget buf name callbackPtr
    buf.Emit(X64.callReg Reg.RAX)
    if result = HostResult.Smi then
        buf.Emit(X64.shlImm Reg.RAX 3)
        buf.Emit(X64.orImm32 Reg.RAX 1)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    if result = HostResult.Unit then
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (int64 Js.Value.Tagged.jsUndefined)))
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    registerPrimitiveGeneratedBuiltin jit name args.Length (buf.ToArray())

let registerManagedHostBuiltin
    (jit: JitCompiler) (name: string) (args: HostArg list) (result: HostResult) (callback: Delegate)
    : unit =
    registerManagedHostBuiltinAddr jit name args result callback |> ignore

/// Decode a primitive chain id before managed compilation and return the raw
/// executable address. Neither side of this callback transports a JS value.
let private registerManagedPrimitiveChainToCodeBuiltin (jit: JitCompiler) (name: string) (callback: DomUnaryDelegate) =
    registerManagedHostBuiltinAddr jit name [ HostArg.Smi ] HostResult.Raw callback

/// Register an explicit primitive-int32 boundary. The JIT call ABI still carries
/// these values as JS immediates, but the generated adapter owns the tag
/// conversion; managed callbacks only see primitive integer payloads.
let registerManagedPrimitiveI32ResultBuiltin0 (jit: JitCompiler) (name: string) (callback: DomNullaryDelegate) =
    registerManagedHostBuiltin jit name [] HostResult.Smi callback

let registerManagedPrimitiveI32ArgUnitBuiltin1 (jit: JitCompiler) (name: string) (callback: DomUnaryDelegate) =
    registerManagedHostBuiltin jit name [ HostArg.Smi ] HostResult.Unit callback

let registerManagedPrimitiveI32ArgI32ResultBuiltin1 (jit: JitCompiler) (name: string) (callback: DomUnaryDelegate) =
    registerManagedHostBuiltin jit name [ HostArg.Smi ] HostResult.Smi callback

let registerManagedPrimitiveI32ArgI32ResultBuiltin2 (jit: JitCompiler) (name: string) (callback: DomBinaryDelegate) =
    registerManagedHostBuiltin jit name [ HostArg.Smi; HostArg.Smi ] HostResult.Smi callback

let registerManagedPrimitiveI32ArgI32ResultBuiltin3 (jit: JitCompiler) (name: string) (callback: DomTernaryDelegate) =
    registerManagedHostBuiltin jit name [ HostArg.Smi; HostArg.Smi; HostArg.Smi ] HostResult.Smi callback

let registerSharedBufferPrimitives (jit: JitCompiler) =
    registerManagedHostBuiltin jit "js_sab_alloc"
        [ HostArg.Raw; HostArg.Raw; HostArg.Raw; HostArg.Raw ] HostResult.Raw
        (HostQuaternaryDelegate(fun initialBytes maxBytes flags outDescPtr ->
            try
                let struct (handleId, dataPtr, lengthPtr) =
                    Js.Runtime.SharedBuffer.SharedBufferRegistry.create
                        initialBytes maxBytes ((flags &&& 1L) <> 0L) ((flags &&& 2L) <> 0L)
                let p = NativeInterop.NativePtr.ofNativeInt<int64> (nativeint outDescPtr)
                NativeInterop.NativePtr.set p 0 (int64 dataPtr)
                NativeInterop.NativePtr.set p 1 (int64 lengthPtr)
                NativeInterop.NativePtr.set p 2 maxBytes
                NativeInterop.NativePtr.set p 3 (int64 (uint32 handleId) ||| (flags <<< 32))
                0L
            with _ -> -1L))
    registerManagedHostBuiltin jit "js_sab_grow"
        [ HostArg.Raw; HostArg.Raw ] HostResult.Raw
        (DomBinaryDelegate(fun handleId newByteLength ->
            Js.Runtime.SharedBuffer.SharedBufferRegistry.grow (int handleId) newByteLength))
    registerManagedHostBuiltin jit "js_atomic_load"
        [ HostArg.Raw; HostArg.Raw ] HostResult.Raw
        (DomBinaryDelegate(fun addr width ->
            Js.Runtime.SharedBuffer.atomicLoad (nativeint addr) (int width)))
    registerManagedHostBuiltin jit "js_atomic_store"
        [ HostArg.Raw; HostArg.Raw; HostArg.Raw ] HostResult.Raw
        (DomTernaryDelegate(fun addr width value ->
            Js.Runtime.SharedBuffer.atomicStore (nativeint addr) (int width) value))
    registerManagedHostBuiltin jit "js_atomic_rmw"
        [ HostArg.Raw; HostArg.Raw; HostArg.Raw; HostArg.Raw ] HostResult.Raw
        (HostQuaternaryDelegate(fun addr width op value ->
            Js.Runtime.SharedBuffer.atomicRmw (nativeint addr) (int width) (int op) value))
    registerManagedHostBuiltin jit "js_atomic_cmpxchg"
        [ HostArg.Raw; HostArg.Raw; HostArg.Raw; HostArg.Raw ] HostResult.Raw
        (HostQuaternaryDelegate(fun addr width expected replacement ->
            Js.Runtime.SharedBuffer.atomicCmpXchg (nativeint addr) (int width) expected replacement))
    registerManagedHostBuiltin jit "js_atomic_wait"
        [ HostArg.Raw; HostArg.Raw; HostArg.Raw; HostArg.Raw ] HostResult.Raw
        (HostQuaternaryDelegate(fun addr width expected timeoutBits ->
            let timeoutMs = BitConverter.Int64BitsToDouble(timeoutBits)
            if width = 4L then
                int64 (Js.Runtime.SharedBuffer.atomicWait32 (nativeint addr) (int32 expected) timeoutMs)
            elif width = 8L then
                int64 (Js.Runtime.SharedBuffer.atomicWait64 (nativeint addr) expected timeoutMs)
            else
                3L))
    registerManagedHostBuiltin jit "js_atomic_notify"
        [ HostArg.Raw; HostArg.Raw ] HostResult.Raw
        (DomBinaryDelegate(fun addr count ->
            int64 (Js.Runtime.SharedBuffer.atomicNotify (nativeint addr) (int32 count))))
    registerManagedHostBuiltin jit "js_atomic_pause"
        [ HostArg.Raw ] HostResult.Raw
        (DomUnaryDelegate(fun iters ->
            Js.Runtime.SharedBuffer.atomicPause (int iters)
            0L))
    registerManagedHostBuiltin jit "js_sab_fill_desc"
        [ HostArg.Raw; HostArg.Raw ] HostResult.Raw
        (DomBinaryDelegate(fun handleId outDescPtr ->
            if Js.Runtime.SharedBuffer.SharedBufferRegistry.tryFillDescriptorOut (int handleId) (nativeint outDescPtr) then 1L else 0L))

let registerDefaultSharedBufferPrimitiveBuiltins (jit: JitCompiler) =
    registerManagedHostBuiltin jit "browser_buffer_from_string" [ HostArg.Ref ] HostResult.Smi
        (DomUnaryDelegate(fun _ -> -1L))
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
    registerSharedBufferPrimitives jit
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

/// Register the managed Number -> String core (Js.Runtime.NumberFormat.format: IEEE754
/// bits, mode, argument -> text length; the text goes to a fixed native buffer). The
/// delegate is process-local, so this runs on every startup path, cold and snapshot
/// alike; JIT code reaches the stub through the cell BuiltinRegistry publishes.
let registerNumberFormatHelper (jit: JitCompiler) =
    registerManagedPrimitiveI64ArgI64ResultBuiltin3 jit "num_format_host"
        (DomTernaryDelegate(fun bits mode argument -> Js.Runtime.NumberFormat.format bits mode argument))

/// Compile Main + direct-call-reachable functions eagerly (deferred functions compiled separately)
let private compileMainOnlyModule (backend: IBackend) (jit: JitCompiler) (prog: HL.Module) : nativeint =
    configureIndirectCallSafety jit
    LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
    LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
    LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
    LowerToLowIR.funcTableSetMeta <- Js.Compile.JsIR.setFunctionMeta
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

/// Each compilation gets its own scratch shape registry. Runtime shape evolution
/// lives in the native shape table for the active context; compile-time shape
/// collection should not share mutable registry state with it.
let private createCompileShapeRegistry () =
    let shapeRegistry = Js.Object.Shape.ShapeRegistry()
    let jitShapeCount = readCtx64 (int ContextOffsets.ShapeCount)
    shapeRegistry.SyncCounter(jitShapeCount)
    shapeRegistry

let private seedFrontendInlineCaches (shapeRegistry: Js.Object.Shape.ShapeRegistry) (prog: HL.Module) : HL.Module =
    Js.Compile.HlIcSeed.seedModule shapeRegistry prog

/// Test-only override: lets the JsIR→HL front-end engage on the HL/CPS tier
/// without the baseline JIT being active (used by the A2 differential harness
/// via plain `--run`). Default off; the app never sets it.
let private jsIrHlFrontendOverride () =
    System.Environment.GetEnvironmentVariable("JS_JSIR_HL_FRONTEND") = "1"

/// Lower a JS AST to JsIR. JsIR is the only JS front-end: an unsupported
/// construct is a hard error, never a silent fallback to another lowering.
let private compileProgramToJsIr (ast: Js.Lang.Ast.Program) =
    let jsIr = ast |> Js.Compile.JsAstToJsIR.compileProgram
    eprintfn "[jsir] front-end (stmts=%d strict=%b)" jsIr.Body.Length jsIr.IsStrict
    match jsIr.Body with
    | first :: _ ->
        eprintfn "[jsir] first=%s" (Js.Compile.JsIR.Pretty.stmtShape 6 first)
    | [] -> ()
    jsIr

/// The JS front-end: AST → JsIR → HighLang, with front-end inline caches seeded.
let private compileAstToHl
    (allowGlobalConstFold: bool)
    (preferBuiltinNamedGet: bool)
    (compileShapes: Js.Object.Shape.ShapeRegistry)
    (ast: Js.Lang.Ast.Program)
    : HL.Module =
    let options =
        { Js.Compile.JsIRToHL.defaultCompileOptions with
            AllowGlobalConstFold = allowGlobalConstFold
            PreferBuiltinNamedGet = preferBuiltinNamedGet }
    compileProgramToJsIr ast
    |> Js.Compile.JsIRToHL.compileProgramWithOptions options
    |> seedFrontendInlineCaches compileShapes

/// Compile JS source with functions through the HL/CPS optimizing pipeline.
/// Escaping functions are deferred (lazy stubs installed) when above threshold; otherwise compiled eagerly.
/// The HL/CPS compile of a parsed program (`source` is its text, or a stand-in of its size, for
/// the log and the large-source decisions).
let private compileHlCpsProgram (allowGlobalConstFold: bool) (jit: JitCompiler) (source: string) (ast: Js.Lang.Ast.Program) : CompiledFuncWithHeap =
    activeLazyJit <- Some jit
    let swTotal = System.Diagnostics.Stopwatch.StartNew()
    let logHlCpsStage (stage: string) =
        eprintfn "[hl-cps-compile] %s at %dms (len=%d)" stage swTotal.ElapsedMilliseconds source.Length
    let compileShapes = createCompileShapeRegistry ()
    let backend = X64Backend() :> IBackend
    logHlCpsStage "before-parse"
    logHlCpsStage "after-parse"
    let directOptimizing = (not useBaselineJIT) && directOptimizingEntryEnabled ()
    let preferBuiltinNamedGet = directOptimizing
    logHlCpsStage "before-jsir"
    let jsIrProg = compileProgramToJsIr ast
    logHlCpsStage "after-jsir"
    let preview =
        if source.Length <= 220 then source
        else source.Substring(0, 220) + "..."
    eprintfn "[jsir] source=%s" (preview.Replace("\n", "\\n").Replace("\r", "\\r"))
    let prog = lazy (
        let options =
            { Js.Compile.JsIRToHL.defaultCompileOptions with
                AllowGlobalConstFold = allowGlobalConstFold
                PreferBuiltinNamedGet = preferBuiltinNamedGet }
        Js.Compile.JsIRToHL.compileProgramWithOptions options jsIrProg
        |> seedFrontendInlineCaches compileShapes)
    syncShapeTable compileShapes

    startLazyProgram ()

    lazyCompilations <- lazyCompilations + 1

    // The JS front-end registers no FuncTable entries of its own — Linearity owns
    // funcTable registration and patching — so there is nothing to pre-seed here.
    let ftIndexList : (string * int) list = []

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
        lz.savedAllBindingsByName.[Id.toLabel name] <- b
    lz.savedAllHlDirectCallees <- bindingCallees
    lz.savedAllHlDeps <- bindingDeps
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
    let initReachable = Set.union directCallReachable hlMainReachable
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
    eprintfn "[lazy] threshold=%d total=%d eager=%d deferrable=%d lowReachable=%d hlReachable=%d initReachable=%d (funcTable=%d)"
        lazyThreshold totalIrFunctions eagerCount deferrableCount directCallReachable.Count hlMainReachable.Count initReachable.Count ftIndexList.Length

    if deferrableCount < lazyThreshold then
        LowerToLowIR.preseedIndices <- ftIndexList
        let addr = compileProgramToMachineCode backend jit (prog.Force())
        lazyEagerBytes <- lastMainModuleCodeSize
        lazyDeferredBytes <- 0
        lazyDeferredModules <- 0
        Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)
    else
        for name in deferrableNames do lz.deferredFunctionNames.Add(name) |> ignore
        match deferredLowSnapshotOpt, deferredLinearityFtOpt, deferredCfgSnapshotOpt, deferredCfgFtOpt with
            | Some deferredLowSnapshot, Some deferredLinearityFt, _, _ ->
                let deferredSnapshot = { deferredLowSnapshot with Main = Low.Return(Low.Lit(int64 Js.Value.Tagged.jsUndefined)) }
                lz.savedDeferredLowProgram <- Some deferredSnapshot
                let (funcsByName, calleesByName) = buildDeferredCallGraph deferredSnapshot
                lz.savedDeferredFunctionsByName <- funcsByName
                lz.savedDeferredDirectCallees <- calleesByName
                lz.savedDeferredLinearityFtIndices.Clear()
                lz.savedDeferredLowNameByFtIdx.Clear()
                for (name, idx) in deferredLinearityFt do
                    lz.savedDeferredLinearityFtIndices.[name] <- idx
                    lz.savedDeferredLowNameByFtIdx.[idx] <- name
                let ftIdxByLowName = deferredLinearityFt |> Map.ofList
                lz.savedDeferredFunctionsByFtIdx <-
                    funcsByName
                    |> Map.toList
                    |> List.choose (fun (name, f) ->
                        match Map.tryFind name ftIdxByLowName with
                        | Some ftIdx -> Some (ftIdx, f)
                        | None -> None)
                    |> Map.ofList
                lz.savedDeferredDirectCalleesByFtIdx <-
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
                lz.savedDeferredCfgProgram <- Some deferredCfgSnapshot
                let (funcsByName, calleesByName) = buildDeferredCfgCallGraph deferredCfgSnapshot
                lz.savedDeferredCfgFunctionsByName <- funcsByName
                lz.savedDeferredCfgDirectCallees <- calleesByName
                lz.savedDeferredCfgFtIndices.Clear()
                lz.savedDeferredCfgNameByFtIdx.Clear()
                for (name, idx) in deferredCfgFt do
                    lz.savedDeferredCfgFtIndices.[name] <- idx
                    lz.savedDeferredCfgNameByFtIdx.[idx] <- name
                let ftIdxByCfgName = deferredCfgFt |> Map.ofList
                lz.savedDeferredCfgFunctionsByFtIdx <-
                    funcsByName
                    |> Map.toList
                    |> List.choose (fun (name, f) ->
                        match Map.tryFind name ftIdxByCfgName with
                        | Some ftIdx -> Some (ftIdx, f)
                        | None -> None)
                    |> Map.ofList
                lz.savedDeferredCfgDirectCalleesByFtIdx <-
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
                lz.savedDeferredLowProgram <- None
                lz.savedDeferredCfgProgram <- None
                lz.savedDeferredFunctionsByName <- Map.empty
                lz.savedDeferredCfgFunctionsByName <- Map.empty
                lz.savedDeferredLowNameByFtIdx.Clear()
                lz.savedDeferredCfgNameByFtIdx.Clear()
                lz.savedDeferredFunctionsByFtIdx <- Map.empty
                lz.savedDeferredCfgFunctionsByFtIdx <- Map.empty
                lz.savedDeferredDirectCallees <- Map.empty
                lz.savedDeferredCfgDirectCallees <- Map.empty
                lz.savedDeferredDirectCalleesByFtIdx <- Map.empty
                lz.savedDeferredCfgDirectCalleesByFtIdx <- Map.empty
                lz.savedDeferredLinearityFtIndices.Clear()
                lz.savedDeferredCfgFtIndices.Clear()

        let stubbedProg =
            match prog.Force().Main with
            | HL.LetRec(bindings, body) ->
                let mutable eagerCount = 0
                let stubbedBindings = bindings |> List.map (fun ((name, parms, rest, expr) as binding) ->
                    let nameLabel = Id.toLabel name
                    if Set.contains nameLabel deferrableNames then
                        lz.savedDeferredBodies.[nameLabel] <- binding
                        let bodyFreeVars = HL.freeVars expr
                        let paramSet = Set.ofList (HL.Params.all parms)
                        let paramSet = match rest with Some r -> Set.add r paramSet | None -> paramSet
                        let captureVars = Set.difference bodyFreeVars paramSet |> Set.toList
                        let stubBody =
                            captureVars |> List.fold (fun acc v -> HL.Seq(HL.Var v, acc)) (HL.Lit(HL.LInt 3L))
                        (name, parms, rest, stubBody)
                    else
                        lz.savedNonEscapingBindings.Add(binding)
                        eagerCount <- eagerCount + 1
                        binding
                )
                eprintfn "[lazy] %d total IR functions: %d eager, %d deferrable"
                    (List.length bindings) eagerCount lz.savedDeferredBodies.Count
                { HL.Main = HL.LetRec(stubbedBindings, body) }
            | _ ->
                prog.Force()

        let deferredNameSet = lz.deferredFunctionNames |> Seq.toList |> Set.ofList
        lz.savedDeferredHlDirectCallees <-
            lz.savedDeferredBodies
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

        if lz.savedDeferredBodies.Count > 0 then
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

        registerLazyProgram ()
        lazyJit <- Some jit

        Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

let private compileWithFunctionsCoreHlCps (allowGlobalConstFold: bool) (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    let ast, _ = parseWithPreparseCache false source
    compileHlCpsProgram allowGlobalConstFold jit source ast

let private resetCompileWithFunctionsState () = startLazyProgram ()

let resetLazyCompilationForTesting () =
    resetCompileWithFunctionsState ()
    lazyPrograms.Clear()
    lazyJit <- None
    activeLazyJit <- None
    // The counter cell is a fixed cell kept for the process (lazyCompileCounterCell).
    if lazyCompileCounterAddr <> 0n then
        Marshal.WriteInt64(lazyCompileCounterAddr, 0L)
        lazyCompileCounterAddr <- 0n
    lazyCallbackDelegate <- null
    lazyTrampolineInitialized <- false
    lazyReturnUndefinedAddr <- 0L
    lazyTotalIRFunctions <- 0
    lazyEagerCount <- 0
    lazyDeferrableCount <- 0
    lazyEagerBytes <- 0
    lazyDeferredBytes <- 0
    lazyDeferredModules <- 0
    lazyCompilations <- 0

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

/// B4 closures always supply themselves at [rbp+32], even when the closed
/// optimized function doesn't capture anything. State the extra slot on the
/// function, not the closure: JS metadata and every existing callee stay intact.
/// The generic JS prologue handles missing and surplus arguments from argc.
let private baselineCallableEntry witness (f: Low.FunDef) =
    let mutable maxReg = (List.maxBy (fun (r: Low.VReg) -> r.Id) f.Params).Id
    let mutable returns = 0
    let work = System.Collections.Generic.Stack<Low.Expr>()
    let note (r: Low.VReg) = maxReg <- max maxReg r.Id
    work.Push f.Body
    while work.Count <> 0 do
        let node = work.Pop()
        Low.nodeRegisters node note
        match node with
        | Low.Return _ -> returns <- returns + 1
        | _ -> for child in snd (Low.exprStep node) do work.Push child
    // Closure conversion can already have inserted an unused env parameter
    // in an escaping, capture-free function. In that case the original B4
    // callee slot is exactly that parameter; inserting another shifts all args.
    let parameters =
        if f.EnvParam then f.Params
        else f.Params.Head :: Low.VReg.stated (maxReg + 1) ValueKind.Value :: f.Params.Tail
    // Some page callers (Function.prototype.call, B4 threaded words) reload R12
    // from context at return. Other internal JIT callers consume live R12. Keep
    // both current without copying the JS arguments into a wrapper frame.
    let allocSlot = Low.Lit (int64 contextPtr + int64 ContextOffsets.AllocPtr)
    // rewriteBottomUp visits siblings right-to-left. Number its returns
    // backwards so the leftmost still receives the first fresh register.
    let mutable last = maxReg + (if f.EnvParam then 0 else 1) + returns
    let body =
        Low.rewriteBottomUp (fun changed child node ->
            match node with
            | Low.Return _ ->
                let ptr = Low.VReg.stated last ValueKind.RawAddr
                last <- last - 1
                Low.LetAllocPtr(ptr, Low.Store(W64, allocSlot, Low.Vreg ptr, node))
            | _ when changed -> Low.mapChildren child node
            | _ -> node) f.Body
    let witnessed =
        match witness with
        | Some address -> Low.Store(W64, Low.Lit address, Low.Lit -1L, body)
        | None -> body
    { f with EnvParam = true; Params = parameters; Body = witnessed }

/// Compile only the selected FuncDef/continuation, never its containing script.
/// The isolated module returns its single entry as an escaping closure. Its
/// main is not executed; publish the native JS entry, not the module trampoline.
let private compilePageTier jit arity (witness: int64 option) produce =
    match produce () with
    | Error reason -> Error reason
    | Ok (prog, sourceLabel) ->
        configureJsLowering jit
        let compileShapes = createCompileShapeRegistry ()
        let prog = Js.Compile.HlIcSeed.seedHotModule compileShapes prog
        syncShapeTable compileShapes
        let contract = ProgramOptimizationContract.openWorld
        let linear = compileModuleToCps prog |> Linearity.linearizeProgramWithOptimizationContract contract
        let low = LowerToLowIR.lowerProgramWithOptimizationContract contract linear true false
        let slots = LowerToLowIR.getLinearityFuncTableIndices()
        match Map.toList slots with
        | [entryLabel, _] ->
            let entry = low.Functions |> List.find (fun f -> f.Name = entryLabel)
            let frame = sprintf "this=%b env=%b direct=%b params=%d args=%d"
                            entry.ThisParam entry.EnvParam entry.DirectCallAbi entry.Params.Length arity
            if witness.IsSome then eprintfn "[tier-frame] %s %s" sourceLabel frame
            let expected = arity + 1 + (if entry.EnvParam then 1 else 0)
            let mutable readsEnv = false
            if entry.EnvParam && entry.ThisParam && entry.Params.Length = expected then
                let env = entry.Params.[1]
                Low.iterRegisters (fun r -> if r = env then readsEnv <- true) entry.Body
            if readsEnv || entry.DirectCallAbi || not entry.ThisParam || entry.Params.Length <> expected then
                Error (sprintf "%s: incompatible lowered closure frame (%s readsEnv=%b)" sourceLabel frame readsEnv)
            else
                let functions =
                    low.Functions |> List.map (fun f ->
                        if f.Name = entryLabel then baselineCallableEntry witness f else f)
                let program = { low with Functions = functions }
                let bytes, patches, labels =
                    compileProgramToBytesWithLabels (X64Backend() :> IBackend) (getBuiltinRegistry()) program true
                let offset = Map.find entryLabel labels
                let addr = int64 (writeCodeWithAddrPatches jit bytes patches)
                registerCodeBlock addr bytes.Length labels
                registerExternalPerfMapCodeBlock addr bytes.Length (Map.ofList [sourceLabel, offset])
                Ok (addr + int64 offset)
        | _ -> Error (sprintf "%s: expected one escaping entry, found %d" sourceLabel slots.Count)

let private pageTiering jit : Js.Compile.BaselineV4.TieringOptions option =
    let threshold name =
        match Int32.TryParse(Environment.GetEnvironmentVariable name) with
        | true, n when n > 0 -> n
        | _ -> 0
    let calls, backedges = threshold "JS_HOT_CALL", threshold "JS_HOT_BACKEDGE"
    if calls = 0 && backedges = 0 then None
    else
        Some { CallThreshold = calls; BackedgeThreshold = backedges
               Trace = Environment.GetEnvironmentVariable "JS_TIER_TRACE" = "1"
               CompileFunction = fun fn witness ->
                    compilePageTier jit fn.Parameters.Length witness (fun () -> Js.Compile.JsIRToHL.tryCompileTierFunction fn)
               CompileLoop = fun fn loop locals witness ->
                    compilePageTier jit locals.Length witness (fun () -> Js.Compile.JsIRToHL.tryCompileTierLoop fn loop locals) }

let private compileBaselineV4
    (jit: JitCompiler)
    (compileShapes: Js.Object.Shape.ShapeRegistry)
    (deferFunctionBodies: bool)
    (tiering: Js.Compile.BaselineV4.TieringOptions option)
    (program: Js.Lang.Ast.Program)
    : nativeint =
    let profileEnabled = baselineV4ProfileEnabled()
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let initTicks =
        measureCompileUnitTicks profileEnabled (fun () ->
            resetCompileWithFunctionsState ()
            lazyCompilations <- lazyCompilations + 1
            lazyJit <- Some jit)
    let jsir, jsirTicks =
        measureCompileTicks profileEnabled (fun () -> Js.Compile.JsAstToJsIR.compileProgram program)
    let lowerMs = sw.ElapsedMilliseconds
    let result, b4CompileTicks =
        measureCompileTicks profileEnabled (fun () ->
            Js.Compile.BaselineV4.compileProgramWithOptions
                jit
                { Js.Compile.BaselineV4.defaultCompileOptions with
                    ShapeRegistry = Some compileShapes
                    SyncShapeTable = Some syncShapeTable
                    Tiering = tiering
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
            Js.Runtime.FuncTable.registerCodePositions codeBase result.Code.Length "" result.Positions
            registerExternalPerfMapCodeBlock
                codeBase
                result.Code.Length
                (Map.ofList [ sprintf "b4_root_len%d" result.Code.Length, 0 ]))
    let totalMs = sw.ElapsedMilliseconds
    match System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_DUMP_PATH") with
    | null | "" -> ()
    | dumpPath ->
        try System.IO.File.WriteAllBytes(dumpPath, result.Code) with _ -> ()
    eprintfn
        "[compile-baseline-v4] lower=%dms emit=%dms total=%dms code=%d words=%d unsupported=%d deferBodies=%b base=0x%X"
        lowerMs
        emitMs
        totalMs
        result.Code.Length
        result.WordCount
        result.UnsupportedCount
        deferFunctionBodies
        addr
    if profileEnabled then
        // The size denominator walks deferred bodies too; only the profiler consumes it.
        let jsirNodes, nodeCountTicks =
            measureCompileTicks true (fun () -> Js.Compile.JsIR.Analysis.stmtListNodeCount jsir.Body)
        let bytesPerNode = if jsirNodes = 0 then 0.0 else float result.Code.Length / float jsirNodes
        let p = result.Profile
        eprintfn
            "[compile-baseline-v4-profile] syncShapes=%dus init=%dus astToJsir=%dus nodeCount=%dus b4Total=%dus b4Analyze=%dus b4StackSlots=%dus b4Init=%dus b4Hoist=%dus b4Body=%dus b4Finish=%dus jitWrite=%dus register=%dus rootCode=%d nestedFns=%d nestedCode=%d nestedWrite=%dus totalCode=%d nodes=%d bytesPerNode=%.2f"
            (compileTicksToUs syncShapeTicks)
            (compileTicksToUs initTicks)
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
            jsirNodes
            bytesPerNode
    addr

let private compileBaselineAstOrHl
    (allowGlobalConstFold: bool)
    (jit: JitCompiler)
    (compileShapes: Js.Object.Shape.ShapeRegistry)
    (deferFunctionBodies: bool)
    (tiering: Js.Compile.BaselineV4.TieringOptions option)
    (program: Js.Lang.Ast.Program)
    : CompiledFuncWithHeap =
    // await and yield suspend on baseline activations, so every script - generators
    // and async functions mixed included - is baseline's.
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(
        compileBaselineV4 jit compileShapes deferFunctionBodies tiering program)

let private compileWithFunctionsCore (allowGlobalConstFold: bool) (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    let compile () =
        activeLazyJit <- Some jit
        // JS_JSIR_HL_FRONTEND=1 (test-only, A2 differential harness) forces the
        // hl-cps branch so the JsIR→HL front-end probe can engage under --baseline.
        if useBaselineJIT && baselineCompilerEnabled() && not (jsIrHlFrontendOverride ()) then
            let profileEnabled = baselineV4ProfileEnabled()
            let sourceStart =
                if profileEnabled then System.Diagnostics.Stopwatch.GetTimestamp() else 0L
            let compileShapes = createCompileShapeRegistry ()
            let ast, parseTicks = parseWithPreparseCache profileEnabled source
            let result, baselineTicks =
                measureCompileTicks profileEnabled (fun () ->
                    compileBaselineAstOrHl
                        allowGlobalConstFold
                        jit
                        compileShapes
                        (baselineV4DeferBodiesForSourceLength source.Length)
                        (pageTiering jit)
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
            let largeSource = source.Length >= 500_000
            eprintfn "[jsir-wrapper] branch=hl-cps baseline=%b large=%b" useBaselineJIT largeSource
            compileWithFunctionsCoreHlCps allowGlobalConstFold jit source
    compile ()

/// The stub of a compiling builtin (`eval_compile`, `dynamic_function_compile`): its first three
/// arguments go to the managed compiler `compileAddr`, which returns the executable address of
/// a script or 0; the script is run and its completion value returned, or on 0 the fourth
/// argument (rooted across compilation) is called to throw.
let private registerCompileAndRunStub (jit: JitCompiler) (name: string) (compileAddr: int64) =
    match Js.Runtime.BuiltinRegistry.tryGet name with
    | Some builtin when jit.ContainsExecAddress builtin.Address -> ()
    | _ ->
        let buf = CodeBuffer()
        let spill = int ContextOffsets.GcRootSpillBase - ContextSize
        let count = int ContextOffsets.GcRootSpillCount - ContextSize
        let alloc = int ContextOffsets.AllocPtr - ContextSize
        buf.Emit(X64.push Reg.RBP)
        buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
        // Root the SyntaxError thrower across managed compilation. Do not wrap
        // evaluation in a new exception handler, checkpoint or execution budget.
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP 40y)
        buf.Emit(X64.push Reg.RDX)
        buf.Emit(X64.movImm64 Reg.RDX 1UL)
        buf.Emit(X64.push Reg.RDX)
        buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 spill)
        buf.Emit(X64.push Reg.RCX)
        buf.Emit(movMemDisp32Reg Reg.R14 spill Reg.RSP)
        buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 count)
        buf.Emit(X64.push Reg.RCX)
        buf.Emit(movMemDisp32Reg Reg.R14 count Reg.RDX)
        for offset in [32y; 24y; 16y] do
            buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP offset)
            buf.Emit(X64.push Reg.RDX)
        buf.EmitCallAddr compileAddr
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP -24y)
        buf.Emit(movMemDisp32Reg Reg.R14 spill Reg.RDX)
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP -32y)
        buf.Emit(movMemDisp32Reg Reg.R14 count Reg.RDX)
        buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
        let failed = buf.Position
        buf.Emit(X64.jeRel32 0)
        buf.Emit(X64.movRegReg Reg.RDI Reg.R14)
        buf.Emit(X64.subImm32 Reg.RDI ContextSize)
        buf.Emit(X64.callReg Reg.RAX)
        buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 alloc)
        let finish = buf.Position
        buf.Emit(X64.jmpRel32 0)
        buf.PatchInt32(failed + 2, buf.Position - (failed + 6))
        buf.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
        buf.Emit(X64.push Reg.RDX)
        buf.Emit(X64.push Reg.RDX)
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP -8y)
        buf.Emit(X64.push Reg.RDX)
        buf.EmitCallAddr (Js.Runtime.BuiltinRegistry.getAddress "fn_apply")
        buf.PatchInt32(finish + 1, buf.Position - (finish + 5))
        buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
        buf.Emit(X64.pop Reg.RBP)
        buf.Emit(X64.ret ())
        let addr, _ = writeCodeBuffer jit buf
        Js.Runtime.BuiltinRegistry.registerByAddress name (int64 addr) 4


/// A script compiled at run time (new Function, eval): its executable address. On the HL tier
/// (the optimizing entry) an indirect eval or a Function constructor's script compiles on HL
/// too, in a lazy state of its own; a direct eval, which reaches its caller's scope, and every
/// script on the baseline tier compile on baseline.
let private compileRuntimeScript (jit: JitCompiler) (source: string) (ast: Js.Lang.Ast.Program) (direct: bool) (deferBodies: bool) : int64 =
    if not direct && not useBaselineJIT && directOptimizingEntryEnabled () then
        eprintfn "[jsir-wrapper] branch=hl-cps runtime-script=true"
        let compiled = compileHlCpsProgram true jit source ast
        int64 (Marshal.GetFunctionPointerForDelegate compiled)
    else
        int64 (compileBaselineV4 jit (createCompileShapeRegistry ())
                    deferBodies (pageTiering jit) ast)

/// A UTF-16 string of the JS heap (flat: header, then the code units), "" for no reference.
let private readHeapString (address: nativeint) =
    if address = 0n then ""
    else
        let length = int (uint32 (Marshal.ReadInt32 address) >>> 8)
        Marshal.PtrToStringUni(address + 4n, length)

/// CreateDynamicFunction (`new Function(...)`, event handler content attributes): the request
/// the runtime (LangIntrinsicsRuntime.createDynamicFunction) stages part by part - the name, the
/// parameter names or parameter text, the body - each copied here as it arrives; then
/// `dynamic_function_compile` parses the parameters and the body EACH ALONE
/// (Parser.parseDynamicFunction) and builds the script as syntax, never as source text:
///   no scope objects:  ({ [name]: function (params) { body } })[name]
///   n scope objects:   (function (%scope0, ..., %scope<n-1>) {
///                         with (%scope<n-1>) ... with (%scope0) { return <the above> } })
/// so the function's scope chain is %scope0 (innermost) ... %scope<n-1>, then the global scope.
/// The name comes from the property definition (NamedEvaluation): it is not a binding.
type private DynamicFunctionRequest = {
    mutable Name: string
    Names: ResizeArray<string>
    mutable ParameterText: string option
    mutable Body: string
    mutable Error: string
    mutable IsAsync: bool }

let private dynamicFunction =
    { Name = "anonymous"; Names = ResizeArray(); ParameterText = None; Body = ""; Error = ""; IsAsync = false }

let private dynamicFunctionProgram (scopeCount: int) : Js.Lang.Ast.Program =
    let request = dynamicFunction
    let parameters =
        match request.ParameterText with
        | Some text -> Js.Lang.Parser.ParameterText text
        | None -> Js.Lang.Parser.ParameterNames (List.ofSeq request.Names)
    let fn = Js.Lang.Parser.parseDynamicFunction request.IsAsync request.Name parameters request.Body
    let named =
        Js.Lang.Ast.EProperty(Js.Lang.Ast.EObject [ Js.Lang.Ast.PropName request.Name, fn ], request.Name)
    if scopeCount = 0 then [ Js.Lang.Ast.SExpr named ]
    else
        let scopes = [ for i in 0 .. scopeCount - 1 -> "%scope" + string i ]
        let body =
            List.fold (fun body scope -> [ Js.Lang.Ast.SWith(Js.Lang.Ast.EVar scope, body) ])
                [ Js.Lang.Ast.SReturn(Some named) ] scopes
        [ Js.Lang.Ast.SExpr(Js.Lang.Ast.EFunction(None, scopes, body)) ]

/// Error stacks: `error_capture_stack` describes the JS frames that are running, as the
/// lines of an Error's `stack` (FuncTable.describeStack), in a new string;
/// `engine_error_frames` those described when a pre-built error was last thrown;
/// `script_source_url` sets the URL errors of the next page script name.
let private engineTypeErrorCallback =
    Js.Runtime.FuncTable.EngineTypeErrorCallback(fun low isNull ->
        let heap = Js.Runtime.Heap.get()
        heap.SyncWithJitAllocPtr(readCtx (int ContextOffsets.AllocPtr))
        try
            let frames = Js.Runtime.FuncTable.describeStackFrom low (readCtx64 (int ContextOffsets.EntryRBP))
            Js.Runtime.FuncTable.lastEngineErrorFrames <- frames
            let tmplBits =
                readCtx64 (if isNull <> 0L then int ContextOffsets.TypeErrorNullValue else int ContextOffsets.TypeErrorUndefinedValue)
            if tmplBits = 0L || (tmplBits &&& 7L) <> 0L then
                tmplBits
            else
                let tmplPtr = heap.HeapBase + nativeint (uint32 tmplBits)
                let hdr0 = Marshal.ReadInt32(tmplPtr)
                let shapeId = Marshal.ReadInt32(tmplPtr + 4n)
                let tmplPropsOff = uint32 (Marshal.ReadInt32(tmplPtr + 8n))
                let dynMap = Marshal.ReadInt32(tmplPtr + 12n)
                let hidden = Marshal.ReadInt32(tmplPtr + 16n)
                if tmplPropsOff = 0u then
                    tmplBits
                else
                    let tmplPropsPtr = heap.HeapBase + nativeint tmplPropsOff
                    let propsHdr = Marshal.ReadInt32(tmplPropsPtr)
                    let cap = int (uint32 propsHdr >>> 16)
                    let prefix =
                        if isNull <> 0L then "TypeError: Cannot read properties of null"
                        else "TypeError: Cannot read properties of undefined"
                    let stackVal = heap.AllocStringValue(prefix + frames)
                    let objPtr = heap.AllocRaw(24)
                    let propsBytes = (4 + cap * 4 + 7) &&& ~~~7
                    let propsPtr = heap.AllocRaw(propsBytes)
                    Marshal.WriteInt32(propsPtr, propsHdr)
                    for i = 0 to cap - 1 do
                        let off = 4n + nativeint (i * 4)
                        Marshal.WriteInt32(propsPtr + off, Marshal.ReadInt32(tmplPropsPtr + off))
                    let oldBase = heap.OldGenBase()
                    let oldEnd = heap.OldGenEnd()
                    let cardTable = nativeint (readCtx64 (int ContextOffsets.CardTableBase))
                    let cardSummary = nativeint (readCtx64 (int ContextOffsets.CardSummaryBase))
                    let markSpan (p: nativeint) (len: int) =
                        if p >= oldBase && p < oldEnd && len > 0 then
                            let firstOff = uint64 (int64 (p - heap.HeapBase))
                            let lastOff = uint64 (int64 (p + nativeint (len - 1) - heap.HeapBase))
                            if cardTable <> 0n then
                                for c in (firstOff >>> Js.IR.RuntimeContextLayout.CardShift) .. (lastOff >>> Js.IR.RuntimeContextLayout.CardShift) do
                                    Marshal.WriteByte(cardTable + nativeint c, 1uy)
                            if cardSummary <> 0n then
                                for s in (firstOff >>> Js.IR.RuntimeContextLayout.CardSummaryShift) .. (lastOff >>> Js.IR.RuntimeContextLayout.CardSummaryShift) do
                                    Marshal.WriteByte(cardSummary + nativeint s, 1uy)
                    let mutable newDynRef = dynMap
                    let mutable stackUpdated = false
                    if dynMap <> 0 && (dynMap &&& 7) = 0 then
                        let tmplDynPtr = heap.HeapBase + nativeint (uint32 dynMap)
                        if (uint32 (Marshal.ReadInt32(tmplDynPtr)) &&& 0xFFu) = 9u then
                            let capSmi = Marshal.ReadInt32(tmplDynPtr + 16n)
                            let dynCap = int (uint32 capSmi >>> 3)
                            let bucketsRef = Marshal.ReadInt32(tmplDynPtr + 20n)
                            let flagsRef = Marshal.ReadInt32(tmplDynPtr + 8n)
                            if dynCap > 0 && bucketsRef <> 0 && (bucketsRef &&& 7) = 0 then
                                let tmplBucketsPtr = heap.HeapBase + nativeint (uint32 bucketsRef)
                                let bucketsHdr = uint32 (Marshal.ReadInt32(tmplBucketsPtr))
                                if (bucketsHdr &&& 0xFFu) = 4u && (bucketsHdr >>> 16) <> 0xFFFFu then
                                    let newDynPtr = heap.AllocRaw(24)
                                    for w = 0 to 5 do
                                        Marshal.WriteInt32(newDynPtr + nativeint (w * 4), Marshal.ReadInt32(tmplDynPtr + nativeint (w * 4)))
                                    let bucketsBytes = 8 + dynCap * 8
                                    let newBucketsPtr = heap.AllocRaw(bucketsBytes)
                                    for w = 0 to (bucketsBytes / 4) - 1 do
                                        Marshal.WriteInt32(newBucketsPtr + nativeint (w * 4), Marshal.ReadInt32(tmplBucketsPtr + nativeint (w * 4)))
                                    for i = 0 to dynCap - 1 do
                                        let entryPtr = newBucketsPtr + 8n + nativeint (i * 8)
                                        let k = Marshal.ReadInt32(entryPtr)
                                        if k <> 0 && (k &&& 7) = 0 then
                                            let keyPtr = heap.HeapBase + nativeint (uint32 k)
                                            if (Marshal.ReadInt32(keyPtr) &&& 0xFF) = 1 && heap.ReadString(keyPtr) = "stack" then
                                                Marshal.WriteInt32(entryPtr + 4n, stackVal.Bits)
                                                stackUpdated <- true
                                    Marshal.WriteInt32(newDynPtr + 20n, Js.Value.Tagged.heapOffsetOfAbsolute newBucketsPtr)
                                    if flagsRef <> 0 && (flagsRef &&& 7) = 0 then
                                        let tmplFlagsPtr = heap.HeapBase + nativeint (uint32 flagsRef)
                                        let flagsHdr = uint32 (Marshal.ReadInt32(tmplFlagsPtr))
                                        if (flagsHdr &&& 0xFFu) = 4u && (flagsHdr >>> 16) <> 0xFFFFu then
                                            let flagsLen = int (flagsHdr >>> 16)
                                            let flagsBytes = (8 + flagsLen * 4 + 7) &&& ~~~7
                                            let newFlagsPtr = heap.AllocRaw(flagsBytes)
                                            for w = 0 to 1 + flagsLen do
                                                Marshal.WriteInt32(newFlagsPtr + nativeint (w * 4), Marshal.ReadInt32(tmplFlagsPtr + nativeint (w * 4)))
                                            if flagsBytes > 8 + flagsLen * 4 then
                                                Marshal.WriteInt32(newFlagsPtr + nativeint (8 + flagsLen * 4), 0)
                                            Marshal.WriteInt32(newDynPtr + 8n, Js.Value.Tagged.heapOffsetOfAbsolute newFlagsPtr)
                                            markSpan newFlagsPtr flagsBytes
                                    newDynRef <- Js.Value.Tagged.heapOffsetOfAbsolute newDynPtr
                                    markSpan newDynPtr 24
                                    markSpan newBucketsPtr bucketsBytes
                    if not stackUpdated then
                        let stackHash = Js.Runtime.Builtins.hashPropertyName "stack"
                        let shapeTableAddr = readCtx64 (int ContextOffsets.ShapeTableBase)
                        if shapeTableAddr <> 0L then
                            let firstBlock = ShapeTable(shapeTableAddr).Block(int64 (uint32 shapeId >>> 8))
                            let totalProps = firstBlock.PropCount
                            let mutable curBlock = firstBlock
                            let mutable slotInBlock = 0
                            let mutable idx = 0
                            let mutable found = false
                            while idx < totalProps && not found do
                                let p = curBlock.Prop(slotInBlock)
                                if p.NameHash = stackHash then
                                    let si = p.SlotIndex &&& 0xFFFF
                                    if si >= 0 && si < cap then
                                        Marshal.WriteInt32(propsPtr + 4n + nativeint (si * 4), stackVal.Bits)
                                    found <- true
                                else
                                    idx <- idx + 1
                                    slotInBlock <- slotInBlock + 1
                                    if idx < totalProps && slotInBlock >= MaxPropsPerBlock then
                                        match curBlock.NextBlock with
                                        | Some nb ->
                                            curBlock <- nb
                                            slotInBlock <- 0
                                        | None ->
                                            idx <- totalProps
                    Marshal.WriteInt32(objPtr, hdr0)
                    Marshal.WriteInt32(objPtr + 4n, shapeId)
                    Marshal.WriteInt32(objPtr + 8n, Js.Value.Tagged.heapOffsetOfAbsolute propsPtr)
                    Marshal.WriteInt32(objPtr + 12n, newDynRef)
                    Marshal.WriteInt32(objPtr + 16n, hidden)
                    Marshal.WriteInt32(objPtr + 20n, 0)
                    markSpan objPtr 24
                    markSpan propsPtr propsBytes
                    int64 (uint32 (Js.Value.Tagged.ofObject objPtr).Bits)
        finally
            writeCtx (int ContextOffsets.AllocPtr) (heap.FreePtr()))

let private engineTypeErrorCallbackPtr () =
    int64 (Marshal.GetFunctionPointerForDelegate engineTypeErrorCallback)

let private initErrorStacks (jit: JitCompiler) =
    let newString (text: string) =
        let heap = Js.Runtime.Heap.get()
        Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
        try int64 (Js.Runtime.Heap.allocStringValue text).Bits
        finally writeCtx(int ContextOffsets.AllocPtr) (heap.FreePtr())
    registerManagedHostBuiltin jit "error_capture_stack" [] HostResult.Raw
        (DomNullaryDelegate(fun () ->
            let marker = NativeInterop.NativePtr.stackalloc<byte> 1
            let low = NativeInterop.NativePtr.toNativeInt marker |> int64
            newString (Js.Runtime.FuncTable.describeStackFrom low (readCtx64 (int ContextOffsets.EntryRBP)))))
    registerManagedHostBuiltin jit "engine_error_frames" [] HostResult.Raw
        (DomNullaryDelegate(fun () -> newString Js.Runtime.FuncTable.lastEngineErrorFrames))
    // The throwers of the pre-built errors (snapshot code) reach their callbacks through
    // import slots of this process.
    Js.Asm.Memory.ImportSlots.set Js.Runtime.FuncTable.engineErrorFramesImportKey (Js.Runtime.FuncTable.engineErrorFramesCallbackPtr ())
    Js.Asm.Memory.ImportSlots.set Js.Runtime.FuncTable.engineTypeErrorImportKey (engineTypeErrorCallbackPtr ())
    registerManagedHostBuiltin jit "script_source_url" [ HostArg.Ref; HostArg.Ref ] HostResult.Smi
        (DomBinaryDelegate(fun url importBase ->
            Js.Runtime.FuncTable.currentSourceUrl <- readHeapString (nativeint url)
            Js.Runtime.FuncTable.currentSourceImportBase <- readHeapString (nativeint importBase)
            0L))

let private initDynamicFunction (jit: JitCompiler) =
    // (kind, text): 0 starts a request, 1 the name, 2 a parameter name, 3 parameter text, 4 the body, 5 marks async.
    registerManagedHostBuiltin jit "dynamic_function_part" [ HostArg.Smi; HostArg.Ref ] HostResult.Smi
        (DomBinaryDelegate(fun kind address ->
            let text = readHeapString (nativeint address)
            let request = dynamicFunction
            match kind with
            | 0L ->
                request.Name <- "anonymous"; request.Names.Clear(); request.ParameterText <- None
                request.Body <- ""; request.Error <- ""; request.IsAsync <- false
            | 1L -> request.Name <- text
            | 2L -> request.Names.Add text
            | 3L -> request.ParameterText <- Some text
            | 5L -> request.IsAsync <- true
            | _ -> request.Body <- text
            0L))
    // The message of the last failed compilation, as a new string.
    registerManagedHostBuiltin jit "dynamic_function_error" [] HostResult.Raw
        (DomNullaryDelegate(fun () ->
            let heap = Js.Runtime.Heap.get()
            Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
            try int64 (Js.Runtime.Heap.allocStringValue dynamicFunction.Error).Bits
            finally writeCtx(int ContextOffsets.AllocPtr) (heap.FreePtr())))
    let compile = DomTernaryDelegate(fun scopeCount _ _ ->
        let heap = Js.Runtime.Heap.get()
        Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
        try
            try
                let program = dynamicFunctionProgram (int scopeCount)
                let ast = Js.Lang.Ast.prepareEvalProgram Js.Lang.Parser.parseDeferredBody false false program
                compileRuntimeScript jit dynamicFunction.Body ast false (baselineV4DeferBodiesForSourceLength dynamicFunction.Body.Length)
            with ex ->
                dynamicFunction.Error <- ex.Message
                0L
        finally writeCtx(int ContextOffsets.AllocPtr) (heap.FreePtr()))
    let compileAddr =
        registerManagedHostBuiltinAddr jit "compile_dynamic_function" [HostArg.Smi; HostArg.Smi; HostArg.Smi] HostResult.Raw compile
    registerCompileAndRunStub jit "dynamic_function_compile" compileAddr

let initDynCompile (jit: JitCompiler) =
    // Copy UTF-16 (including lone surrogates) before compilation can move the
    // source. Only the generated script's executable address crosses back.
    let compile = DomTernaryDelegate(fun sourceAddress direct strict ->
        let address = nativeint sourceAddress
        let length = int (uint32 (Marshal.ReadInt32 address) >>> 8)
        let source = Marshal.PtrToStringUni(address + 4n, length)
        let heap = Js.Runtime.Heap.get()
        Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
        try
            try
                let parsed = Js.Lang.Parser.parseEval (strict <> 0L) source
                let ast = Js.Lang.Ast.prepareEvalProgram Js.Lang.Parser.parseDeferredBody (direct <> 0L) (strict <> 0L) parsed
                compileRuntimeScript jit source ast (direct <> 0L) (baselineV4DeferBodiesForSourceLength source.Length)
            with ex ->
                eprintfn "[eval] compilation failed: %s" ex.Message
                0L
        finally writeCtx(int ContextOffsets.AllocPtr) (heap.FreePtr()))
    let compileAddr =
        registerManagedHostBuiltinAddr jit "compile_eval_source" [HostArg.Ref; HostArg.Smi; HostArg.Smi] HostResult.Raw compile
    registerCompileAndRunStub jit "eval_compile" compileAddr
    initDynamicFunction jit
    initErrorStacks jit

// ============================================================================
// TypeError Throw (property access on null/undefined)
// ============================================================================

/// Call FuncTable's engine-error frame capture with the stack pointer (a native call on
/// a 16-byte aligned stack). Clobbers the registers a native call may.
let private emitCaptureEngineErrorFrames (buf: CodeBuffer) =
    buf.Emit(X64.movRegReg Reg.RDI Reg.RSP)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RSP)
    buf.Emit(andImm32 Reg.RSP -16)
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(Js.Asm.Memory.ImportSlots.movRaxFromBoundSlot
                Js.Runtime.FuncTable.engineErrorFramesImportKey (Js.Runtime.FuncTable.engineErrorFramesCallbackPtr ()))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.pop Reg.RAX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RAX)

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

    // --- Phase 1: Capture stack & clone a fresh TypeError object ---
    let handlerChainDisp = int ContextOffsets.ExceptionHandlerChain - ContextSize
    let exceptionValueDisp = int ContextOffsets.ExceptionValue - ContextSize
    let entryRBPDisp = int ContextOffsets.EntryRBP - ContextSize
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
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
    emitStoreCtx allocPtrDisp Reg.R12
    buf.Emit(X64.xorRegReg Reg.RSI Reg.RSI)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 16y)
    buf.Emit(andImm32 Reg.RCX 7)
    buf.Emit(X64.cmpImm32 Reg.RCX 2)  // 2 = null
    buf.Emit(X64.jneRel32 0)
    let jneNotNullPatch = buf.Position - 4
    buf.Emit(X64.movImm64 Reg.RSI 1UL)
    let afterTagCheckPos = buf.Position
    buf.PatchInt32(jneNotNullPatch, afterTagCheckPos - (jneNotNullPatch + 4))
    buf.Emit(X64.movRegReg Reg.RDI Reg.RSP)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RSP)
    buf.Emit(andImm32 Reg.RSP -16)
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(Js.Asm.Memory.ImportSlots.movRaxFromBoundSlot
                Js.Runtime.FuncTable.engineTypeErrorImportKey (engineTypeErrorCallbackPtr ()))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.pop Reg.RDX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RDX)
    emitLoadCtx Reg.R12 allocPtrDisp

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

/// Initialize RangeError throw infrastructure for native runtime builtins: one
/// no-argument thrower per pre-built RangeError (TypedPtr.PrebuiltRangeError), each
/// raising its own message.
let initRangeErrorThrow (jit: JitCompiler) =
    let emitThrower (name: string) (index: int64) =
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

        // RangeErrorValue holds the array of pre-built errors (TypedPtr.PrebuiltRangeError):
        // element `index`, a 32-bit reference (zero-extended: a heap reference has tag 0).
        // Before the runtime has built it (start-up), the pre-built TypeError.
        emitLoadCtx Reg.RAX rangeErrorDisp
        buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
        buf.Emit(X64.jeRel32 0)
        let jeNoRangeErrorsPatch = buf.Position - 4
        buf.Emit(movReg32MemSibDisp8 Reg.RAX Reg.R14 Reg.RAX 1
                     (int8 (Js.QuoteLang.TypedPtr.Offsets.ArrayData + index * 4L)))
        buf.Emit(X64.jmpRel32 0)
        let jmpHaveRangeErrorPatch = buf.Position - 4
        buf.PatchInt32(jeNoRangeErrorsPatch, buf.Position - (jeNoRangeErrorsPatch + 4))
        emitLoadCtx Reg.RAX typeErrorUndefDisp
        let haveRangeErrorPos = buf.Position
        buf.PatchInt32(jmpHaveRangeErrorPatch, haveRangeErrorPos - (jmpHaveRangeErrorPatch + 4))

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
        Js.Runtime.BuiltinRegistry.registerByAddress name funcAddr 0
    Js.QuoteLang.TypedPtr.PrebuiltRangeError.throwerNames
    |> Array.iteri (fun index name -> emitThrower name (int64 index))

let compileWithFunctions (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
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

/// Compile JS source (convenience wrapper)
let compileSource (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    compileWithFunctions jit source

/// Compile source with builtin-call rewrite enabled ($name(...) -> EBuiltinCall("name", ...)).
/// Intended for privileged runtime shims (e.g. DOM bridge adapters), not untrusted user code.
let compileWithBuiltinAccess (forceBaseline: bool) (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    let prev = useBaselineJIT
    let directOptimizing = directOptimizingEntryEnabled ()
    let useBaselineBuiltinAccess = forceBaseline || baselineV4Enabled()
    useBaselineJIT <- useBaselineBuiltinAccess
    try
        let compile () =
            let sw0 = System.Diagnostics.Stopwatch.StartNew()
            let ast = parse source |> Js.Lang.Ast.rewriteBuiltins Js.Lang.Parser.parseDeferredBody
            let tParse = sw0.ElapsedMilliseconds
            if useBaselineJIT then
                let compileShapes = createCompileShapeRegistry ()
                let tIR = sw0.ElapsedMilliseconds
                eprintfn "[compileWithBuiltinAccess] parse=%dms baselineV4=%dms" tParse (tIR - tParse)
                compileBaselineAstOrHl true jit compileShapes false None ast
            else
                let compileShapes = createCompileShapeRegistry ()
                let prog = compileAstToHl true directOptimizing compileShapes ast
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
let private compilePageScriptCore (_allowGlobalConstFold: bool) (jit: JitCompiler) (source: string) : nativeint =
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
                    compileBaselineV4
                        jit
                        compileShapes
                        (baselineV4DeferBodiesForSourceLength source.Length)
                        (pageTiering jit)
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
        compile ()
    finally
        useBaselineJIT <- prev

let compilePageScript (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(compilePageScriptCore true jit source)

let compilePageScriptNoGlobalConstFoldAddress (jit: JitCompiler) (source: string) : nativeint =
    compilePageScriptCore false jit source

let compilePageScriptNoGlobalConstFold (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(compilePageScriptNoGlobalConstFoldAddress jit source)

/// Shared protected current-stack entry for classic scripts and module graphs.
/// A module resolver runs before the independently owned execution deadline.
let private registerCurrentStackScriptEntry
    (jit: JitCompiler)
    (builtinName: string)
    (beginName: string)
    (endName: string)
    (compileName: string)
    (resolveCallback: DomUnaryDelegate option)
    (compileCallback: DomUnaryDelegate)
    (checkpoint: bool)
    (beginExecution: unit -> int64)
    (endExecution: int64 -> unit)
    : unit =
    let resolveAddr =
        resolveCallback |> Option.map (registerManagedPrimitiveChainToCodeBuiltin jit (builtinName + "_resolve"))
    let compileAddr = registerManagedPrimitiveChainToCodeBuiltin jit compileName compileCallback
    let beginCallback = DomNullaryDelegate(fun () -> beginExecution ())
    let endCallback = DomUnaryDelegate(fun token -> Js.Compile.BaselineV4.reportEnteredPageTiers(); endExecution token; 0L)
    domNullaryDelegates <- beginCallback :: domNullaryDelegates
    domUnaryDelegates <- endCallback :: domUnaryDelegates
    // Named managed stubs are repatched when a runtime snapshot is restored.
    let beginAddr = registerManagedPrimitiveBuiltin jit beginName 0 (Marshal.GetFunctionPointerForDelegate(beginCallback))
    let endAddr = registerManagedPrimitiveBuiltin jit endName 1 (Marshal.GetFunctionPointerForDelegate(endCallback))
    let installed =
        match Js.Runtime.BuiltinRegistry.tryGet builtinName with
        | Some builtin ->
            jit.ContainsExecAddress builtin.Address
        | None -> false
    if not installed then
        let fnApplyAddr = Js.Runtime.BuiltinRegistry.getAddress "fn_apply"
        let buf = CodeBuffer()
        let handlerDisp = int ContextOffsets.ExceptionHandlerChain - ContextSize
        let exceptionDisp = int ContextOffsets.ExceptionValue - ContextSize
        let spillDisp = int ContextOffsets.GcRootSpillBase - ContextSize
        let spillCountDisp = int ContextOffsets.GcRootSpillCount - ContextSize
        let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
        let baselineFtDisp = int ContextOffsets.CurrentBaselineFtIdx - ContextSize
        let baselineSiteDisp = int ContextOffsets.CurrentBaselineSite - ContextSize
        // Five saved registers, a 64-byte catch record, two baseline markers,
        // and an untraced timeout token at [rbp-128]. The counted root frame
        // below it protects the factory, then the result, across callbacks.
        let record field = sbyte (-120 + field)
        buf.Emit(X64.push Reg.RBP)
        buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
        buf.Emit(X64.push Reg.RBX)
        buf.Emit(X64.push Reg.R12)
        buf.Emit(X64.push Reg.R13)
        buf.Emit(X64.push Reg.R14)
        buf.Emit(X64.push Reg.R15)
        buf.Emit(X64.subImm32 Reg.RSP 88)
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP 24y)
        buf.Emit(X64.push Reg.RDX)
        buf.Emit(X64.movImm64 Reg.RDX 1UL)
        buf.Emit(X64.push Reg.RDX)
        buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 spillDisp)
        buf.Emit(X64.push Reg.RDX)
        buf.Emit(movMemDisp32Reg Reg.R14 spillDisp Reg.RSP)
        buf.Emit(X64.movImm64 Reg.RDX 1UL)
        buf.Emit(movMemDisp32Reg Reg.R14 spillCountDisp Reg.RDX)
        // Untraced state below the root frame: 0=no scope, 1=script,
        // 2=checkpoint after failure, 3=checkpoint after success.
        buf.Emit(X64.xorRegReg Reg.RDX Reg.RDX)
        buf.Emit(X64.push Reg.RDX)
        match resolveAddr with
        | Some addr ->
            buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 16y)
            buf.Emit(X64.push Reg.RAX)
            buf.EmitCallAddr addr
            buf.Emit(X64.addImm32 Reg.RSP 8)
            buf.Emit(X64.movRegReg Reg.R15 Reg.RAX)
        | None -> ()
        let resolveFailedPatch =
            match resolveAddr with
            | Some _ ->
                buf.Emit(X64.testRegReg Reg.R15 Reg.R15)
                let patch = buf.Position
                buf.Emit(X64.jeRel32 0)
                Some patch
            | None -> None
        buf.EmitCallAddr beginAddr
        buf.Emit(movMemDisp32Reg Reg.RBP -128 Reg.RAX)
        buf.Emit(X64.movImm64 Reg.RDX 1UL)
        buf.Emit(movMemDisp32Reg Reg.RBP -160 Reg.RDX)
        match resolveAddr with
        | Some _ ->
            // The resolver returns token+1; zero is the failure sentinel.
            buf.Emit(X64.movRegReg Reg.RAX Reg.R15)
            buf.Emit(X64.subImm32 Reg.RAX 1)
            buf.Emit(X64.shlImm Reg.RAX 3)
            buf.Emit(X64.orImm32 Reg.RAX 1)
            buf.Emit(X64.push Reg.RAX)
            buf.EmitCallAddr compileAddr
            buf.Emit(X64.addImm32 Reg.RSP 8)
            buf.Emit(X64.movRegReg Reg.R15 Reg.RAX)
            let patch = resolveFailedPatch.Value
            buf.PatchInt32(patch + 2, buf.Position - (patch + 6))
        | None ->
            buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 16y)
            buf.Emit(X64.push Reg.RAX)
            buf.EmitCallAddr compileAddr
            buf.Emit(X64.addImm32 Reg.RSP 8)
            buf.Emit(X64.movRegReg Reg.R15 Reg.RAX)
        buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 handlerDisp)
        buf.Emit(movMemDisp8Reg Reg.RBP (record 0) Reg.RDX)
        buf.Emit([| 0x48uy; 0x8Duy; 0x05uy; 0uy; 0uy; 0uy; 0uy |])
        let catchPatch = buf.Position - 4
        buf.Emit(movMemDisp8Reg Reg.RBP (record 8) Reg.RAX)
        buf.Emit(movMemDisp8Reg Reg.RBP (record 56) Reg.RAX)
        buf.Emit(movMemDisp8Reg Reg.RBP (record 16) Reg.RBP)
        buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 spillDisp)
        buf.Emit(movMemDisp8Reg Reg.RBP (record 24) Reg.RDX)
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP -24y)
        buf.Emit(movMemDisp8Reg Reg.RBP (record 32) Reg.RDX)
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP -32y)
        buf.Emit(movMemDisp8Reg Reg.RBP (record 40) Reg.RDX)
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP -40y)
        buf.Emit(movMemDisp8Reg Reg.RBP (record 48) Reg.RDX)
        buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 baselineFtDisp)
        buf.Emit(movMemDisp8Reg Reg.RBP (record 64) Reg.RDX)
        buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 baselineSiteDisp)
        buf.Emit(movMemDisp8Reg Reg.RBP (record 72) Reg.RDX)
        buf.Emit(X64.xorRegReg Reg.RDX Reg.RDX)
        buf.Emit(movMemDisp32Reg Reg.R14 exceptionDisp Reg.RDX)
        buf.Emit(X64.movRegReg Reg.RDX Reg.RSP)
        buf.Emit(X64.addImm32 Reg.RDX 40)
        buf.Emit(movMemDisp32Reg Reg.R14 handlerDisp Reg.RDX)
        buf.Emit(X64.testRegReg Reg.R15 Reg.R15)
        let failedPatch = buf.Position
        buf.Emit(X64.jeRel32 0)
        // Keep the outer entry, handler, root chain, and allocator live.
        buf.Emit(X64.movRegReg Reg.RDI Reg.R14)
        buf.Emit(X64.subImm32 Reg.RDI ContextSize)
        buf.Emit(X64.callReg Reg.R15)
        if checkpoint then
            buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
            // Keep the completion rooted while the checkpoint can collect.
            buf.Emit(movMemDisp32Reg Reg.RBP -136 Reg.RAX)
            buf.Emit(X64.movImm64 Reg.RDX 3UL)
            buf.Emit(movMemDisp32Reg Reg.RBP -160 Reg.RDX)
            buf.EmitCallAddr (Js.Runtime.BuiltinRegistry.getAddress "microtask_checkpoint")
            buf.Emit(movRegMemDisp32 Reg.RAX Reg.RBP -136)
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP (record 0))
        buf.Emit(movMemDisp32Reg Reg.R14 handlerDisp Reg.RDX)
        buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP (record 64))
        buf.Emit(movMemDisp32Reg Reg.R14 baselineFtDisp Reg.RDX)
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP (record 72))
        buf.Emit(movMemDisp32Reg Reg.R14 baselineSiteDisp Reg.RDX)
        let successExitPatch = buf.Position
        buf.Emit(X64.jmpRel32 0)

        let failedPos = buf.Position
        buf.PatchInt32(failedPatch + 2, failedPos - (failedPatch + 6))
        buf.Emit(movRegMemDisp32 Reg.RDX Reg.RBP -136)
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        buf.Emit(X64.push Reg.RAX) // no argument array
        buf.Emit(X64.push Reg.RAX) // undefined receiver
        buf.Emit(X64.push Reg.RDX) // rooted factory
        buf.EmitCallAddr fnApplyAddr
        buf.Emit(X64.addImm32 Reg.RSP 24)
        buf.Emit(movMemDisp32Reg Reg.R14 exceptionDisp Reg.RAX)
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP (record 0))
        buf.Emit(movMemDisp32Reg Reg.R14 handlerDisp Reg.RDX)
        buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP (record 64))
        buf.Emit(movMemDisp32Reg Reg.R14 baselineFtDisp Reg.RDX)
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP (record 72))
        buf.Emit(movMemDisp32Reg Reg.R14 baselineSiteDisp Reg.RDX)
        let failedCheckpointPatch = buf.Position
        buf.Emit(X64.jmpRel32 0)

        // A throw abandons frames below this record; restore the published
        // root chain and handler from the record, not from abandoned frames.
        let catchPos = buf.Position
        buf.PatchInt32(catchPatch, catchPos - (catchPatch + 4))
        buf.Emit(movRegMemDisp8 Reg.RBP Reg.RSP 16y)
        buf.Emit(movRegMemDisp8 Reg.R14 Reg.RSP 40y)
        buf.Emit(movRegMemDisp8 Reg.R13 Reg.RSP 32y)
        buf.Emit(movRegMemDisp8 Reg.R15 Reg.RSP 48y)
        if checkpoint then
            // A checkpoint failure must not replace the original script throw.
            buf.Emit(movRegMemDisp32 Reg.RDX Reg.RBP -160)
            buf.Emit(X64.cmpImm32 Reg.RDX 2)
            let ordinaryThrowPatch = buf.Position
            buf.Emit(X64.jneRel32 0)
            buf.Emit(movRegMemDisp32 Reg.RAX Reg.RBP -136)
            buf.PatchInt32(ordinaryThrowPatch + 2, buf.Position - (ordinaryThrowPatch + 6))
        buf.Emit(movMemDisp32Reg Reg.R14 exceptionDisp Reg.RAX)
        buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RSP 24y)
        buf.Emit(movMemDisp32Reg Reg.R14 spillDisp Reg.RDX)
        buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
        buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
        let noRootsPatch = buf.Position
        buf.Emit(X64.jeRel32 0)
        buf.Emit(movRegMemDisp8 Reg.R9 Reg.RDX 8y)
        buf.PatchInt32(noRootsPatch + 2, buf.Position - (noRootsPatch + 6))
        buf.Emit(movMemDisp32Reg Reg.R14 spillCountDisp Reg.R9)
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RSP 0y)
        buf.Emit(movMemDisp32Reg Reg.R14 handlerDisp Reg.RDX)
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RSP 64y)
        buf.Emit(movMemDisp32Reg Reg.R14 baselineFtDisp Reg.RDX)
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RSP 72y)
        buf.Emit(movMemDisp32Reg Reg.R14 baselineSiteDisp Reg.RDX)
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        let failureCheckpointPos = buf.Position
        buf.PatchInt32(failedCheckpointPatch + 1, failureCheckpointPos - (failedCheckpointPatch + 5))
        if checkpoint then
            // Only an owned script scope gets a checkpoint. Save the original
            // exception in the counted root and clear the context for jobs.
            buf.Emit(movRegMemDisp32 Reg.RDX Reg.RBP -160)
            buf.Emit(X64.cmpImm32 Reg.RDX 1)
            let skipCheckpointPatch = buf.Position
            buf.Emit(X64.jneRel32 0)
            buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 exceptionDisp)
            buf.Emit(movMemDisp32Reg Reg.RBP -136 Reg.RDX)
            buf.Emit(X64.xorRegReg Reg.RDX Reg.RDX)
            buf.Emit(movMemDisp32Reg Reg.R14 exceptionDisp Reg.RDX)
            buf.Emit(X64.movImm64 Reg.RDX 2UL)
            buf.Emit(movMemDisp32Reg Reg.RBP -160 Reg.RDX)
            // Reinstall the same handler for a throw from a microtask.
            buf.Emit(X64.movRegReg Reg.RDX Reg.RBP)
            buf.Emit(X64.subImm32 Reg.RDX 120)
            buf.Emit(movMemDisp32Reg Reg.R14 handlerDisp Reg.RDX)
            buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
            buf.Emit(X64.subImm32 Reg.RSP 160)
            buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
            buf.EmitCallAddr (Js.Runtime.BuiltinRegistry.getAddress "microtask_checkpoint")
            buf.Emit(movRegMemDisp32 Reg.RDX Reg.RBP -136)
            buf.Emit(movMemDisp32Reg Reg.R14 exceptionDisp Reg.RDX)
            buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP (record 0))
            buf.Emit(movMemDisp32Reg Reg.R14 handlerDisp Reg.RDX)
            buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
            buf.PatchInt32(skipCheckpointPatch + 2, buf.Position - (skipCheckpointPatch + 6))

        let exitPos = buf.Position
        buf.PatchInt32(successExitPatch + 1, exitPos - (successExitPatch + 5))
        // Preserve the returned JS value in the counted root while cleanup runs.
        // ExceptionValue is itself a context root. The token is never traced.
        buf.Emit(movMemDisp32Reg Reg.RBP -136 Reg.RAX)
        buf.Emit(movRegMemDisp32 Reg.RDX Reg.RBP -160)
        buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
        let noScopePatch = buf.Position
        buf.Emit(X64.jeRel32 0)
        // A throw arrives with RSP at the catch record, not the root frame.
        buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
        buf.Emit(X64.subImm32 Reg.RSP 152)
        buf.Emit(movRegMemDisp32 Reg.RDX Reg.RBP -128)
        buf.Emit(X64.push Reg.RDX)
        buf.EmitCallAddr endAddr
        buf.Emit(X64.addImm32 Reg.RSP 8)
        buf.PatchInt32(noScopePatch + 2, buf.Position - (noScopePatch + 6))
        buf.Emit(movRegMemDisp32 Reg.RAX Reg.RBP -136)
        buf.Emit(movRegMemDisp32 Reg.RDX Reg.RBP -152)
        buf.Emit(movMemDisp32Reg Reg.R14 spillDisp Reg.RDX)
        buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
        buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
        let noOuterRootsPatch = buf.Position
        buf.Emit(X64.jeRel32 0)
        buf.Emit(movRegMemDisp8 Reg.R9 Reg.RDX 8y)
        buf.PatchInt32(noOuterRootsPatch + 2, buf.Position - (noOuterRootsPatch + 6))
        buf.Emit(movMemDisp32Reg Reg.R14 spillCountDisp Reg.R9)
        buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
        buf.Emit(X64.subImm32 Reg.RSP 40)
        buf.Emit(X64.pop Reg.R15)
        buf.Emit(X64.pop Reg.R14)
        buf.Emit(X64.pop Reg.R13)
        buf.Emit(X64.pop Reg.R12)
        buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
        buf.Emit(X64.pop Reg.RBX)
        buf.Emit(X64.pop Reg.RBP)
        buf.Emit(X64.ret ())
        let addr, _ = writeCodeBuffer jit buf
        Js.Runtime.BuiltinRegistry.registerByAddress builtinName (int64 addr) 2

/// Install the browser's consuming UTF-8 source-chain provider.
let registerClassicScriptSourceProvider
    (jit: JitCompiler)
    (takeSource: int -> string option)
    (compileSource: string -> nativeint)
    (beginExecution: unit -> int64)
    (endExecution: int64 -> unit)
    : unit =
    let compileCallback = DomUnaryDelegate(fun chainId ->
        try
            match takeSource (int chainId) with
            | None -> 0L
            | Some source ->
                let heap = Js.Runtime.Heap.get()
                Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
                try int64 (compileSource source)
                finally writeCtx(int ContextOffsets.AllocPtr) (heap.FreePtr())
        with ex ->
            eprintfn "[classic-script] compilation failed: %s" ex.Message
            0L)
    registerCurrentStackScriptEntry jit "browser_execute_classic_script"
        "browser_begin_classic_script_execution" "browser_end_classic_script_execution" "browser_compile_classic_script"
        None compileCallback false beginExecution endExecution
    registerCurrentStackScriptEntry jit "browser_execute_page_script"
        "browser_begin_page_script_execution" "browser_end_page_script_execution" "browser_compile_page_script"
        None compileCallback true beginExecution endExecution

/// Resolve the graph outside the module deadline; compile it inside that scope.
/// The provider retains the resolved graph by id until compileGraph consumes it.
let private registerModuleGraphEntry
    (jit: JitCompiler)
    (builtinName: string)
    (checkpoint: bool)
    (resolveGraph: int -> int option)
    (compileGraph: int -> nativeint)
    (beginExecution: unit -> int64)
    (endExecution: int64 -> unit)
    : unit =
    let resolveCallback = DomUnaryDelegate(fun id ->
        try
            match resolveGraph (int id) with
            | Some token when token >= 0 -> int64 token + 1L
            | Some _ -> invalidArg "resolveGraph" "module token must be nonnegative"
            | None -> 0L
        with ex ->
            eprintfn "[module-script] resolution failed: %s" ex.Message
            0L)
    let compileCallback = DomUnaryDelegate(fun id ->
        try
            let heap = Js.Runtime.Heap.get()
            Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
            try int64 (compileGraph (int id))
            finally writeCtx(int ContextOffsets.AllocPtr) (heap.FreePtr())
        with ex ->
            eprintfn "[module-script] compilation failed: %s" ex.Message
            0L)
    registerCurrentStackScriptEntry jit builtinName
        (builtinName + "_begin") (builtinName + "_end") (builtinName + "_compile")
        (Some resolveCallback) compileCallback checkpoint beginExecution endExecution

let registerModuleGraphProvider jit resolveGraph compileGraph beginExecution endExecution =
    registerModuleGraphEntry jit "browser_execute_module_script" true resolveGraph compileGraph beginExecution endExecution

let registerDynamicModuleGraphProvider jit resolveGraph compileGraph beginExecution endExecution =
    registerModuleGraphEntry jit "browser_execute_dynamic_module_script" false resolveGraph compileGraph beginExecution endExecution


let private buildDirectBaselineModuleProgram cacheEntry (modules: Js.Compile.ModuleLoader.ResolvedModule list) : Js.Lang.Ast.Program =
    let openModule = Js.Lang.Ast.EIntrinsic Js.Lang.Ast.EvaluateModule
    let modVar idx = sprintf "%%module_%d" idx
    let defaultVar = "%module_default"
    let moduleIndex = modules |> List.mapi (fun i m -> m.Path, i) |> Map.ofList
    let exported = Array.create modules.Length Map.empty<string, Js.Lang.Ast.Expr>
    let depRef path = Js.Lang.Ast.EVar(modVar moduleIndex.[path])
    let importExprUnchecked path name = Js.Lang.Ast.EProperty(depRef path, name)
    let importName path name =
        if not (Map.containsKey name exported.[moduleIndex.[path]]) then
            failwithf "Module '%s' does not provide an export named '%s'" path name
        importExprUnchecked path name
    let entryIndex = modules.Length - 1
    let namedImportsPerMod =
        modules
        |> List.map (fun m ->
            m.Imports |> List.collect (fun (path, clause) ->
                let depIdx = moduleIndex.[path]
                match clause with
                | Js.Lang.Ast.ImportNamed specs -> specs |> List.map (fun (name, local) -> local, depIdx, path, Some name, importExprUnchecked path name)
                | Js.Lang.Ast.ImportDefault local -> [local, depIdx, path, Some "default", importExprUnchecked path "default"]
                | Js.Lang.Ast.ImportNamespace local -> [local, depIdx, path, None, depRef path]
                | Js.Lang.Ast.ImportSideEffect -> []))
        |> Array.ofList
    let ownPropsPerMod =
        modules
        |> List.mapi (fun idx m ->
            let importValues =
                namedImportsPerMod.[idx]
                |> List.map (fun (local, _, _, _, expr) -> local, expr)
                |> Map.ofList
            let mutable props =
                m.Exports |> Map.map (fun name binding ->
                    if name = "default" && binding = "default" then Js.Lang.Ast.EVar defaultVar
                    else
                        match importValues.TryFind binding with
                        | Some expr -> expr
                        | None -> Js.Lang.Ast.EVar binding)
            for path, names in m.ReExportFrom do
                for local, name in names do
                    props <- Map.add name (importExprUnchecked path local) props
            props)
        |> Array.ofList
    for idx = 0 to modules.Length - 1 do
        exported.[idx] <- ownPropsPerMod.[idx]
    // Fixpoint propagation supports cyclic `export * from` edges.
    let ambiguousPerMod = Array.init modules.Length (fun _ -> System.Collections.Generic.HashSet<string>())
    let mutable changed = true
    while changed do
        changed <- false
        for idx = 0 to modules.Length - 1 do
            let explicit = ownPropsPerMod.[idx]
            let mutable props = exported.[idx]
            let ambiguous = ambiguousPerMod.[idx]
            for path in modules.[idx].ReExportStar do
                for KeyValue(name, _) in exported.[moduleIndex.[path]] do
                    if name <> "default" && not (Map.containsKey name explicit) && not (ambiguous.Contains name) then
                        let value = importExprUnchecked path name
                        match Map.tryFind name props with
                        | None ->
                            props <- Map.add name value props
                            changed <- true
                        | Some previous when previous = value -> ()
                        | Some _ ->
                            props <- Map.remove name props
                            ambiguous.Add name |> ignore
                            changed <- true
            exported.[idx] <- props
    for idx = 0 to modules.Length - 1 do
        for (_, depIdx, path, optName, _) in namedImportsPerMod.[idx] do
            match optName with
            | Some name when not (Map.containsKey name exported.[depIdx]) ->
                failwithf "Module '%s' does not provide an export named '%s'" path name
            | _ -> ()
        for path, names in modules.[idx].ReExportFrom do
            for local, _ in names do
                ignore (importName path local)
    let moduleVarDecls =
        [ for idx = 0 to modules.Length - 1 do
            yield Js.Lang.Ast.SVar(modVar idx, None) ]
    let definitions =
        modules |> List.mapi (fun idx m ->
            let props = exported.[idx]
            let nsVar = "%module_ns"
            let getters =
                props |> Map.toList |> List.map (fun (name, value) ->
                    Js.Lang.Ast.PropGetter name, Js.Lang.Ast.EFunction(None, [], [Js.Lang.Ast.SReturn(Some value)]))
            let namespaceObject = Js.Lang.Ast.EObject((Js.Lang.Ast.PropProto, Js.Lang.Ast.ENull) :: getters)
            let rawBody =
                m.Ast |> List.choose (function
                    | Js.Lang.Ast.SImport _ -> None
                    | Js.Lang.Ast.SExport(Js.Lang.Ast.ExportDecl decl) -> Some decl
                    | Js.Lang.Ast.SExport _ -> None
                    | Js.Lang.Ast.SExportDefault expr -> Some(Js.Lang.Ast.SSyntheticDecl(defaultVar, expr))
                    | stmt -> Some stmt)
            let importTargets =
                namedImportsPerMod.[idx]
                |> List.map (fun (local, depIdx, _, optName, _) ->
                    if depIdx = idx && optName.IsNone then
                        local, (nsVar, None)
                    else
                        local, (modVar depIdx, optName))
                |> Map.ofList
            let body = Js.Lang.Ast.rewriteModuleImports Js.Lang.Parser.parseDeferredBody importTargets rawBody
            let nsInit = [
                Js.Lang.Ast.SConst(nsVar, namespaceObject)
                Js.Lang.Ast.SExpr(Js.Lang.Ast.EAssign(Js.Lang.Ast.EVar(modVar idx), Js.Lang.Ast.EVar nsVar))
            ]
            let evaluateBody =
                Js.Lang.Ast.SUseStrict ::
                (nsInit @ body @ [Js.Lang.Ast.SReturn(Some(Js.Lang.Ast.EVar nsVar))])
            // Top-level await: the body is an async function, its namespace the promise's value.
            let evaluate =
                if m.HasTopLevelAwait then Js.Lang.Ast.EAsyncFunction(None, [], evaluateBody)
                else Js.Lang.Ast.EFunction(None, [], evaluateBody)
            let cacheKey =
                if idx = entryIndex && not cacheEntry then Js.Lang.Ast.EUndefined
                else Js.Lang.Ast.EString m.Path
            let evalModule = Js.Lang.Ast.ECall(openModule, [cacheKey; evaluate])
            let evalModule = if m.HasTopLevelAwait then Js.Lang.Ast.EAwait evalModule else evalModule
            let assignMod = Js.Lang.Ast.SExpr(Js.Lang.Ast.EAssign(Js.Lang.Ast.EVar(modVar idx), evalModule))
            let tail =
                if idx = entryIndex then [Js.Lang.Ast.SReturn(Some(Js.Lang.Ast.EVar(modVar idx)))]
                else []
            assignMod :: tail)
        |> List.concat
    // The graph's temporary namespace bindings belong to this evaluation, not to
    // the document's global environment or another later compiled graph.
    let runGraph =
        if modules |> List.exists (fun m -> m.HasTopLevelAwait) then
            Js.Lang.Ast.EAsyncFunction(None, [], Js.Lang.Ast.SUseStrict :: (moduleVarDecls @ definitions))
        else Js.Lang.Ast.EFunction(None, [], Js.Lang.Ast.SUseStrict :: (moduleVarDecls @ definitions))
    [Js.Lang.Ast.SReturn(Some(Js.Lang.Ast.ECall(runGraph, [])))]

/// Compile an ES module file (with import/export) through the module graph
let compileModuleFile (jit: JitCompiler) (entryPath: string) : CompiledFuncWithHeap =
    let modules = Js.Compile.ModuleLoader.resolveModules entryPath
    let prev = useBaselineJIT
    useBaselineJIT <- true
    try
        activeLazyJit <- Some jit
        let compileShapes = createCompileShapeRegistry ()
        let program = buildDirectBaselineModuleProgram true modules
        let totalSourceLength = modules |> List.sumBy (fun m -> m.SourceLength)
        compileBaselineAstOrHl true jit compileShapes (baselineV4DeferBodiesForSourceLength totalSourceLength) (pageTiering jit) program
    finally
        useBaselineJIT <- prev

/// Compile a pre-resolved module graph (from URL-based resolution)
let compileModuleGraphEntryAddress (jit: JitCompiler) cacheEntry (modules: Js.Compile.ModuleLoader.ResolvedModule list) : nativeint =
    let prev = useBaselineJIT
    useBaselineJIT <- true
    try
        activeLazyJit <- Some jit
        let compileShapes = createCompileShapeRegistry ()
        let program = buildDirectBaselineModuleProgram cacheEntry modules
        let totalSourceLength = modules |> List.sumBy (fun m -> m.SourceLength)
        compileBaselineV4 jit compileShapes (baselineV4DeferBodiesForSourceLength totalSourceLength) (pageTiering jit) program
    finally
        useBaselineJIT <- prev

let compileModuleGraphAddress jit modules = compileModuleGraphEntryAddress jit true modules

let compileModuleGraph (jit: JitCompiler) (modules: Js.Compile.ModuleLoader.ResolvedModule list) : CompiledFuncWithHeap =
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(compileModuleGraphAddress jit modules)

// ============================================================================
// IC Slow Path Compilation
// ============================================================================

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
        Main = HL.LetRec([(intrinsic.NameId, HL.Params.plain intrinsic.Parameters, None, intrinsic.Body)],
                         HL.Return [HL.Const 0L])
    }
    let cpsProg = Pipeline.compile prog
    let linearProg = Linearity.linearizeProgram cpsProg
    let lowProg = LowerToLowIR.lowerProgram linearProg false false

    // Compile all functions together (ic_slow_get + any sub-functions from LetRec)
    let builtins = getBuiltinRegistry()
    let (code, addrPatches, labels) = compileProgramToBytesWithLabels backend builtins lowProg false
    let baseAddr = writeCodeWithAddrPatches jit code addrPatches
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
        Main = HL.LetRec([(intrinsic.NameId, HL.Params.plain intrinsic.Parameters, None, intrinsic.Body)],
                         HL.Return [HL.Const 0L])
    }
    let cpsProg = Pipeline.compile prog
    let linearProg = Linearity.linearizeProgram cpsProg
    let lowProg = LowerToLowIR.lowerProgram linearProg false false
    let builtins = getBuiltinRegistry()
    let (code, addrPatches, labels) = compileProgramToBytesWithLabels backend builtins lowProg false
    let baseAddr = writeCodeWithAddrPatches jit code addrPatches
    match labels |> Map.tryFind (Id.toLabel (Id.gen "obj_set_prop")) with
    | Some offset ->
        let funcAddr = int64 baseAddr + int64 offset
        // Register as a builtin so semantic builtin calls can target it.
        Js.Runtime.BuiltinRegistry.registerByAddress "obj_set_prop" funcAddr 3
        printfn "obj_set_prop compiled at 0x%X" funcAddr
        funcAddr
    | None ->
        failwith "obj_set_prop function not found in compiled program"

let private builtinCompileProfileEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BUILTIN_COMPILE_PROFILE") = "1"

/// Helper: compile a Builtins.Builtin to native code and register it
let private compileSingleBuiltin (jit: JitCompiler) (builtin: Js.Runtime.Builtins.Builtin) (paramCount: int) : int64 =
    let profile = builtinCompileProfileEnabled()
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let backend = X64Backend() :> IBackend
    let prog : HL.Module = {
        Main = HL.LetRec([(builtin.NameId, HL.Params.plain (builtin.Parameters), None, builtin.Body)],
                         HL.Return [HL.Const 0L])
    }
    let tProg = sw.ElapsedMilliseconds
    let cpsProg = Pipeline.compile prog
    let tCps = sw.ElapsedMilliseconds
    let linearProg = Linearity.linearizeProgram cpsProg
    let tLinear = sw.ElapsedMilliseconds
    let lowProg = LowerToLowIR.lowerProgram linearProg false false
    // Callers pass `paramCount` arguments and nothing else: an entry that was lowered with a
    // closure environment or extra parameters would read every argument from the wrong slot
    // (ic_populate_own_data did: its named-write inline caches were never populated).
    match lowProg.Functions |> List.tryFind (fun f -> f.Name = Id.toLabel (Id.gen builtin.Name)) with
    | Some entry when entry.Params.Length <> paramCount || entry.EnvParam || entry.ThisParam ->
        failwithf "builtin %s: lowered entry takes %d parameters (env=%b this=%b), callers pass %d"
            builtin.Name entry.Params.Length entry.EnvParam entry.ThisParam paramCount
    | _ -> ()
    let tLower = sw.ElapsedMilliseconds
    let registry = getBuiltinRegistry()
    let (code, addrPatches, labels) = compileProgramToBytesWithLabels backend registry lowProg false
    let tCodegen = sw.ElapsedMilliseconds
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
        (b.NameId, HL.Params.plain (b.Parameters), None, Js.Runtime.BuiltinRegistry.rewriteBatchBuiltinReferencesPublic nameSet b.Body))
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
    for (b, paramCount) in builtins do
        let labelName = Id.toLabel (Id.gen b.Name)
        let offset =
            match Map.tryFind labelName labelOffsets with
            | Some offset -> offset
            | None ->
                failwithf "batch builtin label missing for %s (%s)" b.Name labelName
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

/// Register-only fast lookup of an own named shape property on a plain JS object
/// (tag=2, HiddenSlots=0, non-Proxy, Block-0 PropCount <= MaxPropsPerBlock) with a
/// non-large HeapString key (tag=1).
/// Inputs: RDI = obj (tagged), RSI = key (tagged), R14 = HeapBase (ContextBase + ContextSize).
/// Preserves RDI, RSI, RBX, RBP, R12..R15. Clobbers RAX, RCX, RDX, R8..R11.
/// On `found`, call emitLoadMatchedPlainSlotFromDescriptor ->
///   RAX = rawFlags ((rawSI >>> 16) &&& 0xFFFF), R9d = slotVal (zero-extended into R9).
/// Ends immediately after Pass 2 miss so callers typically place `notFoundPos = buf.Position`.
let private emitPlainObjOwnShapePropLookup (buf: CodeBuffer) (requireNoDynMap: bool) =
    let shapeTableBaseDisp = int ContextOffsets.ShapeTableBase - ContextSize
    let flagsOffset = int (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let propCountOffset = int (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeHeaderSize = int (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descNameStrOffset = int (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let shapeDescSize = int ShapeDescriptorSize
    let maxPropsPerBlock = int MaxPropsPerBlock

    let slowPatches = ResizeArray<int>()
    let notFoundPatches = ResizeArray<int>()
    let foundPatches = ResizeArray<int>()
    let emitJccRel32 (patches: ResizeArray<int>) (op1: byte) =
        let p = buf.Position
        buf.Emit([| 0x0Fuy; op1; 0uy; 0uy; 0uy; 0uy |])
        patches.Add(p + 2)

    // R8 = uint32 obj; require non-zero tag=0.
    buf.Emit(X64.movRegReg Reg.R8 Reg.RDI)
    buf.Emit(X64.truncate32 Reg.R8)
    buf.Emit(X64.testRegReg Reg.R8 Reg.R8)
    emitJccRel32 slowPatches 0x84uy // je slow
    buf.Emit(X64.movRegReg Reg.RAX Reg.R8)
    buf.Emit(andImm32 Reg.RAX 7)
    emitJccRel32 slowPatches 0x85uy // jne slow

    // R9 = uint32 key; require non-zero tag=0.
    buf.Emit(X64.movRegReg Reg.R9 Reg.RSI)
    buf.Emit(X64.truncate32 Reg.R9)
    buf.Emit(X64.testRegReg Reg.R9 Reg.R9)
    emitJccRel32 slowPatches 0x84uy // je slow
    buf.Emit(X64.movRegReg Reg.RAX Reg.R9)
    buf.Emit(andImm32 Reg.RAX 7)
    emitJccRel32 slowPatches 0x85uy // jne slow

    // objAbs = R8 + R14: require tag=2 (non-forwarded object) and HiddenSlots == 0.
    buf.Emit(X64.addRegReg Reg.R8 Reg.R14)
    buf.Emit([| 0x41uy; 0x80uy; 0x38uy; 0x02uy |]) // cmp byte ptr [r8], 2
    emitJccRel32 slowPatches 0x85uy // jne slow
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R8 16)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    emitJccRel32 slowPatches 0x85uy // jne slow
    if requireNoDynMap then
        buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R8 12)
        buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
        emitJccRel32 slowPatches 0x85uy // jne slow

    // keyAbs = R9 + R14: require tag=1 (non-forwarded string).
    buf.Emit(X64.addRegReg Reg.R9 Reg.R14)
    buf.Emit([| 0x41uy; 0x80uy; 0x39uy; 0x01uy |]) // cmp byte ptr [r9], 1
    emitJccRel32 slowPatches 0x85uy // jne slow

    // R10 = shapeDescAddr; reject Proxy (flags & 2) and multi-block shapes (propCount > MaxPropsPerBlock).
    buf.Emit(mov32RegMemDisp32 Reg.R10 Reg.R8 4)
    buf.Emit(X64.shrImm Reg.R10 8)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 shapeDescSize))
    buf.Emit(imulRegReg Reg.R10 Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.R14 shapeTableBaseDisp)
    buf.Emit(X64.addRegReg Reg.R10 Reg.RAX)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 flagsOffset)
    buf.Emit(andImm32 Reg.RAX 2)
    emitJccRel32 slowPatches 0x85uy // jne slow
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R10 propCountOffset)
    buf.Emit(X64.cmpImm32 Reg.R11 maxPropsPerBlock)
    emitJccRel32 slowPatches 0x87uy // ja slow
    buf.Emit(X64.testRegReg Reg.R11 Reg.R11)
    emitJccRel32 notFoundPatches 0x84uy // je notFound

    // RCX = propsAbs (validate non-zero aligned heap offset).
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R8 8)
    buf.Emit(X64.testRegReg Reg.RCX Reg.RCX)
    emitJccRel32 slowPatches 0x84uy // je slow
    buf.Emit(X64.movRegReg Reg.RAX Reg.RCX)
    buf.Emit(andImm32 Reg.RAX 7)
    emitJccRel32 slowPatches 0x85uy // jne slow
    buf.Emit(X64.addRegReg Reg.RCX Reg.R14)

    // Pass 1: match PropDescriptor.NameStr (int32) against RSI without hashing.
    buf.Emit(X64.movRegReg Reg.RDX Reg.R10)
    buf.Emit(X64.addImmBest Reg.RDX shapeHeaderSize)
    buf.Emit(X64.movRegReg Reg.R8 Reg.R11)
    let pass1LoopPos = buf.Position
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.RDX descNameStrOffset)
    buf.Emit(cmpRegReg32 Reg.RAX Reg.RSI)
    emitJccRel32 foundPatches 0x84uy // je found
    buf.Emit(X64.addImmBest Reg.RDX propDescSize)
    buf.Emit(X64.subImmBest Reg.R8 1)
    buf.Emit(X64.jneRel32 (pass1LoopPos - (buf.Position + 6)))

    // Pass 2: compute UTF-16 FNV-1a in R8 (using R9 = keyAbs) and scan NameHash.
    buf.Emit(movReg32Mem Reg.RAX Reg.R9)
    buf.Emit(X64.shrImm Reg.RAX 8)
    buf.Emit(X64.movImm64 Reg.R8 0xCBF29CE484222325UL)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jeHashDonePos = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.addImmBest Reg.R9 4)
    buf.Emit(X64.movImm64 Reg.RDX 0x100000001B3UL)
    let hashLoopPos = buf.Position
    buf.Emit(movzxRegMemWord Reg.R11 Reg.R9)
    buf.Emit(xorRegReg Reg.R8 Reg.R11)
    buf.Emit(imulRegReg Reg.R8 Reg.RDX)
    buf.Emit(X64.addImmBest Reg.R9 2)
    buf.Emit(X64.subImmBest Reg.RAX 1)
    buf.Emit(X64.jneRel32 (hashLoopPos - (buf.Position + 6)))
    patchRel32At buf (jeHashDonePos + 2) buf.Position

    buf.Emit(X64.movRegReg Reg.RDX Reg.R10)
    buf.Emit(X64.addImmBest Reg.RDX shapeHeaderSize)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 propCountOffset)
    let pass2LoopPos = buf.Position
    buf.Emit(movRegMemDisp32 Reg.R9 Reg.RDX descNameHashOffset)
    buf.Emit(X64.cmpRegReg Reg.R8 Reg.R9)
    emitJccRel32 foundPatches 0x84uy // je found
    buf.Emit(X64.addImmBest Reg.RDX propDescSize)
    buf.Emit(X64.subImmBest Reg.RAX 1)
    buf.Emit(X64.jneRel32 (pass2LoopPos - (buf.Position + 6)))

    (foundPatches, notFoundPatches, slowPatches)

let private emitLoadMatchedPlainSlotFromDescriptor (buf: CodeBuffer) =
    let descSlotIndexOffset = int (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.RDX descSlotIndexOffset)
    buf.Emit(X64.movRegReg Reg.R8 Reg.RAX)
    buf.Emit(andImm32 Reg.R8 0xFFFF)
    buf.Emit(X64.shrImm Reg.RAX 16)
    buf.Emit(movReg32MemSibDisp8 Reg.R9 Reg.RCX Reg.R8 4 4y)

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
    // The result is argument 0, read from the caller-pushed area AFTER the call: the
    // area is published as an argument-area root frame (kind -2, frame base RBX) so
    // that a collection inside the builtin updates it in place.
    let returnArg0SpillDisp = int ContextOffsets.GcRootSpillBase - ContextSize
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBX 24y)
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 -2L))
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.R14 returnArg0SpillDisp)
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 returnArg0SpillDisp Reg.RSP)
    emitAdapterSaveR13BeforeRawArgs buf 1
    buf.Emit(X64.push Reg.RDX)
    emitAdapterRawCallAfterArgs buf builtinAddr 1
    buf.Emit(movRegMem Reg.RCX Reg.RSP)
    buf.Emit(movMemDisp32Reg Reg.R14 returnArg0SpillDisp Reg.RCX)
    buf.Emit(X64.addImm32 Reg.RSP 32)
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

let private compileJsBuiltinAdapterN (jit: JitCompiler) (builtinAddr: int64) (arity: int) (label: string) : int64 =
    let regs = [| Reg.RDX; Reg.RSI; Reg.R8; Reg.R9 |]
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBX 24y)
    for i = 0 to arity - 1 do
        let dst = regs.[i]
        buf.Emit(X64.cmpImm32 Reg.RCX i)
        let jgHasArg = buf.Position
        buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |])
        buf.Emit(X64.movImm64 dst (uint64 (int64 Js.Value.Tagged.jsUndefined)))
        let jmpReady = buf.Position
        buf.Emit(X64.jmpRel32 0)
        let hasArg = buf.Position
        buf.PatchInt32(jgHasArg + 2, hasArg - (jgHasArg + 6))
        buf.Emit(movRegMemDisp8 dst Reg.RBX (sbyte (32 + i * 8)))
        let ready = buf.Position
        buf.PatchInt32(jmpReady + 1, ready - (jmpReady + 5))
    emitAdapterSaveR13BeforeRawArgs buf arity
    for i = arity - 1 downto 0 do
        buf.Emit(X64.push regs.[i])
    emitAdapterRawCallAfterArgs buf builtinAddr arity
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.ret ())
    writeExternalPerfMappedBuffer jit label buf

let compileJsBuiltinAdapter2 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    compileJsBuiltinAdapterN jit builtinAddr 2 "compile_compileJsBuiltinAdapter2"

let compileJsBuiltinAdapter3 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    compileJsBuiltinAdapterN jit builtinAddr 3 "compile_compileJsBuiltinAdapter3"

let compileJsBuiltinAdapter4 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    compileJsBuiltinAdapterN jit builtinAddr 4 "compile_compileJsBuiltinAdapter4"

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

    let (foundPatches, notFoundPatches, slowPatches) =
        emitPlainObjOwnShapePropLookup buf true
    let notFoundPos = buf.Position
    for p in notFoundPatches do
        patchRel32At buf p notFoundPos
    buf.Emit(X64.movImm64 Reg.RAX (uint64 falseValue))
    let retFalseJmpPos = buf.Position
    buf.Emit(X64.jmpRel32 0)

    let foundPos = buf.Position
    for p in foundPatches do
        patchRel32At buf p foundPos
    emitLoadMatchedPlainSlotFromDescriptor buf
    buf.Emit(X64.cmpImm32 Reg.R9 7)
    let jneReturnTruePos = buf.Position
    buf.Emit(X64.jneRel32 0)
    buf.Emit(X64.movRegReg Reg.R10 Reg.RAX)
    buf.Emit(andImm32 Reg.R10 0x80)
    buf.Emit(X64.jeRel32 (notFoundPos - (buf.Position + 6)))
    buf.Emit(X64.movRegReg Reg.R10 Reg.RAX)
    buf.Emit(andImm32 Reg.R10 0x18)
    buf.Emit(X64.jeRel32 (notFoundPos - (buf.Position + 6)))
    patchRel32At buf (jneReturnTruePos + 2) buf.Position
    buf.Emit(X64.movImm64 Reg.RAX (uint64 trueValue))
    let retTrueJmpPos = buf.Position
    buf.Emit(X64.jmpRel32 0)

    let slowPos = buf.Position
    for p in slowPatches do
        patchRel32At buf p slowPos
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
    patchRel32At buf (retFalseJmpPos + 1) donePos
    patchRel32At buf (retTrueJmpPos + 1) donePos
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
    // The six locals (-8 obj, -16 iterable, -24 len, -32 idx, -40 entry, -48 key) are
    // all JS values and every call below can collect, so they are the value slots of
    // a GC root frame `[prev][6][values]` instead of plain stack words: the collector
    // updates them in place and each use reads the slot again.
    let fromEntriesSpillDisp = int ContextOffsets.GcRootSpillBase - ContextSize
    buf.Emit(X64.xorRegReg Reg.RAX Reg.RAX)
    for _ in 1 .. 6 do buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.movImm64 Reg.RAX 6UL)
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.R14 fromEntriesSpillDisp)
    buf.Emit(X64.push Reg.RAX)                       // prev, at [rbp-64]
    buf.Emit(movMemDisp32Reg Reg.R14 fromEntriesSpillDisp Reg.RSP)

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
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP -64y)
    buf.Emit(movMemDisp32Reg Reg.R14 fromEntriesSpillDisp Reg.RCX)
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
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 (int ContextOffsets.OldGenEnd - ContextSize))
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
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 8y)      // the caller's return address (names the call site)
    buf.Emit(Js.Asm.Memory.ImportSlots.movRaxFromBoundSlot fnApplyBadTraceSnapshotKey fnApplyBadTraceAddr)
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

// ---------------------------------------------------------------------------
// GC roots of the hand-assembled JS-call adapters
//
// An adapter is a JS-call frame: `this` at [rbp+16], the argument count at
// [rbp+24], the arguments from [rbp+32]. The caller pushed them and no root table
// covers them, and an adapter that calls a builtin more than once - one push per
// argument - used to read the later arguments, and keep `this` or its result array
// in a register, across calls that collect.
//
// emitAdapterPushRootFrames publishes, for the life of the adapter's frame:
//   - the argument area (root-frame kind -2: the collector updates `this` and the
//     arguments in place), and
//   - `localCount` rooted locals of the adapter (an ordinary root frame), at
//     adapterRootedLocalDisp from RBP.
// The rule for adapter code is then: a JS value is read from the frame (argument
// area or rooted local) AFTER the last call, never carried across one in a register
// or in a plain stack slot.
// Must follow the adapter's prologue (`push rbp; mov rbp, rsp` and `savedBytes`
// bytes of register pushes) directly. Pushes 32 bytes, plus 16 + 8 * localCount
// when localCount > 0.
// ---------------------------------------------------------------------------

/// RBP displacement of rooted local `index` of `localCount`.
let private adapterRootedLocalDisp (savedBytes: int) (localCount: int) (index: int) : sbyte =
    sbyte (-(savedBytes + 32 + 8 * (localCount - index)))

/// Restore the root-frame chain to what it was before emitAdapterPushRootFrames.
let private emitAdapterUnlinkRootFrames (buf: CodeBuffer) (savedBytes: int) =
    let spillDisp = int ContextOffsets.GcRootSpillBase - ContextSize
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP (sbyte (-(savedBytes + 32))))
    buf.Emit(movMemDisp32Reg Reg.R14 spillDisp Reg.RCX)

let private emitAdapterPushRootFrames (buf: CodeBuffer) (localCount: int) =
    let spillDisp = int ContextOffsets.GcRootSpillBase - ContextSize
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
    buf.Emit(X64.push Reg.RAX)                                   // argument count
    buf.Emit(X64.push Reg.RBP)                                   // the frame
    buf.Emit(X64.movImm64 Reg.RAX (uint64 -2L))
    buf.Emit(X64.push Reg.RAX)                                   // kind -2
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.R14 spillDisp)
    buf.Emit(X64.push Reg.RAX)                                   // prev            [rbp-48]
    buf.Emit(movMemDisp32Reg Reg.R14 spillDisp Reg.RSP)
    if localCount > 0 then
        buf.Emit(X64.xorRegReg Reg.RAX Reg.RAX)
        for _ in 1 .. localCount do buf.Emit(X64.push Reg.RAX)   // locals, 0 = not a reference
        buf.Emit(X64.movImm64 Reg.RAX (uint64 localCount))
        buf.Emit(X64.push Reg.RAX)
        buf.Emit(movRegMemDisp32 Reg.RAX Reg.R14 spillDisp)
        buf.Emit(X64.push Reg.RAX)
        buf.Emit(movMemDisp32Reg Reg.R14 spillDisp Reg.RSP)

/// Unlink the root frames of an adapter whose prologue pushed R13 and R15, and
/// return. RAX is the result.
let private emitAdapterPopRootFramesAndReturn (buf: CodeBuffer) =
    emitAdapterUnlinkRootFrames buf 16
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.subImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

let compileJsMethodBuiltinFoldAdapter1 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    let buf = CodeBuffer()
    // Rooted local 0: the accumulated target. Scratch (raw integers): source index
    // [rbp-88], argument count [rbp-96].
    let targetDisp = adapterRootedLocalDisp 16 2 0
    let indexDisp, limitDisp = -88y, -96y
    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)          // RBP = method frame ptr
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R15)
    emitAdapterPushRootFrames buf 2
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
    buf.Emit(movMemDisp8Reg Reg.RBP targetDisp Reg.R13)

    buf.Emit(movMemDisp8Reg Reg.RBP limitDisp Reg.RCX)    // limit = argCount
    buf.Emit(X64.movImm64 Reg.R10 1UL)               // source index starts at 1
    buf.Emit(movMemDisp8Reg Reg.RBP indexDisp Reg.R10)

    let loopPos = buf.Position
    buf.Emit(movRegMemDisp8 Reg.R10 Reg.RBP indexDisp)
    buf.Emit(movRegMemDisp8 Reg.R11 Reg.RBP limitDisp)
    buf.Emit(X64.cmpRegReg Reg.R10 Reg.R11)
    let jgeDoneLoopPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Duy; 0uy; 0uy; 0uy; 0uy |]) // jge .done

    // The source and the target, from the frame: the previous call may have collected.
    buf.Emit(leaRegSib Reg.RDI Reg.RBP Reg.R10 8)
    buf.Emit(X64.addImm32 Reg.RDI 32)
    buf.Emit(movRegMem Reg.RDX Reg.RDI)              // source = arg[index]

    buf.Emit(X64.cmpImm32 Reg.RDX (int32 Js.Value.Tagged.jsUndefined))
    let jeSkipUndefinedPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x84uy; 0uy; 0uy; 0uy; 0uy |]) // je .skip
    buf.Emit(X64.cmpImm32 Reg.RDX (int32 Js.Value.Tagged.jsNull))
    let jeSkipNullPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x84uy; 0uy; 0uy; 0uy; 0uy |]) // je .skip

    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RBP targetDisp)
    emitAdapterSaveR13BeforeRawArgs buf 2
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.R13)
    emitAdapterRawCallAfterArgs buf builtinAddr 2
    buf.Emit(movMemDisp8Reg Reg.RBP targetDisp Reg.RAX)

    let skipPos = buf.Position
    buf.PatchInt32(jeSkipUndefinedPos + 2, skipPos - (jeSkipUndefinedPos + 6))
    buf.PatchInt32(jeSkipNullPos + 2, skipPos - (jeSkipNullPos + 6))

    buf.Emit(movRegMemDisp8 Reg.R10 Reg.RBP indexDisp)
    buf.Emit(X64.addImm32 Reg.R10 1)
    buf.Emit(movMemDisp8Reg Reg.RBP indexDisp Reg.R10)
    buf.Emit(X64.jmpRel32 (loopPos - (buf.Position + 5)))

    let returnTargetPos = buf.Position
    buf.PatchInt32(jgeDoneLoopPos + 2, returnTargetPos - (jgeDoneLoopPos + 6))
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP targetDisp)
    let donePos = buf.Position
    buf.PatchInt32(jmpDoneNoTargetPos + 1, donePos - (jmpDoneNoTargetPos + 5))
    emitAdapterPopRootFramesAndReturn buf
    writeExternalPerfMappedBuffer jit "compile_compileJsMethodBuiltinFoldAdapter1" buf

/// Hand-assembled JS-call adapter for Array.of-style varargs packaging.
/// Preserves current engine behavior by returning a fresh array containing all
/// user arguments in order, ignoring the JS-call receiver.
let compileJsArrayOfAdapter (jit: JitCompiler) : int64 =
    let arrAllocAddr = Js.Runtime.BuiltinRegistry.getAddress "arr_alloc"
    let methodArrPushAddr = Js.Runtime.BuiltinRegistry.getAddress "method_arr_push"
    let buf = CodeBuffer()
    // Rooted local 0: the result array. Scratch (raw integers): index [rbp-88],
    // argument count [rbp-96].
    let resultDisp = adapterRootedLocalDisp 16 2 0
    let indexDisp, countDisp = -88y, -96y

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)          // RBP = method frame ptr
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R15)
    emitAdapterPushRootFrames buf 2
    buf.Emit(X64.subImm32 Reg.RSP 24)

    // Allocate an empty result array.
    buf.Emit(X64.movImm64 Reg.RAX 0UL)
    emitAdapterSaveR13BeforeRawArgs buf 1
    buf.Emit(X64.push Reg.RAX)
    emitAdapterRawCallAfterArgs buf arrAllocAddr 1
    buf.Emit(movMemDisp8Reg Reg.RBP resultDisp Reg.RAX)

    // User arguments start at frame+32 for native no-env adapters.
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 24y)
    buf.Emit(movMemDisp8Reg Reg.RBP countDisp Reg.RCX)
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    let jgHasArgsPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Fuy; 0uy; 0uy; 0uy; 0uy |]) // jg .has_args
    let jmpDoneNoArgsPos = buf.Position
    buf.Emit(X64.jmpRel32 0)

    let hasArgsPos = buf.Position
    buf.PatchInt32(jgHasArgsPos + 2, hasArgsPos - (jgHasArgsPos + 6))
    buf.Emit(X64.movImm64 Reg.R10 0UL)               // current user arg index
    buf.Emit(movMemDisp8Reg Reg.RBP indexDisp Reg.R10)

    let loopPos = buf.Position
    buf.Emit(movRegMemDisp8 Reg.R10 Reg.RBP indexDisp)
    buf.Emit(movRegMemDisp8 Reg.R11 Reg.RBP countDisp)
    buf.Emit(X64.cmpRegReg Reg.R10 Reg.R11)
    let jgeDoneLoopPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Duy; 0uy; 0uy; 0uy; 0uy |]) // jge .done

    // The argument and the result array, from the frame (see the rule above).
    buf.Emit(leaRegSib Reg.RDI Reg.RBP Reg.R10 8)
    buf.Emit(X64.addImm32 Reg.RDI 32)
    buf.Emit(movRegMem Reg.RDX Reg.RDI)              // RDX = current arg
    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RBP resultDisp)

    emitAdapterSaveR13BeforeRawArgs buf 2
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.R13)
    emitAdapterRawCallAfterArgs buf methodArrPushAddr 2

    buf.Emit(movRegMemDisp8 Reg.R10 Reg.RBP indexDisp)
    buf.Emit(X64.addImm32 Reg.R10 1)
    buf.Emit(movMemDisp8Reg Reg.RBP indexDisp Reg.R10)
    buf.Emit(X64.jmpRel32 (loopPos - (buf.Position + 5)))

    let donePos = buf.Position
    buf.PatchInt32(jgeDoneLoopPos + 2, donePos - (jgeDoneLoopPos + 6))
    buf.PatchInt32(jmpDoneNoArgsPos + 1, donePos - (jmpDoneNoArgsPos + 5))

    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP resultDisp)
    emitAdapterPopRootFramesAndReturn buf

    writeExternalPerfMappedBuffer jit "compile_compileJsArrayOfAdapter" buf

/// Install an export builtin which turns a curried internal closure
/// (receiver -> argument-array -> result) into an ordinary JS function.
/// The name of the builtin is supplied by the language pack.
let private compileCurriedCallbackExportCore (jit: JitCompiler) (builtinName: string) (fixedArgs: int option) : unit =
    let arrAlloc = Js.Runtime.BuiltinRegistry.getAddress "arr_alloc"
    let arrPush = Js.Runtime.BuiltinRegistry.getAddress "method_arr_push"
    let create = Js.Runtime.BuiltinRegistry.getAddress "closure_create1_val"
    let table = uint64 (Js.Runtime.FuncTable.baseAddress())
    let body = CodeBuffer()
    let closureDisp = adapterRootedLocalDisp 16 2 0
    let argsDisp = adapterRootedLocalDisp 16 2 1
    let indexDisp = -88y
    body.Emit(X64.push Reg.RBP)
    body.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    body.Emit(X64.push Reg.R13)
    body.Emit(X64.push Reg.R15)
    emitAdapterPushRootFrames body 2
    body.Emit(X64.subImm32 Reg.RSP 24)
    // Modern closure layout: call metadata at 16, captured closure at 20.
    body.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 32y)
    body.Emit(X64.addRegReg Reg.RAX Reg.R14)
    // A function object can be forwarded when its properties grow.
    body.Emit([| 0x80uy; 0x38uy; 0x07uy |])
    body.Emit([| 0x75uy; 0x08uy |])
    body.Emit([| 0x8Buy; 0x40uy; 0x04uy |])
    body.Emit([| 0x4Cuy; 0x01uy; 0xF0uy |])
    body.Emit([| 0xEBuy; 0xF3uy |])
    body.Emit(movReg32MemDisp8 Reg.RAX Reg.RAX 20y)
    body.Emit(movMemDisp8Reg Reg.RBP closureDisp Reg.RAX)
    match fixedArgs with
    | Some count ->
        // Fixed arity: the JS arguments go straight into the call, `undefined` for the missing
        // ones and extras dropped; nothing is allocated, so nothing is held across a collection.
        // [rbp+24] counts the argument area including index 0, the environment; user argument
        // i is at [rbp+40+8i]. The callee's parameters, in order: closure, receiver, the number
        // of arguments given (a Smi: WebIDL's "too few arguments" check), a0 ... aN-1.
        let pushed = count + 3
        body.Emit(movRegMemDisp8 Reg.RAX Reg.RBP closureDisp)
        body.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        body.Emit(X64.addRegReg Reg.RSI Reg.R14)
        body.Emit(movReg32MemDisp8 Reg.RSI Reg.RSI 4y)
        body.Emit(andImm32 Reg.RSI -8)
        body.Emit(X64.movImm64 Reg.RDX table)
        body.Emit(X64.addRegReg Reg.RSI Reg.RDX)
        body.Emit(movRegMem Reg.RSI Reg.RSI)
        emitAdapterSaveR13BeforeRawArgs body pushed
        for index in count - 1 .. -1 .. 0 do
            body.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
            body.Emit(movRegMemDisp8 Reg.R10 Reg.RBP 24y)
            body.Emit(X64.movImm64 Reg.R11 (uint64 (index + 1)))
            body.Emit(X64.cmpRegReg Reg.R10 Reg.R11)
            let missing = body.Position
            body.Emit([| 0x0Fuy; 0x8Euy; 0uy; 0uy; 0uy; 0uy |])        // jle: argument absent
            body.Emit(movRegMemDisp8 Reg.RDX Reg.RBP (sbyte (40 + 8 * index)))
            body.PatchInt32(missing + 2, body.Position - (missing + 6))
            body.Emit(X64.push Reg.RDX)
        body.Emit(movRegMemDisp8 Reg.RDX Reg.RBP 24y)
        body.Emit(X64.subImm32 Reg.RDX 1)
        body.Emit(X64.shlImm Reg.RDX 3)
        body.Emit(X64.orImm32 Reg.RDX (int32 Js.IR.Types.Tag.Smi))
        body.Emit(X64.push Reg.RDX)
        body.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 16y)
        body.Emit(X64.push Reg.RCX)
        body.Emit(movRegMemDisp8 Reg.RAX Reg.RBP closureDisp)
        body.Emit(X64.push Reg.RAX)
        emitReloadAllocPtrForAdapter body
        body.Emit(X64.callReg Reg.RSI)
        body.Emit(X64.movsxd Reg.RAX)
        body.Emit(X64.addImm32 Reg.RSP (pushed * 8))
        body.Emit(X64.pop Reg.R13)
        if (pushed &&& 1) = 1 then body.Emit(X64.addImm32 Reg.RSP 8)
        emitPublishAllocPtrFromAdapter body
        emitAdapterPopRootFramesAndReturn body
    | None ->
        body.Emit(X64.movImm64 Reg.RAX 1UL)
        emitAdapterSaveR13BeforeRawArgs body 1
        body.Emit(X64.push Reg.RAX)
        emitAdapterRawCallAfterArgs body arrAlloc 1
        body.Emit(movMemDisp8Reg Reg.RBP argsDisp Reg.RAX)
        // Index 0 of the JS argument area is the exported function's environment.
        body.Emit(X64.movImm64 Reg.RAX 1UL)
        body.Emit(movMemDisp8Reg Reg.RBP indexDisp Reg.RAX)
        let loop = body.Position
        body.Emit(movRegMemDisp8 Reg.R10 Reg.RBP indexDisp)
        body.Emit(movRegMemDisp8 Reg.R11 Reg.RBP 24y)
        body.Emit(X64.cmpRegReg Reg.R10 Reg.R11)
        let doneJump = body.Position
        body.Emit([| 0x0Fuy; 0x8Duy; 0uy; 0uy; 0uy; 0uy |])
        body.Emit(leaRegSib Reg.RDI Reg.RBP Reg.R10 8)
        body.Emit(X64.addImm32 Reg.RDI 32)
        body.Emit(movRegMem Reg.RDX Reg.RDI)
        body.Emit(movRegMemDisp8 Reg.R13 Reg.RBP argsDisp)
        emitAdapterSaveR13BeforeRawArgs body 2
        body.Emit(X64.push Reg.RDX)
        body.Emit(X64.push Reg.R13)
        emitAdapterRawCallAfterArgs body arrPush 2
        body.Emit(movRegMemDisp8 Reg.R10 Reg.RBP indexDisp)
        body.Emit(X64.addImm32 Reg.R10 1)
        body.Emit(movMemDisp8Reg Reg.RBP indexDisp Reg.R10)
        body.Emit(X64.jmpRel32 (loop - (body.Position + 5)))
        body.PatchInt32(doneJump + 2, body.Position - (doneJump + 6))
        // The F# front-end flattens the curried arrow chain into one call.
        body.Emit(movRegMemDisp8 Reg.RAX Reg.RBP closureDisp)
        body.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        body.Emit(X64.addRegReg Reg.RSI Reg.R14)
        body.Emit(movReg32MemDisp8 Reg.RSI Reg.RSI 4y)
        body.Emit(andImm32 Reg.RSI -8)
        body.Emit(X64.movImm64 Reg.RDX table)
        body.Emit(X64.addRegReg Reg.RSI Reg.RDX)
        body.Emit(movRegMem Reg.RSI Reg.RSI)
        body.Emit(movRegMemDisp8 Reg.RDX Reg.RBP argsDisp)
        body.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 16y)
        emitAdapterSaveR13BeforeRawArgs body 3
        body.Emit(X64.push Reg.RDX)
        body.Emit(X64.push Reg.RCX)
        body.Emit(X64.push Reg.RAX)
        emitReloadAllocPtrForAdapter body
        body.Emit(X64.callReg Reg.RSI)
        body.Emit(X64.movsxd Reg.RAX)
        body.Emit(X64.addImm32 Reg.RSP 24)
        body.Emit(X64.pop Reg.R13)
        body.Emit(X64.addImm32 Reg.RSP 8)
        emitPublishAllocPtrFromAdapter body
        emitAdapterPopRootFramesAndReturn body
    let code = writeExternalPerfMappedBuffer jit (match fixedArgs with Some n -> sprintf "compile_fixed%d_callback_invoker" n | None -> "compile_curried_callback_invoker") body
    let index = Js.Runtime.FuncTable.register code

    // This entry is a normal builtin, not a JS call. Publish name and callback
    // as roots across allocation; the caller's argument copies are not roots.
    let export = CodeBuffer()
    let spillDisp = int ContextOffsets.GcRootSpillBase - ContextSize
    export.Emit(X64.push Reg.RBP)
    export.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    export.Emit(X64.push Reg.R13)
    export.Emit(X64.push Reg.R15)
    export.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 16y)
    export.Emit(X64.push Reg.RAX) // name [rbp-24]
    export.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 32y)
    export.Emit(X64.push Reg.RAX) // closure [rbp-32]
    export.Emit(X64.movImm64 Reg.RAX 2UL)
    export.Emit(X64.push Reg.RAX)
    export.Emit(movRegMemDisp32 Reg.RAX Reg.R14 spillDisp)
    export.Emit(X64.push Reg.RAX)
    export.Emit(movMemDisp32Reg Reg.R14 spillDisp Reg.RSP)
    // create1 roots its capture itself. Install the name only after it returns.
    export.Emit(movRegMemDisp8 Reg.RDX Reg.RBP -32y)
    emitAdapterSaveR13BeforeRawArgs export 4
    export.Emit(X64.push Reg.RDX)
    export.Emit(X64.movImm64 Reg.RAX 3UL)
    export.Emit(X64.push Reg.RAX)
    export.Emit(X64.movImm64 Reg.RAX 1UL)
    export.Emit(X64.push Reg.RAX)
    export.Emit(X64.movImm64 Reg.RAX (uint64 ((index <<< 3) ||| 1)))
    export.Emit(X64.push Reg.RAX)
    emitAdapterRawCallAfterArgs export create 4
    // Convert the freshly allocated closure to the modern metadata layout.
    // meta = smi(-((arity << 1 | env) + 1)); env=1.
    export.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    export.Emit(X64.addRegReg Reg.RDX Reg.R14)
    export.Emit(movReg32MemDisp8 Reg.RCX Reg.RDX 16y)
    export.Emit(movMemDisp32Reg32 Reg.RDX 20 Reg.RCX) // gc-store: fresh
    export.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 24y)
    export.Emit(X64.sarImm Reg.RCX 3)
    export.Emit(X64.shlImm Reg.RCX 4)
    export.Emit(X64.addImm32 Reg.RCX 15)
    export.Emit(X64.xorRegReg Reg.RSI Reg.RSI)
    export.Emit(subRegReg Reg.RSI Reg.RCX)
    export.Emit(movMemDisp32Reg32 Reg.RDX 16 Reg.RSI) // gc-store: fresh
    export.Emit(movRegMemDisp8 Reg.RCX Reg.RBP -24y)
    export.Emit(movMemDisp32Reg32 Reg.RDX 12 Reg.RCX) // gc-store: fresh
    export.Emit(X64.movImm64 Reg.RCX 0x00054303UL)
    export.Emit(movMemDisp32Reg32 Reg.RDX 0 Reg.RCX) // gc-store: fresh
    export.Emit(movRegMemDisp8 Reg.RCX Reg.RBP -48y)
    export.Emit(movMemDisp32Reg Reg.R14 spillDisp Reg.RCX)
    export.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    export.Emit(X64.subImm32 Reg.RSP 16)
    export.Emit(X64.pop Reg.R15)
    export.Emit(X64.pop Reg.R13)
    export.Emit(X64.pop Reg.RBP)
    export.Emit(X64.ret ())
    let addr = writeExternalPerfMappedBuffer jit "compile_curried_callback_export" export
    Js.Runtime.BuiltinRegistry.registerByAddress builtinName addr 3

/// A snapshot restores both this builtin and its invoker's FuncTable slot.
/// Reuse the restored pair: compiled callers and existing function objects
/// retain the original slot index even when the JIT segments were relocated.
let private compileCallbackExport (jit: JitCompiler) (builtinName: string) (fixedArgs: int option) : unit =
    let alreadyInJit =
        match Js.Runtime.BuiltinRegistry.tryGet builtinName with
        | Some builtin ->
            jit.ContainsExecAddress builtin.Address
        | None -> false
    if not alreadyInJit then
        compileCurriedCallbackExportCore jit builtinName fixedArgs

/// The callback receives the receiver and an array of the arguments.
let compileCurriedCallbackExport (jit: JitCompiler) (builtinName: string) : unit =
    compileCallbackExport jit builtinName None

/// The callback receives the receiver, the number of arguments given (a Smi) and exactly
/// `count` arguments (undefined when absent).
let compileFixedArityCallbackExport (jit: JitCompiler) (builtinName: string) (count: int) : unit =
    if count < 0 || count > 6 then invalidArg "count" "fixed-arity exports take 0 to 6 arguments"
    compileCallbackExport jit builtinName (Some count)

let mutable private boundCallInvokerCode: int64 option = None
let mutable private boundCallInvokerFuncIdxSmi: int32 option = None

let private ensureBoundCallInvoker (jit: JitCompiler) : int32 =
    match boundCallInvokerFuncIdxSmi with
    | Some smi -> smi
    | None ->
        let arrAllocAddr = Js.Runtime.BuiltinRegistry.getAddress "arr_alloc"
        let methodArrPushAddr = Js.Runtime.BuiltinRegistry.getAddress "method_arr_push"
        let fnApplyAddr = Js.Runtime.BuiltinRegistry.getAddress "fn_apply"
        let stackCallAddr = Js.Runtime.BuiltinRegistry.getAddress Js.Compile.BaselineV4.rootedStackCallEntry
        let buf = CodeBuffer()

        // Rooted locals (see "GC roots of the hand-assembled JS-call adapters"):
        // the three captures and the argument array being built. Scratch (raw
        // integers): bound-argument count [rbp-120], loop index [rbp-128].
        let savedBytes = 32
        let fnDisp = adapterRootedLocalDisp savedBytes 4 0
        let boundThisDisp = adapterRootedLocalDisp savedBytes 4 1
        let boundArgsDisp = adapterRootedLocalDisp savedBytes 4 2
        let resultDisp = adapterRootedLocalDisp savedBytes 4 3
        let lenDisp, indexDisp = -120y, -128y
        /// rax = absolute address of the object whose reference is in rax (through
        /// the forwarding markers a grown object leaves behind).
        let emitAbsoluteFollowingForwards () =
            buf.Emit(X64.addRegReg Reg.RAX Reg.R14)
            buf.Emit([| 0x80uy; 0x38uy; 0x07uy |])      // .fwd_check: cmp byte ptr [rax], 7
            buf.Emit([| 0x75uy; 0x08uy |])              // jne .not_fwd
            buf.Emit([| 0x8Buy; 0x40uy; 0x04uy |])      // mov eax, dword ptr [rax+4]
            buf.Emit([| 0x4Cuy; 0x01uy; 0xF0uy |])      // add rax, r14
            buf.Emit([| 0xEBuy; 0xF3uy |])              // jmp .fwd_check

        buf.Emit(X64.push Reg.RBP)
        buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
        buf.Emit(X64.push Reg.RBX)
        buf.Emit(X64.push Reg.R12)
        buf.Emit(X64.push Reg.R13)
        buf.Emit(X64.push Reg.R15)
        emitAdapterPushRootFrames buf 4
        buf.Emit(X64.subImm32 Reg.RSP 16)

        // [RBP+24] = argCount, [RBP+32] = closure env, [RBP+40..] = user args
        buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 32y)    // RAX = closure env bits
        emitAbsoluteFollowingForwards ()
        // captures: fn, boundThis, boundArgsArray - into rooted locals, before any call
        buf.Emit(movReg32MemDisp8 Reg.R10 Reg.RAX 16y)
        buf.Emit(movMemDisp8Reg Reg.RBP fnDisp Reg.R10)
        buf.Emit(movReg32MemDisp8 Reg.R10 Reg.RAX 20y)
        buf.Emit(movMemDisp8Reg Reg.RBP boundThisDisp Reg.R10)
        buf.Emit(movReg32MemDisp8 Reg.R10 Reg.RAX 24y)
        buf.Emit(movMemDisp8Reg Reg.RBP boundArgsDisp Reg.R10)

        // Check whether boundArgs is empty (non-array or length 0). When empty, bypass
        // temporary array allocation and forward stack arguments directly via rootedStackCallEntry.
        buf.Emit(movRegMemDisp8 Reg.RBX Reg.RBP boundArgsDisp)
        buf.Emit(X64.movRegReg Reg.RAX Reg.RBX)
        buf.Emit(andImm32 Reg.RAX 7)
        buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
        let jnzFastZeroPos = buf.Position
        buf.Emit(X64.jneRel32 0)
        buf.Emit(X64.testRegReg Reg.RBX Reg.RBX)
        let jzFastZeroPos = buf.Position
        buf.Emit(X64.jeRel32 0)
        buf.Emit(X64.movRegReg Reg.RAX Reg.RBX)
        emitAbsoluteFollowingForwards ()
        buf.Emit([| 0x80uy; 0x38uy; 0x04uy |])          // cmp byte ptr [rax], 4
        let jneFastZeroNonArrayPos = buf.Position
        buf.Emit(X64.jneRel32 0)
        buf.Emit(movReg32MemDisp8 Reg.RDI Reg.RAX 0y)   // RDI = array header
        buf.Emit(X64.shrImm Reg.RDI 16)                 // RDI = length (or 0xFFFF sentinel)
        buf.Emit(movMemDisp8Reg Reg.RBP lenDisp Reg.RDI)
        buf.Emit(X64.testRegReg Reg.RDI Reg.RDI)
        let jnzSlowHasBoundPos = buf.Position
        buf.Emit(X64.jneRel32 0)

        let fastZeroPos = buf.Position
        buf.PatchInt32(jnzFastZeroPos + 2, fastZeroPos - (jnzFastZeroPos + 6))
        buf.PatchInt32(jzFastZeroPos + 2, fastZeroPos - (jzFastZeroPos + 6))
        buf.PatchInt32(jneFastZeroNonArrayPos + 2, fastZeroPos - (jneFastZeroNonArrayPos + 6))
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBP 24y)    // RDI = raw argCount (1 + userCount)
        buf.Emit(X64.subImm32 Reg.RDI 1)
        buf.Emit([| 0x48uy; 0x85uy; 0xFFuy |])          // test rdi, rdi
        let jnsCountNonNegPos = buf.Position
        buf.Emit([| 0x0Fuy; 0x89uy; 0uy; 0uy; 0uy; 0uy |]) // jns count_non_neg
        buf.Emit(X64.xorRegReg Reg.RDI Reg.RDI)
        let countNonNegPos = buf.Position
        buf.PatchInt32(jnsCountNonNegPos + 2, countNonNegPos - (jnsCountNonNegPos + 6))
        buf.Emit(X64.movRegReg Reg.R9 Reg.RDI)
        buf.Emit(X64.shlImm Reg.R9 3)
        buf.Emit(X64.addRegReg Reg.R9 Reg.RBP)
        buf.Emit(X64.addImm32 Reg.R9 40)                // R9 = end of incoming user args
        buf.Emit(movRegMemDisp8 Reg.R10 Reg.RBP fnDisp)
        buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP boundThisDisp)
        emitAdapterSaveR13BeforeRawArgs buf 0
        emitAdapterRawCallAfterArgs buf stackCallAddr 0
        let jmpEpilogueFromFastPos = buf.Position
        buf.Emit(X64.jmpRel32 0)

        let slowHasBoundPos = buf.Position
        buf.PatchInt32(jnzSlowHasBoundPos + 2, slowHasBoundPos - (jnzSlowHasBoundPos + 6))

        // Slow path (1+ bound args): allocate array, copy bound args, append user args, call fn_apply.
        buf.Emit(X64.movImm64 Reg.RAX 0UL)
        emitAdapterSaveR13BeforeRawArgs buf 1
        buf.Emit(X64.push Reg.RAX)
        emitAdapterRawCallAfterArgs buf arrAllocAddr 1
        buf.Emit(movMemDisp8Reg Reg.RBP resultDisp Reg.RAX)

        buf.Emit(X64.movImm64 Reg.R8 0UL)               // R8 = index
        buf.Emit(movMemDisp8Reg Reg.RBP indexDisp Reg.R8)
        let boundLoopPos = buf.Position
        buf.Emit(movRegMemDisp8 Reg.R8 Reg.RBP indexDisp)
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBP lenDisp)
        buf.Emit(X64.cmpRegReg Reg.R8 Reg.RDI)
        let jgeBoundDonePos = buf.Position
        buf.Emit([| 0x0Fuy; 0x8Duy; 0uy; 0uy; 0uy; 0uy |])
        // The element, through the rooted array reference: the previous push may
        // have collected, so no address of the array survives an iteration.
        buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP boundArgsDisp)
        emitAbsoluteFollowingForwards ()
        buf.Emit(X64.addImm32 Reg.RAX 8)                // RAX = elements base
        buf.Emit(X64.movRegReg Reg.R9 Reg.R8)
        buf.Emit(X64.shlImm Reg.R9 2)
        buf.Emit(X64.addRegReg Reg.R9 Reg.RAX)
        buf.Emit([| 0x49uy; 0x63uy; 0x11uy |])          // movsxd rdx, [r9]
        buf.Emit(movRegMemDisp8 Reg.R13 Reg.RBP resultDisp)
        emitAdapterSaveR13BeforeRawArgs buf 2
        buf.Emit(X64.push Reg.RDX)
        buf.Emit(X64.push Reg.R13)
        emitAdapterRawCallAfterArgs buf methodArrPushAddr 2
        buf.Emit(movRegMemDisp8 Reg.R8 Reg.RBP indexDisp)
        buf.Emit(X64.addImm32 Reg.R8 1)
        buf.Emit(movMemDisp8Reg Reg.RBP indexDisp Reg.R8)
        buf.Emit(X64.jmpRel32 (boundLoopPos - (buf.Position + 5)))
        let boundDonePos = buf.Position
        buf.PatchInt32(jgeBoundDonePos + 2, boundDonePos - (jgeBoundDonePos + 6))

        // Append incoming user args (indices 1..argCount-1), read from the frame.
        buf.Emit(X64.movImm64 Reg.R8 1UL)               // first user arg index
        buf.Emit(movMemDisp8Reg Reg.RBP indexDisp Reg.R8)
        let userLoopPos = buf.Position
        buf.Emit(movRegMemDisp8 Reg.R8 Reg.RBP indexDisp)
        buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 24y)    // RCX = raw argCount
        buf.Emit(X64.cmpRegReg Reg.R8 Reg.RCX)
        let jgeUserDonePos = buf.Position
        buf.Emit([| 0x0Fuy; 0x8Duy; 0uy; 0uy; 0uy; 0uy |])
        buf.Emit(leaRegSib Reg.R9 Reg.RBP Reg.R8 8)
        buf.Emit(X64.addImm32 Reg.R9 32)                // slot base 40 = 32 + 8*1
        buf.Emit(movRegMem Reg.RDX Reg.R9)
        buf.Emit(movRegMemDisp8 Reg.R13 Reg.RBP resultDisp)
        emitAdapterSaveR13BeforeRawArgs buf 2
        buf.Emit(X64.push Reg.RDX)
        buf.Emit(X64.push Reg.R13)
        emitAdapterRawCallAfterArgs buf methodArrPushAddr 2
        buf.Emit(movRegMemDisp8 Reg.R8 Reg.RBP indexDisp)
        buf.Emit(X64.addImm32 Reg.R8 1)
        buf.Emit(movMemDisp8Reg Reg.RBP indexDisp Reg.R8)
        buf.Emit(X64.jmpRel32 (userLoopPos - (buf.Position + 5)))
        let userDonePos = buf.Position
        buf.PatchInt32(jgeUserDonePos + 2, userDonePos - (jgeUserDonePos + 6))

        // Call fn_apply(fn, boundThis, resultArgs)
        buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP resultDisp)
        buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBP boundThisDisp)
        buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBP fnDisp)
        emitAdapterSaveR13BeforeRawArgs buf 3
        buf.Emit(X64.push Reg.RDX)
        buf.Emit(X64.push Reg.RSI)
        buf.Emit(X64.push Reg.RDI)
        emitAdapterRawCallAfterArgs buf fnApplyAddr 3

        let epiloguePos = buf.Position
        buf.PatchInt32(jmpEpilogueFromFastPos + 1, epiloguePos - (jmpEpilogueFromFastPos + 5))
        emitAdapterUnlinkRootFrames buf savedBytes
        buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
        buf.Emit(X64.subImm32 Reg.RSP savedBytes)
        buf.Emit(X64.pop Reg.R15)
        buf.Emit(X64.pop Reg.R13)
        buf.Emit(X64.pop Reg.R12)
        buf.Emit(X64.pop Reg.RBX)
        buf.Emit(X64.pop Reg.RBP)
        buf.Emit(X64.ret ())

        let codeAddr = writeExternalPerfMappedBuffer jit "compile_bound_call_invoker" buf
        let funcIdx = Js.Runtime.FuncTable.register codeAddr
        let smi = (funcIdx <<< 3) ||| 1
        printfn "  compiled bound_call_invoker @ 0x%X" codeAddr
        boundCallInvokerCode <- Some codeAddr
        boundCallInvokerFuncIdxSmi <- Some smi
        smi

let compileJsBindAdapter (jit: JitCompiler) : int64 =
    let arrAllocAddr = Js.Runtime.BuiltinRegistry.getAddress "arr_alloc"
    let methodArrPushAddr = Js.Runtime.BuiltinRegistry.getAddress "method_arr_push"
    let closureCreate3Addr = Js.Runtime.BuiltinRegistry.getAddress "closure_create3"
    let boundFuncIdxSmi = ensureBoundCallInvoker jit
    let buf = CodeBuffer()

    // The target function is the JS-call `this` and boundThis the first argument:
    // both stay in the frame's argument area, which is rooted for the duration, and
    // are read from there for the final call. Rooted local 0: the array of bound
    // arguments being built. Scratch (raw integer): loop index [rbp-96].
    let savedBytes = 24
    let boundArgsDisp = adapterRootedLocalDisp savedBytes 2 0
    let indexDisp = -96y
    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R15)
    emitAdapterPushRootFrames buf 2
    buf.Emit(X64.subImm32 Reg.RSP 8)

    // Pack the bound args (indices 1..argCount-1) into an array.
    buf.Emit(X64.movImm64 Reg.RAX 0UL)
    emitAdapterSaveR13BeforeRawArgs buf 1
    buf.Emit(X64.push Reg.RAX)
    emitAdapterRawCallAfterArgs buf arrAllocAddr 1
    buf.Emit(movMemDisp8Reg Reg.RBP boundArgsDisp Reg.RAX)

    buf.Emit(X64.movImm64 Reg.R8 1UL)
    buf.Emit(movMemDisp8Reg Reg.RBP indexDisp Reg.R8)
    let boundArgsLoopPos = buf.Position
    buf.Emit(movRegMemDisp8 Reg.R8 Reg.RBP indexDisp)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 24y)     // RCX = user arg count
    buf.Emit(X64.cmpRegReg Reg.R8 Reg.RCX)
    let jgeBoundArgsDonePos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Duy; 0uy; 0uy; 0uy; 0uy |])
    buf.Emit(leaRegSib Reg.RDI Reg.RBP Reg.R8 8)
    buf.Emit(X64.addImm32 Reg.RDI 32)
    buf.Emit(movRegMem Reg.RDX Reg.RDI)
    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RBP boundArgsDisp)
    emitAdapterSaveR13BeforeRawArgs buf 2
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.R13)
    emitAdapterRawCallAfterArgs buf methodArrPushAddr 2
    buf.Emit(movRegMemDisp8 Reg.R8 Reg.RBP indexDisp)
    buf.Emit(X64.addImm32 Reg.R8 1)
    buf.Emit(movMemDisp8Reg Reg.RBP indexDisp Reg.R8)
    buf.Emit(X64.jmpRel32 (boundArgsLoopPos - (buf.Position + 5)))
    let boundArgsDonePos = buf.Position
    buf.PatchInt32(jgeBoundArgsDonePos + 2, boundArgsDonePos - (jgeBoundArgsDonePos + 6))

    // closure_create3(boundFuncIdxSmi, smi(0), undefined, fn, boundThis, boundArgsArray)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP boundArgsDisp)
    // boundThis = first user arg if present, else undefined
    buf.Emit(X64.movImm64 Reg.RSI 3UL)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 24y)
    buf.Emit(X64.cmpImm32 Reg.RCX 0)
    let jleNoBoundThisPos = buf.Position
    buf.Emit([| 0x0Fuy; 0x8Euy; 0uy; 0uy; 0uy; 0uy |])
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.RBP 32y)
    let noBoundThisPos = buf.Position
    buf.PatchInt32(jleNoBoundThisPos + 2, noBoundThisPos - (jleNoBoundThisPos + 6))
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.RBP 16y)     // target fn = JS-call thisArg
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

    emitAdapterUnlinkRootFrames buf savedBytes
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.subImm32 Reg.RSP savedBytes)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    let codeAddr = writeExternalPerfMappedBuffer jit "compile_js_bind_adapter" buf
    printfn "  compiled js_bind_adapter @ 0x%X" codeAddr
    codeAddr

/// Hand-assembled __fn_apply(fn, thisArg, argsArray) trampoline
/// Calls fn with thisArg as the JsCall 'this' slot and argsArray elements as arguments
/// Also used by the baseline call word via its private stack-source entry.
let private compileFnApply (jit: JitCompiler) : int64 =
    let buf = CodeBuffer()
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    let fnApplyBadTraceAddr = getFnApplyBadTraceCallbackPtr ()
    // On entry (builtin calling convention): [RSP+8]=fn, [RSP+16]=thisArg, [RSP+24]=argsArray
    // R12=allocPtr, R14=heapBase+context (callee-saved, pinned)

    let prologue () =
        buf.Emit(X64.push Reg.RBP)
        buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
        buf.Emit(X64.push Reg.RBX)
        buf.Emit(X64.push Reg.R15)
        buf.Emit(X64.subImm32 Reg.RSP 8)
    prologue ()

    // Load parameters: [RBP+16]=fn, [RBP+24]=thisArg, [RBP+32]=argsArray
    buf.Emit(movRegMemDisp8 Reg.RBX Reg.RBP 16y)    // RBX = fn (closure, heap offset)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 24y)    // RCX = thisArg
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP 32y)    // RDX = argsArray
    buf.Emit(X64.truncate32 Reg.RBX)
    buf.Emit(X64.truncate32 Reg.RCX)
    buf.Emit(X64.truncate32 Reg.RDX)
    buf.Emit(X64.xorRegReg Reg.R8 Reg.R8)            // zero: decode argsArray after validating fn
    let dispatch = buf.Position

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
    let resolveCalleePos = buf.Position
    buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)          // RSI = fn heap offset
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)           // RSI = absolute closure address
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 (int ContextOffsets.OldGenEnd - ContextSize)) // R11 = end of the heap (old space lies above the nursery)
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
    // Proxy callability is inherited from its target. Resolve the target before
    // interpreting closure metadata; the Proxy's slots are not a closure.
    buf.Emit([| 0x80uy; 0x3Euy; 0x02uy |])         // cmp byte ptr [rsi], 2
    buf.Emit(X64.jneRel32 0)
    let notObjectPos = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.RSI 4)
    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Object.Shape.registry.ProxyShape.Id))
    buf.Emit(X64.jneRel32 0)
    let notProxyPos = buf.Position - 4
    buf.Emit(mov32RegMemDisp32 Reg.RBX Reg.RSI 12)
    buf.Emit(X64.jmpRel32 0)
    patchRel32At buf (buf.Position - 4) resolveCalleePos
    patchRel32At buf notProxyPos buf.Position
    patchRel32At buf notObjectPos buf.Position
    // A non-callable's first field (e.g. an array's capacity) can itself be
    // a valid Smi function index. Never interpret that field as closure metadata.
    buf.Emit([| 0x80uy; 0x3Euy; 0x03uy |])         // cmp byte ptr [rsi], HeapTag.Function
    let notFunction = buf.Position
    buf.Emit(X64.jneRel32 0)
    badFnJumps.Add(notFunction, 777)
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

    // The private entry has already supplied the rooted stack range.
    buf.Emit(X64.testRegReg Reg.R8 Reg.R8)
    buf.Emit(X64.jneRel32 0)
    let stackArgsReady = buf.Position - 4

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
    buf.Emit(movRegMemDisp32 Reg.R11 Reg.R14 (int ContextOffsets.OldGenEnd - ContextSize)) // R11 = end of the heap (old space lies above the nursery)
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
    buf.Emit(X64.cmpImm32 Reg.RDI (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel))
    buf.Emit(X64.jeRel32 0)
    let largeArgs = buf.Position - 4
    buf.Emit(X64.addImm32 Reg.RAX (int Js.QuoteLang.TypedPtr.Offsets.ArrayData))
    buf.Emit(X64.jmpRel32 0)
    let smallArgs = buf.Position - 4
    patchRel32At buf largeArgs buf.Position
    // A large-layout backing store can have a *short* logical length after
    // shrinking. Use its actual length and element base, not the sentinel.
    buf.Emit(mov32RegMemDisp32 Reg.RDI Reg.RAX (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength))
    buf.Emit(X64.cmpImm32 Reg.RDI Js.Compile.BaselineV4.maxCallArgumentCount)
    buf.Emit([| 0x0Fuy; 0x87uy; 0uy; 0uy; 0uy; 0uy |]) // ja .too_many_args
    let tooManyArgs = buf.Position - 4
    buf.Emit(X64.addImm32 Reg.RAX (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayData))
    patchRel32At buf smallArgs buf.Position
    buf.Emit(leaRegSib Reg.R9 Reg.RAX Reg.RDI 4)    // end of array elements
    buf.Emit(X64.movImm64 Reg.R8 4UL)               // bytes per source slot

    // Common JsCall setup. No call or safepoint while R9 addresses argument
    // storage. The source remains rooted by the caller; the target sees the
    // same incoming argument area on all tiers, including lazy dispatch.
    let argsReady = buf.Position
    patchRel32At buf stackArgsReady argsReady
    buf.Emit(X64.movRegReg Reg.R10 Reg.RDI)
    buf.Emit(X64.addRegReg Reg.R10 Reg.R15)
    buf.Emit(X64.shlImm Reg.R10 3)                  // two header words do not change alignment
    buf.Emit(X64.movRegReg Reg.RAX Reg.RSP)
    buf.Emit(subRegReg Reg.RAX Reg.R10)
    buf.Emit(andImm32 Reg.RAX 8)
    buf.Emit(subRegReg Reg.RSP Reg.RAX)
    buf.Emit(X64.movRegReg Reg.R10 Reg.RDI)
    buf.Emit(X64.testRegReg Reg.R10 Reg.R10)
    buf.Emit(X64.jeRel32 0)
    let empty = buf.Position - 4
    let pushLoop = buf.Position
    buf.Emit(subRegReg Reg.R9 Reg.R8)
    buf.Emit([| 0x49uy; 0x63uy; 0x01uy |])          // movsxd rax, dword [r9]
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.subImm32 Reg.R10 1)
    buf.Emit(X64.jneRel32 (pushLoop - (buf.Position + 6)))
    patchRel32At buf empty buf.Position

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

    let noArgsPos = buf.Position
    for p in [ jnzNoArgsPos; jzNoArgsPos; jbNoArgsAbsPos; jaNoArgsAbsPos; jneNoArgsNonArrayPos ] do
        patchRel32At buf (p + 2) noArgsPos
    buf.Emit(X64.xorRegReg Reg.RDI Reg.RDI)
    buf.Emit(X64.jmpRel32 (argsReady - (buf.Position + 5)))

    // A huge argument list must not consume unbounded native stack or wrap
    // a callee's rest-array length. Throw before the first argument push.
    patchRel32At buf tooManyArgs buf.Position
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.subImm32 Reg.RSP 8)
    buf.EmitCallAddr (Js.Runtime.BuiltinRegistry.getAddress "js_throw_range_error")
    buf.Emit(X64.addImm32 Reg.RSP 8)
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
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 8y)      // the caller's return address (names the call site)
    buf.Emit(Js.Asm.Memory.ImportSlots.movRaxFromBoundSlot fnApplyBadTraceSnapshotKey fnApplyBadTraceAddr)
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

    // Private entry (only reached from the baseline call word): fn in R10,
    // this in RCX, user count in RDI, end of rooted 8-byte eval slots in R9.
    let stackEntry = buf.Position
    prologue ()
    buf.Emit(X64.movRegReg Reg.RBX Reg.R10)
    buf.Emit(X64.truncate32 Reg.RBX)
    buf.Emit(X64.truncate32 Reg.RCX)
    buf.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined)) // bad-call diagnostics
    buf.Emit(X64.movImm64 Reg.R8 8UL)
    buf.Emit(X64.jmpRel32 (dispatch - (buf.Position + 5)))

    // Direct stack-argument entries fn_call0..fn_call4(fn, thisArg, a0..a_{k-1}):
    // read arguments directly from the caller's rooted call-arg slots without
    // allocating a temporary args array on the JS heap.
    let callEntries = [|
        for k in 0 .. 4 do
            let entryPos = buf.Position
            prologue ()
            buf.Emit(movRegMemDisp8 Reg.RBX Reg.RBP 16y)
            buf.Emit(X64.truncate32 Reg.RBX)
            buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 24y)
            buf.Emit(X64.truncate32 Reg.RCX)
            buf.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
            buf.Emit(X64.movImm64 Reg.RDI (uint64 k))
            buf.Emit(X64.movImm64 Reg.R8 8UL)
            buf.Emit(X64.movRegReg Reg.R9 Reg.RBP)
            buf.Emit(X64.addImm32 Reg.R9 (32 + k * 8))
            buf.Emit(X64.jmpRel32 (dispatch - (buf.Position + 5)))
            yield (k, entryPos)
    |]

    let addr, code = writeCodeBuffer jit buf
    let funcAddr = int64 addr
    Js.Runtime.BuiltinRegistry.registerByAddress "fn_apply" funcAddr 3
    Js.Runtime.BuiltinRegistry.registerByAddress Js.Compile.BaselineV4.rootedStackCallEntry (funcAddr + int64 stackEntry) 0
    for (k, entryPos) in callEntries do
        Js.Runtime.BuiltinRegistry.registerByAddress (sprintf "fn_call%d" k) (funcAddr + int64 entryPos) (k + 2)
    printfn "  compiled fn_apply (%d bytes) @ 0x%X" code.Length funcAddr
    funcAddr

/// Protected JIT-side fn_apply wrapper.
/// This preserves the no-managed-reentry rule while giving QuoteLang runtime
/// code the same exception isolation that the old managed callback path used:
/// an exception that leaves the callee is recorded in context.ExceptionValue and
/// the call returns `undefined`; the QuoteLang caller can then consume that
/// exception explicitly.
///
/// The wrapper is a real handler: it links a handler record of its own onto the
/// exception chain, so a throw anywhere below - in the callee or in anything the
/// callee calls, on either tier - unwinds to this frame like to any `catch`.
/// (It used to clear the chain and EntryRBP instead and rely on the throwers'
/// "no handler, no entry frame" fallback, which does not unwind: the baseline
/// throw word returned into the throwing function, which then ran the statements
/// after its `throw`, and the optimizing tier returned from the throwing function
/// only, so a caller in between carried on with `undefined`.)
///
/// Record layout is the baseline one (BaselineV4 emitPushExceptionHandlerInline),
/// a superset of the optimizing tier's CatchFrame:
///   [0] prev  [8] handler  [16] RBP  [24] GcRootSpillBase  [32] R13  [40] R14
///   [48] R15  [56] catch target
/// Every thrower enters the handler with RSP = record and RAX = exception value.
let private compileFnApplyProtected (jit: JitCompiler) (fnApplyAddr: int64) : int64 =
    let buf = CodeBuffer()
    let entryRBPDisp = int ContextOffsets.EntryRBP - ContextSize
    let exceptionHandlerChainDisp = int ContextOffsets.ExceptionHandlerChain - ContextSize
    let exceptionValueDisp = int ContextOffsets.ExceptionValue - ContextSize
    let gcRootSpillBaseDisp = int ContextOffsets.GcRootSpillBase - ContextSize
    let gcRootSpillCountDisp = int ContextOffsets.GcRootSpillCount - ContextSize
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    // Frame: [rbp-8] RBX, [rbp-16] R15, [rbp-24] saved EntryRBP,
    // [rbp-32] saved handler chain, [rbp-96 .. rbp-32) the handler record.
    let recordBytes = 64
    let recordDisp (field: int) = int8 (-32 - recordBytes + field)

    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.subImm32 Reg.RSP (16 + recordBytes))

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

    // Handler record.
    buf.Emit(movMemDisp8Reg Reg.RBP (recordDisp 0) Reg.R15)        // prev
    buf.Emit([| 0x48uy; 0x8Duy; 0x05uy; 0uy; 0uy; 0uy; 0uy |])     // lea rax, [rip+handler]
    let handlerPatch = buf.Position - 4
    buf.Emit(movMemDisp8Reg Reg.RBP (recordDisp 8) Reg.RAX)        // handler
    buf.Emit(movMemDisp8Reg Reg.RBP (recordDisp 56) Reg.RAX)       // catch target
    buf.Emit(movMemDisp8Reg Reg.RBP (recordDisp 16) Reg.RBP)
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.R14 gcRootSpillBaseDisp)
    buf.Emit(movMemDisp8Reg Reg.RBP (recordDisp 24) Reg.RAX)
    buf.Emit(movMemDisp8Reg Reg.RBP (recordDisp 32) Reg.R13)
    buf.Emit(movMemDisp8Reg Reg.RBP (recordDisp 40) Reg.R14)
    buf.Emit(movMemDisp8Reg Reg.RBP (recordDisp 48) Reg.R15)

    buf.Emit(X64.xorRegReg Reg.RAX Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 entryRBPDisp Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 exceptionValueDisp Reg.RAX)
    // RSP is the record's address here.
    buf.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.RSP)

    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RCX)
    buf.Emit(X64.push Reg.RBX)
    buf.EmitCallAddr fnApplyAddr
    buf.Emit(X64.truncate32 Reg.RAX)

    // Common exit: drop the record and the arguments, put the caller's EntryRBP
    // and handler chain back.
    let exitPos = buf.Position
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

    // Handler: RSP = record, RAX = exception value; nothing else is promised.
    // The frames between the thrower and here were abandoned, so everything they
    // would have undone on a normal return is undone from the record: the frame
    // pointer, the pinned registers, and the GC root-frame chain as it was on
    // entry. The thrower's R12 is the live allocation pointer (throwers that keep
    // it in the context have just written the same value there).
    let handlerPos = buf.Position
    buf.PatchInt32(handlerPatch, handlerPos - (handlerPatch + 4))
    buf.Emit(movRegMemDisp8 Reg.RBP Reg.RSP 16y)
    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RSP 40y)
    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RSP 32y)
    buf.Emit(movMemDisp32Reg Reg.R14 exceptionValueDisp Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RSP 24y)
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillBaseDisp Reg.RDX)
    buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    buf.Emit(X64.jeRel32 0)
    let noRootFramePatch = buf.Position - 4
    buf.Emit(movRegMemDisp8 Reg.R9 Reg.RDX 8y)
    buf.PatchInt32(noRootFramePatch, buf.Position - (noRootFramePatch + 4))
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillCountDisp Reg.R9)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.jmpRel32 (exitPos - (buf.Position + 5)))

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
    buf.Emit(movMemReg32 Reg.RAX Reg.RSI)  // gc-store: fresh
    buf.Emit(X64.movImm32 Reg.RSI 0u)
    buf.Emit(movMemDisp8Reg32 Reg.RAX 4y Reg.RSI)  // gc-store: fresh
    buf.Emit(movMemDisp8Reg32 Reg.RAX 8y Reg.RDX)        // elem0 = setter value // gc-store: fresh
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
    buf.Emit(movMemReg32 Reg.RAX Reg.RDX)  // gc-store: fresh
    buf.Emit(X64.movImm32 Reg.RDX 0u)
    buf.Emit(movMemDisp8Reg32 Reg.RAX 4y Reg.RDX)  // gc-store: fresh
    buf.Emit(movMemDisp8Reg32 Reg.RAX 8y Reg.R8)  // gc-store: fresh
    buf.Emit(movMemDisp8Reg32 Reg.RAX 12y Reg.R9)  // gc-store: fresh
    buf.Emit(movMemDisp8Reg32 Reg.RAX 16y Reg.R10)  // gc-store: fresh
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

    // An accessor without a getter (defined with only a setter: the slot holds 0) or a
    // getter that is not a heap reference reads as undefined. Vue's reactivity proxies
    // read setter-only properties; fn_apply threw a TypeError for the 0.
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.testRegReg Reg.RBX Reg.RBX)
    let jzNoGetterPos = buf.Position
    buf.Emit(X64.jeRel32 0)                             // JE .getter_return (patch later)
    buf.Emit(X64.movRegReg Reg.R10 Reg.RBX)
    buf.Emit(andImm32 Reg.R10 7)
    buf.Emit(X64.testRegReg Reg.R10 Reg.R10)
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
    buf.PatchInt32(jzNoGetterPos + 2, getterReturnPos - (jzNoGetterPos + 6))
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
    // Count DISPATCHED callbacks, not popped nodes.  Every reject path above
    // jumps back to the loop head without running the callback; bumping the
    // counter before those checks made a silently-dropped microtask report as
    // successfully drained.
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RBP localDisp)
    buf.Emit(X64.addImm32 Reg.RAX 1)
    buf.Emit(movMemDisp8Reg Reg.RBP localDisp Reg.RAX)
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
        // MUST go through writeCodeBuffer: the body's `call fn_apply` is emitted by
        // EmitCallAddr as a `call rel32` with a placeholder displacement plus a
        // pending address patch.  jit.WriteCode does NOT apply address patches, so
        // writing this buffer with it left the displacement at 0 — `call $+0` —
        // which pushed a return address, fell through to the next instruction, and
        // let the following `mov rsp, rbp` quietly undo the damage.  Result: every
        // microtask was dequeued and counted as drained, but its callback never ran.
        let managedAddrNative, managedCode = writeCodeBuffer jit managedBuf
        let managedAddr = int64 managedAddrNative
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
        // Same reason as the managed entry above: this buffer also contains an
        // EmitCallAddr `call fn_apply` that needs its address patch applied.
        let builtinAddrNative, builtinCode = writeCodeBuffer jit builtinBuf
        let builtinAddr = int64 builtinAddrNative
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

/// `gc_heap_exhausted(reason)`: the collector and the allocation slow paths call
/// this when the JS heap is full (see Context.nurseryReserveBytes). It reports and
/// ends the process: at that point there is no room to build an exception, and
/// during a collection the heap is half evacuated. A managed callback, so it is
/// registered in every process (a snapshot's stub is patched to the new one).
let registerHeapExhaustedCallback (jit: JitCompiler) =
    do
        registerManagedPrimitiveBuiltin1 jit "gc_heap_exhausted"
            (DomUnaryDelegate(fun reason ->
                let heap = Js.Runtime.Heap.get()
                let why =
                    match reason with
                    | 1L -> "the live data does not fit in old space"
                    | 2L -> "an allocation does not fit in the nursery even after a collection"
                    | 4L -> "the nursery has less than its reserve free after a collection"
                    | 3L -> "an object built at the allocation pointer without a size check ran past the end of the nursery"
                    | 5L ->
                        sprintf "a collection was needed inside the no-collection scope '%s', where managed code holds JS references in locals (the nursery is too small for that scope)"
                            (Js.Runtime.Builtins.noCollectionScopeLabel ())
                    | 7L -> "heap verifier: the walk of old space reached a word that is no object header"
                    | 9L -> "heap verifier: a root points into the nursery evacuated by the previous collection"
                    | 11L -> "heap verifier: a shape block older than the last collection holds a property name in the nursery (a name written into a block that was not just made)"
                    | 10L -> "heap verifier: a stack-map root holds a reference-shaped value (tag 0) that is no object start: an integer or an address in a register stated a JS value"
                    | 8L -> "heap verifier: an object being promoted holds a reference into the nursery evacuated by the previous collection"
                    | 6L -> "heap verifier: an old object holds a reference into the evacuated nursery"
                    | 12L -> "heap verifier: an inline cache slot still holds a reference into the evacuated nursery"
                    | _ -> "unknown reason"
                eprintfn "FATAL: JS heap out of memory: %s (nursery %d KB, old space %d MB, %d collections, %d full; JS_HEAP_SIZE_MB sets the heap size)"
                    why (heap.SpaceSize / 1024) (heap.OldSpaceSize / (1024 * 1024)) (Js.Runtime.Builtins.gcMinorCount()) (Js.Runtime.Builtins.gcFullCount())
                // Which object did not fit: its first words tell a large object from a
                // header that was overwritten.
                let obj = Js.Runtime.Builtins.gcExhaustedObject ()
                if reason = 3L then
                    let at = Js.Runtime.Builtins.gcExhaustedObject ()
                    eprintfn "  allocation pointer 0x%X (heap offset 0x%X), nursery from 0x%X" at (at - int64 heap.HeapBase)
                        (Js.Runtime.Context.readCtx64 (int ContextOffsets.YoungFromBase) - int64 heap.HeapBase)
                if reason = 10L then
                    eprintfn "  the stack map's function was at 0x%X (the return address of the callee frame visited before it)" obj
                if reason = 9L || reason = 10L then
                    // The root frame that holds the slot: its frame pointer, the frame's return
                    // address and the words pushed below the root frame (the safepoint's call).
                    let slot, _ = Js.Runtime.Builtins.gcVerifyFailure ()
                    let rd (a: int64) = System.Runtime.InteropServices.Marshal.ReadInt64(nativeint a)
                    let mutable rf = Js.Runtime.Context.readCtx64 (int ContextOffsets.GcRootSpillBase)
                    let mutable depth = 0
                    while rf <> 0L && depth < 64 do
                        if rd (rf + 8L) = -1L then
                            let fp = rd (rf + 16L)
                            let baseOff = rd (rf + 24L)
                            let count = rd (rf + 32L)
                            let hi = fp + baseOff
                            if slot <= hi && slot > hi - count * 8L then
                                eprintfn "  root frame #%d at 0x%X: frame pointer 0x%X, base offset %d, %d slots, slot index %d (frame offset %d), frame return address 0x%X"
                                    depth rf fp baseOff count ((hi - slot) / 8L) (slot - fp) (rd (fp + 8L))
                                eprintfn "  words below the root frame: %s"
                                    (String.concat " " [ for i in 1L .. 8L -> sprintf "0x%X" (rd (rf - i * 8L)) ])
                        elif rd (rf + 8L) = BaselineFrame.Kind then
                            let fp = rd (rf + BaselineFrame.FramePointerOffset)
                            let first = rd (fp + int64 BaselineFrame.EvalBaseDisp)
                            let stop = rd (rf + BaselineFrame.EvalEndOffset)
                            let table = rd (fp + int64 BaselineFrame.LocalTableDisp)
                            let count = rd (fp + int64 BaselineFrame.LocalCountDisp)
                            let mutable i = 0L
                            while i < count && fp + int64 (Marshal.ReadInt32(nativeint (table + i * 4L))) <> slot do
                                i <- i + 1L
                            if (slot >= first && slot < stop) || slot = fp + int64 BaselineFrame.EnvDisp || i < count then
                                eprintfn "  B4 root frame #%d at 0x%X: frame offset %d, eval range [0x%X,0x%X), return address 0x%X" depth rf (slot - fp) first stop (rd (fp + 8L))
                        else
                            eprintfn "  root frame #%d at 0x%X: kind %d" depth rf (rd (rf + 8L))
                        rf <- rd rf
                        depth <- depth + 1
                if reason = 10L then
                    let _, value = Js.Runtime.Builtins.gcVerifyFailure ()
                    let at = value + int64 heap.HeapBase
                    eprintfn "  the value's first words: %08X %08X %08X %08X"
                        (System.Runtime.InteropServices.Marshal.ReadInt32(nativeint at))
                        (System.Runtime.InteropServices.Marshal.ReadInt32(nativeint (at + 4L)))
                        (System.Runtime.InteropServices.Marshal.ReadInt32(nativeint (at + 8L)))
                        (System.Runtime.InteropServices.Marshal.ReadInt32(nativeint (at + 12L)))
                if reason = 9L || reason = 10L then
                    let slot, value = Js.Runtime.Builtins.gcVerifyFailure ()
                    eprintfn "  root at 0x%X holds 0x%X (root frame chain head 0x%X)" slot value
                        (Js.Runtime.Context.readCtx64 (int ContextOffsets.GcRootSpillBase))
                if reason = 11L then
                    let slot, value = Js.Runtime.Builtins.gcVerifyFailure ()
                    eprintfn "  shape block 0x%X, name slot 0x%X holds 0x%X" obj slot value
                    let tableBase = Js.Runtime.Context.readCtx64 (int ContextOffsets.ShapeTableBase)
                    eprintfn "  block index %d, ShapeCount %d, scan mark %d (a block just below the mark: taken, then a collection, then the name written)" ((obj - tableBase) / int64 ShapeDescriptorSize) (Js.Runtime.Context.readCtx64 (int ContextOffsets.ShapeCount)) (Js.Runtime.Builtins.gcShapeScanMark ())
                if reason = 6L || reason = 8L then
                    let slot, value = Js.Runtime.Builtins.gcVerifyFailure ()
                    let hdr (a: int64) (i: int) = System.Runtime.InteropServices.Marshal.ReadInt32(nativeint a + nativeint (i * 4))
                    eprintfn "  object 0x%X header %08X %08X, slot +%d holds 0x%X"
                        (obj - int64 heap.HeapBase) (hdr obj 0) (hdr obj 1) (slot - obj) value
                    if value > 0L && (value &&& 7L) = 0L then
                        let at = value + int64 heap.HeapBase
                        eprintfn "  target 0x%X words: %08X %08X %08X %08X"
                            value (hdr at 0) (hdr at 1) (hdr at 2) (hdr at 3)
                if reason = 7L then
                    let prev, size = Js.Runtime.Builtins.gcVerifyFailure ()
                    let w (a: int64) (i: int) = System.Runtime.InteropServices.Marshal.ReadInt32(nativeint a + nativeint (i * 4))
                    let off = obj - int64 (heap.OldGenBase())
                    let bitsAddr = Js.Runtime.Context.readCtx64 (int Js.IR.RuntimeContextLayout.GcObjectBitsBase) + (off >>> 6)
                    let bit = (System.Runtime.InteropServices.Marshal.ReadByte(nativeint bitsAddr) >>> int ((off >>> 3) &&& 7L)) &&& 1uy
                    eprintfn "  verify failed at 0x%X (bitSet=%d)" (obj - int64 heap.HeapBase) bit
                    if prev <> 0L then
                        eprintfn "  previous object 0x%X, size %d: words %08X %08X %08X %08X %08X %08X %08X %08X"
                            (prev - int64 heap.HeapBase) size (w prev 0) (w prev 1) (w prev 2) (w prev 3) (w prev 4) (w prev 5) (w prev 6) (w prev 7)
                        if size > 32L then
                            let tailIdx = int (size / 4L) - 4
                            eprintfn "  previous tail: %08X %08X %08X %08X" (w prev tailIdx) (w prev (tailIdx + 1)) (w prev (tailIdx + 2)) (w prev (tailIdx + 3))
                    let w0 = int64 (uint32 (w obj 0))
                    if w0 > 0L && (w0 &&& 7L) = 0L && w0 + int64 heap.HeapBase < int64 (heap.OldGenEnd()) then
                        let t = w0 + int64 heap.HeapBase
                        eprintfn "  w0 target 0x%X words: %08X %08X %08X %08X" w0 (w t 0) (w t 1) (w t 2) (w t 3)
                if (reason = 1L || reason = 6L || reason = 7L || reason = 8L) && obj <> 0L then
                    let word (i: int) = System.Runtime.InteropServices.Marshal.ReadInt32(nativeint obj + nativeint (i * 4))
                    eprintfn "  object at heap offset 0x%X: words %08X %08X %08X %08X"
                        (obj - int64 heap.HeapBase) (word 0) (word 1) (word 2) (word 3)
                if reason = 12L && obj <> 0L then
                    let icBase = Js.Runtime.Context.readCtx64 (int ContextOffsets.ICDataBase)
                    let icCount = Js.Runtime.Context.readCtx64 (int ContextOffsets.ICSlotCount)
                    let slotIdx = (obj - icBase) / int64 ICDataSlotSize
                    let entryCount = Marshal.ReadInt32(nativeint obj)
                    let state = Marshal.ReadInt32(nativeint (obj + 4L))
                    eprintfn "  icAddr=0x%X slot=%d/%d entryCount=%d state=%d" obj slotIdx icCount entryCount state
                    for ei, off in [ (0, 8L); (1, 24L); (2, 40L); (3, 56L) ] do
                        let shapeId = Marshal.ReadInt64(nativeint (obj + off))
                        let byteOff = Marshal.ReadInt32(nativeint (obj + off + 8L))
                        let protoVal = Marshal.ReadInt32(nativeint (obj + off + 12L))
                        eprintfn "    entry%d: shapeId=0x%X byteOffset=0x%X protoValidity=0x%X" ei shapeId byteOff protoVal
                System.Console.Error.Flush()
                System.Console.Out.Flush()
                System.Environment.Exit 134
                0L))
    // Not a safepoint for its callers (it never returns): the collector, which calls
    // it, must stay free of root frames and address rematerialisation.
    let stubAddr = Js.Runtime.BuiltinRegistry.getAddress "gc_heap_exhausted"
    Js.Runtime.BuiltinRegistry.registerManagedCallbackByAddressWithMode
        (Some Js.QuoteLang.Compile.LowLevelNoGc) "gc_heap_exhausted" stubAddr 1
    Js.IR.LowCodeGen.setHeapExhaustedHandler stubAddr

let private compileNativeGcTrampoline (jit: JitCompiler) : int64 =
    let ctxAddr = int64 contextPtr
    // gc_protect_range(addr, len, prot): the mprotect system call, for the trap mode
    // of JS_GC_POISON (the collector makes the evacuated semispace inaccessible).
    // Arguments are on the stack like any builtin's; every register it touches is
    // restored (the system call itself clobbers RCX and R11), RAX is the result.
    let protectBuf = CodeBuffer()
    for r in [ Reg.RDI; Reg.RSI; Reg.RDX; Reg.RCX; Reg.R11 ] do protectBuf.Emit(X64.push r)
    protectBuf.Emit(movRegMemDisp8 Reg.RDI Reg.RSP 48y)
    protectBuf.Emit(movRegMemDisp8 Reg.RSI Reg.RSP 56y)
    protectBuf.Emit(movRegMemDisp8 Reg.RDX Reg.RSP 64y)
    protectBuf.Emit(X64.movImm64 Reg.RAX 10UL)
    protectBuf.Emit([| 0x0Fuy; 0x05uy |])
    for r in [ Reg.R11; Reg.RCX; Reg.RDX; Reg.RSI; Reg.RDI ] do protectBuf.Emit(X64.pop r)
    protectBuf.Emit(X64.ret ())
    let protectAddr = int64 (jit.WriteCode(protectBuf.ToArray()))
    Js.Runtime.BuiltinRegistry.registerByAddressWithMode (Some Js.QuoteLang.Compile.LowLevelNoGc) "gc_protect_range" protectAddr 3
    // gc_clock(clockId): clock_gettime as a raw system call, nanoseconds in RAX, for
    // JS_GC_PAUSE_LOG. Same conventions as gc_protect_range.
    let clockBuf = CodeBuffer()
    for r in [ Reg.RDI; Reg.RSI; Reg.RDX; Reg.RCX; Reg.R11 ] do clockBuf.Emit(X64.push r)
    clockBuf.Emit(movRegMemDisp8 Reg.RDI Reg.RSP 48y)
    clockBuf.Emit([| 0x48uy; 0x83uy; 0xECuy; 0x10uy |]) // sub rsp, 16
    clockBuf.Emit(X64.movRegReg Reg.RSI Reg.RSP)
    clockBuf.Emit(X64.movImm64 Reg.RAX 228UL)
    clockBuf.Emit([| 0x0Fuy; 0x05uy |])
    clockBuf.Emit([| 0x48uy; 0x8Buy; 0x04uy; 0x24uy |]) // mov rax, [rsp]
    clockBuf.Emit([| 0x48uy; 0x69uy; 0xC0uy; 0x00uy; 0xCAuy; 0x9Auy; 0x3Buy |]) // imul rax, rax, 1000000000
    clockBuf.Emit([| 0x48uy; 0x03uy; 0x44uy; 0x24uy; 0x08uy |]) // add rax, [rsp+8]
    clockBuf.Emit([| 0x48uy; 0x83uy; 0xC4uy; 0x10uy |]) // add rsp, 16
    for r in [ Reg.R11; Reg.RCX; Reg.RDX; Reg.RSI; Reg.RDI ] do clockBuf.Emit(X64.pop r)
    clockBuf.Emit(X64.ret ())
    let clockAddr = int64 (jit.WriteCode(clockBuf.ToArray()))
    Js.Runtime.BuiltinRegistry.registerByAddressWithMode (Some Js.QuoteLang.Compile.LowLevelNoGc) "gc_clock" clockAddr 1
    // gc_release_range(addr, len): madvise(MADV_DONTNEED), same conventions.
    let releaseBuf = CodeBuffer()
    for r in [ Reg.RDI; Reg.RSI; Reg.RDX; Reg.RCX; Reg.R11 ] do releaseBuf.Emit(X64.push r)
    releaseBuf.Emit(movRegMemDisp8 Reg.RDI Reg.RSP 48y)
    releaseBuf.Emit(movRegMemDisp8 Reg.RSI Reg.RSP 56y)
    releaseBuf.Emit(X64.movImm64 Reg.RDX 4UL)
    releaseBuf.Emit(X64.movImm64 Reg.RAX 28UL)
    releaseBuf.Emit([| 0x0Fuy; 0x05uy |])
    for r in [ Reg.R11; Reg.RCX; Reg.RDX; Reg.RSI; Reg.RDI ] do releaseBuf.Emit(X64.pop r)
    releaseBuf.Emit(X64.ret ())
    let releaseAddr = int64 (jit.WriteCode(releaseBuf.ToArray()))
    Js.Runtime.BuiltinRegistry.registerByAddressWithMode (Some Js.QuoteLang.Compile.LowLevelNoGc) "gc_release_range" releaseAddr 2
    // The collector's two slot helpers, hand-assembled (the code generator spills every intermediate
    // to the frame, and the collector's slot loops are what a promotion spends its time in). Same
    // conventions as gc_protect_range: arguments on the stack, every register touched restored, the
    // result in RAX. Both read 32-bit slots; a reference is a non-zero value with the low three bits
    // clear, `heapBase` added, inside [c0Lo, c0Hi) or [c1Lo, c1Hi) (condemned space).
    //   gc_next_ref(p, end, heapBase, c0Lo, c0Hi, c1Lo, c1Hi, mask, base): the address of the first
    //     slot in [p, end) that holds such a reference, or `end`. Slot i = (address - base) / 4 is looked
    //     at only if bit i of `mask` is set (-1: all), the F# aggregates' root mask.
    //   gc_prefetch_range(p, end, heapBase, c0Lo, c0Hi, c1Lo, c1Hi): prefetcht0 of the object each such
    //     slot refers to, for every slot in [p, end); returns 0.
    let assembleRoutine (pushes: byte[] list) (argRegs: int list) (body: (string * byte[] * string) list) (pops: byte[] list) =
        // Argument k is at [rsp + 8 * pushes + 8 + 8k]; mov r64, [rsp + disp32] with the register number r.
        let loadArg (reg: int) (k: int) =
            let disp = 8 * pushes.Length + 8 + 8 * k
            [| yield 0x48uy ||| (if reg >= 8 then 0x04uy else 0uy)
               yield 0x8Buy
               yield 0x80uy ||| (byte (reg &&& 7) <<< 3) ||| 0x04uy
               yield 0x24uy
               yield byte disp; yield byte (disp >>> 8); yield 0uy; yield 0uy |]
        let items =
            List.concat [
                [ for r in pushes -> ("b", r, "") ]
                [ for (k, reg) in List.indexed argRegs -> ("b", loadArg reg k, "") ]
                body
                [ for r in pops -> ("b", r, "") ]
                [ ("b", [| 0xC3uy |], "") ] ]
        let labelAt = System.Collections.Generic.Dictionary<string, int>()
        let mutable pos = 0
        for (kind, bytes, label) in items do
            match kind with
            | "b" -> pos <- pos + bytes.Length
            | "j" -> pos <- pos + 2
            | _ -> labelAt.[label] <- pos
        let buf = CodeBuffer()
        pos <- 0
        for (kind, bytes, label) in items do
            match kind with
            | "b" -> buf.Emit(bytes); pos <- pos + bytes.Length
            | "j" ->
                let rel = labelAt.[label] - (pos + 2)
                if rel < -128 || rel > 127 then failwithf "gc slot helper: jump to %s out of short range" label
                buf.Emit([| bytes.[0]; byte (sbyte rel) |]); pos <- pos + 2
            | _ -> ()
        int64 (jit.WriteCode(buf.ToArray()))
    // register numbers: rax 0, rcx 1, rdx 2, rbx 3, rsp 4, rbp 5, rsi 6, rdi 7, r8..r15 8..15
    let pushRsi, pushRdi, pushRdx, pushRcx = [| 0x56uy |], [| 0x57uy |], [| 0x52uy |], [| 0x51uy |]
    let pushR n = [| 0x41uy; byte (0x50 + n) |]
    let popR n = [| 0x41uy; byte (0x58 + n) |]
    // The reference test, from "rax = the slot's 32-bit value" to "hit" (rax = the referent's address),
    // falling to "loop" otherwise. rdx = heapBase, r8..r11 = the two spaces.
    let refTest =
        [ ("b", [| 0x85uy; 0xC0uy |], "")                         // test eax, eax
          ("j", [| 0x74uy |], "loop")                             // jz loop
          ("b", [| 0xA8uy; 0x07uy |], "")                         // test al, 7
          ("j", [| 0x75uy |], "loop")                             // jnz loop
          ("b", [| 0x48uy; 0x01uy; 0xD0uy |], "")                 // add rax, rdx
          ("b", [| 0x4Cuy; 0x39uy; 0xC0uy |], "")                 // cmp rax, r8
          ("j", [| 0x7Cuy |], "try1")                             // jl try1
          ("b", [| 0x4Cuy; 0x39uy; 0xC8uy |], "")                 // cmp rax, r9
          ("j", [| 0x7Cuy |], "hit")                              // jl hit
          ("l", [||], "try1")
          ("b", [| 0x4Cuy; 0x39uy; 0xD0uy |], "")                 // cmp rax, r10
          ("j", [| 0x7Cuy |], "loop")                             // jl loop
          ("b", [| 0x4Cuy; 0x39uy; 0xD8uy |], "")                 // cmp rax, r11
          ("j", [| 0x7Duy |], "loop")                             // jge loop
          ("l", [||], "hit") ]
    // gc_next_ref: rsi = p, rdi = end, rdx = heapBase, r8/r9 = c0, r10/r11 = c1, r12 = mask, r13 = base, rcx = index
    let nextRefAddr =
        assembleRoutine
            [ pushRsi; pushRdi; pushRdx; pushRcx; pushR 0; pushR 1; pushR 2; pushR 3; pushR 4; pushR 5 ]
            [ 6; 7; 2; 8; 9; 10; 11; 12; 13 ]
            (List.concat [
                [ ("l", [||], "loop")
                  ("b", [| 0x48uy; 0x39uy; 0xFEuy |], "")             // cmp rsi, rdi
                  ("j", [| 0x73uy |], "none")                         // jae none
                  ("b", [| 0x8Buy; 0x06uy |], "")                     // mov eax, [rsi]
                  ("b", [| 0x48uy; 0x83uy; 0xC6uy; 0x04uy |], "")     // add rsi, 4
                  ("b", [| 0x48uy; 0x8Duy; 0x4Euy; 0xFCuy |], "")     // lea rcx, [rsi-4]
                  ("b", [| 0x4Cuy; 0x29uy; 0xE9uy |], "")             // sub rcx, r13
                  ("b", [| 0x48uy; 0xC1uy; 0xE9uy; 0x02uy |], "")     // shr rcx, 2
                  ("b", [| 0x49uy; 0x0Fuy; 0xA3uy; 0xCCuy |], "")     // bt r12, rcx
                  ("j", [| 0x73uy |], "loop") ]                       // jnc loop
                refTest
                [ ("b", [| 0x48uy; 0x8Duy; 0x46uy; 0xFCuy |], "")     // lea rax, [rsi-4]
                  ("j", [| 0xEBuy |], "out")                          // jmp out
                  ("l", [||], "none")
                  ("b", [| 0x48uy; 0x89uy; 0xF8uy |], "")             // mov rax, rdi
                  ("l", [||], "out") ] ])
            [ popR 5; popR 4; popR 3; popR 2; popR 1; popR 0; [| 0x59uy |]; [| 0x5Auy |]; [| 0x5Fuy |]; [| 0x5Euy |] ]
    Js.Runtime.BuiltinRegistry.registerByAddressWithMode (Some Js.QuoteLang.Compile.LowLevelNoGc) "gc_next_ref" nextRefAddr 9
    // gc_prefetch_range: same registers, no mask
    let prefetchRangeAddr =
        assembleRoutine
            [ pushRsi; pushRdi; pushRdx; pushR 0; pushR 1; pushR 2; pushR 3 ]
            [ 6; 7; 2; 8; 9; 10; 11 ]
            (List.concat [
                [ ("l", [||], "loop")
                  ("b", [| 0x48uy; 0x39uy; 0xFEuy |], "")             // cmp rsi, rdi
                  ("j", [| 0x73uy |], "out")                          // jae out
                  ("b", [| 0x8Buy; 0x06uy |], "")                     // mov eax, [rsi]
                  ("b", [| 0x48uy; 0x83uy; 0xC6uy; 0x04uy |], "") ]   // add rsi, 4
                refTest
                [ ("b", [| 0x0Fuy; 0x18uy; 0x08uy |], "")             // prefetcht0 [rax]
                  ("j", [| 0xEBuy |], "loop")                         // jmp loop
                  ("l", [||], "out")
                  ("b", [| 0x31uy; 0xC0uy |], "") ] ])                // xor eax, eax
            [ popR 3; popR 2; popR 1; popR 0; [| 0x5Auy |]; [| 0x5Fuy |]; [| 0x5Euy |] ]
    Js.Runtime.BuiltinRegistry.registerByAddressWithMode (Some Js.QuoteLang.Compile.LowLevelNoGc) "gc_prefetch_range" prefetchRangeAddr 7
    // gc_next_ref_strided(p, end, heapBase, c0Lo, c0Hi, c1Lo, c1Hi, stride): the address of the first
    // slot p + k * stride below `end` that holds a reference into condemned space, or `end`. The
    // shape table's name slots (one per 24-byte descriptor, every descriptor of a block below
    // ShapeCount a root): one call per block instead of one collector call per descriptor.
    // rsi = p, rdi = end, rdx = heapBase, r8/r9 = c0, r10/r11 = c1, r12 = stride
    let nextRefStridedAddr =
        assembleRoutine
            [ pushRsi; pushRdi; pushRdx; pushR 0; pushR 1; pushR 2; pushR 3; pushR 4 ]
            [ 6; 7; 2; 8; 9; 10; 11; 12 ]
            (List.concat [
                [ ("l", [||], "loop")
                  ("b", [| 0x48uy; 0x39uy; 0xFEuy |], "")             // cmp rsi, rdi
                  ("j", [| 0x73uy |], "none")                         // jae none
                  ("b", [| 0x8Buy; 0x06uy |], "")                     // mov eax, [rsi]
                  ("b", [| 0x4Cuy; 0x01uy; 0xE6uy |], "") ]           // add rsi, r12
                refTest
                [ ("b", [| 0x48uy; 0x89uy; 0xF0uy |], "")             // mov rax, rsi
                  ("b", [| 0x4Cuy; 0x29uy; 0xE0uy |], "")             // sub rax, r12
                  ("j", [| 0xEBuy |], "out")                          // jmp out
                  ("l", [||], "none")
                  ("b", [| 0x48uy; 0x89uy; 0xF8uy |], "")             // mov rax, rdi
                  ("l", [||], "out") ] ])
            [ popR 4; popR 3; popR 2; popR 1; popR 0; [| 0x5Auy |]; [| 0x5Fuy |]; [| 0x5Euy |] ]
    Js.Runtime.BuiltinRegistry.registerByAddressWithMode (Some Js.QuoteLang.Compile.LowLevelNoGc) "gc_next_ref_strided" nextRefStridedAddr 8
    // gc_copy(dst, src, bytes): bytes / 8 words, the ranges not overlapping (a collection's object copy).
    let copyAddr =
        assembleRoutine
            [ pushRsi; pushRdi; pushRcx; pushR 3 ]
            [ 7; 6; 1 ]
            [ ("b", [| 0x48uy; 0xC1uy; 0xE9uy; 0x03uy |], "")        // shr rcx, 3
              ("j", [| 0x74uy |], "out")                              // jz out
              ("l", [||], "loop")
              ("b", [| 0x4Cuy; 0x8Buy; 0x1Euy |], "")                 // mov r11, [rsi]
              ("b", [| 0x4Cuy; 0x89uy; 0x1Fuy |], "")                 // mov [rdi], r11
              ("b", [| 0x48uy; 0x83uy; 0xC6uy; 0x08uy |], "")         // add rsi, 8
              ("b", [| 0x48uy; 0x83uy; 0xC7uy; 0x08uy |], "")         // add rdi, 8
              ("b", [| 0x48uy; 0xFFuy; 0xC9uy |], "")                 // dec rcx
              ("j", [| 0x75uy |], "loop")                             // jnz loop
              ("l", [||], "out")
              ("b", [| 0x31uy; 0xC0uy |], "") ]                       // xor eax, eax
            [ popR 3; [| 0x59uy |]; [| 0x5Fuy |]; [| 0x5Euy |] ]
    Js.Runtime.BuiltinRegistry.registerByAddressWithMode (Some Js.QuoteLang.Compile.LowLevelNoGc) "gc_copy" copyAddr 3
    registerHeapExhaustedCallback jit
    Js.Runtime.Builtins.registerGcCollectMarkers ()
    // The collector and its local functions: what it writes is the copy of the heap.
    for name in [ "gc_collect_minor"; "gcForwardVal"; "gcScanObject"; "gcVisitSlot"; "gcRewriteRoot32"; "gcRewriteRoot64"
                  "gcVerifyNativeRoot"
                  "gcScanCard"; "gcOldGenBaseOf"; "gcHoldsYoung"; "gcObjectSizeAt"
                  "gcIsValidForwardableHeader"; "gcPauseStamp" ] do
        Js.IR.LowCodeGen.declareNoStoreBarrier name
    Js.IR.LowCodeGen.declareNoStoreBarrier "gc_old_alloc"
    compileBatchBuiltins jit
        [ (Js.Runtime.Builtins.createGcCollectBuiltin ctxAddr, 2)
          (Js.Runtime.Builtins.createGcOldAllocBuiltin ctxAddr, 1) ]
    Js.IR.LowCodeGen.setOldAllocHandler (Js.Runtime.BuiltinRegistry.getAddress "gc_old_alloc")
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
    let trampolineAddr = compileNativeGcTrampoline jit
    Js.IR.LowCodeGen.setGcTrampoline trampolineAddr
    // force_minor_gc(): an ordinary 0-parameter builtin (published as the global function
    // `__forceMinorGC` by the runtime bootstrap) that runs a minor collection and returns
    // undefined. It is registered in the default mode, not no-GC, so every call site roots
    // its frame (the baseline call word publishes the eval stack, env and locals;
    // optimizing code treats the call as a safepoint). Arguments are on the stack like any
    // builtin's; the allocation pointer is published before the collection and reloaded after.
    let allocPtrDisp = int ContextOffsets.AllocPtr - ContextSize
    let spillDisp = int ContextOffsets.GcRootSpillBase - ContextSize
    let buf = CodeBuffer()
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    buf.Emit(X64.movRegReg Reg.RDI Reg.RBP)
    buf.Emit(movRegMemDisp32 Reg.RSI Reg.R14 spillDisp)
    buf.Emit(andImm32 Reg.RSP -16)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 trampolineAddr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.ret ())
    let forceAddr = int64 (jit.WriteCode(buf.ToArray()))
    Js.Runtime.BuiltinRegistry.registerByAddress "force_minor_gc" forceAddr 0

let forceMinorGcForTesting () =
    let gcAddr = Js.IR.LowCodeGen.getGcTrampoline()
    if gcAddr <> 0L then
        Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
        writeCtx64 (int ContextOffsets.GcRootSpillBase) 0L
        writeCtx64 (int ContextOffsets.GcRootSpillCount) 0L
        let del = Marshal.GetDelegateForFunctionPointer<GcTrampolineFunc>(nativeint gcAddr)
        let result = del.Invoke(0L, 0L)
        Js.Runtime.Heap.get().SyncWithNativeYoungState(
            readCtx(int ContextOffsets.YoungFromBase),
            readCtx(int ContextOffsets.AllocPtr))
        result
    else 0L

/// Everything live moves to the other old space, and the nursery is empty afterwards.
/// Called with no JIT frame on the stack.
let forceFullCollection () =
    Js.Runtime.Builtins.requestFullCollection ()
    forceMinorGcForTesting ()

let private compileObjGetByNameFastWrapper (jit: JitCompiler) (slowObjGetByNameAddr: int64) : int64 =
    let propertyLookupFoundDisp = int (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound")) - ContextSize
    let buf = CodeBuffer()
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Runtime.Builtins.builtinPerfEnabledAddr))
    buf.Emit(movRegMem Reg.RAX Reg.RAX)
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jnePerfPos = buf.Position
    buf.Emit(X64.jneRel32 0)

    buf.Emit(movRegMemDisp8 Reg.RDI Reg.RSP 8y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.RSP 16y)
    let (foundPatches, notFoundPatches, slowPatches) =
        emitPlainObjOwnShapePropLookup buf false

    let slowPos = buf.Position
    patchRel32At buf (jnePerfPos + 2) slowPos
    for p in notFoundPatches do
        patchRel32At buf p slowPos
    for p in slowPatches do
        patchRel32At buf p slowPos
    buf.EmitJmpAddr slowObjGetByNameAddr

    let foundPos = buf.Position
    for p in foundPatches do
        patchRel32At buf p foundPos
    emitLoadMatchedPlainSlotFromDescriptor buf
    buf.Emit(X64.movRegReg Reg.R10 Reg.RAX)
    buf.Emit(andImm32 Reg.R10 0x80)
    let jzNotAccPos = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.movRegReg Reg.R10 Reg.RAX)
    buf.Emit(andImm32 Reg.R10 0x18)
    buf.Emit(X64.jneRel32 (slowPos - (buf.Position + 6)))
    patchRel32At buf (jzNotAccPos + 2) buf.Position
    buf.Emit(X64.cmpImm32 Reg.R9 7)
    buf.Emit(X64.jeRel32 (slowPos - (buf.Position + 6)))
    buf.Emit(X64.movImm64 Reg.RAX 1UL)
    buf.Emit(movMemDisp32Reg Reg.R14 propertyLookupFoundDisp Reg.RAX)
    buf.Emit(X64.movRegReg Reg.RAX Reg.R9)
    buf.Emit(X64.ret ())

    let addr, _code = writeCodeBuffer jit buf
    int64 addr

/// Initialize IC slow paths - must be called after heap is initialized and before any IC usage
let initializeIC (jit: JitCompiler) =
    let ctxAddr = int64 contextPtr
    printfn "Initializing IC slow path with context at 0x%X" ctxAddr
    registerObjGetByNameMarkers()
    compileSingleBuiltin jit (createShapeTransitionLookupBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createShapeTransitionRecordBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createHiddenSlotGetBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createHiddenSlotGetIcBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createHiddenSlotSetBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createTypedArrayKeyStateBuiltin()) 2 |> ignore
    compileSingleBuiltin jit (createArrGetProtoBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createSharedRecordAllocBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createSharedRecordLayoutRememberBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createPromiseGetStateAnyBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createPromiseGetValueAnyBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createObjGetAccessorSetterBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjSetAccessorSetterBuiltin ctxAddr) 3 |> ignore
    // objDictInsert backs the per-object dynamic map (objDynMapSet); it must be
    // compiled before objGetShapeChain (read) and the objSetNamedObjectProp* write
    // chain / objDynMap* builtins, which reference it.
    compileSingleBuiltin jit (createObjDictInsertBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjDynMapGetBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjDynMapReadBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjDynMapSetBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjDynMapGetFlagsBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjDynMapSetFlagsBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjDynMapLiveCountBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createObjDynMapEntryAtBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createInternalPropGetBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createInternalPropSetBuiltin ctxAddr) 3 |> ignore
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
    // Legacy DOM builtins remain registered until the weak-table collector pass is removed.
    compileSingleBuiltin jit (createDomRingCreateBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createDomRingPush2Builtin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createDomRingPush3Builtin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createDomRingPush4Builtin ctxAddr) 4 |> ignore
    compileSingleBuiltin jit (createDomRingReadBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createDomWeakGetBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createDomWeakSetBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropEnsureCapacityBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropCachedChildBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropCommitBuiltin ctxAddr) 5 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropFillNewShapeBuiltin ctxAddr) 5 |> ignore
    compileSingleBuiltin jit (createObjSetNamedObjectPropRecordTransitionBuiltin ctxAddr) 5 |> ignore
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
    let objSetPropFlagsAddr = compileSingleBuiltin jit (createObjSetPropFlagsBuiltin ctxAddr) 3
    compileSingleBuiltin jit (createObjDefineOwnPropertyByNameFlagsBuiltin ctxAddr) 5 |> ignore
    compileSingleBuiltin jit (createObjDeleteOwnByNameFastBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjGetFunctionFallbackByHashBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjGetFunctionCompanionByHashBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjGetFunctionByNameBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjGetByHashBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createNameSymbolTryFindByStringBuiltin ctxAddr) 1 |> ignore
    let slowObjGetByNameAddr = compileSingleBuiltin jit (createObjGetByNameBuiltin ctxAddr) 2
    Js.Runtime.BuiltinRegistry.registerByAddress "obj_get_by_name_slow" slowObjGetByNameAddr 2
    let objGetByNameAddr = compileObjGetByNameFastWrapper jit slowObjGetByNameAddr
    Js.Runtime.BuiltinRegistry.registerByAddress "obj_get_by_name" objGetByNameAddr 2
    compileSingleBuiltin jit (createComputedStringDynMapGetICBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjDefineOwnDataByNameBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsThrowBufferTypeErrorBuiltin()) 0 |> ignore
    let throwSabTypeErrorAddr = compileSingleBuiltin jit (createJsThrowSabTypeErrorBuiltin()) 1
    let throwAtomicsTypeErrorAddr = compileSingleBuiltin jit (createJsThrowAtomicsTypeErrorBuiltin()) 1
    let throwAtomicsCannotBlockErrorAddr = compileSingleBuiltin jit (createJsThrowAtomicsCannotBlockErrorBuiltin()) 1
    compileSingleBuiltin jit (createJsThrowBigIntToNumberBuiltin()) 0 |> ignore
    compileSingleBuiltin jit (createJsThrowBigIntTypeErrorBuiltin()) 0 |> ignore
    compileSingleBuiltin jit (createJsThrowIntegrityErrorBuiltin()) 1 |> ignore
    for getter in createJsBufferDescriptorBuiltins () do
        compileSingleBuiltin jit getter 1 |> ignore
    compileSingleBuiltin jit (createObjGetByValBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createJsArrayBufferMaterializeHostDataBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createJsInBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createJsInstanceOfBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createLookupPropertyDirectBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createHasOwnPropertyLookupBuiltin ctxAddr) 2 |> ignore
    compileICSlowPath jit ctxAddr |> ignore
    compileSingleBuiltin jit (createICPopulateOwnDataBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createICTryGetOwnDynMapBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createICTrySetOwnDynMapBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createICPopulateOwnDynMapKeyBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createICTrySetOwnDynMapKeyBuiltin ctxAddr) 4 |> ignore
    compileSingleBuiltin jit (createObjSetByValBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createReflectSetPrototypeOfBuiltin()) 2 |> ignore
    compileSingleBuiltin jit (createReflectIsExtensibleBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createReflectPreventExtensionsBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createGlobalSetByValBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjAllocDefaultBuiltin()) 1 |> ignore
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
    compileSingleBuiltin jit (createJsTypedArrayConstructorBootstrapBuiltin ctxAddr "BigInt64Array" "js_bigint64_array_constructor" 8L) 3 |> ignore
    compileSingleBuiltin jit (createJsTypedArrayConstructorBootstrapBuiltin ctxAddr "BigUint64Array" "js_biguint64_array_constructor" 8L) 3 |> ignore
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
    compileSingleBuiltin jit (createJsDataViewGetBigInt64Builtin()) 3 |> ignore
    compileSingleBuiltin jit (createJsDataViewGetBigUint64Builtin()) 3 |> ignore
    compileSingleBuiltin jit (createJsDataViewSetBigInt64Builtin()) 4 |> ignore
    compileSingleBuiltin jit (createJsDataViewSetBigUint64Builtin()) 4 |> ignore
    compileSingleBuiltin jit (createJsTypedArraySubarrayBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsTypedArraySliceBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsTypedArraySetBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsFunctionConstructorBootstrapBuiltin()) 2 |> ignore
    compileSingleBuiltin jit (createEventPreventDefaultBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createJsValueKindBuiltin()) 1 |> ignore
    let jsNotAddr = Js.Runtime.BuiltinRegistry.getAddress "js_not"
    compileSingleBuiltin jit (createJsBooleanConstructorBuiltin jsNotAddr) 1 |> ignore
    compileSingleBuiltin jit (createJsStringLengthValueBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createJsStringCharCodeAtBuiltin()) 2 |> ignore
    compileSingleBuiltin jit (createJsArrayLengthValueBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createJsBytesBlockLengthBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createJsArrayGetIndexBuiltin()) 2 |> ignore
    compileSingleBuiltin jit (createJsTypeofBuiltin()) 1 |> ignore
    let objSetPropAddr = compileObjSetProp jit ctxAddr
    // Compile Object enumeration/assign builtins as one shared batch
    let enumerationBuiltins = createJsObjectEnumerationBuiltins ctxAddr objGetByNameAddr objSetPropAddr
    compileBatchBuiltins jit [
        for b in enumerationBuiltins do
            yield (b, List.length b.Parameters)
    ]
    // obj_keys / obj_keys_enum / obj_symbol_keys / obj_keys_enum_proto: one group over a
    // shared core (the single place that decides own-key order).
    compileBatchBuiltins jit [
        for b in createObjOwnKeysBuiltins ctxAddr do
            yield (b, List.length b.Parameters)
    ]
    let objGetPropFlagsAddr = compileSingleBuiltin jit (createObjGetPropFlagsBuiltin ctxAddr) 2
    // The raw [[GetPrototypeOf]]: the Proxy-following one replaces it below.
    compileSingleBuiltin jit (createObjSetInheritedBuiltin ctxAddr (Js.Runtime.BuiltinRegistry.getAddress "js_object_get_prototype_static")) 3 |> ignore
    compileSingleBuiltin jit (createFnMetaLiveBuiltin (Js.Runtime.BuiltinRegistry.getAddress "fn_meta")) 3 |> ignore
    compileSingleBuiltin jit (createObjSetStrictReasonBuiltin ctxAddr (Js.Runtime.BuiltinRegistry.getAddress "js_object_get_prototype_static")) 2 |> ignore
    compileSingleBuiltin jit (createReflectDeletePropertyBuiltin()) 2 |> ignore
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
    compileSingleBuiltin jit (createJsonStringifyFastBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createJsObjectGetOwnPropertySymbolsBuiltin ()) 1 |> ignore
    compileSingleBuiltin jit (createObjPreventExtensionsBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createObjIsExtensibleBuiltin ctxAddr) 1 |> ignore
    let fnApplyAddr = compileFnApply jit
    compileSingleBuiltin jit (createJsToBigIntBuiltin()) 1 |> ignore
    compileFnApplyProtected jit fnApplyAddr |> ignore
    Js.IR.LowCodeGen.setFnApply fnApplyAddr
    let methodArrPushAddr = Js.Runtime.BuiltinRegistry.getAddress "method_arr_push"
    let arrayFromBuiltins = createJsArrayFromBuiltins fnApplyAddr methodArrPushAddr
    compileBatchBuiltins jit [
        for b in arrayFromBuiltins do
            yield (b, List.length b.Parameters)
    ]
    let invokeAccessorGetterAddr = compileInvokeAccessorGetter jit
    let invokeAccessorSetterAddr = compileInvokeAccessorSetter jit
    compileBatchBuiltins jit [
        for b in createProxyPropertyDefaultBuiltins fnApplyAddr invokeAccessorGetterAddr Js.Runtime.BuiltinRegistry.getAddress do
            yield (b, List.length b.Parameters)
    ]
    compileBatchBuiltins jit [
        for b in createProxyOwnKeysBuiltins fnApplyAddr invokeAccessorGetterAddr Js.Runtime.BuiltinRegistry.getAddress do
            yield (b, List.length b.Parameters)
    ]
    compileSingleBuiltin jit (createJsObjectGetOwnPropertySymbolsBuiltin ()) 1 |> ignore
    let proxyGetTargetAddr = Js.Runtime.BuiltinRegistry.getAddress "proxy_get_target"
    let proxyGetHandlerAddr = Js.Runtime.BuiltinRegistry.getAddress "proxy_get_handler"
    compileBatchBuiltins jit [
        for b in createBaselineNamedAccessBuiltins objGetByNameAddr objSetPropAddr proxyGetTargetAddr proxyGetHandlerAddr (Js.Runtime.BuiltinRegistry.getAddress "js_same_value") fnApplyAddr invokeAccessorGetterAddr invokeAccessorSetterAddr do
            yield (b, List.length b.Parameters)
    ]
    // The value-reading enumeration builtins run getters, so they are compiled once the
    // accessor trampoline exists. They read their keys through obj_keys_enum.
    compileSingleBuiltin jit (createJsObjectOwnValueByKeyBuiltin ctxAddr invokeAccessorGetterAddr (Js.Runtime.BuiltinRegistry.getAddress "js_get_by_val")) 2 |> ignore
    compileSingleBuiltin jit (createObjAssignBuiltin ctxAddr invokeAccessorGetterAddr objSetPropAddr) 2 |> ignore
    compileSingleBuiltin jit (createJsObjectAssignBuiltin ctxAddr objSetPropAddr invokeAccessorGetterAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjValuesBuiltin ctxAddr invokeAccessorGetterAddr) 1 |> ignore
    compileSingleBuiltin jit (createObjEntriesBuiltin ctxAddr invokeAccessorGetterAddr) 1 |> ignore
    compileSingleBuiltin jit (createProxyConstructorCallBuiltin fnApplyAddr) 2 |> ignore
    compileSingleBuiltin jit (createProxyConstructorBuiltin (Js.Runtime.BuiltinRegistry.getAddress "proxy_create") fnApplyAddr) 2 |> ignore
    compileSingleBuiltin jit (createJsObjectConstructorBuiltin fnApplyAddr) 1 |> ignore
    compileSingleBuiltin jit (createJsConstructApplyBuiltin fnApplyAddr (Js.Runtime.BuiltinRegistry.getAddress "baseline_named_get") (Js.Runtime.BuiltinRegistry.getAddress "hidden_slot_get") (Js.Runtime.BuiltinRegistry.getAddress "hidden_slot_set")) 3 |> ignore
    compileSingleBuiltin jit (createReflectConstructBuiltin()) 3 |> ignore
    let jsGetByValAddr = Js.Runtime.BuiltinRegistry.getAddress "js_get_by_val"
    let jsConstructApplyAddr = Js.Runtime.BuiltinRegistry.getAddress "js_construct_apply"
    let sabAllocAddr = Js.Runtime.BuiltinRegistry.getAddress "js_sab_alloc"
    let sabFillDescAddr = Js.Runtime.BuiltinRegistry.getAddress "js_sab_fill_desc"
    let sabGrowAddr = Js.Runtime.BuiltinRegistry.getAddress "js_sab_grow"
    let atomicLoadAddr = Js.Runtime.BuiltinRegistry.getAddress "js_atomic_load"
    let atomicStoreAddr = Js.Runtime.BuiltinRegistry.getAddress "js_atomic_store"
    let atomicRmwAddr = Js.Runtime.BuiltinRegistry.getAddress "js_atomic_rmw"
    let atomicCmpXchgAddr = Js.Runtime.BuiltinRegistry.getAddress "js_atomic_cmpxchg"
    let atomicWaitAddr = Js.Runtime.BuiltinRegistry.getAddress "js_atomic_wait"
    let atomicNotifyAddr = Js.Runtime.BuiltinRegistry.getAddress "js_atomic_notify"
    let atomicPauseAddr = Js.Runtime.BuiltinRegistry.getAddress "js_atomic_pause"
    compileSingleBuiltin jit (createJsSharedArrayBufferConstructorCallBuiltin throwSabTypeErrorAddr) 2 |> ignore
    compileSingleBuiltin jit (createJsSharedArrayBufferConstructorBuiltin jsGetByValAddr sabAllocAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsSharedArrayBufferAttachBuiltin sabFillDescAddr) 2 |> ignore
    compileSingleBuiltin jit (createJsSharedArrayBufferHandleBuiltin ()) 1 |> ignore
    compileSingleBuiltin jit (createJsSharedArrayBufferByteLengthBuiltin throwSabTypeErrorAddr) 1 |> ignore
    compileSingleBuiltin jit (createJsSharedArrayBufferMaxByteLengthBuiltin throwSabTypeErrorAddr) 1 |> ignore
    compileSingleBuiltin jit (createJsSharedArrayBufferGrowableBuiltin throwSabTypeErrorAddr) 1 |> ignore
    compileSingleBuiltin jit (createJsSharedArrayBufferGrowBuiltin throwSabTypeErrorAddr sabGrowAddr) 2 |> ignore
    compileSingleBuiltin jit (createJsSharedArrayBufferSliceBuiltin ctxAddr jsGetByValAddr jsConstructApplyAddr throwSabTypeErrorAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsAtomicsLoadBuiltin throwAtomicsTypeErrorAddr atomicLoadAddr) 2 |> ignore
    compileSingleBuiltin jit (createJsAtomicsStoreBuiltin throwAtomicsTypeErrorAddr atomicStoreAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsAtomicsAddBuiltin throwAtomicsTypeErrorAddr atomicRmwAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsAtomicsSubBuiltin throwAtomicsTypeErrorAddr atomicRmwAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsAtomicsAndBuiltin throwAtomicsTypeErrorAddr atomicRmwAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsAtomicsOrBuiltin throwAtomicsTypeErrorAddr atomicRmwAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsAtomicsXorBuiltin throwAtomicsTypeErrorAddr atomicRmwAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsAtomicsExchangeBuiltin throwAtomicsTypeErrorAddr atomicRmwAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsAtomicsCompareExchangeBuiltin throwAtomicsTypeErrorAddr atomicCmpXchgAddr) 4 |> ignore
    compileSingleBuiltin jit (createJsAtomicsIsLockFreeBuiltin()) 1 |> ignore
    compileSingleBuiltin jit (createJsAtomicsWaitBuiltin throwAtomicsTypeErrorAddr throwAtomicsCannotBlockErrorAddr atomicWaitAddr) 4 |> ignore
    compileSingleBuiltin jit (createJsAtomicsNotifyBuiltin throwAtomicsTypeErrorAddr atomicNotifyAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsAtomicsPauseBuiltin throwAtomicsTypeErrorAddr atomicPauseAddr) 1 |> ignore
    initEventLoopBoundary jit
    // Compile to_primitive_string (walks prototype chain, returns toString closure or 0)
    let toPrimStrAddr = compileSingleBuiltin jit (createToPrimitiveStringBuiltin ctxAddr) 1
    // Set toPrimStr address in LowCodeGen for JsAdd slow path to call directly
    Js.IR.LowCodeGen.setToPrimStr toPrimStrAddr
    // Compile to_primitive_number (walks prototype chain, returns valueOf closure or 0)
    let toPrimNumAddr = compileSingleBuiltin jit (createToPrimitiveNumberBuiltin ctxAddr) 1
    Js.IR.LowCodeGen.setToPrimNum toPrimNumAddr
    // ToPrimitive and the operators / conversions that need it: one group, which
    // re-registers the primitive builtins' names with coercing versions (see
    // createCoercionBuiltins). Compiled once fn_apply exists.
    compileBatchBuiltins jit [
        for b in createCoercionBuiltins fnApplyAddr Js.Runtime.BuiltinRegistry.getAddress do
            yield (b, List.length b.Parameters)
    ]
    compileSingleBuiltin jit (createReflectHasBuiltin()) 2 |> ignore
    // Reflect.set stores through js_set_by_val (it runs an accessor's setter), which exists
    // only from here on.
    compileSingleBuiltin jit (createReflectSetBuiltin()) 3 |> ignore
    compileSingleBuiltin jit (createReflectGetBuiltin ctxAddr invokeAccessorGetterAddr (Js.Runtime.BuiltinRegistry.getAddress "obj_get_by_val")) 3 |> ignore
    // String(x) is ToString(x): compiled after the group so it reaches the coercing to_string.
    let toStringAddr = Js.Runtime.BuiltinRegistry.getAddress "to_string"
    compileSingleBuiltin jit (createJsStringConstructorBuiltin toStringAddr fnApplyAddr) 2 |> ignore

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
    writeCtx64 (int Js.IR.RuntimeContextLayout.EmbedderStateRoot) 0L
    writeCtx64 (int Js.IR.RuntimeContextLayout.EmbedderModuleRoot) 0L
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
    // Runtime builtins read context fields through literal addresses; the backend's
    // safepoint analyses need to know which literal is the context.
    Js.IR.LowCodeGen.setRuntimeContextAddress (int64 heap.ContextBase)
    let allocPtr = heap.FreePtr()
    let heapBase = heap.HeapBase
    printfn "Heap initialized. AllocPtr = 0x%X, HeapBase = 0x%X, ContextBase = 0x%X" allocPtr heapBase heap.ContextBase
    writeCtx(int ContextOffsets.AllocPtr) allocPtr
    writeCtx(int ContextOffsets.AllocEnd) (nurseryAllocLimit (heap.FromSpaceBase()) (int64 heap.SpaceSize))
    writeCtx(int ContextOffsets.HeapBase) heapBase
    writeCtx64 (int ContextOffsets.ShapeTableBase) shapeTableBase
    // A world that is initialized again (resetEngineForTesting) reuses the shape
    // table from index 0. The collector treats the name of EVERY descriptor slot of
    // every block below ShapeCount as a root, not only the first PropCount, so a
    // block must not keep the descriptors of the shape that had its index in the
    // previous world: their names are heap offsets of that world, and the collector
    // would "copy" whatever lies at those offsets now and write a forwarding marker
    // into the middle of a live object. Rewinding ShapeCount always clears the
    // abandoned blocks (here, cloneRuntimeImage and JsTabContext.ResetForNavigation).
    clearShapeTableRange 0L (readCtx64 (int ContextOffsets.ShapeCount))
    writeCtx64 (int ContextOffsets.ShapeCount) 0L
    clearHeapWorldContextSlots()
    Js.Runtime.NameSymbols.installInContext()
    Js.Runtime.Context.initNativeSideTables()
    Js.Runtime.Context.initNativeHiddenShapeTable()
    Js.Runtime.Context.initNativeShapeTransitionTable()
    Js.Runtime.Builtins.resetNamedShapeFanoutTable()
    Js.Runtime.Builtins.resetIcYoungDirtyTable()
    // Static registry shapes occupy reserved low table indexes. Seed them before
    // runtime allocation so JIT-created shapes cannot overwrite base descriptors.
    syncShapeTable Js.Object.Shape.registry
    writeCtx64 (int ContextOffsets.ICDataBase) (Js.Compile.IcSlots.getICDataBase())
    writeCtx64 (int ContextOffsets.ICSlotCount) (Js.Compile.IcSlots.getICSlotCount())
    // Initialize validity cells for proto IC caching
    writeCtx64 (int ContextOffsets.ValidityCellBase) (int64 validityCellPtr)
    writeCtx64 (int ContextOffsets.ValidityCellLimit) (int64 (getValidityCellSize()))
    writeCtx64 (int ContextOffsets.NextValidityCell) 4L  // start at byte offset 4 (offset 0 is sentinel)
    // Initialize GC semispace fields
    Js.Runtime.Gc.initGcFields heapBase heap.SpaceSize (heap.OldGenBase()) (heap.OldGenEnd())
    // Initialize console output buffer
    Js.Runtime.Context.initConsoleOutput()
    Js.Runtime.Context.initRegexScratch()
    // Pin UCD trie data and store pointer in context for JIT regex unicode support
    writeCtx64 (int ContextOffsets.UcdBaseAddr) (int64 Rbt.Unicode.UcdJit.baseAddr)
    writeCtx64 (int ContextOffsets.UcdCoreOff) (int64 Rbt.Unicode.UcdJit.coreOffset)
    writeCtx64 (int ContextOffsets.UcdBprpOff) (int64 Rbt.Unicode.UcdJit.bprpOffset)
    writeCtx64 (int ContextOffsets.RangeErrorValue) 0L
    Js.Runtime.Roots.publishNativeRootTableToContext()

/// Initialize heap state for a specific tab's heap and shape table.
/// Used by JsTabContext to set up a new tab's context without affecting global state.
let initHeapStateForTab (heap: Js.Runtime.Heap.Heap) (stBase: int64) =
    // Point context at this heap's context prefix
    migrateContextToHeap heap.ContextBase
    // Runtime builtins read context fields through literal addresses; the backend's
    // safepoint analyses need to know which literal is the context.
    Js.IR.LowCodeGen.setRuntimeContextAddress (int64 heap.ContextBase)
    let allocPtr = heap.FreePtr()
    let heapBase = heap.HeapBase
    writeCtx(int ContextOffsets.AllocPtr) allocPtr
    writeCtx(int ContextOffsets.AllocEnd) (nurseryAllocLimit (heap.FromSpaceBase()) (int64 heap.SpaceSize))
    writeCtx(int ContextOffsets.HeapBase) heapBase
    writeCtx64 (int ContextOffsets.ShapeTableBase) stBase
    writeCtx64 (int ContextOffsets.ShapeCount) 0L
    Js.Runtime.Builtins.shapeTableRewound ()
    clearHeapWorldContextSlots()
    Js.Runtime.NameSymbols.installInContext()
    Js.Runtime.Context.initNativeSideTables()
    Js.Runtime.Context.initNativeHiddenShapeTable()
    Js.Runtime.Context.initNativeShapeTransitionTable()
    Js.Runtime.Builtins.resetNamedShapeFanoutTable()
    Js.Runtime.Builtins.resetIcYoungDirtyTable()
    syncShapeTable Js.Object.Shape.registry
    writeCtx64 (int ContextOffsets.ICDataBase) (Js.Compile.IcSlots.getICDataBase())
    writeCtx64 (int ContextOffsets.ICSlotCount) (Js.Compile.IcSlots.getICSlotCount())
    writeCtx64 (int ContextOffsets.ValidityCellBase) (int64 validityCellPtr)
    writeCtx64 (int ContextOffsets.ValidityCellLimit) (int64 (getValidityCellSize()))
    writeCtx64 (int ContextOffsets.NextValidityCell) 4L
    Js.Runtime.Gc.initGcFields heapBase heap.SpaceSize (heap.OldGenBase()) (heap.OldGenEnd())
    Js.Runtime.Context.initConsoleOutput()
    Js.Runtime.Context.initRegexScratch()
    writeCtx64 (int ContextOffsets.UcdBaseAddr) (int64 Rbt.Unicode.UcdJit.baseAddr)
    writeCtx64 (int ContextOffsets.UcdCoreOff) (int64 Rbt.Unicode.UcdJit.coreOffset)
    writeCtx64 (int ContextOffsets.UcdBprpOff) (int64 Rbt.Unicode.UcdJit.bprpOffset)
    writeCtx64 (int ContextOffsets.RangeErrorValue) 0L
    Js.Runtime.Roots.publishNativeRootTableToContext()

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
        if iterations >= maxIterations && readCtx(int ContextOffsets.MicrotaskQueueHead) <> 0n then
            eprintfn "[microtask] hit iteration cap=%d remainingHead=0x%X" maxIterations (int64 (readCtx(int ContextOffsets.MicrotaskQueueHead)))
        Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))
        iterations

let performMicrotaskCheckpointBounded (maxIterations: int) : int =
    drainMicrotasksBounded maxIterations

/// Called on the JIT thread: 1 when it starts, 2 when the compiled function has returned (before
/// any microtask drain). Measurement only (app/src/EngineAttribution.fs); it must not touch the heap.
let mutable jitThreadProbe : int -> unit = ignore

/// One long-lived thread with the JIT stack for the VM document entries, instead of a thread
/// created and joined per call. JIT code keeps nothing on it between calls: every call resets
/// EntryRBP, the handler chain and the root spill frames (below) before it runs, as for a new
/// thread. Calls are serialized; the caller waits for the call to finish.
type private PersistentJitThread() =
    let gate = obj ()
    let request = new System.Threading.SemaphoreSlim(0)
    let finished = new System.Threading.SemaphoreSlim(0)
    let mutable work : unit -> unit = ignore
    let thread =
        let t =
            System.Threading.Thread(
                (fun () ->
                    while true do
                        request.Wait()
                        try work () finally finished.Release() |> ignore),
                jitExecutionThreadStackSize)
        t.IsBackground <- true
        t.Name <- "vm-document-entry"
        t.Start()
        t
    member _.IsCurrent = obj.ReferenceEquals(System.Threading.Thread.CurrentThread, thread)
    member _.Run(body: unit -> unit) =
        lock gate (fun () ->
            work <- body
            request.Release() |> ignore
            finished.Wait()
            work <- ignore)

let private persistentJitThread = lazy (PersistentJitThread())

/// A thread that runs document entries itself rather than handing each to the persistent JIT
/// thread and waiting for it (two thread switches per entry): a process whose requests all
/// enter the VM (the document worker) runs its request loop on it. An entry nested in one goes
/// to the persistent thread as before.
let mutable private documentEntryThread : System.Threading.Thread = null
let mutable private documentEntryDepth = 0
let createDocumentEntryThread (body: unit -> unit) =
    let thread = System.Threading.Thread(body, jitExecutionThreadStackSize)
    documentEntryThread <- thread
    thread

/// Debugging aid (JS_RUN_TRACE_TYPEERROR_DIAG=1): pages that catch an error and log it (Vue,
/// React) hide where it came from; the generated code records the property of the last
/// failed read, printed with the console line that mentions a TypeError.
let traceTypeErrorDiag (console: string) =
    if console.Contains("TypeError") && System.Environment.GetEnvironmentVariable("JS_RUN_TRACE_TYPEERROR_DIAG") = "1" then
        let hash = Js.IR.LowCodeGen.getTypeErrorPropHash()
        let name = if hash = 0L then "<none>" else Js.Runtime.StructuredClone.tryGetPropertyName hash |> Option.defaultValue (sprintf "hash=0x%X" (uint64 hash))
        eprintfn "[typeerror-diag] prop=%s reason=%d retaddr=0x%X callsite=0x%X console=%s"
            name (Js.IR.LowCodeGen.getTypeErrorReason()) (uint64 (Js.IR.LowCodeGen.getTypeErrorRetAddr()))
            (uint64 (Js.IR.LowCodeGen.getTypeErrorCallSite())) (console.Trim())

let private runWithHeapNamedCore (drainMicrotasks: bool) (label: string) (func: CompiledFuncWithHeap) : int64 =
    // Sync context allocation state with the heap before running JIT code.
    // R14 is loaded from the fixed compressed-pointer base. YoungFromBase and
    // AllocEnd track semispace flips; HeapBase must stay anchored before space 0
    // because context fields are addressed at negative offsets from R14.
    let heap = Js.Runtime.Heap.get()
    Js.Value.Tagged.initHeapBase heap.HeapBase
    writeCtx(int ContextOffsets.AllocPtr) (heap.FreePtr())
    writeCtx(int ContextOffsets.AllocEnd)
        (Js.Runtime.Builtins.youngAllocLimit (heap.FreePtr()) (nurseryAllocLimit (heap.FromSpaceBase()) (int64 heap.SpaceSize)))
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
    let body () =
        // The outermost entry on this thread sets the JS stack limit; a nested entry (on this
        // thread or one of its own) keeps or replaces it for its duration.
        let savedStackLimit = readCtx64 (int ContextOffsets.StackLimit)
        let mutable spProbe = 0L
        let entrySp = NativeInterop.NativePtr.toNativeInt &&spProbe |> int64
        writeCtx64 (int ContextOffsets.StackLimit) (stackLimitForCurrentThread savedStackLimit entrySp)
        try
          (fun () ->
            try
                jitThreadProbe 1
                result <- func.Invoke(contextPtr)
                jitThreadProbe 2
                // The top-level JIT entry frame is gone now.  Microtask drains
                // below re-enter JIT from managed code and must establish their
                // own entry frame; otherwise an uncaught throw in a microtask can
                // abort through a stale EntryRBP from the just-returned script.
                writeCtx64 (int ContextOffsets.EntryRBP) 0L
                // This outer entry started with an empty chain. An uncaught
                // throw can skip ordinary call returns: none of those native
                // descriptors may be visited by a collecting microtask.
                writeCtx64 (int ContextOffsets.GcRootSpillBase) 0L
                writeCtx64 (int ContextOffsets.GcRootSpillCount) 0L
                // Drain the microtask queue on THIS thread before exiting:
                // JS is single-threaded, so each Promise.then / queueMicrotask
                // callback runs via the existing managed→JIT trampoline on the
                // same JIT stack we just used.  No new threads, no thread.Join
                // hops — those caused the YT browse deadlock (unbounded join
                // per microtask).
                // The script's completion value is a JS value held by managed code
                // while the microtasks run - and collect. Managed locals are not
                // roots: it sits in the native root table for the duration and is
                // read back afterwards. (A stale result was stringified by the
                // caller: `await-promise-all` under a collection every 4 KB.)
                if drainMicrotasks then
                    let resultRoot = Js.Runtime.Roots.pushTemporaryRoots [| result |]
                    try
                        try
                            let drained = drainMicrotasksBounded 10000
                            writeCtx64 (int ContextOffsets.EntryRBP) 0L
                        with mtEx ->
                            eprintfn "[JIT-CRASH] Exception draining microtasks: %s (%s)" mtEx.Message (mtEx.GetType().Name)
                            eprintfn "[JIT-CRASH] %s" mtEx.StackTrace
                            writeCtx64 (int ContextOffsets.EntryRBP) 0L
                    finally
                        result <- (Js.Runtime.Roots.readTemporaryRoots resultRoot 1).[0]
                        Js.Runtime.Roots.popTemporaryRoots resultRoot
            with ex ->
                eprintfn "[JIT-CRASH] Exception in JIT thread: %s (%s)" ex.Message (ex.GetType().Name)
                eprintfn "[JIT-CRASH] %s" ex.StackTrace
                jitException <- ex) ()
        finally writeCtx64 (int ContextOffsets.StackLimit) savedStackLimit
    // A document entry (no microtask drain: VmEntry's dispatcher) runs on the persistent JIT
    // thread; everything else, and an entry nested in one, on a thread of its own.
    if not drainMicrotasks && documentEntryDepth = 0
       && obj.ReferenceEquals(System.Threading.Thread.CurrentThread, documentEntryThread) then
        documentEntryDepth <- 1
        try body () finally documentEntryDepth <- 0
    elif not drainMicrotasks && not (persistentJitThread.Force().IsCurrent) then
        persistentJitThread.Value.Run body
    else
        let thread = System.Threading.Thread(body, jitExecutionThreadStackSize)
        thread.Start()
        thread.Join()
    if jitException <> null then
        eprintfn "[JIT-CRASH] JIT thread crashed, result defaulted to 0"
    let result = result

    // Sync F# heap's nextFree with JIT's updated AllocPtr
    // This ensures F# allocations don't overwrite JIT allocations
    Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))

    // (Microtask drain happens inside the JIT thread body above, so the
    // single-thread JS event-loop invariant is preserved.)

    // Flush console output buffer
    let consPos = Marshal.ReadInt64(contextPtr + nativeint (int ContextOffsets.ConsoleOutputPos))
    if consPos > 0L then
        let consLen = int consPos
        let consBytes = Array.zeroCreate<byte> consLen
        Marshal.Copy(Js.Runtime.Context.consoleOutputPtr, consBytes, 0, consLen)
        let consStr = System.Text.Encoding.UTF8.GetString(consBytes, 0, consLen)
        Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.ConsoleOutputPos), 0L)
        traceTypeErrorDiag consStr
        Js.Runtime.Context.consoleOutputSink consStr
    // Return raw JIT result (32-bit tagged value, zero-extended to int64)
    // Callers either truncate raw tagged bits or convert heap offsets to absolute pointers.
    result

let runWithHeapNamed label func = runWithHeapNamedCore true label func

/// A compiled document turn owns its own checkpoints; do not re-enter JIT
/// from managed code after it returns, especially while async work is yielded.
let runWithHeapNamedWithoutCheckpoint label func = runWithHeapNamedCore false label func
