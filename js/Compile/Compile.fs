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
open Js.IR.Ident
module Id = Js.IR.Ident
open Js.Asm.Machine
module Masm = Js.Asm.Masm
module Abi = Js.Asm.Abi
module JitConvention = Js.IR.JitConvention

let private internedStringNames = System.Collections.Concurrent.ConcurrentDictionary<int64, string>()

[<Literal>]
let private heapMagicStandard = 0x42
[<Literal>]
let private heapMagicCallMeta = 0x43
[<Literal>]
let private jsArrayTag = 4
[<Literal>]
let private jsArrayHeaderOffset = 0
[<Literal>]
let private jsArrayCapacityOffset = 4
[<Literal>]
let private jsArrayElementsOffset = 8

let private allocInternedStringLiteral (value: string) =
    let symbol = Js.Runtime.NameSymbols.internName value
    let bits = int64 (Js.Runtime.NameSymbols.stringBits symbol)
    internedStringNames.[bits] <- value
    bits

let private tryAllocNamedWriteICSlotByOffset (offset: int64) =
    match internedStringNames.TryGetValue offset with
    | true, name -> Some (Js.Compile.HlIcSeed.allocNamedICSlot name)
    | false, _ -> None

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
    let defaultThreshold = 8 * 1024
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
let private preparseMinLength = 100_000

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
// Large pages like YouTube can legitimately allocate beyond 1M shape-table entries once
// compile-time overflow blocks and runtime-created shapes accumulate. Reserve substantially
// more virtual address space up front; mmap-backed reservation is cheap until pages are touched.
let private shapeTableReservationSize = 16L * 1024L * 1024L * 1024L  // 16GB
let private shapeTableMaxEntries = int (shapeTableReservationSize / int64 ShapeDescriptorSize)

let mutable private shapeCapacity = shapeTableMaxEntries
let mutable private shapeTableBase =
    let preferredBase = nativeint 0x540000000000L
    let flags = Js.Asm.Memory.Unix.MAP_PRIVATE ||| Js.Asm.Memory.Unix.MAP_ANON_FLAG
    // Lands exactly at the address or returns -1 (Linux: MAP_FIXED_NOREPLACE; macOS: an honoured hint).
    let ptr =
        Js.Asm.Memory.Unix.mmapAtNoReplace preferredBase (unativeint shapeTableReservationSize) (1 ||| 2) flags -1 0L
    if ptr = nativeint -1 || ptr <> preferredBase then
        // Snapshot code embeds this address (engine code, 2026-11-17 inventory in
        // docs/SHARED-CODE-IMAGE.md): a table elsewhere would be read through it.
        failwithf "FATAL: the shape table cannot be mapped at its fixed address 0x%X (errno %d)"
            (int64 preferredBase) (Marshal.GetLastWin32Error())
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
    Js.Runtime.Builtins.setShapeShareFloor startIndex
    Js.Runtime.Context.clearShapePropHashRange startIndex endIndexExclusive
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
    if Environment.GetEnvironmentVariable "JS_STACK_LIMIT" = "0" then 0L
    else
        let (low, high) = Js.Asm.Memory.ThreadStack.bounds ()
        if low = 0L && high = 0L then 0L
        else
            let floor = low + jsStackReserve
            if current >= floor && current < entrySp then current
            else
                let limit = max floor (entrySp - jsStackBudget)
                if limit >= entrySp then 0L else limit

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

// ============================================================================
// Target-neutral stub emission (docs/BACKENDS.md)
//
// Every hand-written stub in this file is built with `Asm` (labels, external
// sites), `Masm` operations, `Abi` native roles and `JitConvention` JIT roles.
// No encoder, byte literal, displacement or instruction length appears here.
//
// Conventions shared by the stubs below:
//   * A stub that calls anything starts with `enterFrame` and addresses its
//     incoming (caller-pushed) slots as [FP + 16 + 8i] (`inSlot i`).
//   * Its own words live in a frame reserved right after `enterFrame`
//     (`StubFrame`), addressed as [FP - 8k]; the reservation is granule-rounded.
//   * JIT -> JIT calls push their arguments with one batched `Masm.push`
//     (arg 0 nearest SP) and release `Abi.pushSize n` afterwards (`callJit`).
//   * JIT -> native calls go through `nativeCall`: arguments already in
//     `Abi.arg i`, SP saved in a callee-saved register, `Masm.alignSp`, call,
//     restore; the result is in `Abi.ret ()`.
// ============================================================================

/// The JIT's value/result register (JS and internal calls return here).
let private jsResult = JitConvention.result
let private heapBase = JitConvention.heapBase
let private allocPtr = JitConvention.allocPtr

/// [heapBase - ContextSize + field]: a RuntimeContext field.
let inline private ctxMem (field: ^F) = Mem.at heapBase (int field - ContextSize)
let private fpMem (disp: int) = Mem.at Reg.FP disp
let private spMem (disp: int) = Mem.at Reg.SP disp
/// Incoming caller-pushed slot i (after enterFrame).
let private inSlot (i: int) = fpMem (16 + 8 * i)

type Js.Asm.Masm.Asm with
    member a.Mov(dst: Reg, src: Reg) = if dst <> src then a.Emit(Masm.mov W64 dst src)
    member a.Mov32(dst: Reg, src: Reg) = a.Emit(Masm.mov W32 dst src)
    member a.MovI(dst: Reg, imm: int64) = a.Emit(Masm.movImm W64 dst imm)
    member a.Ld(dst: Reg, mem: Mem) = a.Emit(Masm.load W64 false dst mem)
    member a.Ld32(dst: Reg, mem: Mem) = a.Emit(Masm.load W32 false dst mem)
    member a.Ld8(dst: Reg, mem: Mem) = a.Emit(Masm.load W8 false dst mem)
    member a.St(mem: Mem, src: Reg) = a.Emit(Masm.store W64 mem src)
    member a.St32(mem: Mem, src: Reg) = a.Emit(Masm.store W32 mem src)
    member a.StI(mem: Mem, imm: int64) = a.Emit(Masm.storeImm W64 mem imm)
    member a.Lea(dst: Reg, mem: Mem) = a.Emit(Masm.lea dst mem)
    member a.Alu(op: AluOp, dst: Reg, x: Reg, b: Operand) = a.Emit(Masm.alu op W64 dst x b)
    member a.AddI(dst: Reg, imm: int64) = a.Emit(Masm.alu Add W64 dst dst (Imm imm))
    member a.SubI(dst: Reg, imm: int64) = a.Emit(Masm.alu Sub W64 dst dst (Imm imm))
    member a.AddR(dst: Reg, src: Reg) = a.Emit(Masm.alu Add W64 dst dst (Rg src))
    member a.SubR(dst: Reg, src: Reg) = a.Emit(Masm.alu Sub W64 dst dst (Rg src))
    member a.AndI(dst: Reg, imm: int64) = a.Emit(Masm.alu And W64 dst dst (Imm imm))
    member a.OrI(dst: Reg, imm: int64) = a.Emit(Masm.alu Or W64 dst dst (Imm imm))
    member a.ShlI(dst: Reg, n: int) = a.Emit(Masm.alu Shl W64 dst dst (Imm(int64 n)))
    member a.ShrI(dst: Reg, n: int) = a.Emit(Masm.alu Shr W64 dst dst (Imm(int64 n)))
    member a.SarI(dst: Reg, n: int) = a.Emit(Masm.alu Sar W64 dst dst (Imm(int64 n)))
    member a.Zero(dst: Reg) = a.Emit(Masm.movImm W64 dst 0L)
    member a.Push(regs: Reg list) = a.Emit(Masm.push regs)
    member a.Pop(regs: Reg list) = a.Emit(Masm.pop regs)
    member a.AdjustSp(delta: int) = if delta <> 0 then a.Emit(Masm.adjustSp delta)
    member a.Enter() = a.Emit(Masm.enterFrame ())
    member a.Leave() = a.Emit(Masm.leaveFrame ())
    member a.Ret() = a.Emit(Masm.ret ())
    member a.CallReg(r: Reg) = a.Emit(Masm.callReg r)
    member a.JumpReg(r: Reg) = a.Emit(Masm.jumpReg r)
    /// [mem] += imm (a plain, non-atomic counter bump).
    member a.Bump(mem: Mem, imm: int64) = a.Emit(Masm.aluMem Add W64 mem (Imm imm))
    /// dst := [slot] for the import slot of `key`, bound to `target` in this process.
    /// The slot address is fixed (Memory.ImportSlots), so it is a plain constant.
    member a.LoadImportSlot(dst: Reg, key: string, target: int64) =
        let slot = Js.Asm.Memory.ImportSlots.bind key target
        a.MovI(dst, slot)
        a.Ld(dst, Mem.at dst 0)
    /// Branch when `cond`, else fall through, to a fresh label bound by `body`'s end:
    /// `a.SkipIf(cond, fun () -> ...)` runs body only when cond is false.
    member a.SkipIf(cond: Cond, body: unit -> unit) =
        let skip = a.NewLabel()
        a.Branch(cond, skip)
        body ()
        a.Bind skip
    /// JIT -> JIT call of an absolute address with the internal calling
    /// convention: args.[0] ends at [SP] (the callee's [FP+16]); the caller releases them.
    /// The pushed block is padded below to the call alignment, so SP keeps the
    /// alignment it had before (x64: an odd count gets 8 bytes of padding).
    member a.CallJit(target: int64, args: Reg list) =
        let bytes = if args.IsEmpty then 0 else Abi.pushSize args.Length
        let pad = Abi.callAlignPad bytes
        a.AdjustSp(-pad)
        if not args.IsEmpty then a.Push(List.rev args)
        a.CallAbs target
        a.AdjustSp(bytes + pad)
    /// JIT -> native call: arguments already in Abi.arg i; `saveSp` is a register the
    /// stub owns that a native callee preserves (one of Abi.calleeSaved). The callee
    /// address is loaded into `via` (not an argument register). Result in Abi.ret ().
    member a.NativeCallWith(saveSp: Reg, via: Reg, loadTarget: Reg -> unit) =
        a.Mov(saveSp, Reg.SP)
        a.Emit(Masm.alignSp ())
        loadTarget via
        a.CallReg via
        a.Mov(Reg.SP, saveSp)
    member a.NativeCall(saveSp: Reg, target: int64) =
        a.NativeCallWith(saveSp, Reg.R0, fun r -> a.MovAddr(r, target))
    member a.NativeCallSlot(saveSp: Reg, key: string, target: int64) =
        a.NativeCallWith(saveSp, Reg.R0, fun r -> a.LoadImportSlot(r, key, target))

/// Code-hash log (JS_CODE_HASH_LOG=<file>): one line per code blob this file
/// writes, "<seq> len=<n> <hash>", the hash taken with every external site
/// neutralised (re-patched to target 0 at offset 0), so it is stable across
/// processes and address layouts. Used to check that a backend change leaves
/// generated code unchanged (compare two logs line by line).
let private codeHashLogPath = Environment.GetEnvironmentVariable "JS_CODE_HASH_LOG"
let mutable private codeHashSeq = 0
let private stableCodeHash (code: byte[]) (sites: Js.Asm.Masm.ExternalSite list) =
    let masked = Array.copy code
    let masm = Masm.current ()
    for s in sites do
        masm.PatchSite(masked, 0, s.Site, int64 s.Site.Pos, 0L)
    SHA256.HashData masked
let private logCodeHash (code: byte[]) (sites: Js.Asm.Masm.ExternalSite list) =
    if not (String.IsNullOrEmpty codeHashLogPath) then
        let h = stableCodeHash code sites
        lock codeHashLogPath (fun () ->
            codeHashSeq <- codeHashSeq + 1
            IO.File.AppendAllText(
                codeHashLogPath,
                sprintf "%05d len=%d %s\n" codeHashSeq code.Length (BitConverter.ToString(h, 0, 8).Replace("-", ""))))

/// Write a finished stub: its external sites are applied (and recorded for
/// snapshot relocation) by the JIT. Returns (exec address, code bytes).
let private writeAsm (jit: JitCompiler) (a: Js.Asm.Masm.Asm) : int64 * byte[] =
    a.CheckResolved()
    let code = a.Buffer.ToArray()
    let sites = a.ExternalSites
    logCodeHash code sites
    int64 (jit.WriteCodeWithSites(code, sites)), code

/// Write generated code with its external sites (applied, veneered where needed,
/// and recorded for snapshot relocation by the JIT).
let private writeCodeWithSites (jit: JitCompiler) (code: byte[]) (sites: Js.Asm.Masm.ExternalSite list) =
    logCodeHash code sites
    jit.WriteCodeWithSites(code, sites)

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
    elif key = Js.Compile.BaselineV4.globalLexicalEpochBumpImportKey then
        Some(Js.Compile.BaselineV4.globalLexicalEpochBumpCallbackPtr ())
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
    let code, sites, labelOffsets = compileProgramToBytesWithSites backend (getBuiltinRegistry()) lowProg jsCallConvention
    code, sites, labelOffsets, t1, t2, t3

let private configureCommonJsLowering (heapBase: int64) =
    Js.IR.LowCodeGen.setProxyShapeId (int64 Js.Object.Shape.registry.ProxyShape.Id)
    LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
    LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
    LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
    LowerToLowIR.funcTableSetMeta <- Js.Compile.JsIR.setFunctionMeta
    LowerToLowIR.heapBaseAddr <- heapBase
    LowerToLowIR.allocPermanentString <- allocInternedStringLiteral
    Js.IR.CpsEmit.allocPermanentString <- allocInternedStringLiteral
    Js.IR.CpsEmit.allocPermanentNumber <- allocPermanentNumberLiteral

let private configureJsLowering jit =
    configureIndirectCallSafety jit
    // Snapshot/prelude code must remain process-relocatable; keep process-local IC/FuncTable fast paths off here.
    Js.IR.LowCodeGen.clearAllocCallICSlot ()
    Js.IR.LowCodeGen.setFuncTableBase 0L
    Js.IR.LowCodeGen.clearTypeofStrings ()
    LowerToLowIR.allocNamedWriteICSlot <- None
    LowerToLowIR.allocNamedWriteICSlotByOffset <- None
    configureCommonJsLowering (readCtx64 (int ContextOffsets.HeapBase))

let private configureJsLoweringForPageTier (heapBase: int64) =
    Js.IR.LowCodeGen.setAllocCallICSlot (fun () -> int64 (Js.Compile.IcSlots.allocICSlot()))
    Js.IR.LowCodeGen.setFuncTableBase (int64 (Js.Runtime.FuncTable.baseAddress()))
    Js.IR.LowCodeGen.setTypeofStrings {
        Undefined = allocInternedStringLiteral "undefined"
        Object = allocInternedStringLiteral "object"
        Boolean = allocInternedStringLiteral "boolean"
        Number = allocInternedStringLiteral "number"
        String = allocInternedStringLiteral "string"
        Function = allocInternedStringLiteral "function"
        Symbol = allocInternedStringLiteral "symbol"
    }
    LowerToLowIR.allocNamedWriteICSlot <- Some Js.Compile.HlIcSeed.allocNamedICSlot
    LowerToLowIR.allocNamedWriteICSlotByOffset <- Some tryAllocNamedWriteICSlotByOffset
    configureCommonJsLowering heapBase

let compileIRToMachineCodeWithOptimizationContractAndConvention
    (optimizationContract: ProgramOptimizationContract)
    (backend: IBackend)
    (jit: JitCompiler)
    (jsCallConvention: bool)
    (ir: HL.Expr)
    : nativeint =
    lock Js.Compile.BaselineV4.compileLock (fun () -> lock Js.Compile.BaselineV4.hlCompileLock (fun () ->
        configureJsLowering jit
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let (code, sites, labelOffsets, t1, t2, t3) =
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
                (BitConverter.ToString(stableCodeHash code sites).Replace("-", "").Substring(0, 16))
        compileCount <- compileCount + 1
        timeCps <- timeCps + t1; timeLinearity <- timeLinearity + (t2-t1)
        timeLower <- timeLower + (t3-t2); timeCodegen <- timeCodegen + (t4-t3)
        timeTotal <- timeTotal + t4
        let codeBase = writeCodeWithSites jit code sites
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
        codeBase))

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
    let (code, sites, labelOffsets) = compileProgramToBytesWithSites backend (getBuiltinRegistry()) lowProg true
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
    let codeBase = writeCodeWithSites jit code sites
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

/// Bytes of one per-function lazy stub: room for its own form (ftIdx into
/// `Abi.arg 0`, jump to the shared body) and for the patched form (an absolute
/// jump to the compiled function), whichever is longer, on the current target.
let private lazyStubSize =
    lazy (
        let own = (Masm.movImm W32 (Abi.arg 0) (int64 Int32.MaxValue)).Length + (fst (Masm.jump true)).Length
        let patched = (fst (Masm.jumpAbs ())).Length
        let n = max own patched
        let align = Masm.instrAlign ()
        (n + align - 1) / align * align)

/// The patched form of a lazy stub: jump to `target`, padded; its site (Pos
/// relative to the stub) for JitCompiler.PatchLiveCode, which applies and records it.
let private lazyStubJumpTo (target: int64) =
    let bytes, site = Masm.jumpAbs ()
    let code = Array.append bytes (Masm.nops (lazyStubSize.Force() - bytes.Length))
    code, [ ({ Site = site; Target = target } : Masm.ExternalSite) ]

let private patchLazyStubTarget (ftIdx: int) (absAddr: int64) =
    match lz.lazyStubAddrByFtIdx.TryGetValue(ftIdx) with
    | true, stubAddr when stubAddr <> absAddr ->
        // Called from the compile callback: the thread is in the shared body, never
        // inside this stub, so rewriting the whole stub is safe.
        let patch, sites = lazyStubJumpTo absAddr
        match activeLazyJit with
        | Some jit ->
            try jit.PatchLiveCode(stubAddr, patch, sites)
            with ex -> failwithf "Could not patch lazy stub ftIdx=%d at 0x%X: %s" ftIdx stubAddr ex.Message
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
    let backend = Js.Asm.Backend.current ()
    let cpsProg = compileModuleToCps prog
    let tCps = mark()
    let linearProg = Linearity.linearizeProgram cpsProg
    let tLin = mark()
    let lowProg = LowerToLowIR.lowerProgram linearProg true false
    let tLow = mark()
    let (code, sites, labelOffsets) = compileProgramToBytesWithSites backend (getBuiltinRegistry()) lowProg true
    let tCode = mark()
    let codeBase = writeCodeWithSites jit code sites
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
    let backend = Js.Asm.Backend.current ()
    let (code, sites, labelOffsets) = compileProgramToBytesWithSites backend (getBuiltinRegistry()) prog true
    let codeBase = writeCodeWithSites jit code sites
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
    // The lazy stub passes its frame pointer: the JS call frame layout of
    // JitConvention.Frame (this, argument count, arguments).
    refreshSlot (framePtr + nativeint JitConvention.Frame.thisSlot)
    let argCount = Marshal.ReadInt64(framePtr + nativeint JitConvention.Frame.argCountSlot)
    for i in 0L .. argCount - 1L do
        refreshSlot (framePtr + nativeint (JitConvention.Frame.argSlot (int i)))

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

/// Assemble per-function lazy stubs + shared trampoline body.
/// Each deferrable function gets a `lazyStubSize` stub: ftIdx into Abi.arg 0, jump to
/// the shared body. The shared body calls the .NET callback to compile on demand
/// (which patches the stub to jump to the compiled code), then tail-calls the real code.
let private compileLazyStubs (jit: JitCompiler) (deferrableIndices: (string * int) list) =
    let deferrableIndices = deferrableIndices |> List.sortBy snd
    let a = Masm.Asm()
    let stubSize = lazyStubSize.Force()
    let stubCount = List.length deferrableIndices
    let stubPositions = System.Collections.Generic.Dictionary<int, int>()  // ftIdx -> stub offset
    let shared = a.NewLabel()
    let ftIdxReg = Abi.arg 0

    for (_, ftIdx) in deferrableIndices do
        let stubPos = a.Position
        stubPositions.[ftIdx] <- stubPos
        a.Emit(Masm.movImm W32 ftIdxReg (int64 ftIdx))
        a.Jump(shared)
        a.Emit(Masm.nops (stubPos + stubSize - a.Position))

    // Shared body. Entered like the JS function it stands for: the caller's
    // pushed this/argCount/args are at JitConvention.Frame slots after enterFrame.
    a.Bind shared
    a.Enter()
    let frameBytes = Abi.roundStack 8
    a.AdjustSp(-frameBytes)
    let ftIdxSlot = fpMem -8
    a.St(ftIdxSlot, ftIdxReg)
    // The compile callback is a call that can collect: the allocation pointer goes
    // to the context before it and is read back after it.
    a.St(ctxMem ContextOffsets.AllocPtr, allocPtr)
    // compileLazyFunction(ftIdx, framePtr)
    a.Mov(Abi.arg 1, Reg.FP)
    let callbackPtr = Marshal.GetFunctionPointerForDelegate(lazyCallbackDelegate)
    a.Emit(Masm.alignSp ())
    a.LoadImportSlot(Reg.R0, lazyCallbackImportKey, int64 callbackPtr)
    a.CallReg Reg.R0
    a.Mov(Reg.SP, Reg.FP)
    a.AdjustSp(-frameBytes)
    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)
    // Tail-call the real code through the function table.
    a.Ld32(Reg.R1, ftIdxSlot)
    a.MovI(Reg.R0, int64 (Js.Runtime.FuncTable.baseAddress()))
    a.Ld(Reg.R0, Mem.idx Reg.R0 Reg.R1 8 0)
    a.Leave()
    a.JumpReg Reg.R0

    let codeBase, code = writeAsm jit a

    // Patch FuncTable entries with stub addresses
    for (_, ftIdx) in deferrableIndices do
        let stubOffset = stubPositions.[ftIdx]
        let stubAddr = codeBase + int64 stubOffset
        lz.lazyStubAddrByFtIdx.[ftIdx] <- stubAddr
        patchFuncTable ftIdx stubAddr

    eprintfn "[lazy] installed %d stubs + shared trampoline (%d bytes total) at base 0x%X" stubCount code.Length codeBase
    let sample = deferrableIndices |> List.truncate 24
    for (name, ftIdx) in sample do
        let stubOffset = stubPositions.[ftIdx]
        let stubAddr = codeBase + int64 stubOffset
        let ftEntry = Js.Runtime.FuncTable.lookup ftIdx
        eprintfn "[lazy]   FT#%d (%s): stub=0x%X, FT entry=0x%X, match=%b" ftIdx name stubAddr ftEntry (stubAddr = ftEntry)
    if stubCount > sample.Length then
        eprintfn "[lazy]   ... %d more stubs omitted" (stubCount - sample.Length)
    nativeint codeBase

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
        // A frameless leaf: two fixed cells, summed, tagged as a Smi.
        let a = Masm.Asm()
        a.MovI(jsResult, int64 lazyCompileCounterAddr)
        a.Ld(jsResult, Mem.at jsResult 0)
        // Include activation stubs. Those stubs patch an already-emitted direct
        // function-table slot on first call, matching the lazy reachability event
        // observed by this test builtin.
        a.MovI(Reg.R2, int64 (Js.Runtime.FuncTable.activationCountAddress()))
        a.Ld(Reg.R2, Mem.at Reg.R2 0)
        a.AddR(jsResult, Reg.R2)
        a.ShlI(jsResult, 3)
        a.OrI(jsResult, 1L)
        a.Ret()
        let funcAddr, code = writeAsm jit a
        Js.Runtime.BuiltinRegistry.registerByAddress "lazy_compiled_count" funcAddr 0
        eprintfn "[lazy] initialized: counter at 0x%X, __compiledCount builtin at 0x%X (%d bytes)"
            lazyCompileCounterAddr funcAddr code.Length

    // Debug helper for isolating lazy-call crashes: return JS undefined.
    let ua = Masm.Asm()
    ua.MovI(jsResult, int64 Js.Value.Tagged.jsUndefined)
    ua.Ret()
    lazyReturnUndefinedAddr <- fst (writeAsm jit ua)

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

/// `dst := [slot]` for the managed callback `name`: the stub's code holds the
/// address of the callback's import slot, the slot holds this process's delegate
/// entry point. A process that loads the stub from a snapshot fills the slot when
/// it registers the callback, and keeps the stub (registerManagedStubCode).
let private emitManagedCallbackTarget (a: Masm.Asm) (dst: Reg) (name: string) (callbackPtr: nativeint) =
    a.LoadImportSlot(dst, "managed:" + name, int64 callbackPtr)

let private patchPriorManagedCallbackStub (jit: JitCompiler) (name: string) (funcAddr: int64) =
    match Js.Runtime.BuiltinRegistry.tryGet name with
    | Some b when b.IsManaged && b.Address <> funcAddr ->
        // Snapshot-loaded callback stubs embed a process-local delegate address.
        // Fresh registration emits a current-process stub; patch the saved entry
        // point so old direct call sites in cached QuoteLang thunks land there.
        // Every managed stub is longer than an absolute jump.
        let oldAddr = b.Address
        let bytes, site = Masm.jumpAbs ()
        try jit.PatchLiveCode(oldAddr, bytes, [ ({ Site = site; Target = funcAddr } : Masm.ExternalSite) ])
        with _ ->
            eprintfn "[snapshot] failed to patch managed callback stub %s old=0x%X new=0x%X" name oldAddr funcAddr
    | _ -> ()

/// Register the stub `code` of the managed callback `name`. A stub with the same
/// bytes already in the code (loaded from a snapshot, or registered before) is
/// kept: its import slot, already rebound by emitManagedCallbackTarget, makes it
/// call this process's delegate, and code in a shared image is never patched.
/// Different bytes get a new stub, and the old entry point is patched to jump to
/// it when it is in writable code.
let private registerManagedStubCode (jit: JitCompiler) (name: string) (arity: int) (a: Masm.Asm) : int64 =
    a.CheckResolved()
    let code = a.Buffer.ToArray()
    if not a.ExternalSites.IsEmpty then
        failwithf "managed stub %s: stubs compared by bytes must not have external sites" name
    let reusable =
        match Js.Runtime.BuiltinRegistry.tryGet name with
        | Some b when b.IsManaged
                      && jit.ContainsExecAddress b.Address
                      && jit.ContainsExecAddress (b.Address + int64 code.Length - 1L) ->
            let existing = jit.ReadCode(b.Address, code.Length)
            if existing = code then Some b.Address else None
        | _ -> None
    match reusable with
    | Some funcAddr ->
        Js.Runtime.BuiltinRegistry.registerManagedCallbackByAddress name funcAddr arity
        funcAddr
    | None ->
        let funcAddr, _ = writeAsm jit a
        patchPriorManagedCallbackStub jit name funcAddr
        Js.Runtime.BuiltinRegistry.registerManagedCallbackByAddress name funcAddr arity
        funcAddr

/// The native call of a managed-callback stub: the allocation pointer is published
/// before and reloaded after (the callback can allocate or collect), the result
/// moves from the native return register to the JIT result register. Arguments
/// are already in Abi.arg i. Inside a frame (SP is restored by leaveFrame).
let private emitManagedCallbackCall (a: Masm.Asm) (name: string) (callbackPtr: nativeint) =
    a.St(ctxMem ContextOffsets.AllocPtr, allocPtr)
    a.Emit(Masm.alignSp ())
    emitManagedCallbackTarget a Reg.R0 name callbackPtr
    a.CallReg Reg.R0
    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)
    a.Mov(jsResult, Abi.ret ())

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
    let a = Masm.Asm()
    a.Enter()
    // Arguments are the caller-pushed slots (JitConvention.Frame internal convention).
    for i in 0 .. arity - 1 do
        a.Ld(Abi.arg i, inSlot i)
    emitManagedCallbackCall a name callbackPtr
    a.Leave()
    a.Ret()
    registerManagedStubCode jit name arity a

let private registerManagedPrimitiveBuiltin (jit: JitCompiler) (name: string) (arity: int) (callbackPtr: nativeint) : int64 =
    registerManagedCallbackBuiltin Js.Runtime.ManagedBoundary.PrimitiveCallback jit name arity callbackPtr

let private registerPrimitiveGeneratedBuiltin (jit: JitCompiler) (name: string) (arity: int) (a: Masm.Asm) : int64 =
    Js.Runtime.ManagedBoundary.registerManagedCallbackSurface
        name
        Js.Runtime.ManagedBoundary.PrimitiveCallback
        arity
    |> ignore
    registerManagedStubCode jit name arity a

let private registerNativeUndefinedBuiltin (jit: JitCompiler) (name: string) (arity: int) : int64 =
    let a = Masm.Asm()
    a.MovI(jsResult, int64 Js.Value.Tagged.jsUndefined)
    a.Ret()
    let funcAddr, _ = writeAsm jit a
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
    let a = Masm.Asm()
    a.Enter()
    args |> List.iteri (fun i kind ->
        let dst = Abi.arg i
        a.Ld(dst, inSlot i)
        match kind with
        | HostArg.Raw -> ()
        | HostArg.Smi -> a.SarI(dst, 3)
        | HostArg.Ref ->
            // dst = (tag = 0 && offset <> 0) ? heapBase + offset : 0
            let notRef = a.NewLabel()
            let fin = a.NewLabel()
            a.Branch(CTest(false, W64, dst, Imm 7L), notRef)
            a.Mov32(dst, dst)
            a.Branch(CZero dst, fin)
            a.Ld(Reg.R11, ctxMem ContextOffsets.HeapBase)
            a.AddR(dst, Reg.R11)
            a.Jump(fin)
            a.Bind notRef
            a.Zero dst
            a.Bind fin)
    emitManagedCallbackCall a name callbackPtr
    match result with
    | HostResult.Smi ->
        a.ShlI(jsResult, 3)
        a.OrI(jsResult, 1L)
    | HostResult.Unit -> a.MovI(jsResult, int64 Js.Value.Tagged.jsUndefined)
    | HostResult.Raw -> ()
    a.Leave()
    a.Ret()
    registerPrimitiveGeneratedBuiltin jit name args.Length a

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
    let (code, sites, labelOffsets) = compileProgramToBytesWithSites backend (getBuiltinRegistry()) lowProg true
    let t4 = sw.ElapsedMilliseconds
    compileCount <- compileCount + 1
    timeCps <- timeCps + t1; timeLinearity <- timeLinearity + (t2-t1)
    timeLower <- timeLower + (t3-t2); timeCodegen <- timeCodegen + (t4-t3)
    timeTotal <- timeTotal + t4
    lastMainModuleCodeSize <- code.Length
    let codeBase = writeCodeWithSites jit code sites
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
    let backend = Js.Asm.Backend.current ()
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

let private scanMaxRegAndReturns (f: Low.FunDef) =
    let mutable maxReg =
        if List.isEmpty f.Params then 0
        else (List.maxBy (fun (r: Low.VReg) -> r.Id) f.Params).Id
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
    maxReg, returns

let private wrapReturnAllocPtr (lastReg: int) (allocSlot: Low.Atom) (body: Low.Expr) =
    // Some page callers (Function.prototype.call, B4 threaded words) reload R12
    // from context at return. Other internal JIT callers consume live R12. Keep
    // both current without copying the JS arguments into a wrapper frame.
    let mutable last = lastReg
    Low.rewriteBottomUp (fun changed child node ->
        match node with
        | Low.Return _ ->
            let ptr = Low.VReg.stated last ValueKind.RawAddr
            last <- last - 1
            Low.LetAllocPtr(ptr, Low.Store(Js.IR.Types.W64, allocSlot, Low.Vreg ptr, node))
        | _ when changed -> Low.mapChildren child node
        | _ -> node) body

/// B4 closures always supply themselves at [rbp+32], even when the closed
/// optimized function doesn't capture anything. State the extra slot on the
/// function, not the closure: JS metadata and every existing callee stay intact.
/// The generic JS prologue handles missing and surplus arguments from argc.
let private baselineCallableEntry witness (f: Low.FunDef) =
    let maxReg, returns = scanMaxRegAndReturns f
    // Closure conversion can already have inserted an unused env parameter
    // in an escaping, capture-free function. In that case the original B4
    // callee slot is exactly that parameter; inserting another shifts all args.
    let parameters =
        if f.EnvParam then f.Params
        else f.Params.Head :: Low.VReg.stated (maxReg + 1) ValueKind.Value :: f.Params.Tail
    let envParam = parameters.[1]
    let allocSlot = Low.Lit (int64 contextPtr + int64 ContextOffsets.AllocPtr)
    let isEnvSlotBuiltin prim =
        match Low.primopBuiltinName prim with
        | Some ("baseline_env_slot_get" | "baseline_env_slot_set") -> true
        | _ -> false
    let isClosureEnvBuiltin prim =
        match Low.primopBuiltinName prim with
        | Some "baseline_closure_env" -> true
        | _ -> false
    let bodyWithEnv =
        Low.rewriteBottomUp (fun changed child node ->
            match node with
            | Low.LetPrim(dst, prim, _, cont) when isClosureEnvBuiltin prim ->
                Low.LetAtom(dst, Low.Vreg envParam, child cont)
            | Low.LetPrim(dst, prim, Low.Lit 0L :: restArgs, cont) when isEnvSlotBuiltin prim ->
                Low.LetPrim(dst, prim, Low.Vreg envParam :: restArgs, child cont)
            | Low.LetPrim(_, prim, args, _) when isEnvSlotBuiltin prim ->
                failwithf "baselineCallableEntry: expected placeholder 0L first arg for env builtin, got %A" args
            | _ when changed -> Low.mapChildren child node
            | _ -> node) f.Body
    // rewriteBottomUp visits siblings right-to-left. Number its returns
    // backwards so the leftmost still receives the first fresh register.
    let last = maxReg + (if f.EnvParam then 0 else 1) + returns
    let body = wrapReturnAllocPtr last allocSlot bodyWithEnv
    let witnessed =
        match witness with
        | Some address -> Low.Store(Js.IR.Types.W64, Low.Lit address, Low.Lit -1L, body)
        | None -> body
    { f with EnvParam = true; Params = parameters; Body = witnessed }

/// Escaping pure child closures created inside a tiered function keep their
/// ClosureConvert-derived ABI (matching their CallMeta), but must still sync
/// AllocPtr before returning in case a BaselineV4 word called them directly.
let private wrapEscapingChildEntry (f: Low.FunDef) =
    let maxReg, returns = scanMaxRegAndReturns f
    let allocSlot = Low.Lit (int64 contextPtr + int64 ContextOffsets.AllocPtr)
    { f with Body = wrapReturnAllocPtr (maxReg + returns) allocSlot f.Body }

// A JIT owns its code for its entire lifetime. Only the serialized page
// compiler populates this table; helpers contain no world-specific JS values.
let private pageRoutines =
    System.Runtime.CompilerServices.ConditionalWeakTable<JitCompiler, Collections.Generic.Dictionary<SharedRoutine,int64>>()

let private internPageRoutine (jit: JitCompiler) trace =
    let cache = pageRoutines.GetOrCreateValue jit
    fun key build ->
        match cache.TryGetValue key with
        | true, addr -> addr
        | _ ->
            // Only the outer group is a function. Inner labels must fall
            // through to the epilogue, not receive implicit returns.
            let body = Js.Asm.StructuredAsm.LabelBlock ["entry", build ()]
            let cfg = Js.Asm.StructuredAsm.lowerToCfg "page_helper" Map.empty body
            let bytes, sites, _ = Js.Asm.StructuredAsm.emitWithSites (Js.Asm.Backend.current ()) cfg
            let addr = int64 (writeCodeWithSites jit bytes sites)
            cache.Add(key, addr)
            if trace then eprintfn "[tier-helper] bytes=%d %A" bytes.Length key
            addr

/// Compile only the selected FuncDef/continuation, never its containing script.
/// The isolated module returns its single entry as an escaping closure. Its
/// main is not executed; publish the native JS entry, not the module trampoline.
/// Runs off-thread-safe HL/IC/CPS/Linearity/Lower/codegen under `hlCompileLock`
/// (independent of BaselineV4's `compileLock`) and returns a main-thread publisher
/// that writes executable code and registers blocks.
let private preparePageTierCode
    (jit: JitCompiler)
    (heapBase: int64)
    (arity: int)
    (witness: int64 option)
    (checkGeneration: unit -> bool)
    (produce: unit -> Result<HL.Module * string, string>)
    : Result<Js.Compile.BaselineV4.PreparedTierPublish, string> =
    lock Js.Compile.BaselineV4.hlCompileLock (fun () ->
        if not (checkGeneration ()) then
            Error "stale tier generation"
        else
            let stamp () = if witness.IsSome then System.Diagnostics.Stopwatch.GetTimestamp() else 0L
            // Attribute only this compiler thread, not concurrent page or worker activity.
            let jitStart = if witness.IsSome then System.Runtime.JitInfo.GetCompilationTime(true) else TimeSpan.Zero
            let allocStart = if witness.IsSome then GC.GetAllocatedBytesForCurrentThread() else 0L
            let start = stamp ()
            match produce () with
            | Error reason -> Error reason
            | Ok (prog, sourceLabel) ->
                if not (checkGeneration ()) then
                    Error "stale tier generation"
                else
                    // Use a local scratch ShapeRegistry so background compilation never mutates
                    // Js.Object.Shape.registry or races with native Context ShapeCount updates.
                    let scratchShapes = Js.Object.Shape.ShapeRegistry()
                    let prog = Js.Compile.HlIcSeed.seedHotModule scratchShapes prog
                    if not (checkGeneration ()) then
                        Error "stale tier generation"
                    else
                        Js.Compile.JsIRToHL.ensureTierEnvBuiltinFacts ()
                        configureJsLoweringForPageTier heapBase
                        let contract = ProgramOptimizationContract.openWorld
                        let prepared = stamp ()
                        let cfg = Pipeline.compileToCfg prog
                        let builtCfg = stamp ()
                        let cps = Pipeline.compileCfg cfg
                        let builtCps = stamp ()
                        let linear = Linearity.linearizeProgramWithOptimizationContract contract cps
                        let linearized = stamp ()
                        let low, slots =
                            LowerToLowIR.isolatedProgramTables (fun () ->
                                let lowered = LowerToLowIR.lowerProgramWithOptimizationContract contract linear true false
                                lowered, LowerToLowIR.getLinearityFuncTableIndices())
                        let lowered = stamp ()
                        if not (checkGeneration ()) then
                            Error "stale tier generation"
                        else
                            let hasEnvBuiltin (body: Low.Expr) =
                                let mutable found = false
                                let work = System.Collections.Generic.Stack<Low.Expr>()
                                work.Push body
                                while not found && work.Count > 0 do
                                    let node = work.Pop()
                                    match node with
                                    | Low.LetPrim(_, prim, _, _) ->
                                        match Low.primopBuiltinName prim with
                                        | Some ("baseline_env_slot_get" | "baseline_env_slot_set" | "baseline_closure_env") -> found <- true
                                        | _ -> ()
                                    | _ -> ()
                                    if not found then Low.iterExprSteps work.Push node
                                found
                            let entryLabelOpt =
                                if Map.containsKey sourceLabel slots then Some sourceLabel
                                elif slots.Count = 1 then slots |> Map.toSeq |> Seq.tryHead |> Option.map fst
                                else None
                            match entryLabelOpt with
                            | Some entryLabel ->
                                let entry = low.Functions |> List.find (fun f -> f.Name = entryLabel)
                                let frame = sprintf "this=%b env=%b direct=%b params=%d args=%d"
                                                entry.ThisParam entry.EnvParam entry.DirectCallAbi entry.Params.Length arity
                                let expected = arity + 1 + (if entry.EnvParam then 1 else 0)
                                let mutable readsEnv = false
                                if entry.EnvParam && entry.ThisParam && entry.Params.Length = expected then
                                    let env = entry.Params.[1]
                                    Low.iterRegisters (fun r -> if r = env then readsEnv <- true) entry.Body
                                if readsEnv || entry.DirectCallAbi || not entry.ThisParam || entry.Params.Length <> expected then
                                    Error (sprintf "%s: incompatible lowered closure frame (%s readsEnv=%b)" sourceLabel frame readsEnv)
                                elif low.Functions |> List.exists (fun f -> f.Name <> entryLabel && hasEnvBuiltin f.Body) then
                                    Error (sprintf "%s: env slot builtin escaped tier entry" sourceLabel)
                                else
                                    let functions =
                                        low.Functions |> List.map (fun f ->
                                            if f.Name = entryLabel then baselineCallableEntry witness f
                                            elif Map.containsKey f.Name slots then wrapEscapingChildEntry f
                                            else f)
                                    let program = { low with Functions = functions }
                                    let bytes, patches, labels =
                                        withSharedRoutines (internPageRoutine jit witness.IsSome) (fun () ->
                                            compileProgramToBytesWithSites (Js.Asm.Backend.current ()) (getBuiltinRegistry()) program true)
                                    if not (checkGeneration ()) then
                                        Error "stale tier generation"
                                    else
                                        let offset = Map.find entryLabel labels
                                        if witness.IsSome then
                                            let finished = stamp ()
                                            let us a b = (b - a) * 1000000L / System.Diagnostics.Stopwatch.Frequency
                                            let allocated = GC.GetAllocatedBytesForCurrentThread() - allocStart
                                            let clrUs = (System.Runtime.JitInfo.GetCompilationTime(true) - jitStart).Ticks / 10L
                                            eprintfn "[tier-compile] %s prepare=%dus cfg=%dus cps=%dus linear=%dus lower=%dus codegen=%dus total=%dus bytes=%d clr=%dus alloc=%d"
                                                sourceLabel (us start prepared) (us prepared builtCfg) (us builtCfg builtCps)
                                                (us builtCps linearized) (us linearized lowered) (us lowered finished)
                                                (us start finished) bytes.Length clrUs allocated
                                        Ok (fun () ->
                                            if witness.IsSome then eprintfn "[tier-frame] %s %s" sourceLabel frame
                                            let addr = int64 (writeCodeWithSites jit bytes patches)
                                            registerCodeBlock addr bytes.Length labels
                                            registerExternalPerfMapCodeBlock addr bytes.Length (Map.ofList [sourceLabel, offset])
                                            for KeyValue(lbl, ftIdx) in slots do
                                                match Map.tryFind lbl labels with
                                                | Some lblOffset -> Js.Runtime.FuncTable.patch ftIdx (addr + int64 lblOffset)
                                                | None -> ()
                                            addr + int64 offset)
                            | None -> Error (sprintf "%s: missing escaping tier entry in %d slots" sourceLabel slots.Count))

let mutable private suppressPageTieringDepth = 0

let withPageTieringSuppressed (f: unit -> 'T) : 'T =
    suppressPageTieringDepth <- suppressPageTieringDepth + 1
    try f ()
    finally suppressPageTieringDepth <- suppressPageTieringDepth - 1

let private pageTieringDisabledByKillswitch () =
    match Environment.GetEnvironmentVariable "JS_HOT_TIER" with
    | "0" | "false" | "False" | "FALSE" -> true
    | _ -> false

let private pageTieringOptIn () =
    match Environment.GetEnvironmentVariable "JS_HOT_TIER" with
    | "1" | "true" | "True" | "TRUE" -> true
    | _ -> false

let private isBootstrapOrSnapshotContext () =
    suppressPageTieringDepth > 0
    || not (String.IsNullOrEmpty(Environment.GetEnvironmentVariable "JS_SNAPSHOT_SAVE"))
    || Js.Runtime.Builtins.noCollectionScopeLabel () <> "<none>"
    || Js.Runtime.Context.contextPtr = 0n
    || Js.Runtime.Heap.globalHeap.IsNone
    || not (Js.Runtime.BuiltinRegistry.isBuiltin "obj_create_default")

let private preInternJsIrToHlFixedStrings () =
    for s in [ "undefined"; "object"; "boolean"; "number"; "string"; "function"; "symbol"
               "length"; "name"; "ReferenceError"; "message"; "delete" ] do
        Js.Runtime.NameSymbols.internName s |> ignore

let private pageTiering jit : Js.Compile.BaselineV4.TieringOptions option =
    if pageTieringDisabledByKillswitch () || isBootstrapOrSnapshotContext () then
        None
    else
        let threshold name defaultValue =
            match Environment.GetEnvironmentVariable name with
            | null | "" -> defaultValue
            | raw ->
                match Int32.TryParse raw with
                | true, n when n > 0 -> n
                | true, _ -> 0
                | false, _ -> defaultValue
        // Avoid compiling short initialization bursts that finish before publication.
        let defaultCall, defaultBackedge = if pageTieringOptIn () then 8000, 32000 else 0, 0
        let calls, backedges = threshold "JS_HOT_CALL" defaultCall, threshold "JS_HOT_BACKEDGE" defaultBackedge
        if calls = 0 && backedges = 0 then None
        else
            configureIndirectCallSafety jit
            preInternJsIrToHlFixedStrings ()
            Some { CallThreshold = calls; BackedgeThreshold = backedges
                   Trace = Environment.GetEnvironmentVariable "JS_TIER_TRACE" = "1"
                   PrepareFunction = fun heapBase fn allowedGlobals localEnvs parentEnvs witness checkGen ->
                        preparePageTierCode jit heapBase fn.Parameters.Length witness checkGen (fun () -> Js.Compile.JsIRToHL.tryCompileTierFunctionWithEnvs allowedGlobals localEnvs parentEnvs fn)
                   PrepareLoop = fun heapBase fn loop locals allowedGlobals localEnvs parentEnvs witness checkGen ->
                        let arity = locals.Length + (if Map.isEmpty localEnvs then 0 else 1)
                        preparePageTierCode jit heapBase arity witness checkGen (fun () -> Js.Compile.JsIRToHL.tryCompileTierLoopWithEnvs allowedGlobals localEnvs parentEnvs fn loop locals) }

let private compileBaselineV4
    (jit: JitCompiler)
    (compileShapes: Js.Object.Shape.ShapeRegistry)
    (deferFunctionBodies: bool)
    (tiering: Js.Compile.BaselineV4.TieringOptions option)
    (program: Js.Lang.Ast.Program)
    : nativeint =
    Js.Compile.BaselineV4.drainCompletedPageTiers ()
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
    let result, b4CompileTicks, syncShapeTicks, addr, writeTicks =
        lock Js.Compile.BaselineV4.compileLock (fun () ->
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
            let addr, writeTicks =
                measureCompileTicks profileEnabled (fun () ->
                    logCodeHash result.Code result.Sites
                    jit.WriteCodeWithSites(result.Code, result.Sites))
            result, b4CompileTicks, syncShapeTicks, addr, writeTicks)
    let emitMs = sw.ElapsedMilliseconds - lowerMs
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
    if profileEnabled || System.Environment.GetEnvironmentVariable("JS_TIER_TRACE") = "1" then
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
        // Frame: a counted GC root record [FP-24] = previous root chain, [FP-16] = 1,
        // [FP-8] = the SyntaxError thrower (caller slot 3); [FP-32] = previous count.
        let a = Masm.Asm()
        let spill = ctxMem ContextOffsets.GcRootSpillBase
        let count = ctxMem ContextOffsets.GcRootSpillCount
        a.Enter()
        a.AdjustSp(-32)
        // Root the SyntaxError thrower across managed compilation. Do not wrap
        // evaluation in a new exception handler, checkpoint or execution budget.
        a.Ld(Reg.R2, inSlot 3)
        a.St(fpMem -8, Reg.R2)
        a.MovI(Reg.R2, 1L)
        a.St(fpMem -16, Reg.R2)
        a.Ld(Reg.R1, spill)
        a.St(fpMem -24, Reg.R1)
        a.Lea(Reg.R1, fpMem -24)
        a.St(spill, Reg.R1)
        a.Ld(Reg.R1, count)
        a.St(fpMem -32, Reg.R1)
        a.St(count, Reg.R2)
        a.Ld(Reg.R1, inSlot 0)
        a.Ld(Reg.R2, inSlot 1)
        a.Ld(Reg.R6, inSlot 2)
        a.CallJit(compileAddr, [ Reg.R1; Reg.R2; Reg.R6 ])
        a.Ld(Reg.R2, fpMem -24)
        a.St(spill, Reg.R2)
        a.Ld(Reg.R2, fpMem -32)
        a.St(count, Reg.R2)
        let failed = a.NewLabel()
        let finish = a.NewLabel()
        a.Branch(CZero jsResult, failed)
        // The compiled script's entry is a native function taking the context.
        a.Lea(JitConvention.entryContext (), Mem.at heapBase -ContextSize)
        a.Emit(Masm.alignSp ())
        a.CallReg jsResult
        a.Mov(jsResult, Abi.ret ())
        a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)
        a.Jump(finish)
        // Compilation failed: call the thrower (fn_apply(thrower, undefined, undefined)).
        a.Bind failed
        a.MovI(Reg.R2, int64 Js.Value.Tagged.jsUndefined)
        a.Ld(Reg.R1, fpMem -8)
        a.CallJit(Js.Runtime.BuiltinRegistry.getAddress "fn_apply", [ Reg.R1; Reg.R2; Reg.R2 ])
        a.Bind finish
        a.Leave()
        a.Ret()
        let addr, _ = writeAsm jit a
        Js.Runtime.BuiltinRegistry.registerByAddress name addr 4


/// Bounded runtime script cache (new Function & indirect eval), scoped per (heap, jit)
/// so compiled code only reuses permanent-space / shape / JIT pointers from the same world.
let private runtimeScriptCache =
    System.Runtime.CompilerServices.ConditionalWeakTable<obj, JitCompiler * System.Collections.Concurrent.ConcurrentDictionary<string, int64>>()

let private tryGetRuntimeScriptCache (heapObj: obj) (jit: JitCompiler) : System.Collections.Concurrent.ConcurrentDictionary<string, int64> =
    lock runtimeScriptCache (fun () ->
        match runtimeScriptCache.TryGetValue heapObj with
        | true, (cachedJit, dict) when obj.ReferenceEquals(cachedJit, jit) -> dict
        | true, _ ->
            runtimeScriptCache.Remove heapObj |> ignore
            let dict = System.Collections.Concurrent.ConcurrentDictionary<string, int64>()
            runtimeScriptCache.Add(heapObj, (jit, dict))
            dict
        | _ ->
            let dict = System.Collections.Concurrent.ConcurrentDictionary<string, int64>()
            runtimeScriptCache.Add(heapObj, (jit, dict))
            dict)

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

let private dynamicFunctionCacheKey (req: DynamicFunctionRequest) (scopeCount: int) =
    let paramKey =
        match req.ParameterText with
        | Some text -> "T:" + text
        | None -> "N:" + String.concat "\u0000" req.Names
    sprintf "fn|%b|%d|%s|%s|%s" req.IsAsync scopeCount req.Name paramKey req.Body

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
    let stackHash = Js.Runtime.Builtins.hashPropertyName "stack"
    let headerBytes = nativeint (Marshal.SizeOf<ShapeHeader>())
    let descriptorBytes = nativeint (Marshal.SizeOf<PropDescriptor>())
    let slotOffset = int (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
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
                        // A flagged own data property can live in the template's shape.
                        // ShapeBlock's field loads are QuoteLang markers, not managed reads.
                        let shapeTableAddr = readCtx64 (int ContextOffsets.ShapeTableBase)
                        let firstBlock = ShapeTable(shapeTableAddr).Block(int64 (uint32 shapeId >>> 8)).RawNative
                        let mutable remaining = if shapeTableAddr = 0L then 0 else Marshal.ReadInt32(firstBlock)
                        let mutable desc = firstBlock + headerBytes
                        let mutable slotInBlock = 0
                        while remaining > 0 && not stackUpdated do
                            if slotInBlock = MaxPropsPerBlock then
                                // The reserved descriptor links to the next block.
                                desc <- nativeint (Marshal.ReadInt64(desc)) + headerBytes
                                slotInBlock <- 0
                            if Marshal.ReadInt64(desc) = stackHash then
                                let slot = Marshal.ReadInt32(desc, slotOffset) &&& 0xFFFF
                                if slot < cap then
                                    Marshal.WriteInt32(propsPtr + 4n + nativeint (slot * 4), stackVal.Bits)
                                    stackUpdated <- true
                            desc <- desc + descriptorBytes
                            slotInBlock <- slotInBlock + 1
                            remaining <- remaining - 1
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
                let cache = tryGetRuntimeScriptCache heap jit
                let key = dynamicFunctionCacheKey dynamicFunction (int scopeCount)
                match cache.TryGetValue key with
                | true, addr -> addr
                | _ ->
                    let program = dynamicFunctionProgram (int scopeCount)
                    let ast = Js.Lang.Ast.prepareEvalProgram Js.Lang.Parser.parseDeferredBody false false program
                    let addr = compileRuntimeScript jit dynamicFunction.Body ast false (baselineV4DeferBodiesForSourceLength dynamicFunction.Body.Length)
                    if addr <> 0L && cache.Count < 256 then
                        cache.TryAdd(key, addr) |> ignore
                    addr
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
                if direct = 0L then
                    let cache = tryGetRuntimeScriptCache heap jit
                    let key = sprintf "ev|%b|%s" (strict <> 0L) source
                    match cache.TryGetValue key with
                    | true, addr -> addr
                    | _ ->
                        let parsed = Js.Lang.Parser.parseEval (strict <> 0L) source
                        let ast = Js.Lang.Ast.prepareEvalProgram Js.Lang.Parser.parseDeferredBody false (strict <> 0L) parsed
                        let addr = compileRuntimeScript jit source ast false (baselineV4DeferBodiesForSourceLength source.Length)
                        if addr <> 0L && cache.Count < 256 then
                            cache.TryAdd(key, addr) |> ignore
                        addr
                else
                    let parsed = Js.Lang.Parser.parseEval (strict <> 0L) source
                    let ast = Js.Lang.Ast.prepareEvalProgram Js.Lang.Parser.parseDeferredBody true (strict <> 0L) parsed
                    compileRuntimeScript jit source ast true (baselineV4DeferBodiesForSourceLength source.Length)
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

/// Throw the value in `jsResult` from a stub with a frame (enterFrame, the caller's R3
/// saved at [FP-8]). With a catch frame linked: unlink it, publish the exception, and
/// resume at its handler with its frame pointer and SP = the catch frame. Without one:
/// publish the exception and return to managed code from the JIT entry frame recorded
/// in the context (restoring the managed-preserved registers), or, with no entry frame,
/// return from this stub. `onUncaught` runs first on the no-handler path.
let private emitStubThrow (a: Masm.Asm) (onUncaught: unit -> unit) =
    let handlerChain = ctxMem ContextOffsets.ExceptionHandlerChain
    let exceptionValue = ctxMem ContextOffsets.ExceptionValue
    a.St(ctxMem ContextOffsets.AllocPtr, allocPtr)
    let uncaught = a.NewLabel()
    a.Ld(Reg.R2, handlerChain)
    a.Branch(CZero Reg.R2, uncaught)
    a.Ld(Reg.R8, Mem.at Reg.R2 JitConvention.CatchFrame.handlerSlot)
    a.Ld(Reg.R9, Mem.at Reg.R2 JitConvention.CatchFrame.prevSlot)
    a.St(handlerChain, Reg.R9)
    a.St(exceptionValue, jsResult)
    a.Ld(Reg.R3, fpMem -8)
    a.Ld(Reg.FP, Mem.at Reg.R2 JitConvention.CatchFrame.savedFramePtrSlot)
    a.Mov(Reg.SP, Reg.R2)
    a.JumpReg Reg.R8
    // No handler. Keep diagnostics in pinned memory; do not bounce back into
    // managed code from page JS just to report an uncaught throw.
    a.Bind uncaught
    onUncaught ()
    a.St(exceptionValue, jsResult)
    let noEntry = a.NewLabel()
    a.Ld(Reg.R6, ctxMem ContextOffsets.EntryRBP)
    a.Branch(CZero Reg.R6, noEntry)
    a.Mov(Reg.FP, Reg.R6)
    for bytes in JitConvention.Frame.restoreManagedPreservedFromBytes Reg.FP do
        a.Emit bytes
    a.Mov(Abi.ret (), jsResult)
    a.Leave()
    a.Ret()
    // No JIT entry frame is active; restore and return directly.
    a.Bind noEntry
    a.Ld(Reg.R3, fpMem -8)
    a.Leave()
    a.Ret()

/// Initialize TypeError throw infrastructure
/// Creates a pure native JIT stub that selects a pre-built TypeError object
/// (null vs undefined message), then performs ThrowWithUnwind.
let initTypeErrorThrow (jit: JitCompiler) =
    // Called with caller slot 0 = original tagged value (null/undefined).
    // This stub NEVER RETURNS to its caller normally: it unwinds to a catch handler,
    // returns from the JIT entry frame, or (no entry) returns the error.
    let a = Masm.Asm()
    a.Enter()
    a.AdjustSp(-16)
    a.St(fpMem -8, Reg.R3)

    // Diagnostic: save the return address to diagBuf
    a.Ld(Reg.R1, fpMem 8)
    a.MovI(Reg.R2, int64 Js.IR.LowCodeGen.typeErrorDiagRetAddrAddr)
    a.St(Mem.at Reg.R2 0, Reg.R1)
    // Diagnostic: save the active baseline function table slot at the throw
    // site before catch handlers can run user JS and overwrite the context.
    a.Ld(Reg.R1, ctxMem ContextOffsets.CurrentBaselineFtIdx)
    a.MovI(Reg.R2, int64 Js.IR.LowCodeGen.typeErrorDiagFtIdxAddr)
    a.St(Mem.at Reg.R2 0, Reg.R1)
    // Raw diagnostic counter (no managed callback - just a memory increment)
    a.MovI(Reg.R2, int64 Js.IR.LowCodeGen.typeErrorDiagCountPtr)
    a.Bump(Mem.at Reg.R2 0, 1L)

    // --- Phase 1: Capture stack & clone a fresh TypeError object ---
    // engineTypeError(stackPointer, isNull)
    a.St(ctxMem ContextOffsets.AllocPtr, allocPtr)
    a.Ld(Reg.R1, inSlot 0)
    a.AndI(Reg.R1, 7L)
    a.Emit(Masm.setCond (CCmp(Eq, W64, Reg.R1, Imm 2L)) (Abi.arg 1))  // tag 2 = null
    a.Mov(Abi.arg 0, Reg.SP)
    a.NativeCallSlot(Reg.R3, Js.Runtime.FuncTable.engineTypeErrorImportKey, engineTypeErrorCallbackPtr ())
    a.Mov(jsResult, Abi.ret ())
    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)

    // --- Phase 2: ThrowWithUnwind (jsResult = exception value) ---
    emitStubThrow a (fun () ->
        a.MovI(Reg.R2, int64 Js.IR.LowCodeGen.typeErrorAbortCountPtr)
        a.Bump(Mem.at Reg.R2 0, 1L))

    let funcAddr, _ = writeAsm jit a
    Js.IR.LowCodeGen.setTypeErrorThrow funcAddr

/// Initialize RangeError throw infrastructure for native runtime builtins: one
/// no-argument thrower per pre-built RangeError (TypedPtr.PrebuiltRangeError), each
/// raising its own message.
let initRangeErrorThrow (jit: JitCompiler) =
    let emitThrower (name: string) (index: int64) =
        let a = Masm.Asm()
        a.Enter()
        a.AdjustSp(-16)
        a.St(fpMem -8, Reg.R3)
        // RangeErrorValue holds the array of pre-built errors (TypedPtr.PrebuiltRangeError):
        // element `index`, a 32-bit reference (zero-extended: a heap reference has tag 0).
        // Before the runtime has built it (start-up), the pre-built TypeError.
        let noRangeErrors = a.NewLabel()
        let haveError = a.NewLabel()
        a.Ld(jsResult, ctxMem ContextOffsets.RangeErrorValue)
        a.Branch(CZero jsResult, noRangeErrors)
        a.Ld32(jsResult, Mem.idx heapBase jsResult 1 (int (Js.QuoteLang.TypedPtr.Offsets.ArrayData + index * 4L)))
        a.Jump(haveError)
        a.Bind noRangeErrors
        a.Ld(jsResult, ctxMem ContextOffsets.TypeErrorUndefinedValue)
        a.Bind haveError
        emitStubThrow a ignore
        let funcAddr, _ = writeAsm jit a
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
                let backend = Js.Asm.Backend.current ()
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
            if profileEnabled || System.Environment.GetEnvironmentVariable("JS_TIER_TRACE") = "1" then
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
        let checkpointAddr () = Js.Runtime.BuiltinRegistry.getAddress "microtask_checkpoint"
        let handler = ctxMem ContextOffsets.ExceptionHandlerChain
        let exn = ctxMem ContextOffsets.ExceptionValue
        let spill = ctxMem ContextOffsets.GcRootSpillBase
        let spillCount = ctxMem ContextOffsets.GcRootSpillCount
        let allocMem = ctxMem ContextOffsets.AllocPtr
        let baselineFt = ctxMem ContextOffsets.CurrentBaselineFtIdx
        let baselineSite = ctxMem ContextOffsets.CurrentBaselineSite
        let undefinedBits = int64 Js.Value.Tagged.jsUndefined
        // Frame (FP-relative, identical on every target):
        //   -8..-40   saved R3, R12, R13, R14, R15
        //   -48       the timeout token (untraced)
        //   -128      a catch record (fields 0..72; the unwinder resumes with SP here):
        //             0 previous handler, 8 handler, 16 saved FP, 24 root chain,
        //             32/40/48 saved R13/R14/R15, 56 handler, 64/72 baseline markers
        //   -152      a counted root frame: [-152] previous chain, [-144] = 1,
        //             [-136] the factory, later the result
        //   -160      state (untraced): 0=no scope, 1=script, 2=checkpoint after
        //             failure, 3=checkpoint after success
        let frameBytes = 160
        let saved = [ Reg.R3; Reg.R12; Reg.R13; Reg.R14; Reg.R15 ]
        let savedSlot i = fpMem (-8 - 8 * i)
        let token = fpMem -48
        let recordBase = -128
        let record field = fpMem (recordBase + field)
        let rootLink = -152
        let rootValue = fpMem -136
        let state = fpMem -160
        let a = Masm.Asm()
        let resetSp () =
            a.Mov(Reg.SP, Reg.FP)
            a.AdjustSp(-frameBytes)
        let setState (v: int64) =
            a.MovI(Reg.R2, v)
            a.St(state, Reg.R2)
        let restoreHandlerAndMarkers () =
            a.Ld(Reg.R2, record 0)
            a.St(handler, Reg.R2)
            a.Ld(allocPtr, allocMem)
            a.Ld(Reg.R2, record 64)
            a.St(baselineFt, Reg.R2)
            a.Ld(Reg.R2, record 72)
            a.St(baselineSite, Reg.R2)
        // Root chain := `link`; count := link = 0 ? 0 : [link + 8].
        let restoreRootChain (link: Reg) =
            a.St(spill, link)
            a.Zero Reg.R9
            a.SkipIf(CZero link, fun () -> a.Ld(Reg.R9, Mem.at link 8))
            a.St(spillCount, Reg.R9)
        a.Enter()
        a.AdjustSp(-frameBytes)
        saved |> List.iteri (fun i r -> a.St(savedSlot i, r))
        a.Ld(Reg.R2, inSlot 1)
        a.St(rootValue, Reg.R2)
        a.MovI(Reg.R2, 1L)
        a.St(fpMem (rootLink + 8), Reg.R2)
        a.Ld(Reg.R1, spill)
        a.St(fpMem rootLink, Reg.R1)
        a.Lea(Reg.R1, fpMem rootLink)
        a.St(spill, Reg.R1)
        a.St(spillCount, Reg.R2)
        setState 0L
        let resolveFailed = a.NewLabel()
        match resolveAddr with
        | Some addr ->
            a.Ld(Reg.R1, inSlot 0)
            a.CallJit(addr, [ Reg.R1 ])
            a.Mov(Reg.R15, jsResult)
            a.Branch(CZero Reg.R15, resolveFailed)
        | None -> ()
        a.CallJit(beginAddr, [])
        a.St(token, jsResult)
        setState 1L
        match resolveAddr with
        | Some _ ->
            // The resolver returns token+1; zero is the failure sentinel.
            a.Mov(Reg.R1, Reg.R15)
            a.SubI(Reg.R1, 1L)
            a.ShlI(Reg.R1, 3)
            a.OrI(Reg.R1, 1L)
            a.CallJit(compileAddr, [ Reg.R1 ])
        | None ->
            a.Ld(Reg.R1, inSlot 0)
            a.CallJit(compileAddr, [ Reg.R1 ])
        a.Mov(Reg.R15, jsResult)
        a.Bind resolveFailed
        // Link the catch record.
        let catchLbl = a.NewLabel()
        a.Ld(Reg.R2, handler)
        a.St(record 0, Reg.R2)
        a.LeaLabel(Reg.R1, catchLbl)
        a.St(record 8, Reg.R1)
        a.St(record 56, Reg.R1)
        a.St(record 16, Reg.FP)
        a.Ld(Reg.R2, spill)
        a.St(record 24, Reg.R2)
        for i in 2 .. 4 do
            a.Ld(Reg.R2, savedSlot i)
            a.St(record (32 + 8 * (i - 2)), Reg.R2)
        a.Ld(Reg.R2, baselineFt)
        a.St(record 64, Reg.R2)
        a.Ld(Reg.R2, baselineSite)
        a.St(record 72, Reg.R2)
        a.Zero Reg.R2
        a.St(exn, Reg.R2)
        a.Lea(Reg.R2, fpMem recordBase)
        a.St(handler, Reg.R2)
        let failed = a.NewLabel()
        let failureCheckpoint = a.NewLabel()
        let exitLbl = a.NewLabel()
        a.Branch(CZero Reg.R15, failed)
        // Run the script: a native entry taking the context.
        // Keep the outer entry, handler, root chain, and allocator live.
        a.Lea(JitConvention.entryContext (), Mem.at heapBase -ContextSize)
        a.Emit(Masm.alignSp ())
        a.CallReg Reg.R15
        a.Mov(jsResult, Abi.ret ())
        resetSp ()
        if checkpoint then
            a.Ld(allocPtr, allocMem)
            // Keep the completion rooted while the checkpoint can collect.
            a.St(rootValue, jsResult)
            setState 3L
            a.CallJit(checkpointAddr (), [])
            a.Ld(jsResult, rootValue)
        restoreHandlerAndMarkers ()
        a.Jump(exitLbl)

        // Compilation failed: call the factory (fn_apply(factory, undefined, undefined)).
        a.Bind failed
        a.Ld(Reg.R1, rootValue)
        a.MovI(Reg.R2, undefinedBits)
        a.CallJit(fnApplyAddr, [ Reg.R1; Reg.R2; Reg.R2 ])
        a.St(exn, jsResult)
        a.MovI(jsResult, undefinedBits)
        restoreHandlerAndMarkers ()
        a.Jump(failureCheckpoint)

        // A throw abandons frames below this record; restore the published
        // root chain and handler from the record, not from abandoned frames.
        // Entered with SP = the record.
        a.Bind catchLbl
        a.Ld(Reg.FP, Mem.at Reg.SP 16)
        a.Ld(heapBase, Mem.at Reg.SP 40)
        a.Ld(Reg.R13, Mem.at Reg.SP 32)
        a.Ld(Reg.R15, Mem.at Reg.SP 48)
        resetSp ()
        if checkpoint then
            // A checkpoint failure must not replace the original script throw.
            a.Ld(Reg.R2, state)
            a.SkipIf(CCmp(Ne, W64, Reg.R2, Imm 2L), fun () -> a.Ld(jsResult, rootValue))
        a.St(exn, jsResult)
        a.St(allocMem, allocPtr)
        a.Ld(Reg.R2, record 24)
        restoreRootChain Reg.R2
        a.Ld(Reg.R2, record 0)
        a.St(handler, Reg.R2)
        a.Ld(Reg.R2, record 64)
        a.St(baselineFt, Reg.R2)
        a.Ld(Reg.R2, record 72)
        a.St(baselineSite, Reg.R2)
        a.MovI(jsResult, undefinedBits)
        a.Bind failureCheckpoint
        if checkpoint then
            // Only an owned script scope gets a checkpoint. Save the original
            // exception in the counted root and clear the context for jobs.
            a.Ld(Reg.R2, state)
            a.SkipIf(CCmp(Ne, W64, Reg.R2, Imm 1L), fun () ->
                a.Ld(Reg.R2, exn)
                a.St(rootValue, Reg.R2)
                a.Zero Reg.R2
                a.St(exn, Reg.R2)
                setState 2L
                // Reinstall the same handler for a throw from a microtask.
                a.Lea(Reg.R2, fpMem recordBase)
                a.St(handler, Reg.R2)
                resetSp ()
                a.Ld(allocPtr, allocMem)
                a.CallJit(checkpointAddr (), [])
                a.Ld(Reg.R2, rootValue)
                a.St(exn, Reg.R2)
                a.Ld(Reg.R2, record 0)
                a.St(handler, Reg.R2)
                a.MovI(jsResult, undefinedBits))

        a.Bind exitLbl
        // Preserve the returned JS value in the counted root while cleanup runs.
        // ExceptionValue is itself a context root. The token is never traced.
        a.St(rootValue, jsResult)
        a.Ld(Reg.R2, state)
        a.SkipIf(CZero Reg.R2, fun () ->
            resetSp ()
            a.Ld(Reg.R1, token)
            a.CallJit(endAddr, [ Reg.R1 ]))
        a.Ld(jsResult, rootValue)
        a.Ld(Reg.R2, fpMem rootLink)
        restoreRootChain Reg.R2
        saved |> List.iteri (fun i r -> a.Ld(r, savedSlot i))
        a.Ld(allocPtr, allocMem)
        a.Leave()
        a.Ret()
        let addr, _ = writeAsm jit a
        Js.Runtime.BuiltinRegistry.registerByAddress builtinName addr 2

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
    let backend = Js.Asm.Backend.current ()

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
    let (code, sites, labels) = compileProgramToBytesWithSites backend builtins lowProg false
    let baseAddr = writeCodeWithSites jit code sites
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
    let backend = Js.Asm.Backend.current ()
    let intrinsic = createObjSetPropBuiltin ctxAddr
    let prog : HL.Module = {
        Main = HL.LetRec([(intrinsic.NameId, HL.Params.plain intrinsic.Parameters, None, intrinsic.Body)],
                         HL.Return [HL.Const 0L])
    }
    let cpsProg = Pipeline.compile prog
    let linearProg = Linearity.linearizeProgram cpsProg
    let lowProg = LowerToLowIR.lowerProgram linearProg false false
    let builtins = getBuiltinRegistry()
    let (code, sites, labels) = compileProgramToBytesWithSites backend builtins lowProg false
    let baseAddr = writeCodeWithSites jit code sites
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
    let backend = Js.Asm.Backend.current ()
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
    let (code, sites, labels) = compileProgramToBytesWithSites backend registry lowProg false
    let tCodegen = sw.ElapsedMilliseconds
    let codeBase = writeCodeWithSites jit code sites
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
    let backend = Js.Asm.Backend.current ()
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
    let (code, sites, labelOffsets) = Js.IR.LowCodeGen.compileProgramToBytesWithSites backend registry lowProg false
    let tCodegen = sw.ElapsedMilliseconds
    let codeBase = writeCodeWithSites jit code sites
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

// ---- JS-convention adapters ------------------------------------------------
//
// An adapter is entered with the JS calling convention (this, argument count and
// arguments in the caller-pushed slots, JitConvention.Frame) and calls a builtin
// with the internal convention. Frame: enterFrame, then 16 bytes holding the
// caller's R13 at [FP-8] (raw builtins may clobber it).

let private undefinedBits = int64 Js.Value.Tagged.jsUndefined
let private jsThis = fpMem JitConvention.Frame.thisSlot
let private jsArgCount = fpMem JitConvention.Frame.argCountSlot
let private jsArg (i: int) = fpMem (JitConvention.Frame.argSlot i)

let private adapterEnter (a: Masm.Asm) =
    a.Enter()
    a.AdjustSp(-16)
    a.St(fpMem -8, Reg.R13)

let private adapterLeave (a: Masm.Asm) =
    a.Leave()
    a.Ret()

/// dst := JS argument `index`, or undefined when the caller passed fewer.
/// Clobbers R1 (dst must not be R1).
let private loadJsArgOrUndefined (a: Masm.Asm) (index: int) (dst: Reg) =
    a.Ld(Reg.R1, jsArgCount)
    a.MovI(dst, undefinedBits)
    a.SkipIf(CCmp(Le, W64, Reg.R1, Imm(int64 index)), fun () -> a.Ld(dst, jsArg index))

/// Raw builtin call from an adapter: the allocation pointer is reloaded from the
/// context before and published after; the builtin's 32-bit result is sign-extended
/// into jsResult; R13 is restored.
let private adapterRawCallWith (r13Slot: int) (a: Masm.Asm) (addr: int64) (args: Reg list) =
    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)
    a.CallJit(addr, args)
    a.Emit(Masm.extend true W32 jsResult jsResult)
    a.Ld(Reg.R13, fpMem r13Slot)
    a.St(ctxMem ContextOffsets.AllocPtr, allocPtr)

let private adapterRawCall (a: Masm.Asm) (addr: int64) (args: Reg list) = adapterRawCallWith -8 a addr args

/// Write a finished adapter with a perf-map symbol.
let private writeExternalPerfMappedAsm (jit: JitCompiler) label (a: Masm.Asm) =
    let addr, code = writeAsm jit a
    registerExternalPerfMapCodeBlock addr code.Length (Map.ofList [ label, 0 ])
    addr

/// Register-only fast lookup of an own named shape property on a plain JS object
/// (tag=2, HiddenSlots=0, non-Proxy, Block-0 PropCount <= MaxPropsPerBlock) with a
/// non-large HeapString key (tag=1).
/// Inputs: R7 = obj (tagged), R6 = key (tagged), heapBase.
/// Preserves R7, R6, R3, FP, R12..R15. Clobbers R0, R1, R2, R8..R11.
/// Branches to `found` (then use emitLoadMatchedPlainSlotFromDescriptor: R2 = the
/// descriptor, R1 = props), `slow`, or `notFound`; falls through on a pass-2 miss
/// (callers bind `notFound` right after).
let private emitPlainObjOwnShapePropLookup (a: Masm.Asm) (requireNoDynMap: bool) (found: Masm.Label) (notFound: Masm.Label) (slow: Masm.Label) =
    let flagsOffset = int (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let propCountOffset = int (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeHeaderSize = int (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descNameStrOffset = int (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let maxPropsPerBlock = int64 MaxPropsPerBlock
    // R8 = uint32 obj; R9 = uint32 key; both non-zero heap references.
    for (dst, src) in [ (Reg.R8, Reg.R7); (Reg.R9, Reg.R6) ] do
        a.Mov32(dst, src)
        a.Branch(CZero dst, slow)
        a.Branch(CTest(false, W64, dst, Imm 7L), slow)
    // objAbs = R8 + heapBase: require tag=2 (non-forwarded object) and HiddenSlots == 0.
    a.AddR(Reg.R8, heapBase)
    a.Ld8(Reg.R0, Mem.at Reg.R8 0)
    a.Branch(CCmp(Ne, W64, Reg.R0, Imm 2L), slow)
    a.Ld32(Reg.R0, Mem.at Reg.R8 16)
    a.Branch(CNotZero Reg.R0, slow)
    if requireNoDynMap then
        a.Ld32(Reg.R0, Mem.at Reg.R8 12)
        a.Branch(CNotZero Reg.R0, slow)
    // keyAbs = R9 + heapBase: require tag=1 (non-forwarded string).
    a.AddR(Reg.R9, heapBase)
    a.Ld8(Reg.R0, Mem.at Reg.R9 0)
    a.Branch(CCmp(Ne, W64, Reg.R0, Imm 1L), slow)
    // R10 = shapeDescAddr; reject Proxy (flags & 2) and multi-block shapes.
    a.Ld32(Reg.R10, Mem.at Reg.R8 4)
    a.ShrI(Reg.R10, 8)
    a.Alu(Mul, Reg.R10, Reg.R10, Imm shapeDescSize)
    a.Ld(Reg.R0, ctxMem ContextOffsets.ShapeTableBase)
    a.AddR(Reg.R10, Reg.R0)
    a.Ld32(Reg.R0, Mem.at Reg.R10 flagsOffset)
    a.Branch(CTest(false, W64, Reg.R0, Imm 2L), slow)
    a.Ld32(Reg.R11, Mem.at Reg.R10 propCountOffset)
    a.Branch(CCmp(GtU, W64, Reg.R11, Imm maxPropsPerBlock), slow)
    a.Branch(CZero Reg.R11, notFound)
    // R1 = propsAbs (validate non-zero aligned heap offset).
    a.Ld32(Reg.R1, Mem.at Reg.R8 8)
    a.Branch(CZero Reg.R1, slow)
    a.Branch(CTest(false, W64, Reg.R1, Imm 7L), slow)
    a.AddR(Reg.R1, heapBase)
    // Pass 1: match PropDescriptor.NameStr (int32) against the key without hashing.
    a.Lea(Reg.R2, Mem.at Reg.R10 shapeHeaderSize)
    a.Mov(Reg.R8, Reg.R11)
    let pass1 = a.NewLabel()
    a.Bind pass1
    a.Ld32(Reg.R0, Mem.at Reg.R2 descNameStrOffset)
    a.Branch(CCmp(Eq, W32, Reg.R0, Rg Reg.R6), found)
    a.AddI(Reg.R2, propDescSize)
    a.SubI(Reg.R8, 1L)
    a.Branch(CNotZero Reg.R8, pass1)
    // Pass 2: compute UTF-16 FNV-1a in R8 (R9 = keyAbs) and scan NameHash.
    a.Ld32(Reg.R0, Mem.at Reg.R9 0)
    a.ShrI(Reg.R0, 8)
    a.MovI(Reg.R8, int64 0xCBF29CE484222325UL)
    let hashDone = a.NewLabel()
    a.Branch(CZero Reg.R0, hashDone)
    a.AddI(Reg.R9, 4L)
    a.MovI(Reg.R2, 0x100000001B3L)
    let hashLoop = a.NewLabel()
    a.Bind hashLoop
    a.Emit(Masm.load W16 false Reg.R11 (Mem.at Reg.R9 0))
    a.Alu(Xor, Reg.R8, Reg.R8, Rg Reg.R11)
    a.Alu(Mul, Reg.R8, Reg.R8, Rg Reg.R2)
    a.AddI(Reg.R9, 2L)
    a.SubI(Reg.R0, 1L)
    a.Branch(CNotZero Reg.R0, hashLoop)
    a.Bind hashDone
    a.Lea(Reg.R2, Mem.at Reg.R10 shapeHeaderSize)
    a.Ld32(Reg.R0, Mem.at Reg.R10 propCountOffset)
    let pass2 = a.NewLabel()
    a.Bind pass2
    a.Ld(Reg.R9, Mem.at Reg.R2 descNameHashOffset)
    a.Branch(CEqual(Reg.R8, Reg.R9), found)
    a.AddI(Reg.R2, propDescSize)
    a.SubI(Reg.R0, 1L)
    a.Branch(CNotZero Reg.R0, pass2)

/// After `found`: R0 = rawFlags ((rawSI >>> 16) &&& 0xFFFF), R9 = the slot value
/// (zero-extended 32 bits).
let private emitLoadMatchedPlainSlotFromDescriptor (a: Masm.Asm) =
    let descSlotIndexOffset = int (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    a.Ld32(Reg.R0, Mem.at Reg.R2 descSlotIndexOffset)
    a.Mov(Reg.R8, Reg.R0)
    a.AndI(Reg.R8, 0xFFFFL)
    a.ShrI(Reg.R0, 16)
    a.Ld32(Reg.R9, Mem.idx Reg.R1 Reg.R8 4 4)

/// A JS-convention adapter that passes `this` (when `withThis`) and the first `arity`
/// JS arguments (undefined when missing) to a raw builtin, in that order.
let private compileJsArgsAdapter (jit: JitCompiler) (builtinAddr: int64) (withThis: bool) (arity: int) (label: string) : int64 =
    let regs = [| Reg.R2; Reg.R6; Reg.R8; Reg.R9 |]
    let a = Masm.Asm()
    adapterEnter a
    for i in 0 .. arity - 1 do
        loadJsArgOrUndefined a i regs.[i]
    let args = [ for i in 0 .. arity - 1 -> regs.[i] ]
    if withThis then
        a.Ld(Reg.R0, jsThis)
        adapterRawCall a builtinAddr (Reg.R0 :: args)
    else
        adapterRawCall a builtinAddr args
    adapterLeave a
    writeExternalPerfMappedAsm jit label a

let compileJsBuiltinAdapter0 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    compileJsArgsAdapter jit builtinAddr false 0 "compile_compileJsBuiltinAdapter0"

let compileJsBuiltinAdapter1 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    compileJsArgsAdapter jit builtinAddr false 1 "compile_compileJsBuiltinAdapter1"

let compileJsBuiltinAdapter1ReturnArg0 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    let a = Masm.Asm()
    adapterEnter a
    loadJsArgOrUndefined a 0 Reg.R2
    // The result is argument 0, read from the caller-pushed area AFTER the call: the
    // area is published as an argument-area root frame (kind -2, frame base FP:
    // [prev][-2][frame pointer][argument count]) so that a collection inside the
    // builtin updates it in place.
    let spill = ctxMem ContextOffsets.GcRootSpillBase
    a.Ld(Reg.R0, jsArgCount)
    a.MovI(Reg.R8, -2L)
    a.Ld(Reg.R9, spill)
    a.Push([ Reg.R0; Reg.FP; Reg.R8; Reg.R9 ])
    a.Mov(Reg.R10, Reg.SP)                          // SP is not a store source on every target
    a.St(spill, Reg.R10)
    adapterRawCall a builtinAddr [ Reg.R2 ]
    a.Ld(Reg.R1, spMem 0)
    a.St(spill, Reg.R1)
    a.AdjustSp(Abi.pushSize 4)
    a.Ld(jsResult, jsArg 0)
    adapterLeave a
    writeExternalPerfMappedAsm jit "compile_compileJsBuiltinAdapter1ReturnArg0" a

let compileJsBuiltinAdapterArgc1 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    let a = Masm.Asm()
    adapterEnter a
    loadJsArgOrUndefined a 0 Reg.R2
    a.Ld(Reg.R6, jsArgCount)
    adapterRawCall a builtinAddr [ Reg.R6; Reg.R2 ]
    adapterLeave a
    writeExternalPerfMappedAsm jit "compile_compileJsBuiltinAdapterArgc1" a

let compileJsBuiltinAdapter2 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    compileJsArgsAdapter jit builtinAddr false 2 "compile_compileJsBuiltinAdapter2"

let compileJsBuiltinAdapter3 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    compileJsArgsAdapter jit builtinAddr false 3 "compile_compileJsBuiltinAdapter3"

let compileJsBuiltinAdapter4 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    compileJsArgsAdapter jit builtinAddr false 4 "compile_compileJsBuiltinAdapter4"

let compileJsMethodBuiltinAdapter0 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    compileJsArgsAdapter jit builtinAddr true 0 "compile_compileJsMethodBuiltinAdapter0"

let compileJsMethodBuiltinAdapter1 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    compileJsArgsAdapter jit builtinAddr true 1 "compile_compileJsMethodBuiltinAdapter1"

let compileJsMethodBuiltinAdapter2 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    compileJsArgsAdapter jit builtinAddr true 2 "compile_compileJsMethodBuiltinAdapter2"

let compileJsObjectGetOwnPropertyDescriptorMethodAdapter (jit: JitCompiler) : int64 =
    let descriptorBuiltinAddr = Js.Runtime.BuiltinRegistry.getAddress "js_object_get_own_property_descriptor"
    let a = Masm.Asm()
    adapterEnter a
    loadJsArgOrUndefined a 0 Reg.R7             // obj
    loadJsArgOrUndefined a 1 Reg.R6             // name
    a.MovI(Reg.R0, undefinedBits)
    adapterRawCall a descriptorBuiltinAddr [ Reg.R0; Reg.R7; Reg.R6 ]
    adapterLeave a
    writeExternalPerfMappedAsm jit "compile_compileJsObjectGetOwnPropertyDescriptorMethodAdapter" a

/// jsResult := (jsResult = missing flags) ? false : true.
let private emitFlagsToBoolean (a: Masm.Asm) =
    let missingFlags = int64 (Js.Value.Tagged.mkSmi -1)
    a.MovI(Reg.R1, int64 Js.Value.Tagged.jsFalse)
    a.MovI(Reg.R2, int64 Js.Value.Tagged.jsTrue)
    a.Emit(Masm.select (CCmp(Eq, W64, jsResult, Imm missingFlags)) W64 jsResult Reg.R1 Reg.R2)

let compileJsObjectHasOwnMethodAdapter (jit: JitCompiler) : int64 =
    let objGetPropFlagsAddr = Js.Runtime.BuiltinRegistry.getAddress "obj_get_prop_flags"
    let a = Masm.Asm()
    adapterEnter a
    loadJsArgOrUndefined a 0 Reg.R7
    loadJsArgOrUndefined a 1 Reg.R6
    let found = a.NewLabel()
    let notFound = a.NewLabel()
    let slow = a.NewLabel()
    let returnTrue = a.NewLabel()
    let fin = a.NewLabel()
    emitPlainObjOwnShapePropLookup a true found notFound slow
    a.Bind notFound
    a.MovI(jsResult, int64 Js.Value.Tagged.jsFalse)
    a.Jump(fin)
    a.Bind found
    emitLoadMatchedPlainSlotFromDescriptor a
    a.Branch(CCmp(Ne, W64, Reg.R9, Imm 7L), returnTrue)
    a.Branch(CTest(true, W64, Reg.R0, Imm 0x80L), notFound)
    a.Branch(CTest(true, W64, Reg.R0, Imm 0x18L), notFound)
    a.Bind returnTrue
    a.MovI(jsResult, int64 Js.Value.Tagged.jsTrue)
    a.Jump(fin)
    a.Bind slow
    adapterRawCall a objGetPropFlagsAddr [ Reg.R7; Reg.R6 ]
    emitFlagsToBoolean a
    a.Bind fin
    adapterLeave a
    writeExternalPerfMappedAsm jit "compile_compileJsObjectHasOwnMethodAdapter" a

let compileJsObjectHasOwnPropertyMethodAdapter (jit: JitCompiler) : int64 =
    let objGetPropFlagsAddr = Js.Runtime.BuiltinRegistry.getAddress "obj_get_prop_flags"
    let a = Masm.Asm()
    adapterEnter a
    a.Ld(Reg.R7, jsThis)
    loadJsArgOrUndefined a 0 Reg.R6               // property key
    let found = a.NewLabel()
    let notFound = a.NewLabel()
    let slow = a.NewLabel()
    let returnTrue = a.NewLabel()
    let fin = a.NewLabel()
    emitPlainObjOwnShapePropLookup a true found notFound slow
    a.Bind notFound
    a.MovI(jsResult, int64 Js.Value.Tagged.jsFalse)
    a.Jump(fin)
    a.Bind found
    emitLoadMatchedPlainSlotFromDescriptor a
    a.Branch(CCmp(Ne, W64, Reg.R9, Imm 7L), returnTrue)
    a.Branch(CTest(true, W64, Reg.R0, Imm 0x80L), notFound)
    a.Branch(CTest(true, W64, Reg.R0, Imm 0x18L), notFound)
    a.Bind returnTrue
    a.MovI(jsResult, int64 Js.Value.Tagged.jsTrue)
    a.Jump(fin)
    a.Bind slow
    adapterRawCall a objGetPropFlagsAddr [ Reg.R7; Reg.R6 ]
    emitFlagsToBoolean a
    a.Bind fin
    adapterLeave a
    writeExternalPerfMappedAsm jit "compile_compileJsObjectHasOwnPropertyMethodAdapter" a

let compileJsObjectFromEntriesMethodAdapter (jit: JitCompiler) : int64 =
    let objCreateDefaultAddr = Js.Runtime.BuiltinRegistry.getAddress "obj_create_default"
    let arrLenAddr = Js.Runtime.BuiltinRegistry.getAddress "arr_len_smi"
    let arrGetAddr = Js.Runtime.BuiltinRegistry.getAddress "arr_get"
    let objSetByValAddr = Js.Runtime.BuiltinRegistry.getAddress "obj_set_by_val"
    let normalizeAddr = Js.Runtime.BuiltinRegistry.getAddress "normalize_heap_value"
    let undefinedValue = int64 Js.Value.Tagged.jsUndefined
    let zeroSmi = int64 (Js.Value.Tagged.mkSmi 0)
    let oneSmi = int64 (Js.Value.Tagged.mkSmi 1)

    let a = Masm.Asm()
    a.Enter()
    // The six locals (-8 obj, -16 iterable, -24 len, -32 idx, -40 entry, -48 key) are
    // all JS values and every call below can collect, so they are the value slots of
    // a GC root frame `[prev][6][values]` at [FP-64] instead of plain stack words: the
    // collector updates them in place and each use reads the slot again. The caller's
    // R13 is at [FP-72].
    a.AdjustSp(-80)
    let r13Slot = -72
    a.St(fpMem r13Slot, Reg.R13)
    let spill = ctxMem ContextOffsets.GcRootSpillBase
    let obj, iterable, len, idx, entry, key = fpMem -8, fpMem -16, fpMem -24, fpMem -32, fpMem -40, fpMem -48
    for slot in [ obj; iterable; len; idx; entry; key ] do
        a.StI(slot, 0L)
    a.MovI(Reg.R0, 6L)
    a.St(fpMem -56, Reg.R0)
    a.Ld(Reg.R0, spill)
    a.St(fpMem -64, Reg.R0)
    a.Lea(Reg.R0, fpMem -64)
    a.St(spill, Reg.R0)
    let call addr args = adapterRawCallWith r13Slot a addr args

    loadJsArgOrUndefined a 0 Reg.R0
    a.St(iterable, Reg.R0)
    a.MovI(Reg.R0, 0L)
    call objCreateDefaultAddr [ Reg.R0 ]
    a.St(obj, jsResult)
    a.Ld(Reg.R0, iterable)
    call arrLenAddr [ Reg.R0 ]
    a.St(len, jsResult)
    a.MovI(Reg.R0, zeroSmi)
    a.St(idx, Reg.R0)

    let loop = a.NewLabel()
    let fin = a.NewLabel()
    a.Bind loop
    a.Ld(Reg.R8, idx)
    a.Ld(Reg.R0, len)
    a.Branch(CCmp(Le, W64, Reg.R0, Rg Reg.R8), fin)
    a.Ld(Reg.R6, idx)
    a.Ld(Reg.R7, iterable)
    call arrGetAddr [ Reg.R7; Reg.R6 ]
    a.St(entry, jsResult)
    a.MovI(Reg.R6, zeroSmi)
    a.Ld(Reg.R7, entry)
    call arrGetAddr [ Reg.R7; Reg.R6 ]
    a.St(key, jsResult)
    a.MovI(Reg.R6, oneSmi)
    a.Ld(Reg.R7, entry)
    call arrGetAddr [ Reg.R7; Reg.R6 ]
    a.Mov(Reg.R2, jsResult)
    a.Ld(Reg.R6, key)
    a.Ld(Reg.R7, obj)
    call objSetByValAddr [ Reg.R7; Reg.R6; Reg.R2 ]
    a.Ld(Reg.R0, obj)
    call normalizeAddr [ Reg.R0 ]
    a.St(obj, jsResult)
    a.Ld(Reg.R0, idx)
    a.AddI(Reg.R0, 8L)
    a.St(idx, Reg.R0)
    a.Jump(loop)

    a.Bind fin
    a.Ld(jsResult, obj)
    a.Ld(Reg.R1, fpMem -64)
    a.St(spill, Reg.R1)
    adapterLeave a
    writeExternalPerfMappedAsm jit "compile_compileJsObjectFromEntriesMethodAdapter" a

let compileJsMethodBuiltinAdapter3 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    compileJsArgsAdapter jit builtinAddr true 3 "compile_compileJsMethodBuiltinAdapter3"

/// Validate a JS function value before a direct call (shared by the call adapters):
/// `fnReg` = the function (32-bit reference; updated when forwarded), `absReg` := its
/// absolute address. Branches to `bad` unless it is a non-null heap reference inside
/// the heap. Clobbers R0, R10, R11.
let private emitValidateCallTarget (a: Masm.Asm) (fnReg: Reg) (absReg: Reg) (bad: Masm.Label) =
    a.Lea(absReg, Mem.idx heapBase fnReg 1 0)
    a.Ld(Reg.R11, ctxMem ContextOffsets.OldGenEnd)  // end of the heap (old space lies above the nursery)
    a.Branch(CCmp(LtU, W64, absReg, Rg heapBase), bad)
    a.Lea(Reg.R10, Mem.at absReg 8)
    a.Branch(CCmp(GtU, W64, Reg.R10, Rg Reg.R11), bad)
    let notForwarded = a.NewLabel()
    a.Ld8(Reg.R0, Mem.at absReg 0)
    a.Branch(CCmp(Ne, W64, Reg.R0, Imm 7L), notForwarded)
    a.Emit(Masm.load W32 true fnReg (Mem.at absReg 4))
    a.Branch(CZero fnReg, bad)
    a.Lea(absReg, Mem.idx heapBase fnReg 1 0)
    a.Bind notForwarded

/// Decode a validated closure at `absReg` for a direct call: `codeReg` := its code
/// address and `envFlag` := 1 when the callee takes the closure as a leading
/// environment argument (from its call metadata; compat default 1), else 0. New
/// QuoteLang closures keep call metadata in a dedicated slot (16) so the companion
/// slot (8) can remain an ordinary function-static property object; pre-call-metadata
/// positive companion Smis keep the old convention. Branches to `bad` when the
/// function-index slot is not a Smi or the table entry is not code. Clobbers R0, R10.
let private emitDecodeClosureCall (a: Masm.Asm) (absReg: Reg) (codeReg: Reg) (envFlag: Reg) (bad: Masm.Label) =
    a.MovI(envFlag, 1L)                       // default compat env arg = closure
    let decoded = a.NewLabel()
    // envFlag := ((-((meta - 1) >> 3)) - 1) & 1 for a negative Smi metadata word.
    let decodeMeta (disp: int) =
        let noMeta = a.NewLabel()
        a.Emit(Masm.load W32 true Reg.R0 (Mem.at absReg disp))
        a.Mov(Reg.R10, Reg.R0)
        a.AndI(Reg.R10, 7L)
        a.Branch(CCmp(Ne, W64, Reg.R10, Imm 1L), noMeta)
        a.Branch(CCmp(Ge, W64, Reg.R0, Imm 0L), noMeta)
        a.SubI(Reg.R0, 1L)
        a.SarI(Reg.R0, 3)
        a.Emit(Masm.unary Neg W64 Reg.R0 Reg.R0)
        a.SubI(Reg.R0, 1L)
        a.AndI(Reg.R0, 1L)
        a.Mov(envFlag, Reg.R0)
        a.Jump(decoded)
        a.Bind noMeta
    let noCallMeta = a.NewLabel()
    a.Ld32(Reg.R0, Mem.at absReg 0)              // header
    a.Mov(Reg.R10, Reg.R0)
    a.ShrI(Reg.R10, 8)
    a.AndI(Reg.R10, 0xFFL)
    a.Branch(CCmp(Ne, W64, Reg.R10, Imm(int64 heapMagicCallMeta)), noCallMeta)   // modern call-metadata layout
    a.ShrI(Reg.R0, 16)
    a.Branch(CCmp(LtU, W64, Reg.R0, Imm 4L), noCallMeta)
    decodeMeta 16
    a.Bind noCallMeta
    decodeMeta 8
    a.Bind decoded
    a.Ld(Reg.R0, Mem.at absReg 4)
    a.AndI(Reg.R0, 7L)
    a.Branch(CCmp(Ne, W64, Reg.R0, Imm 1L), bad)
    a.Emit(Masm.load W32 true codeReg (Mem.at absReg 4))
    a.AndI(codeReg, -8L)
    a.MovI(Reg.R0, int64 (Js.Runtime.FuncTable.baseAddress()))
    a.Ld(codeReg, Mem.idx Reg.R0 codeReg 1 0)
    a.Branch(CZero codeReg, bad)
    a.Branch(CCmp(LeU, W64, codeReg, Imm 4096L), bad)

/// The fn_apply-bad trace (a native callback): trace(fn, this, args, site) with the
/// caller's return address naming the site. Call inside a frame; SP is restored to
/// FP - `frameBytes` afterwards. Clobbers the native caller-saved registers.
let private emitFnApplyBadTraceCall (a: Masm.Asm) (fnReg: Reg) (thisReg: Reg) (argsReg: Reg) (frameBytes: int) =
    let args = [ fnReg; thisReg; argsReg ]
    // Stage through the stack so argument registers can be any of the inputs.
    a.Push(List.rev args)
    a.Ld(Abi.arg 0, spMem 0)
    a.Ld(Abi.arg 1, spMem 8)
    a.Ld(Abi.arg 2, spMem 16)
    a.Ld(Abi.arg 3, fpMem 8)                       // the caller's return address
    a.Emit(Masm.alignSp ())
    a.LoadImportSlot(Reg.R0, fnApplyBadTraceSnapshotKey, getFnApplyBadTraceCallbackPtr ())
    a.CallReg Reg.R0
    a.Mov(Reg.SP, Reg.FP)
    a.AdjustSp(-frameBytes)

/// The TypeError of a non-callable target: diagnostics (reason 3, the value), then the
/// TypeError thrower when it is installed.
let private emitNotCallableTypeError (a: Masm.Asm) (fnReg: Reg) =
    let teAddr = Js.IR.LowCodeGen.getTypeErrorThrow()
    if teAddr <> 0L then
        a.MovI(Reg.R2, int64 Js.IR.LowCodeGen.typeErrorDiagPropHashAddr)
        a.StI(Mem.at Reg.R2 0, 0L)
        a.MovI(Reg.R2, int64 Js.IR.LowCodeGen.typeErrorDiagReasonAddr)
        a.StI(Mem.at Reg.R2 0, 3L)
        a.MovI(Reg.R2, int64 Js.IR.LowCodeGen.typeErrorDiagAuxAddr)
        a.St(Mem.at Reg.R2 0, fnReg)
        a.CallJit(teAddr, [ fnReg ])

let compileJsFunctionCallMethodAdapter (jit: JitCompiler) : int64 =
    let a = Masm.Asm()
    // Frame: [FP-8] R3, [FP-16] R15, [FP-24]/[FP-32] scratch saves.
    let frameBytes = 32
    a.Enter()
    a.AdjustSp(-frameBytes)
    a.St(fpMem -8, Reg.R3)
    a.St(fpMem -16, Reg.R15)
    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)

    let fnReg, userArgc, targetThis, targetArgc, code, envFlag = Reg.R3, Reg.R2, Reg.R1, Reg.R7, Reg.R6, Reg.R15
    a.Ld32(fnReg, jsThis)                        // target function = method thisArg
    a.Ld32(userArgc, jsArgCount)                 // Function.prototype.call user argc
    // call() uses its first user argument as the target thisArg.
    a.MovI(targetThis, undefinedBits)
    a.Zero targetArgc
    a.SkipIf(CCmp(Le, W64, userArgc, Imm 0L), fun () ->
        a.Ld(targetThis, jsArg 0)
        a.Mov(targetArgc, userArgc)
        a.SubI(targetArgc, 1L))                  // target user argc excludes call-this

    // Validate and decode the target closure exactly like fn_apply, but pass
    // the existing call() frame directly instead of allocating an args array.
    let bad = a.NewLabel()
    let epilogue = a.NewLabel()
    a.Branch(CTest(false, W64, fnReg, Imm 7L), bad)
    emitValidateCallTarget a fnReg Reg.R9 bad
    emitDecodeClosureCall a Reg.R9 code envFlag bad

    // Reserve the JS call block on an aligned stack: this, argCount, [closure], args.
    a.Mov(Reg.R8, targetArgc)
    a.AddR(Reg.R8, envFlag)
    a.AddI(Reg.R8, 2L)
    a.ShlI(Reg.R8, 3)
    a.AddI(Reg.R8, 15L)
    a.AndI(Reg.R8, -16L)
    a.Emit(Masm.alignSp ())
    a.Alu(Sub, Reg.SP, Reg.SP, Rg Reg.R8)
    a.St(spMem 0, targetThis)
    a.Mov(Reg.R0, targetArgc)
    a.AddR(Reg.R0, envFlag)
    a.St(spMem 8, Reg.R0)
    a.Lea(Reg.R9, spMem 16)
    a.SkipIf(CZero envFlag, fun () ->
        a.St(Mem.at Reg.R9 0, fnReg)
        a.AddI(Reg.R9, 8L))
    // Target argument i = call()'s user argument i + 1 (32-bit, sign-extended).
    a.Zero Reg.R8
    let copyLoop = a.NewLabel()
    let copied = a.NewLabel()
    a.Bind copyLoop
    a.Branch(CCmp(Ge, W64, Reg.R8, Rg targetArgc), copied)
    a.Emit(Masm.load W32 true Reg.R10 (Mem.idx Reg.FP Reg.R8 8 (JitConvention.Frame.argSlot 1)))
    a.St(Mem.idx Reg.R9 Reg.R8 8 0, Reg.R10)
    a.AddI(Reg.R8, 1L)
    a.Jump(copyLoop)
    a.Bind copied

    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)
    a.CallReg code
    a.Mov32(jsResult, jsResult)
    a.Mov(Reg.SP, Reg.FP)
    a.AdjustSp(-frameBytes)
    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)

    a.Bind epilogue
    a.Ld(Reg.R15, fpMem -16)
    a.Ld(Reg.R3, fpMem -8)
    a.Leave()
    a.Ret()

    a.Bind bad
    a.St(fpMem -24, targetThis)
    a.St(fpMem -32, userArgc)
    emitFnApplyBadTraceCall a fnReg targetThis userArgc frameBytes
    a.Ld(targetThis, fpMem -24)
    a.Ld(userArgc, fpMem -32)
    emitNotCallableTypeError a fnReg
    a.MovI(jsResult, 3L)
    a.Jump(epilogue)
    writeExternalPerfMappedAsm jit "compile_compileJsFunctionCallMethodAdapter" a

// ---------------------------------------------------------------------------
// GC roots of the hand-assembled JS-call adapters
//
// An adapter is a JS-call frame: `this`, the argument count and the arguments
// in the caller-pushed slots (JitConvention.Frame). The caller pushed them and no root table
// covers them, and an adapter that calls a builtin more than once - one push per
// argument - used to read the later arguments, and keep `this` or its result array
// in a register, across calls that collect.
//
// emitAdapterPushRootFrames publishes, for the life of the adapter's frame:
//   - the argument area (root-frame kind -2: the collector updates `this` and the
//     arguments in place), and
//   - `localCount` rooted locals of the adapter (an ordinary root frame), at
//     RootedAdapterFrame.Local.
// The rule for adapter code is then: a JS value is read from the frame (argument
// area or rooted local) AFTER the last call, never carried across one in a register
// or in a plain stack slot.
// Frame (FP-relative, RootedAdapterFrame): [FP-8..-32] saved registers (the
// caller's R13 first); the argument-area root frame [prev][-2][FP][argument count]
// at [FP-64]; the locals' root frame [prev][localCount][locals] below it; raw
// scratch words below that.
// ---------------------------------------------------------------------------

type private RootedAdapterFrame(localCount: int, scratchCount: int, saved: Reg list) =
    do if List.isEmpty saved || List.head saved <> Reg.R13 || saved.Length > 4 then
        invalidArg "saved" "R13 first, at most four registers"
    let argFrame = -64
    let localsBase = argFrame - 16 - 8 * localCount
    let bytes = Abi.roundStack (-localsBase + 8 * scratchCount)
    let spill = ctxMem ContextOffsets.GcRootSpillBase
    /// Rooted local `index` (a JS value, updated by the collector).
    member _.Local(index: int) = fpMem (localsBase + 16 + 8 * index)
    /// Raw scratch word `index` (not traced).
    member _.Scratch(index: int) = fpMem (localsBase - 8 * (index + 1))
    member _.Bytes = bytes
    member _.Enter(a: Masm.Asm) =
        a.Enter()
        a.AdjustSp(-bytes)
        saved |> List.iteri (fun i r -> a.St(fpMem (-8 - 8 * i), r))
        a.Ld(Reg.R0, jsArgCount)
        a.St(fpMem (argFrame + 24), Reg.R0)                // argument count
        a.St(fpMem (argFrame + 16), Reg.FP)                // the frame
        a.MovI(Reg.R0, -2L)
        a.St(fpMem (argFrame + 8), Reg.R0)                 // kind -2
        a.Ld(Reg.R0, spill)
        a.St(fpMem argFrame, Reg.R0)                       // prev
        a.Lea(Reg.R0, fpMem argFrame)
        a.St(spill, Reg.R0)
        if localCount > 0 then
            for i in 0 .. localCount - 1 do
                a.StI(fpMem (localsBase + 16 + 8 * i), 0L)   // 0 = not a reference
            a.MovI(Reg.R0, int64 localCount)
            a.St(fpMem (localsBase + 8), Reg.R0)
            a.Ld(Reg.R0, spill)
            a.St(fpMem localsBase, Reg.R0)
            a.Lea(Reg.R0, fpMem localsBase)
            a.St(spill, Reg.R0)
    /// Unlink the root frames, restore the saved registers and return; jsResult is the result.
    member _.Return(a: Masm.Asm) =
        a.Ld(Reg.R1, fpMem argFrame)
        a.St(spill, Reg.R1)
        saved |> List.iteri (fun i r -> a.Ld(r, fpMem (-8 - 8 * i)))
        adapterLeave a

let compileJsMethodBuiltinFoldAdapter1 (jit: JitCompiler) (builtinAddr: int64) : int64 =
    let a = Masm.Asm()
    // Rooted local 0: the accumulated target. Scratch (raw integers): source index,
    // argument count.
    let frame = RootedAdapterFrame(1, 2, [ Reg.R13 ])
    let target = frame.Local 0
    let index, limit = frame.Scratch 0, frame.Scratch 1
    frame.Enter a
    let fin = a.NewLabel()
    let returnTarget = a.NewLabel()
    a.MovI(jsResult, undefinedBits)
    a.Ld(Reg.R1, jsArgCount)
    a.Branch(CCmp(Le, W64, Reg.R1, Imm 0L), fin)
    a.Ld(Reg.R0, jsArg 0)                                   // target = arg0
    a.St(target, Reg.R0)
    a.St(limit, Reg.R1)
    a.StI(index, 1L)                                        // source index starts at 1
    let loop = a.NewLabel()
    let skip = a.NewLabel()
    a.Bind loop
    a.Ld(Reg.R10, index)
    a.Ld(Reg.R11, limit)
    a.Branch(CCmp(Ge, W64, Reg.R10, Rg Reg.R11), returnTarget)
    // The source and the target, from the frame: the previous call may have collected.
    a.Ld(Reg.R2, Mem.idx Reg.FP Reg.R10 8 (JitConvention.Frame.argSlot 0))
    a.Branch(CCmp(Eq, W64, Reg.R2, Imm(int64 (int32 Js.Value.Tagged.jsUndefined))), skip)
    a.Branch(CCmp(Eq, W64, Reg.R2, Imm(int64 (int32 Js.Value.Tagged.jsNull))), skip)
    a.Ld(Reg.R13, target)
    adapterRawCall a builtinAddr [ Reg.R13; Reg.R2 ]
    a.St(target, jsResult)
    a.Bind skip
    a.Ld(Reg.R10, index)
    a.AddI(Reg.R10, 1L)
    a.St(index, Reg.R10)
    a.Jump(loop)
    a.Bind returnTarget
    a.Ld(jsResult, target)
    a.Bind fin
    frame.Return a
    writeExternalPerfMappedAsm jit "compile_compileJsMethodBuiltinFoldAdapter1" a

/// Hand-assembled JS-call adapter for Array.of-style varargs packaging.
/// Preserves current engine behavior by returning a fresh array containing all
/// user arguments in order, ignoring the JS-call receiver.
let compileJsArrayOfAdapter (jit: JitCompiler) : int64 =
    let arrAllocAddr = Js.Runtime.BuiltinRegistry.getAddress "arr_alloc"
    let methodArrPushAddr = Js.Runtime.BuiltinRegistry.getAddress "method_arr_push"
    let a = Masm.Asm()
    // Rooted local 0: the result array. Scratch (raw integers): index, argument count.
    let frame = RootedAdapterFrame(1, 2, [ Reg.R13 ])
    let result = frame.Local 0
    let index, count = frame.Scratch 0, frame.Scratch 1
    frame.Enter a
    // Allocate an empty result array.
    a.MovI(Reg.R0, 0L)
    adapterRawCall a arrAllocAddr [ Reg.R0 ]
    a.St(result, jsResult)
    let fin = a.NewLabel()
    a.Ld(Reg.R1, jsArgCount)
    a.St(count, Reg.R1)
    a.Branch(CCmp(Le, W64, Reg.R1, Imm 0L), fin)
    a.StI(index, 0L)                                        // current user arg index
    let loop = a.NewLabel()
    a.Bind loop
    a.Ld(Reg.R10, index)
    a.Ld(Reg.R11, count)
    a.Branch(CCmp(Ge, W64, Reg.R10, Rg Reg.R11), fin)
    // The argument and the result array, from the frame (see the rule above).
    a.Ld(Reg.R2, Mem.idx Reg.FP Reg.R10 8 (JitConvention.Frame.argSlot 0))
    a.Ld(Reg.R13, result)
    adapterRawCall a methodArrPushAddr [ Reg.R13; Reg.R2 ]
    a.Ld(Reg.R10, index)
    a.AddI(Reg.R10, 1L)
    a.St(index, Reg.R10)
    a.Jump(loop)
    a.Bind fin
    a.Ld(jsResult, result)
    frame.Return a
    writeExternalPerfMappedAsm jit "compile_compileJsArrayOfAdapter" a

/// Install an export builtin which turns a curried internal closure
/// (receiver -> argument-array -> result) into an ordinary JS function.
/// The name of the builtin is supplied by the language pack.
/// Reserve `n` outgoing call slots (slot k at [SP + 8k], padding above, SP keeping the
/// call alignment it had). Returns the bytes to release after the call.
let private reserveCallSlots (a: Masm.Asm) (n: int) =
    let bytes = if n = 0 then 0 else Abi.pushSize n
    let total = bytes + Abi.callAlignPad bytes
    a.AdjustSp(-total)
    total

/// codeReg := the code address of the closure reference in `closureReg` (its
/// function-table index at [abs + 4]).
let private emitClosureCodeAddress (a: Masm.Asm) (codeReg: Reg) (closureReg: Reg) (tmp: Reg) =
    a.Lea(codeReg, Mem.idx heapBase closureReg 1 0)
    a.Ld32(codeReg, Mem.at codeReg 4)
    a.AndI(codeReg, -8L)
    a.MovI(tmp, int64 (Js.Runtime.FuncTable.baseAddress()))
    a.Ld(codeReg, Mem.idx tmp codeReg 1 0)

let private compileCurriedCallbackExportCore (jit: JitCompiler) (builtinName: string) (fixedArgs: int option) : unit =
    let arrAlloc = Js.Runtime.BuiltinRegistry.getAddress "arr_alloc"
    let arrPush = Js.Runtime.BuiltinRegistry.getAddress "method_arr_push"
    let create = Js.Runtime.BuiltinRegistry.getAddress "closure_create1_val"
    let a = Masm.Asm()
    let frame = RootedAdapterFrame(2, 1, [ Reg.R13 ])
    let closureLocal = frame.Local 0
    let argsLocal = frame.Local 1
    let index = frame.Scratch 0
    frame.Enter a
    // Modern closure layout: call metadata at 16, captured closure at 20.
    // A function object can be forwarded when its properties grow.
    a.Ld(Reg.R0, jsArg 0)
    a.AddR(Reg.R0, heapBase)
    let follow = a.NewLabel()
    let notForwarded = a.NewLabel()
    a.Bind follow
    a.Ld8(Reg.R1, Mem.at Reg.R0 0)
    a.Branch(CCmp(Ne, W64, Reg.R1, Imm 7L), notForwarded)
    a.Ld32(Reg.R0, Mem.at Reg.R0 4)
    a.AddR(Reg.R0, heapBase)
    a.Jump(follow)
    a.Bind notForwarded
    a.Ld32(Reg.R0, Mem.at Reg.R0 20)
    a.St(closureLocal, Reg.R0)
    match fixedArgs with
    | Some count ->
        // Fixed arity: the JS arguments go straight into the call, `undefined` for the missing
        // ones and extras dropped; nothing is allocated, so nothing is held across a collection.
        // The argument count includes index 0, the environment; user argument i is JS
        // argument i + 1. The callee's parameters, in order: closure, receiver, the number
        // of arguments given (a Smi: WebIDL's "too few arguments" check), a0 ... aN-1.
        let pushed = count + 3
        a.Ld(Reg.R0, closureLocal)
        emitClosureCodeAddress a Reg.R6 Reg.R0 Reg.R2
        let release = reserveCallSlots a pushed
        for i in 0 .. count - 1 do
            a.MovI(Reg.R2, undefinedBits)
            a.Ld(Reg.R10, jsArgCount)
            a.SkipIf(CCmp(Le, W64, Reg.R10, Imm(int64 (i + 1))), fun () -> a.Ld(Reg.R2, jsArg (i + 1)))
            a.St(spMem (8 * (3 + i)), Reg.R2)
        a.Ld(Reg.R2, jsArgCount)
        a.SubI(Reg.R2, 1L)
        a.ShlI(Reg.R2, 3)
        a.OrI(Reg.R2, int64 Js.IR.Types.Tag.Smi)
        a.St(spMem 16, Reg.R2)
        a.Ld(Reg.R1, jsThis)
        a.St(spMem 8, Reg.R1)
        a.Ld(Reg.R0, closureLocal)
        a.St(spMem 0, Reg.R0)
        a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)
        a.CallReg Reg.R6
        a.Emit(Masm.extend true W32 jsResult jsResult)
        a.AdjustSp release
        a.Ld(Reg.R13, fpMem -8)
        a.St(ctxMem ContextOffsets.AllocPtr, allocPtr)
        frame.Return a
    | None ->
        a.MovI(Reg.R0, 1L)
        adapterRawCall a arrAlloc [ Reg.R0 ]
        a.St(argsLocal, jsResult)
        // Index 0 of the JS argument area is the exported function's environment.
        a.StI(index, 1L)
        let loop = a.NewLabel()
        let fin = a.NewLabel()
        a.Bind loop
        a.Ld(Reg.R10, index)
        a.Ld(Reg.R11, jsArgCount)
        a.Branch(CCmp(Ge, W64, Reg.R10, Rg Reg.R11), fin)
        a.Ld(Reg.R2, Mem.idx Reg.FP Reg.R10 8 (JitConvention.Frame.argSlot 0))
        a.Ld(Reg.R13, argsLocal)
        adapterRawCall a arrPush [ Reg.R13; Reg.R2 ]
        a.Ld(Reg.R10, index)
        a.AddI(Reg.R10, 1L)
        a.St(index, Reg.R10)
        a.Jump(loop)
        a.Bind fin
        // The F# front-end flattens the curried arrow chain into one call:
        // (closure, receiver, argument array).
        a.Ld(Reg.R0, closureLocal)
        emitClosureCodeAddress a Reg.R6 Reg.R0 Reg.R2
        a.Ld(Reg.R2, argsLocal)
        a.Ld(Reg.R1, jsThis)
        a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)
        let release = reserveCallSlots a 3
        a.St(spMem 0, Reg.R0)
        a.St(spMem 8, Reg.R1)
        a.St(spMem 16, Reg.R2)
        a.CallReg Reg.R6
        a.Emit(Masm.extend true W32 jsResult jsResult)
        a.AdjustSp release
        a.Ld(Reg.R13, fpMem -8)
        a.St(ctxMem ContextOffsets.AllocPtr, allocPtr)
        frame.Return a
    let code = writeExternalPerfMappedAsm jit (match fixedArgs with Some n -> sprintf "compile_fixed%d_callback_invoker" n | None -> "compile_curried_callback_invoker") a
    let fnIndex = Js.Runtime.FuncTable.register code

    // This entry is a normal builtin, not a JS call: arguments name, arity (Smi),
    // callback. Publish name and callback as roots across allocation; the caller's
    // argument copies are not roots. Root frame at [FP-48]: [prev][2][callback][name].
    let e = Masm.Asm()
    let spill = ctxMem ContextOffsets.GcRootSpillBase
    adapterEnter e
    e.AdjustSp(-32)
    e.Ld(Reg.R0, inSlot 0)
    e.St(fpMem -24, Reg.R0)                // name
    e.Ld(Reg.R0, inSlot 2)
    e.St(fpMem -32, Reg.R0)                // closure
    e.MovI(Reg.R0, 2L)
    e.St(fpMem -40, Reg.R0)
    e.Ld(Reg.R0, spill)
    e.St(fpMem -48, Reg.R0)
    e.Lea(Reg.R0, fpMem -48)
    e.St(spill, Reg.R0)
    // create1 roots its capture itself. Install the name only after it returns.
    e.MovI(Reg.R0, int64 ((fnIndex <<< 3) ||| 1))
    e.MovI(Reg.R1, 1L)
    e.MovI(Reg.R6, 3L)
    e.Ld(Reg.R2, fpMem -32)
    adapterRawCall e create [ Reg.R0; Reg.R1; Reg.R6; Reg.R2 ]
    // Convert the freshly allocated closure to the modern metadata layout.
    // meta = smi(-((arity << 1 | env) + 1)); env=1.  (gc-stores: fresh object)
    e.Lea(Reg.R2, Mem.idx heapBase jsResult 1 0)
    e.Ld32(Reg.R1, Mem.at Reg.R2 16)
    e.St32(Mem.at Reg.R2 20, Reg.R1)
    e.Ld(Reg.R1, inSlot 1)
    e.SarI(Reg.R1, 3)
    e.ShlI(Reg.R1, 4)
    e.AddI(Reg.R1, 15L)
    e.Emit(Masm.unary Neg W64 Reg.R6 Reg.R1)
    e.St32(Mem.at Reg.R2 16, Reg.R6)
    e.Ld(Reg.R1, fpMem -24)
    e.St32(Mem.at Reg.R2 12, Reg.R1)
    e.MovI(Reg.R1, 0x00054303L)
    e.St32(Mem.at Reg.R2 0, Reg.R1)
    e.Ld(Reg.R1, fpMem -48)
    e.St(spill, Reg.R1)
    adapterLeave e
    let addr = writeExternalPerfMappedAsm jit "compile_curried_callback_export" e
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
        let a = Masm.Asm()
        // Rooted locals (see "GC roots of the hand-assembled JS-call adapters"):
        // the three captures and the argument array being built. Scratch (raw
        // integers): bound-argument count, loop index. The stack-call entry may
        // clobber R3, R12 and R15: they are saved too.
        let frame = RootedAdapterFrame(4, 2, [ Reg.R13; Reg.R3; Reg.R12; Reg.R15 ])
        let fnLocal, boundThisLocal, boundArgsLocal, resultLocal = frame.Local 0, frame.Local 1, frame.Local 2, frame.Local 3
        let len, index = frame.Scratch 0, frame.Scratch 1
        frame.Enter a
        /// reg = absolute address of the object whose reference is in reg (through
        /// the forwarding markers a grown object leaves behind). Clobbers R11.
        let absoluteFollowingForwards (reg: Reg) =
            a.AddR(reg, heapBase)
            let check = a.NewLabel()
            let notForwarded = a.NewLabel()
            a.Bind check
            a.Ld8(Reg.R11, Mem.at reg 0)
            a.Branch(CCmp(Ne, W64, Reg.R11, Imm 7L), notForwarded)
            a.Ld32(reg, Mem.at reg 4)
            a.AddR(reg, heapBase)
            a.Jump(check)
            a.Bind notForwarded

        // JS argument 0 = the closure env, then the user arguments.
        a.Ld(Reg.R0, jsArg 0)
        absoluteFollowingForwards Reg.R0
        // captures: fn, boundThis, boundArgsArray - into rooted locals, before any call
        for (disp, local) in [ (16, fnLocal); (20, boundThisLocal); (24, boundArgsLocal) ] do
            a.Ld32(Reg.R10, Mem.at Reg.R0 disp)
            a.St(local, Reg.R10)

        // Check whether boundArgs is empty (non-array or length 0). When empty, bypass
        // temporary array allocation and forward stack arguments directly via rootedStackCallEntry.
        let fastZero = a.NewLabel()
        let slow = a.NewLabel()
        let epilogue = a.NewLabel()
        a.Ld(Reg.R3, boundArgsLocal)
        a.Branch(CTest(false, W64, Reg.R3, Imm 7L), fastZero)
        a.Branch(CZero Reg.R3, fastZero)
        a.Mov(Reg.R0, Reg.R3)
        absoluteFollowingForwards Reg.R0
        a.Ld8(Reg.R1, Mem.at Reg.R0 0)
        a.Branch(CCmp(Ne, W64, Reg.R1, Imm 4L), fastZero)
        a.Ld32(Reg.R7, Mem.at Reg.R0 0)                 // array header
        a.ShrI(Reg.R7, 16)                              // length (or 0xFFFF sentinel)
        a.St(len, Reg.R7)
        a.Branch(CNotZero Reg.R7, slow)

        // Stack-call entry (BaselineV4.rootedStackCallEntry): R7 = user argument count,
        // R9 = end of the incoming user arguments, R10 = fn, R1 = this.
        a.Bind fastZero
        a.Ld(Reg.R7, jsArgCount)                        // raw argCount (1 + userCount)
        a.SubI(Reg.R7, 1L)
        a.SkipIf(CCmp(Ge, W64, Reg.R7, Imm 0L), fun () -> a.Zero Reg.R7)
        a.Lea(Reg.R9, Mem.idx Reg.FP Reg.R7 8 (JitConvention.Frame.argSlot 1))
        a.Ld(Reg.R10, fnLocal)
        a.Ld(Reg.R1, boundThisLocal)
        adapterRawCall a stackCallAddr []
        a.Jump(epilogue)

        // Slow path (1+ bound args): allocate array, copy bound args, append user args, call fn_apply.
        a.Bind slow
        a.MovI(Reg.R0, 0L)
        adapterRawCall a arrAllocAddr [ Reg.R0 ]
        a.St(resultLocal, jsResult)
        a.StI(index, 0L)
        let boundLoop = a.NewLabel()
        let boundDone = a.NewLabel()
        a.Bind boundLoop
        a.Ld(Reg.R8, index)
        a.Ld(Reg.R7, len)
        a.Branch(CCmp(Ge, W64, Reg.R8, Rg Reg.R7), boundDone)
        // The element, through the rooted array reference: the previous push may
        // have collected, so no address of the array survives an iteration.
        a.Ld(Reg.R0, boundArgsLocal)
        absoluteFollowingForwards Reg.R0
        a.Emit(Masm.load W32 true Reg.R2 (Mem.idx Reg.R0 Reg.R8 4 8))
        a.Ld(Reg.R13, resultLocal)
        adapterRawCall a methodArrPushAddr [ Reg.R13; Reg.R2 ]
        a.Ld(Reg.R8, index)
        a.AddI(Reg.R8, 1L)
        a.St(index, Reg.R8)
        a.Jump(boundLoop)
        a.Bind boundDone

        // Append incoming user args (JS argument indices 1..argCount-1), read from the frame.
        a.StI(index, 1L)
        let userLoop = a.NewLabel()
        let userDone = a.NewLabel()
        a.Bind userLoop
        a.Ld(Reg.R8, index)
        a.Ld(Reg.R1, jsArgCount)
        a.Branch(CCmp(Ge, W64, Reg.R8, Rg Reg.R1), userDone)
        a.Ld(Reg.R2, Mem.idx Reg.FP Reg.R8 8 (JitConvention.Frame.argSlot 0))
        a.Ld(Reg.R13, resultLocal)
        adapterRawCall a methodArrPushAddr [ Reg.R13; Reg.R2 ]
        a.Ld(Reg.R8, index)
        a.AddI(Reg.R8, 1L)
        a.St(index, Reg.R8)
        a.Jump(userLoop)
        a.Bind userDone

        // Call fn_apply(fn, boundThis, resultArgs)
        a.Ld(Reg.R2, resultLocal)
        a.Ld(Reg.R6, boundThisLocal)
        a.Ld(Reg.R7, fnLocal)
        adapterRawCall a fnApplyAddr [ Reg.R7; Reg.R6; Reg.R2 ]

        a.Bind epilogue
        frame.Return a

        let codeAddr = writeExternalPerfMappedAsm jit "compile_bound_call_invoker" a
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
    let a = Masm.Asm()
    // The target function is the JS-call `this` and boundThis the first argument:
    // both stay in the frame's argument area, which is rooted for the duration, and
    // are read from there for the final call. Rooted local 0: the array of bound
    // arguments being built. Scratch (raw integer): loop index.
    let frame = RootedAdapterFrame(1, 1, [ Reg.R13; Reg.R12; Reg.R15 ])
    let boundArgs = frame.Local 0
    let index = frame.Scratch 0
    frame.Enter a

    // Pack the bound args (JS argument indices 1..argCount-1) into an array.
    a.MovI(Reg.R0, 0L)
    adapterRawCall a arrAllocAddr [ Reg.R0 ]
    a.St(boundArgs, jsResult)
    a.StI(index, 1L)
    let loop = a.NewLabel()
    let fin = a.NewLabel()
    a.Bind loop
    a.Ld(Reg.R8, index)
    a.Ld(Reg.R1, jsArgCount)
    a.Branch(CCmp(Ge, W64, Reg.R8, Rg Reg.R1), fin)
    a.Ld(Reg.R2, Mem.idx Reg.FP Reg.R8 8 (JitConvention.Frame.argSlot 0))
    a.Ld(Reg.R13, boundArgs)
    adapterRawCall a methodArrPushAddr [ Reg.R13; Reg.R2 ]
    a.Ld(Reg.R8, index)
    a.AddI(Reg.R8, 1L)
    a.St(index, Reg.R8)
    a.Jump(loop)
    a.Bind fin

    // closure_create3(boundFuncIdxSmi, smi(0), undefined, fn, boundThis, boundArgsArray)
    a.Ld(Reg.R2, boundArgs)
    // boundThis = first user arg if present, else undefined
    a.MovI(Reg.R6, 3L)
    a.Ld(Reg.R1, jsArgCount)
    a.SkipIf(CCmp(Le, W64, Reg.R1, Imm 0L), fun () -> a.Ld(Reg.R6, jsArg 0))
    a.Ld(Reg.R7, jsThis)                                // target fn = JS-call thisArg
    a.MovI(Reg.R0, int64 (uint32 boundFuncIdxSmi))
    a.MovI(Reg.R11, 1L)                                 // companion = smi(0)
    a.MovI(Reg.R10, 3L)                                 // name = undefined
    adapterRawCall a closureCreate3Addr [ Reg.R0; Reg.R11; Reg.R10; Reg.R7; Reg.R6; Reg.R2 ]
    frame.Return a

    let codeAddr = writeExternalPerfMappedAsm jit "compile_js_bind_adapter" a
    printfn "  compiled js_bind_adapter @ 0x%X" codeAddr
    codeAddr

/// Hand-assembled __fn_apply(fn, thisArg, argsArray) trampoline
/// Calls fn with thisArg as the JsCall 'this' slot and argsArray elements as arguments
/// Also used by the baseline call word via its private stack-source entry.
let private compileFnApply (jit: JitCompiler) (proxyBaselineNamedGetSlot: int) : int64 =
    let a = Masm.Asm()
    // On entry (builtin calling convention): caller slots 0..2 = fn, thisArg, argsArray.
    // Frame: [FP-8] R3, [FP-16] R15, [FP-24]/[FP-32] spare words (used on Proxy slow path).
    let frameBytes = 32
    let prologue () =
        a.Enter()
        a.AdjustSp(-frameBytes)
        a.St(fpMem -8, Reg.R3)
        a.St(fpMem -16, Reg.R15)
    // Dispatch registers: fn (32-bit reference), this, argsArray, the source stride
    // (0 = decode argsArray; else bytes per slot of a rooted source ending at srcEnd),
    // the argument count, the env flag, the callee's code address.
    let fnReg, thisReg, argsReg, stride, count, srcEnd, envFlag, code =
        Reg.R3, Reg.R1, Reg.R2, Reg.R8, Reg.R7, Reg.R9, Reg.R15, Reg.R6
    prologue ()
    a.Ld32(fnReg, inSlot 0)
    a.Ld32(thisReg, inSlot 1)
    a.Ld32(argsReg, inSlot 2)
    a.Zero stride                                     // decode argsArray after validating fn
    let dispatch = a.NewLabel()
    let bad = a.NewLabel()
    let epilogue = a.NewLabel()
    let proxyCall = a.NewLabel()
    a.Bind dispatch

    // Validate fn looks like a heap-relative closure offset before dereference.
    // fn_apply can be reached from dynamic IC/accessor paths with non-callables.
    a.Branch(CTest(false, W64, fnReg, Imm 7L), bad)  // require tag=0 (heap offset)
    let resolveCallee = a.NewLabel()
    a.Bind resolveCallee
    let abs = Reg.R6
    emitValidateCallTarget a fnReg abs bad
    // Proxy callability is inherited from its target and invokes handler.apply
    // when present; otherwise unwraps to target.
    let notProxy = a.NewLabel()
    a.Ld8(Reg.R0, Mem.at abs 0)
    a.Branch(CCmp(Ne, W64, Reg.R0, Imm 2L), notProxy)
    a.Ld32(Reg.R0, Mem.at abs 4)
    a.Branch(CCmp(Eq, W64, Reg.R0, Imm(int64 Js.Object.Shape.registry.ProxyShape.Id)), proxyCall)
    a.Bind notProxy
    // A non-callable's first field (e.g. an array's capacity) can itself be
    // a valid Smi function index. Never interpret that field as closure metadata.
    a.Ld8(Reg.R0, Mem.at abs 0)
    a.Branch(CCmp(Ne, W64, Reg.R0, Imm 3L), bad)     // HeapTag.Function
    // Call metadata (modern layout) or companion metadata (closures produced before
    // the call-metadata slot existed) decide whether the closure goes as args[0];
    // then the code address from the function table.
    emitDecodeClosureCall a abs code envFlag bad
    // FuncTable uses a 4GB demand-zero reservation, so invalid 32-bit indices
    // read back as a null code pointer and take the bad-function path above.

    // The private entries have already supplied the rooted stack range.
    let argsReady = a.NewLabel()
    let noArgs = a.NewLabel()
    a.Branch(CNotZero stride, argsReady)

    // Check if argsArray is a valid heap pointer (tag=0, non-null)
    a.Branch(CTest(false, W64, argsReg, Imm 7L), noArgs)
    a.Branch(CZero argsReg, noArgs)
    a.Lea(Reg.R0, Mem.idx heapBase argsReg 1 0)      // absolute array addr
    a.Ld(Reg.R11, ctxMem ContextOffsets.OldGenEnd)
    a.Branch(CCmp(LtU, W64, Reg.R0, Rg heapBase), noArgs)
    a.Lea(Reg.R10, Mem.at Reg.R0 8)
    a.Branch(CCmp(GtU, W64, Reg.R10, Rg Reg.R11), noArgs)
    // Follow forwarded args arrays.  Indexed array growth relocates the inline
    // storage and leaves a forwarding header behind; Function.apply must see
    // the live array just like normal length/index reads do.
    let follow = a.NewLabel()
    let argsNotForwarded = a.NewLabel()
    a.Bind follow
    a.Ld8(Reg.R10, Mem.at Reg.R0 0)
    a.Branch(CCmp(Ne, W64, Reg.R10, Imm 7L), argsNotForwarded)
    a.Emit(Masm.load W32 true Reg.R0 (Mem.at Reg.R0 4))
    a.AddR(Reg.R0, heapBase)
    a.Jump(follow)
    a.Bind argsNotForwarded
    // Require HeapTag.Array (4) before reading array header/count.
    a.Branch(CCmp(Ne, W64, Reg.R10, Imm 4L), noArgs)
    // Array header: [tag:8][flags:8][count:16]; elements from ArrayData, 4 bytes each.
    a.Ld32(count, Mem.at Reg.R0 0)
    a.ShrI(count, 16)
    let largeArgs = a.NewLabel()
    let haveElements = a.NewLabel()
    let tooManyArgs = a.NewLabel()
    a.Branch(CCmp(Eq, W64, count, Imm(int64 Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel)), largeArgs)
    a.AddI(Reg.R0, int64 Js.QuoteLang.TypedPtr.Offsets.ArrayData)
    a.Jump(haveElements)
    a.Bind largeArgs
    // A large-layout backing store can have a *short* logical length after
    // shrinking. Use its actual length and element base, not the sentinel.
    a.Ld32(count, Mem.at Reg.R0 (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength))
    a.Branch(CCmp(GtU, W64, count, Imm(int64 Js.Compile.BaselineV4.maxCallArgumentCount)), tooManyArgs)
    a.AddI(Reg.R0, int64 Js.QuoteLang.TypedPtr.Offsets.LargeArrayData)
    a.Bind haveElements
    a.Lea(srcEnd, Mem.idx Reg.R0 count 4 0)          // end of array elements
    a.MovI(stride, 4L)                               // bytes per source slot

    // Common JsCall setup. No call or safepoint while srcEnd addresses argument
    // storage. The source remains rooted by the caller; the target sees the
    // same incoming argument area on all tiers, including lazy dispatch.
    // Block (on an aligned stack): [SP] this, [SP+8] argCount, [SP+16] closure
    // for env-taking callees, then the arguments in order.
    a.Bind argsReady
    a.Mov(Reg.R10, count)
    a.AddR(Reg.R10, envFlag)
    a.AddI(Reg.R10, 2L)
    a.ShlI(Reg.R10, 3)
    a.AddI(Reg.R10, 15L)
    a.AndI(Reg.R10, -16L)
    a.Emit(Masm.alignSp ())
    a.Alu(Sub, Reg.SP, Reg.SP, Rg Reg.R10)
    a.St(spMem 0, thisReg)
    a.Mov(Reg.R0, count)
    a.AddR(Reg.R0, envFlag)
    a.St(spMem 8, Reg.R0)                            // argCount = array_len + env
    a.Lea(Reg.R11, spMem 16)
    a.SkipIf(CZero envFlag, fun () ->
        a.St(Mem.at Reg.R11 0, fnReg)                // closure as first arg
        a.AddI(Reg.R11, 8L))
    let copyLoop = a.NewLabel()
    let copied = a.NewLabel()
    a.Mov(Reg.R10, count)
    a.Bind copyLoop
    a.Branch(CZero Reg.R10, copied)
    a.SubI(Reg.R10, 1L)
    a.SubR(srcEnd, stride)
    a.Emit(Masm.load W32 true Reg.R0 (Mem.at srcEnd 0))
    a.St(Mem.idx Reg.R11 Reg.R10 8 0, Reg.R0)
    a.Jump(copyLoop)
    a.Bind copied

    // Call the function
    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)
    a.CallReg code
    a.Mov32(jsResult, jsResult)
    a.Mov(Reg.SP, Reg.FP)
    a.AdjustSp(-frameBytes)
    // A JS callee may publish a newer allocPtr into context while restoring the caller's
    // callee-saved R12 on return. Refresh from context here instead of writing caller R12 back.
    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)

    a.Bind epilogue
    a.Ld(Reg.R15, fpMem -16)
    a.Ld(Reg.R3, fpMem -8)
    a.Leave()
    a.Ret()

    a.Bind noArgs
    a.Zero count
    a.Jump(argsReady)

    // A huge argument list must not consume unbounded native stack or wrap
    // a callee's rest-array length. Throw before the first argument.
    a.Bind tooManyArgs
    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)
    a.CallJit(Js.Runtime.BuiltinRegistry.getAddress "js_throw_range_error", [])
    a.Jump(epilogue)

    // .bad_fn: non-callable/invalid fn input.
    a.Bind bad
    emitFnApplyBadTraceCall a fnReg thisReg argsReg frameBytes
    emitNotCallableTypeError a fnReg
    a.MovI(jsResult, 3L)
    a.Jump(epilogue)

    // Callable Proxy dispatch: verify target is callable (throwing TypeError before
    // touching handler if not), root inputs, check handler.apply trap, and either
    // invoke trap(target, thisArg, argsArray) or unwrap to target.
    let followForwarding (refReg: Reg) (absReg: Reg) =
        a.Lea(absReg, Mem.idx heapBase refReg 1 0)
        let chk = a.NewLabel()
        let doneFwd = a.NewLabel()
        a.Bind chk
        a.Ld8(Reg.R0, Mem.at absReg 0)
        a.Branch(CCmp(Ne, W64, Reg.R0, Imm 7L), doneFwd)
        a.Emit(Masm.load W32 true refReg (Mem.at absReg 4))
        a.Lea(absReg, Mem.idx heapBase refReg 1 0)
        a.Jump(chk)
        a.Bind doneFwd

    a.Bind proxyCall
    a.St(fpMem -24, fnReg)
    let proxyNotCallable = a.NewLabel()
    let proxyTargetCheck = a.NewLabel()
    let proxyTargetNonProxy = a.NewLabel()
    a.Bind proxyTargetCheck
    a.Ld32(fnReg, Mem.at abs 12)
    a.Branch(CTest(false, W64, fnReg, Imm 7L), proxyNotCallable)
    emitValidateCallTarget a fnReg abs proxyNotCallable
    a.Ld8(Reg.R0, Mem.at abs 0)
    a.Branch(CCmp(Ne, W64, Reg.R0, Imm 2L), proxyTargetNonProxy)
    a.Ld32(Reg.R0, Mem.at abs 4)
    a.Branch(CCmp(Eq, W64, Reg.R0, Imm(int64 Js.Object.Shape.registry.ProxyShape.Id)), proxyTargetCheck)
    a.Bind proxyTargetNonProxy
    a.Ld8(Reg.R0, Mem.at abs 0)
    a.Branch(CCmp(Ne, W64, Reg.R0, Imm 3L), proxyNotCallable)
    emitDecodeClosureCall a abs code envFlag proxyNotCallable

    // Allocate counted GC root frame: [prev][count][proxy][this][args][handler][trap][stackArgs...]
    a.MovI(Reg.R11, 5L)
    a.SkipIf(CZero stride, fun () -> a.AddR(Reg.R11, count))
    a.Mov(Reg.R0, Reg.R11)
    a.AddI(Reg.R11, 2L)
    a.ShlI(Reg.R11, 3)
    a.AddI(Reg.R11, 15L)
    a.AndI(Reg.R11, -16L)
    a.Alu(Sub, Reg.SP, Reg.SP, Rg Reg.R11)
    a.St(spMem 8, Reg.R0)
    a.Ld(Reg.R0, fpMem -24)
    a.St(spMem 16, Reg.R0)
    a.St(spMem 24, thisReg)
    a.St(spMem 32, argsReg)
    a.StI(spMem 40, 0L)
    a.StI(spMem 48, 0L)
    a.St(fpMem -24, stride)
    a.St(fpMem -32, count)
    let rootArgsCopied = a.NewLabel()
    let rootArgsLoop = a.NewLabel()
    a.Branch(CZero stride, rootArgsCopied)
    a.Lea(Reg.R11, spMem 56)
    a.Mov(Reg.R0, count)
    a.Bind rootArgsLoop
    a.Branch(CZero Reg.R0, rootArgsCopied)
    a.SubI(Reg.R0, 1L)
    a.SubR(srcEnd, stride)
    a.Emit(Masm.load W32 true Reg.R6 (Mem.at srcEnd 0))
    a.St(Mem.idx Reg.R11 Reg.R0 8 0, Reg.R6)
    a.Jump(rootArgsLoop)
    a.Bind rootArgsCopied
    a.Ld(Reg.R0, ctxMem ContextOffsets.GcRootSpillBase)
    a.St(spMem 0, Reg.R0)
    a.St(ctxMem ContextOffsets.GcRootSpillBase, Reg.SP)
    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)

    // Read handler = proxy.handler, then trap = baseline_named_get(handler, "apply")
    a.Ld(Reg.R11, ctxMem ContextOffsets.GcRootSpillBase)
    a.Ld32(Reg.R0, Mem.at Reg.R11 16)
    followForwarding Reg.R0 Reg.R6
    a.Ld32(Reg.R1, Mem.at Reg.R6 16)
    a.St(Mem.at Reg.R11 40, Reg.R1)
    let applySym = Js.Runtime.NameSymbols.internName "apply"
    a.Ld(Reg.R0, ctxMem ContextOffsets.NameTableBase)
    a.Ld32(Reg.R2, Mem.at Reg.R0 (applySym * Js.Runtime.NameSymbols.EntrySize + Js.Runtime.NameSymbols.StringBitsOffset))
    a.MovI(Reg.R0, int64 (Js.Runtime.FuncTable.baseAddress()) + int64 (proxyBaselineNamedGetSlot * 8))
    a.Ld(Reg.R0, Mem.at Reg.R0 0)
    a.Push([ Reg.R2; Reg.R1 ])
    a.CallReg Reg.R0
    a.AdjustSp 16
    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)
    a.Mov32(Reg.R0, Reg.R0)
    a.Ld(Reg.R11, ctxMem ContextOffsets.GcRootSpillBase)
    a.St(Mem.at Reg.R11 48, Reg.R0)

    let proxyHasTrap = a.NewLabel()
    let proxyNoTrap = a.NewLabel()
    a.Branch(CCmp(Eq, W64, Reg.R0, Imm undefinedBits), proxyNoTrap)
    a.Branch(CCmp(Ne, W64, Reg.R0, Imm 2L), proxyHasTrap)

    a.Bind proxyNoTrap
    a.Ld(stride, fpMem -24)
    a.Ld(count, fpMem -32)
    a.Ld(thisReg, Mem.at Reg.R11 24)
    a.Ld32(Reg.R0, Mem.at Reg.R11 16)
    followForwarding Reg.R0 Reg.R6
    a.Ld32(fnReg, Mem.at Reg.R6 12)
    a.Ld(Reg.R0, Mem.at Reg.R11 0)
    a.St(ctxMem ContextOffsets.GcRootSpillBase, Reg.R0)
    let proxyNoTrapStack = a.NewLabel()
    a.Branch(CNotZero stride, proxyNoTrapStack)
    a.Ld(argsReg, Mem.at Reg.R11 32)
    a.Mov(Reg.SP, Reg.FP)
    a.AdjustSp(-frameBytes)
    a.Jump(dispatch)
    a.Bind proxyNoTrapStack
    a.MovI(argsReg, undefinedBits)
    a.MovI(stride, 8L)
    a.Lea(srcEnd, Mem.idx Reg.R11 count 8 56)
    a.Jump(dispatch)

    a.Bind proxyHasTrap
    let arrAllocAddr = Js.Runtime.BuiltinRegistry.getAddress "arr_alloc"
    let trapArgsReady = a.NewLabel()
    let trapCheckArray = a.NewLabel()
    let trapAllocEmptyArgs = a.NewLabel()
    a.Ld(stride, fpMem -24)
    a.Branch(CZero stride, trapCheckArray)
    a.Ld(Reg.R0, fpMem -32)
    a.ShlI(Reg.R0, 3)
    a.OrI(Reg.R0, 1L)
    a.CallJit(arrAllocAddr, [ Reg.R0 ])
    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)
    a.Ld(Reg.R11, ctxMem ContextOffsets.GcRootSpillBase)
    a.St(Mem.at Reg.R11 32, Reg.R0)
    a.Ld(count, fpMem -32)
    a.Branch(CZero count, trapArgsReady)
    a.Lea(Reg.R6, Mem.idx heapBase Reg.R0 1 0)
    a.Ld32(Reg.R10, Mem.at Reg.R6 0)
    a.ShrI(Reg.R10, 16)
    let trapSmallArr = a.NewLabel()
    let trapHaveBase = a.NewLabel()
    a.Branch(CCmp(Ne, W64, Reg.R10, Imm(int64 Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel)), trapSmallArr)
    a.AddI(Reg.R6, int64 Js.QuoteLang.TypedPtr.Offsets.LargeArrayData)
    a.Jump(trapHaveBase)
    a.Bind trapSmallArr
    a.AddI(Reg.R6, int64 Js.QuoteLang.TypedPtr.Offsets.ArrayData)
    a.Bind trapHaveBase
    a.Zero Reg.R10
    let trapCopyLoop = a.NewLabel()
    a.Bind trapCopyLoop
    a.Branch(CCmp(Ge, W64, Reg.R10, Rg count), trapArgsReady)
    a.Ld32(Reg.R0, Mem.idx Reg.R11 Reg.R10 8 56)
    a.St32(Mem.idx Reg.R6 Reg.R10 4 0, Reg.R0)
    a.AddI(Reg.R10, 1L)
    a.Jump(trapCopyLoop)

    a.Bind trapCheckArray
    a.Ld32(Reg.R0, Mem.at Reg.R11 32)
    a.Branch(CTest(false, W64, Reg.R0, Imm 7L), trapAllocEmptyArgs)
    a.Branch(CZero Reg.R0, trapAllocEmptyArgs)
    a.Lea(Reg.R6, Mem.idx heapBase Reg.R0 1 0)
    a.Ld(Reg.R10, ctxMem ContextOffsets.OldGenEnd)
    a.Branch(CCmp(LtU, W64, Reg.R6, Rg heapBase), trapAllocEmptyArgs)
    a.Lea(Reg.R0, Mem.at Reg.R6 8)
    a.Branch(CCmp(GtU, W64, Reg.R0, Rg Reg.R10), trapAllocEmptyArgs)
    let trapFollowArr = a.NewLabel()
    let trapArrNotFwd = a.NewLabel()
    a.Bind trapFollowArr
    a.Ld8(Reg.R0, Mem.at Reg.R6 0)
    a.Branch(CCmp(Ne, W64, Reg.R0, Imm 7L), trapArrNotFwd)
    a.Emit(Masm.load W32 true Reg.R0 (Mem.at Reg.R6 4))
    a.Lea(Reg.R6, Mem.idx heapBase Reg.R0 1 0)
    a.Jump(trapFollowArr)
    a.Bind trapArrNotFwd
    a.Branch(CCmp(Eq, W64, Reg.R0, Imm 4L), trapArgsReady)
    a.Bind trapAllocEmptyArgs
    a.MovI(Reg.R0, 1L)
    a.CallJit(arrAllocAddr, [ Reg.R0 ])
    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)
    a.Ld(Reg.R11, ctxMem ContextOffsets.GcRootSpillBase)
    a.St(Mem.at Reg.R11 32, Reg.R0)

    a.Bind trapArgsReady
    a.MovI(Reg.R0, (3L <<< 3) ||| 1L)
    a.CallJit(arrAllocAddr, [ Reg.R0 ])
    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)
    a.Mov32(argsReg, Reg.R0)
    a.Ld(Reg.R11, ctxMem ContextOffsets.GcRootSpillBase)
    a.Ld32(Reg.R0, Mem.at Reg.R11 16)
    followForwarding Reg.R0 Reg.R6
    a.Ld32(Reg.R0, Mem.at Reg.R6 12)
    a.Lea(Reg.R6, Mem.idx heapBase argsReg 1 0)
    a.St32(Mem.at Reg.R6 (int Js.QuoteLang.TypedPtr.Offsets.ArrayData), Reg.R0)
    a.Ld32(Reg.R0, Mem.at Reg.R11 24)
    a.St32(Mem.at Reg.R6 (int Js.QuoteLang.TypedPtr.Offsets.ArrayData + 4), Reg.R0)
    a.Ld32(Reg.R0, Mem.at Reg.R11 32)
    a.St32(Mem.at Reg.R6 (int Js.QuoteLang.TypedPtr.Offsets.ArrayData + 8), Reg.R0)
    a.Ld32(fnReg, Mem.at Reg.R11 48)
    a.Ld32(thisReg, Mem.at Reg.R11 40)
    a.Zero stride
    a.Ld(Reg.R0, Mem.at Reg.R11 0)
    a.St(ctxMem ContextOffsets.GcRootSpillBase, Reg.R0)
    a.Mov(Reg.SP, Reg.FP)
    a.AdjustSp(-frameBytes)
    a.Jump(dispatch)

    a.Bind proxyNotCallable
    a.Ld(fnReg, fpMem -24)
    a.Jump(bad)

    // Private entry (only reached from the baseline call word and the bound-call
    // invoker): fn in R10, this in R1, user count in R7, end of rooted 8-byte slots in R9.
    let stackEntry = a.Position
    prologue ()
    a.Mov32(fnReg, Reg.R10)
    a.Mov32(thisReg, thisReg)
    a.MovI(argsReg, undefinedBits)                   // bad-call diagnostics
    a.MovI(stride, 8L)
    a.Jump(dispatch)

    // Direct stack-argument entries fn_call0..fn_call4(fn, thisArg, a0..a_{k-1}):
    // read arguments directly from the caller's rooted call-arg slots without
    // allocating a temporary args array on the JS heap.
    let callEntries = [|
        for k in 0 .. 4 do
            let entryPos = a.Position
            prologue ()
            a.Ld32(fnReg, inSlot 0)
            a.Ld32(thisReg, inSlot 1)
            a.MovI(argsReg, undefinedBits)
            a.MovI(count, int64 k)
            a.MovI(stride, 8L)
            a.Lea(srcEnd, inSlot (2 + k))
            a.Jump(dispatch)
            yield (k, entryPos)
    |]

    let funcAddr, code = writeAsm jit a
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
    let a = Masm.Asm()
    let entryRBP = ctxMem ContextOffsets.EntryRBP
    let handlerChain = ctxMem ContextOffsets.ExceptionHandlerChain
    let exceptionValue = ctxMem ContextOffsets.ExceptionValue
    let spill = ctxMem ContextOffsets.GcRootSpillBase
    let spillCount = ctxMem ContextOffsets.GcRootSpillCount
    // Frame: [FP-8] R3, [FP-16] R15, [FP-24] saved EntryRBP,
    // [FP-32] saved handler chain, [FP-96 .. FP-32) the handler record.
    let recordBytes = 64
    let recordBase = -32 - recordBytes
    let record (field: int) = fpMem (recordBase + field)
    a.Enter()
    a.AdjustSp(-(32 + recordBytes))
    a.St(fpMem -8, Reg.R3)
    a.St(fpMem -16, Reg.R15)
    a.Ld32(Reg.R3, inSlot 0)
    a.Ld32(Reg.R1, inSlot 1)
    a.Ld32(Reg.R2, inSlot 2)
    a.Ld(Reg.R15, entryRBP)
    a.St(fpMem -24, Reg.R15)
    a.Ld(Reg.R15, handlerChain)
    a.St(fpMem -32, Reg.R15)

    // Handler record.
    let handler = a.NewLabel()
    a.St(record 0, Reg.R15)                                  // prev
    a.LeaLabel(Reg.R0, handler)
    a.St(record 8, Reg.R0)                                   // handler
    a.St(record 56, Reg.R0)                                  // catch target
    a.St(record 16, Reg.FP)
    a.Ld(Reg.R0, spill)
    a.St(record 24, Reg.R0)
    a.St(record 32, Reg.R13)
    a.St(record 40, heapBase)
    a.St(record 48, Reg.R15)

    a.Zero Reg.R0
    a.St(entryRBP, Reg.R0)
    a.St(exceptionValue, Reg.R0)
    // SP is the record's address here (SP is not a store source on every target).
    a.Mov(Reg.R0, Reg.SP)
    a.St(handlerChain, Reg.R0)

    a.CallJit(fnApplyAddr, [ Reg.R3; Reg.R1; Reg.R2 ])
    a.Mov32(jsResult, jsResult)

    // Common exit: drop the record and the arguments, put the caller's EntryRBP
    // and handler chain back.
    let exitLbl = a.NewLabel()
    a.Bind exitLbl
    a.Ld(Reg.R15, fpMem -24)
    a.St(entryRBP, Reg.R15)
    a.Ld(Reg.R15, fpMem -32)
    a.St(handlerChain, Reg.R15)
    a.Ld(Reg.R15, fpMem -16)
    a.Ld(Reg.R3, fpMem -8)
    a.Leave()
    a.Ret()

    // Handler: SP = record, jsResult = exception value; nothing else is promised.
    // The frames between the thrower and here were abandoned, so everything they
    // would have undone on a normal return is undone from the record: the frame
    // pointer, the pinned registers, and the GC root-frame chain as it was on
    // entry. The thrower's R12 is the live allocation pointer (throwers that keep
    // it in the context have just written the same value there).
    a.Bind handler
    a.Ld(Reg.FP, spMem 16)
    a.Ld(heapBase, spMem 40)
    a.Ld(Reg.R13, spMem 32)
    a.St(exceptionValue, jsResult)
    a.St(ctxMem ContextOffsets.AllocPtr, allocPtr)
    a.Ld(Reg.R2, spMem 24)
    a.St(spill, Reg.R2)
    a.Zero Reg.R9
    a.SkipIf(CZero Reg.R2, fun () -> a.Ld(Reg.R9, Mem.at Reg.R2 8))
    a.St(spillCount, Reg.R9)
    a.MovI(jsResult, undefinedBits)
    a.Jump(exitLbl)

    let funcAddr, code = writeAsm jit a
    Js.Runtime.BuiltinRegistry.registerByAddress "fn_apply_protected" funcAddr 3
    printfn "  compiled fn_apply_protected (%d bytes) @ 0x%X" code.Length funcAddr
    funcAddr

/// Hand-assembled invoke_accessor_setter(dummy) trampoline
/// Reads setter fn, thisArg, value from RuntimeContext fields and calls setter(value)
/// Also handles proxy SET: if ProxyTarget != 0, calls setTrap(target, propKey, value, receiver) via fn_apply
/// Resolve a proxy trap closure (`fnReg`, a 32-bit reference, updated when forwarded)
/// to its JsCall code address in `codeReg`; `bad` when it is not a heap reference or
/// has no code. Clobbers R0 and `absReg`.
let private emitResolveTrapCode (a: Masm.Asm) (fnReg: Reg) (absReg: Reg) (codeReg: Reg) (bad: Masm.Label) =
    a.Branch(CTest(false, W64, fnReg, Imm 7L), bad)
    let check = a.NewLabel()
    let notForwarded = a.NewLabel()
    a.Lea(absReg, Mem.idx heapBase fnReg 1 0)
    a.Bind check
    a.Ld8(Reg.R0, Mem.at absReg 0)
    a.Branch(CCmp(Ne, W64, Reg.R0, Imm 7L), notForwarded)
    a.Ld32(fnReg, Mem.at absReg 4)                     // forwarded heap offset
    a.Lea(absReg, Mem.idx heapBase fnReg 1 0)
    a.Jump(check)
    a.Bind notForwarded
    a.Emit(Masm.load W32 true codeReg (Mem.at absReg 4))
    a.AndI(codeReg, -8L)
    a.MovI(Reg.R0, int64 (Js.Runtime.FuncTable.baseAddress()))
    a.Ld(codeReg, Mem.idx Reg.R0 codeReg 1 0)
    a.Branch(CZero codeReg, bad)

/// Initialize a freshly bump-allocated small JS array's header word (+0) and
/// explicit Smi-tagged capacity word (+4). Both `length` and `capacity` are
/// required so +4 capacity can never be omitted or left zero.
let private emitFreshJsArrayHeader (a: Masm.Asm) (dstPtr: Reg) (length: int) (capacity: int) =
    let header = int64 (jsArrayTag ||| (heapMagicStandard <<< 8) ||| (length <<< 16))
    a.MovI(Reg.R0, header)
    a.St32(Mem.at dstPtr jsArrayHeaderOffset, Reg.R0)   // gc-store: fresh
    a.MovI(Reg.R0, (int64 capacity <<< 3) ||| 1L)
    a.St32(Mem.at dstPtr jsArrayCapacityOffset, Reg.R0) // gc-store: fresh

/// Allocate a fresh JS array of the given 32-bit elements at the allocation pointer
/// (no limit check: a few words, the caller's budget) and publish the new pointer.
/// `dst` := its heap reference. Clobbers R0.
let private emitBumpSmallArray (a: Masm.Asm) (dst: Reg) (elems: Reg list) =
    let n = elems.Length
    emitFreshJsArrayHeader a allocPtr n n
    elems |> List.iteri (fun i r -> a.St32(Mem.at allocPtr (jsArrayElementsOffset + 4 * i), r))  // gc-store: fresh
    a.Mov(dst, allocPtr)
    a.SubR(dst, heapBase)
    a.AddI(allocPtr, int64 ((jsArrayElementsOffset + 4 * n + 7) / 8 * 8))
    a.St(ctxMem ContextOffsets.AllocPtr, allocPtr)

/// Accessor trampoline prologue: frame with R3 at [FP-8] and R15 at [FP-16]; the
/// allocation pointer reloaded from the context (accessor trampolines can be reached
/// from QuoteLang builtins after a semispace flip: the caller's R12 may still carry
/// the old from-space base).
let private accessorEnter (a: Masm.Asm) =
    a.Enter()
    a.AdjustSp(-16)
    a.St(fpMem -8, Reg.R3)
    a.St(fpMem -16, Reg.R15)
    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)

/// Clear the accessor/proxy dispatch context (scratch for a single property operation,
/// so later calls cannot observe stale state), reload the allocation pointer (the
/// context is authoritative) and return jsResult.
let private accessorReturn (a: Masm.Asm) (fields: Mem list) =
    a.Zero Reg.R2
    for f in fields do a.St(f, Reg.R2)
    a.Mov(Reg.SP, Reg.FP)
    a.AdjustSp(-16)
    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)
    a.Ld(Reg.R15, fpMem -16)
    a.Ld(Reg.R3, fpMem -8)
    a.Leave()
    a.Ret()

/// Hand-assembled invoke_accessor_setter(dummy) trampoline
/// Reads setter fn, thisArg, value from RuntimeContext fields and calls setter(value)
/// Also handles proxy SET: if ProxyTarget != 0, calls setTrap(target, propKey, value, receiver) directly
let private compileInvokeAccessorSetter (jit: JitCompiler) : int64 =
    let a = Masm.Asm()
    let fnApplyAddr = Js.Runtime.BuiltinRegistry.getAddress "fn_apply"
    let fnMem = ctxMem ContextOffsets.AccessorSetterFn
    let thisMem = ctxMem ContextOffsets.AccessorSetterThisObj
    let valMem = ctxMem ContextOffsets.AccessorSetterValue
    let proxyTarget = ctxMem ContextOffsets.ProxyTarget
    let propKey = ctxMem ContextOffsets.ProxyPropKey
    let receiver = ctxMem ContextOffsets.ProxyReceiver
    accessorEnter a
    let normal = a.NewLabel()
    let setterReturn = a.NewLabel()
    a.Ld(Reg.R0, proxyTarget)
    a.Branch(CZero Reg.R0, normal)

    // ---- Proxy SET path ----
    // Directly call setTrap(target, propKey, value, receiver) with the standard
    // JsCall frame layout. This avoids re-entering fn_apply from the accessor
    // trap path, which is both slower and has been a recurrent source of stack/
    // ABI corruption when proxy traps fire during runtime/bootstrap code.
    a.Ld(Reg.R3, fnMem)                                // setTrap
    a.Ld(Reg.R1, thisMem)                              // handler
    a.Ld(Reg.R8, proxyTarget)
    a.Ld(Reg.R9, propKey)
    a.Ld(Reg.R2, valMem)
    a.Ld(Reg.R10, receiver)
    emitResolveTrapCode a Reg.R3 Reg.R6 Reg.R6 setterReturn
    // Clear ProxyTarget to prevent re-triggering while inside the trap.
    a.Zero Reg.R0
    a.St(proxyTarget, Reg.R0)
    // this = handler, argCount = closure + 4 args, closure, target, key, value, receiver
    let release = reserveCallSlots a 7
    a.St(spMem 0, Reg.R1)
    a.MovI(Reg.R0, 5L)
    a.St(spMem 8, Reg.R0)
    a.St(spMem 16, Reg.R3)
    a.St(spMem 24, Reg.R8)
    a.St(spMem 32, Reg.R9)
    a.St(spMem 40, Reg.R2)
    a.St(spMem 48, Reg.R10)
    a.CallReg Reg.R6
    a.AdjustSp release
    a.Jump(setterReturn)

    // ---- Normal setter path ----
    a.Bind normal
    a.Ld(Reg.R3, fnMem)                                // setter fn (closure heap offset)
    a.Ld(Reg.R1, thisMem)
    a.Ld(Reg.R2, valMem)
    // Validate setter fn looks like a heap-relative closure offset before dereference.
    a.Branch(CTest(false, W64, Reg.R3, Imm 7L), setterReturn)
    // Dispatch through fn_apply with argsArray=[value]. This keeps accessor
    // setter calls on the same hardened function-call path as managed callers.
    emitBumpSmallArray a Reg.R6 [ Reg.R2 ]
    a.CallJit(fnApplyAddr, [ Reg.R3; Reg.R1; Reg.R6 ])

    a.Bind setterReturn
    a.MovI(jsResult, undefinedBits)
    accessorReturn a [ fnMem; thisMem; valMem; proxyTarget; propKey; receiver ]

    let funcAddr, code = writeAsm jit a
    Js.Runtime.BuiltinRegistry.registerByAddress "invoke_accessor_setter" funcAddr 1
    printfn "  compiled invoke_accessor_setter (%d bytes) @ 0x%X" code.Length funcAddr
    funcAddr

/// Hand-assembled invoke_accessor_getter(dummy) trampoline
/// Reads getter fn and thisArg from RuntimeContext fields and calls getter()
/// Also handles proxy GET: if ProxyTarget != 0, calls getTrap(target, propKey, receiver) via fn_apply
let private compileInvokeAccessorGetter (jit: JitCompiler) : int64 =
    let a = Masm.Asm()
    let fnApplyAddr = Js.Runtime.BuiltinRegistry.getAddress "fn_apply"
    let fnMem = ctxMem ContextOffsets.AccessorGetterFn
    let thisMem = ctxMem ContextOffsets.AccessorThisObj
    let proxyTarget = ctxMem ContextOffsets.ProxyTarget
    let propKey = ctxMem ContextOffsets.ProxyPropKey
    let receiver = ctxMem ContextOffsets.ProxyReceiver
    accessorEnter a
    let normal = a.NewLabel()
    let bad = a.NewLabel()
    let getterReturn = a.NewLabel()
    a.Ld(Reg.R0, proxyTarget)
    a.Branch(CZero Reg.R0, normal)

    // ---- Proxy GET path ----
    // getTrap(target, propKey, receiver) through fn_apply with a fresh args array.
    a.Ld(Reg.R3, fnMem)                                // getTrap
    a.Ld(Reg.R1, thisMem)                              // handler
    a.Ld(Reg.R8, proxyTarget)
    a.Ld(Reg.R9, propKey)
    a.Ld(Reg.R10, receiver)
    emitResolveTrapCode a Reg.R3 Reg.R6 Reg.R6 bad
    a.Zero Reg.R0
    a.St(proxyTarget, Reg.R0)
    emitBumpSmallArray a Reg.R2 [ Reg.R8; Reg.R9; Reg.R10 ]
    a.CallJit(fnApplyAddr, [ Reg.R3; Reg.R1; Reg.R2 ])
    a.Jump(getterReturn)

    // ---- Normal getter path ----
    a.Bind normal
    a.Ld(Reg.R3, fnMem)
    a.Ld(Reg.R1, thisMem)
    // An accessor without a getter (defined with only a setter: the slot holds 0) or a
    // getter that is not a heap reference reads as undefined. Vue's reactivity proxies
    // read setter-only properties; fn_apply threw a TypeError for the 0.
    a.Branch(CZero Reg.R3, bad)
    a.Branch(CTest(false, W64, Reg.R3, Imm 7L), bad)
    // Dispatch through fn_apply with no user arguments (argsArray = undefined).
    a.MovI(Reg.R2, undefinedBits)
    a.CallJit(fnApplyAddr, [ Reg.R3; Reg.R1; Reg.R2 ])
    a.Jump(getterReturn)

    a.Bind bad
    a.MovI(jsResult, undefinedBits)
    a.Bind getterReturn
    // The getter result is in jsResult.
    accessorReturn a [ fnMem; thisMem; proxyTarget; propKey; receiver ]

    let funcAddr, code = writeAsm jit a
    Js.Runtime.BuiltinRegistry.registerByAddress "invoke_accessor_getter" funcAddr 1
    printfn "  compiled invoke_accessor_getter (%d bytes) @ 0x%X" code.Length funcAddr
    funcAddr

/// Cached delegate for calling microtask closures from managed code
let mutable private microtaskCallerDelegate: CompiledFuncWithHeap option = None
let mutable private nativeMicrotaskCheckpointDelegate: CompiledFuncWithHeap option = None
let mutable private nativeMicrotaskCheckpointBuiltinAddr: int64 option = None

/// Drain the native microtask queue (at most 10000 callbacks) through fn_apply.
/// Uses R3 (callback) and R15 (args array) as preserved working registers (the
/// caller saved them), the frame word `counter` as the dispatched count, and resets
/// SP to FP - `frameBytes` after each call. Leaves the count (or undefined) in jsResult.
let private emitNativeMicrotaskCheckpointBody
    (a: Masm.Asm)
    (counter: Mem)
    (frameBytes: int)
    (returnUndefined: bool)
    =
    let allocMem = ctxMem ContextOffsets.AllocPtr
    let headMem = ctxMem ContextOffsets.MicrotaskQueueHead
    let tailMem = ctxMem ContextOffsets.MicrotaskQueueTail
    let fnApplyAddr = Js.Runtime.BuiltinRegistry.getAddress "fn_apply"
    let slotDisp (slot: int64) = int (Js.QuoteLang.TypedPtr.Offsets.ArrayData + slot * 4L)
    let nodeCallbackDisp = slotDisp Js.Runtime.Microtask.NodeSlots.Callback
    let nodeArgsDisp = slotDisp Js.Runtime.Microtask.NodeSlots.Args
    let nodeNextDisp = slotDisp Js.Runtime.Microtask.NodeSlots.Next
    let loop = a.NewLabel()
    let fin = a.NewLabel()
    let clearQueue = a.NewLabel()
    let abs = Reg.R6

    /// Follow forwarding cells from heap offset `r` (abs := its address); `bad` on a
    /// null forward.
    let followForwarding (r: Reg) (bad: Masm.Label) =
        let check = a.NewLabel()
        let notForwarded = a.NewLabel()
        a.Lea(abs, Mem.idx heapBase r 1 0)
        a.Bind check
        a.Ld8(Reg.R0, Mem.at abs 0)
        a.Branch(CCmp(Ne, W64, Reg.R0, Imm 7L), notForwarded)
        a.Ld32(r, Mem.at abs 4)                       // forwarded heap offset
        a.Branch(CZero r, bad)
        a.Lea(abs, Mem.idx heapBase r 1 0)
        a.Jump(check)
        a.Bind notForwarded

    a.Zero Reg.R0
    a.St(counter, Reg.R0)
    a.Bind loop
    a.Ld(Reg.R0, counter)
    a.Branch(CCmp(Ge, W64, Reg.R0, Imm 10000L), fin)
    a.Ld(Reg.R2, headMem)
    a.Branch(CZero Reg.R2, fin)

    // Queue head is a compressed heap value pointing at a small JS array node:
    // [callback, argsArrayOrZero, nextNodeOrZero]. Follow any forwarding cell
    // before reading its slots.
    a.Branch(CTest(false, W64, Reg.R2, Imm 7L), clearQueue)
    followForwarding Reg.R2 clearQueue
    a.Ld8(Reg.R0, Mem.at abs 0)
    a.Branch(CCmp(Ne, W64, Reg.R0, Imm 4L), clearQueue)

    a.Ld32(Reg.R3, Mem.at abs nodeCallbackDisp)      // callback heap offset
    a.Ld32(Reg.R15, Mem.at abs nodeArgsDisp)         // args array heap offset, or 0 for none
    a.Ld32(Reg.R1, Mem.at abs nodeNextDisp)          // next node heap offset
    a.St(headMem, Reg.R1)
    a.SkipIf(CNotZero Reg.R1, fun () ->
        a.Zero Reg.R0
        a.St(tailMem, Reg.R0))

    a.Branch(CZero Reg.R3, loop)
    // Callback must be a heap-offset closure. Follow forwarding cells, then
    // check the native function table without exposing the value to managed code.
    a.Branch(CTest(false, W64, Reg.R3, Imm 7L), loop)
    followForwarding Reg.R3 loop
    a.Ld32(Reg.R0, Mem.at abs 4)
    a.AndI(Reg.R0, 7L)
    a.Branch(CCmp(Ne, W64, Reg.R0, Imm 1L), loop)
    a.Emit(Masm.load W32 true Reg.R2 (Mem.at abs 4))
    a.AndI(Reg.R2, -8L)
    a.MovI(Reg.R0, int64 (Js.Runtime.FuncTable.baseAddress()))
    a.Ld(Reg.R2, Mem.idx Reg.R0 Reg.R2 1 0)
    a.Branch(CZero Reg.R2, loop)

    a.MovI(Reg.R2, undefinedBits)
    a.SkipIf(CZero Reg.R15, fun () -> a.Mov(Reg.R2, Reg.R15))
    a.MovI(Reg.R1, undefinedBits)                    // thisArg = undefined
    // Count DISPATCHED callbacks, not popped nodes.  Every reject path above
    // jumps back to the loop head without running the callback; bumping the
    // counter before those checks made a silently-dropped microtask report as
    // successfully drained.
    a.Bump(counter, 1L)
    a.Ld(allocPtr, allocMem)
    a.CallJit(fnApplyAddr, [ Reg.R3; Reg.R1; Reg.R2 ])
    a.Mov(Reg.SP, Reg.FP)
    a.AdjustSp(-frameBytes)
    a.Ld(allocPtr, allocMem)
    a.Jump(loop)

    a.Bind clearQueue
    a.Zero Reg.R0
    a.St(headMem, Reg.R0)
    a.St(tailMem, Reg.R0)

    a.Bind fin
    a.St(allocMem, allocPtr)
    if returnUndefined then a.MovI(jsResult, undefinedBits)
    else a.Ld(jsResult, counter)

let private compileNativeMicrotaskCheckpoint (jit: JitCompiler) : unit =
    if nativeMicrotaskCheckpointDelegate.IsNone || nativeMicrotaskCheckpointBuiltinAddr.IsNone then
        // Managed entry (a native function: the context record in Abi.arg 0 holds the
        // allocation pointer at +0 and the heap base at +48). Saves the registers the
        // managed caller expects preserved; the counter sits below the save area.
        let a = Masm.Asm()
        let saved = JitConvention.managedPreserved
        let counterDisp = JitConvention.Frame.firstSpillSlot ()
        let frameBytes = Abi.roundStack (-counterDisp)
        a.Enter()
        a.Push saved
        a.AdjustSp(-(frameBytes - Abi.pushSize saved.Length))
        let ctxArg = JitConvention.entryContext ()
        a.Ld(heapBase, Mem.at ctxArg 48)
        a.Ld(allocPtr, Mem.at ctxArg 0)
        emitNativeMicrotaskCheckpointBody a (fpMem counterDisp) frameBytes false
        a.Mov(Abi.ret (), jsResult)
        for b in JitConvention.Frame.restoreManagedPreservedFromBytes Reg.FP do a.Emit b
        a.Leave()
        a.Ret()
        let managedAddr, managedCode = writeAsm jit a
        nativeMicrotaskCheckpointDelegate <- Some (Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(nativeint managedAddr))
        printfn "  compiled native_microtask_checkpoint_managed (%d bytes) @ 0x%X" managedCode.Length managedAddr

        // JIT builtin entry: R3 at [FP-8], R15 at [FP-16], counter at [FP-24].
        let b = Masm.Asm()
        let builtinFrame = 32
        b.Enter()
        b.AdjustSp(-builtinFrame)
        b.St(fpMem -8, Reg.R3)
        b.St(fpMem -16, Reg.R15)
        emitNativeMicrotaskCheckpointBody b (fpMem -24) builtinFrame false
        b.Ld(Reg.R15, fpMem -16)
        b.Ld(Reg.R3, fpMem -8)
        b.Leave()
        b.Ret()
        let builtinAddr, builtinCode = writeAsm jit b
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

/// A hand-assembled collector helper with the builtin convention: arguments in the
/// caller's stack slots (argument k at [FP + 16 + 8k] after the frame is set up),
/// every abstract register except jsResult restored, the result in jsResult.
/// `argRegs.[k]` receives argument k; `body` runs with `saved` pushed.
let private writeGcHelper (jit: JitCompiler) (name: string) (saved: Reg list) (argRegs: Reg list) (body: Masm.Asm -> unit) =
    let a = Masm.Asm()
    a.Enter()
    a.Push saved
    argRegs |> List.iteri (fun k r -> a.Ld(r, inSlot k))
    body a
    a.Pop saved
    a.Leave()
    a.Ret()
    let addr, _ = writeAsm jit a
    Js.Runtime.BuiltinRegistry.registerByAddressWithMode (Some Js.QuoteLang.Compile.LowLevelNoGc) name addr argRegs.Length
    addr

/// A collector helper that calls a native (C ABI) function with its stack arguments:
/// the native caller-saved registers (except jsResult) and the SP-save register are
/// preserved; `prepare` may move SP down (by whole granules) before the call and sees
/// the arguments in Abi.arg k; `finish` runs after the call with SP as `prepare` left
/// it and the native result in Abi.ret (), and must leave the result in jsResult.
let private writeGcNativeHelper
    (jit: JitCompiler) (name: string) (arity: int) (importKey: string, target: int64)
    (prepare: Masm.Asm -> unit) (finish: Masm.Asm -> unit) =
    let saveSp = Reg.R3
    let saved = (Abi.callerSaved () |> List.filter (fun r -> r <> jsResult)) @ [ saveSp ]
    let args = [ for k in 0 .. arity - 1 -> Abi.arg k ]
    writeGcHelper jit name saved args (fun a ->
        prepare a
        // Through the import slot: the target is process-local (snapshot code).
        a.NativeCallSlot(saveSp, importKey, target)
        finish a)

let private compileNativeGcTrampoline (jit: JitCompiler) : int64 =
    let ctxAddr = int64 contextPtr
    let isLinux = OperatingSystem.IsLinux()
    // gc_protect_range(addr, len, prot): mprotect, for the trap mode of JS_GC_POISON
    // (the collector makes the evacuated semispace inaccessible).
    writeGcNativeHelper jit "gc_protect_range" 3 (Js.Asm.LinuxIpc.OsNative.importKey "mprotect", Js.Asm.LinuxIpc.OsNative.libcExport "mprotect")
        ignore (fun a -> a.Mov(jsResult, Abi.ret ()))
    |> ignore
    // gc_clock(clockId): clock_gettime in nanoseconds, for JS_GC_PAUSE_LOG. The
    // collector passes the Linux clock ids (1 = CLOCK_MONOTONIC, 3 =
    // CLOCK_THREAD_CPUTIME_ID); they are mapped to the running OS's here.
    writeGcNativeHelper jit "gc_clock" 1 (Js.Asm.LinuxIpc.OsNative.importKey "clock_gettime", Js.Asm.LinuxIpc.OsNative.libcExport "clock_gettime")
        (fun a ->
            a.AdjustSp(-16)                         // the timespec
            if not isLinux then
                let id = Abi.arg 0
                let mapClock (linuxId: int64) (osId: int) =
                    a.SkipIf(CCmp(Ne, W64, id, Imm linuxId), fun () -> a.MovI(id, int64 osId))
                mapClock 1L Js.Asm.LinuxIpc.OsNative.ClockMonotonic
                mapClock 3L 16                      // macOS CLOCK_THREAD_CPUTIME_ID
            a.Lea(Abi.arg 1, spMem 0))
        (fun a ->
            a.Ld(jsResult, spMem 0)
            a.Alu(Mul, jsResult, jsResult, Imm 1000000000L)
            a.Ld(Reg.R1, spMem 8)
            a.AddR(jsResult, Reg.R1)
            a.AdjustSp 16)
    |> ignore
    // gc_release_range(addr, len): give an evacuated old space back to the system,
    // which also zeroes it (Linux: madvise MADV_DONTNEED; elsewhere the OS helper).
    if isLinux then
        writeGcNativeHelper jit "gc_release_range" 2 (Js.Asm.LinuxIpc.OsNative.importKey "madvise", Js.Asm.LinuxIpc.OsNative.libcExport "madvise")
            (fun a -> a.MovI(Abi.arg 2, int64 Js.Asm.LinuxIpc.OsNative.MadvDontneed))
            (fun a -> a.Mov(jsResult, Abi.ret ()))
        |> ignore
    else
        writeGcNativeHelper jit "gc_release_range" 2 (Js.Asm.LinuxIpc.OsNative.releaseRangeZeroedKey, Js.Asm.LinuxIpc.OsNative.releaseRangeZeroedPtr)
            ignore (fun a -> a.Mov(jsResult, Abi.ret ()))
        |> ignore
    // The collector's slot helpers, hand-assembled (the code generator spills every intermediate
    // to the frame, and the collector's slot loops are what a promotion spends its time in). Both
    // read 32-bit slots; a reference is a non-zero value with the low three bits clear, `heapBase`
    // added, inside [c0Lo, c0Hi) or [c1Lo, c1Hi) (condemned space).
    //   gc_next_ref(p, end, heapBase, c0Lo, c0Hi, c1Lo, c1Hi, mask, base): the address of the first
    //     slot in [p, end) that holds such a reference, or `end`. Slot i = (address - base) / 4 is looked
    //     at only if bit i (mod 64) of `mask` is set (-1: all), the F# aggregates' root mask.
    // Registers: R6 = p, R7 = end, R2 = heapBase, R8/R9 = c0, R10/R11 = c1, R12 = mask or stride,
    // R13 = base, R1 = scratch; jsResult (R0) holds the slot value.
    let p, pend, hb, c0Lo, c0Hi, c1Lo, c1Hi = Reg.R6, Reg.R7, Reg.R2, Reg.R8, Reg.R9, Reg.R10, Reg.R11
    let v = jsResult
    // From "v = the slot's 32-bit value" to falling through on a hit (v = the referent's
    // address), branching to `miss` otherwise. Condemned bounds compare signed (as before).
    let refTest (a: Masm.Asm) (miss: Masm.Label) =
        let try1 = a.NewLabel()
        let hit = a.NewLabel()
        a.Branch(CZero v, miss)
        a.Branch(CTest(false, W64, v, Imm 7L), miss)
        a.AddR(v, hb)
        a.Branch(CCmp(Lt, W64, v, Rg c0Lo), try1)
        a.Branch(CCmp(Lt, W64, v, Rg c0Hi), hit)
        a.Bind try1
        a.Branch(CCmp(Lt, W64, v, Rg c1Lo), miss)
        a.Branch(CCmp(Ge, W64, v, Rg c1Hi), miss)
        a.Bind hit
    let nextRefAddr =
        writeGcHelper jit "gc_next_ref" [ p; pend; hb; Reg.R1; c0Lo; c0Hi; c1Lo; c1Hi; Reg.R12; Reg.R13 ]
            [ p; pend; hb; c0Lo; c0Hi; c1Lo; c1Hi; Reg.R12; Reg.R13 ]
            (fun a ->
                let loop = a.NewLabel()
                let none = a.NewLabel()
                let found = a.NewLabel()
                let out = a.NewLabel()
                a.Bind loop
                a.Branch(CCmp(GeU, W64, p, Rg pend), none)
                a.Ld32(v, Mem.at p 0)
                a.AddI(p, 4L)
                // refTest only does arithmetic. Check the bitmap before returning a
                // candidate, not on every slot (and never shift the all-roots mask).
                refTest a loop
                a.Branch(CCmp(Eq, W64, Reg.R12, Imm(-1L)), found)
                a.Lea(Reg.R1, Mem.at p -4)
                a.SubR(Reg.R1, Reg.R13)
                a.ShrI(Reg.R1, 2)
                a.Alu(Shr, Reg.R1, Reg.R12, Rg Reg.R1)       // bit i (mod 64) of the mask
                a.Branch(CTest(true, W64, Reg.R1, Imm 1L), loop)
                a.Bind found
                a.Lea(v, Mem.at p -4)
                a.Jump(out)
                a.Bind none
                a.Mov(v, pend)
                a.Bind out)
    ignore nextRefAddr
    // gc_next_ref_strided(p, end, heapBase, c0Lo, c0Hi, c1Lo, c1Hi, stride): the address of the first
    // slot p + k * stride below `end` that holds a reference into condemned space, or `end`. The
    // shape table's name slots (one per 24-byte descriptor, every descriptor of a block below
    // ShapeCount a root): one call per block instead of one collector call per descriptor.
    writeGcHelper jit "gc_next_ref_strided" [ p; pend; hb; c0Lo; c0Hi; c1Lo; c1Hi; Reg.R12 ]
        [ p; pend; hb; c0Lo; c0Hi; c1Lo; c1Hi; Reg.R12 ]
        (fun a ->
            let loop = a.NewLabel()
            let none = a.NewLabel()
            let out = a.NewLabel()
            a.Bind loop
            a.Branch(CCmp(GeU, W64, p, Rg pend), none)
            a.Ld32(v, Mem.at p 0)
            a.AddR(p, Reg.R12)
            refTest a loop
            a.Mov(v, p)
            a.SubR(v, Reg.R12)
            a.Jump(out)
            a.Bind none
            a.Mov(v, pend)
            a.Bind out)
    |> ignore
    // gc_copy(dst, src, bytes): bytes / 8 words, the ranges not overlapping (a collection's object copy).
    writeGcHelper jit "gc_copy" [ Reg.R7; Reg.R6; Reg.R1 ] [ Reg.R7; Reg.R6; Reg.R1 ]
        (fun a ->
            a.AndI(Reg.R1, -8L)
            a.Emit(Masm.copyBytes Reg.R7 Reg.R6 Reg.R1)
            a.Zero v)
    |> ignore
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
    // The trampoline: a native function gc(currentFp, spillBase) callable from .NET and
    // from JIT code (force_minor_gc, the allocation slow path). Saves every callee-saved
    // register it uses, loads the heap registers from the context, and calls the compiled
    // collector with its two arguments in stack slots ([FP+16] = currentFp, [FP+24] = the
    // second argument).
    let a = Masm.Asm()
    let saved = JitConvention.managedPreserved
    a.Enter()
    a.Push saved
    a.MovI(Reg.R0, ctxAddr)
    a.Ld(heapBase, Mem.at Reg.R0 (int ContextOffsets.HeapBase))
    a.Ld(allocPtr, Mem.at Reg.R0 (int ContextOffsets.AllocPtr))
    a.CallJit(gcCollectAddr, [ Abi.arg 0; Abi.arg 1 ])
    a.Mov(Abi.ret (), jsResult)
    for b in JitConvention.Frame.restoreManagedPreservedFromBytes Reg.FP do a.Emit b
    a.Leave()
    a.Ret()
    writeExternalPerfMappedAsm jit "compile_compileNativeGcTrampoline" a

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
    // The collector walks frames from its first argument: the caller's frame pointer.
    let a = Masm.Asm()
    a.St(ctxMem ContextOffsets.AllocPtr, allocPtr)
    a.Enter()
    a.AdjustSp(-16)
    a.St(fpMem -8, Reg.R3)
    a.Ld(Abi.arg 0, fpMem 0)
    a.Ld(Abi.arg 1, ctxMem ContextOffsets.GcRootSpillBase)
    a.NativeCall(Reg.R3, trampolineAddr)
    a.Ld(Reg.R3, fpMem -8)
    a.Ld(allocPtr, ctxMem ContextOffsets.AllocPtr)
    a.MovI(jsResult, undefinedBits)
    a.Leave()
    a.Ret()
    let forceAddr, _ = writeAsm jit a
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
    let a = Masm.Asm()
    let slow = a.NewLabel()
    let found = a.NewLabel()
    a.Enter()
    a.MovI(Reg.R0, Js.Runtime.Builtins.builtinPerfEnabledAddr)
    a.Ld(Reg.R0, Mem.at Reg.R0 0)
    a.Branch(CNotZero Reg.R0, slow)
    a.Ld(Reg.R7, inSlot 0)
    a.Ld(Reg.R6, inSlot 1)
    emitPlainObjOwnShapePropLookup a false found slow slow
    a.Bind slow
    a.Leave()
    a.JumpAbs slowObjGetByNameAddr

    a.Bind found
    emitLoadMatchedPlainSlotFromDescriptor a
    // Accessor slots (flag 0x80 with getter/setter bits 0x18) and holes take the slow path.
    a.SkipIf(CTest(true, W64, Reg.R0, Imm 0x80L), fun () ->
        a.Branch(CTest(false, W64, Reg.R0, Imm 0x18L), slow))
    a.Branch(CCmp(Eq, W64, Reg.R9, Imm 7L), slow)
    a.MovI(Reg.R0, 1L)
    a.St(Mem.at heapBase (int (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound")) - ContextSize), Reg.R0)
    a.Mov(jsResult, Reg.R9)
    a.Leave()
    a.Ret()

    let addr, _code = writeAsm jit a
    addr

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
    let objGetPropFlagsAddr = compileSingleBuiltin jit (createObjGetPropFlagsBuiltin ctxAddr) 2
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
    // The raw [[GetPrototypeOf]]: the Proxy-following one replaces it below.
    compileSingleBuiltin jit (createObjSetInheritedBuiltin ctxAddr (Js.Runtime.BuiltinRegistry.getAddress "js_object_get_prototype_static")) 3 |> ignore
    compileSingleBuiltin jit (createFnMetaLiveBuiltin (Js.Runtime.BuiltinRegistry.getAddress "fn_meta")) 3 |> ignore
    compileSingleBuiltin jit (createObjSetStrictReasonBuiltin ctxAddr (Js.Runtime.BuiltinRegistry.getAddress "js_object_get_prototype_static")) 2 |> ignore
    compileSingleBuiltin jit (createReflectDeletePropertyBuiltin()) 2 |> ignore
    // The storage operations. Object.create and Object.defineProperties join the
    // coercion group below, after the accessors and proxy operations are available.
    compileSingleBuiltin jit (createJsObjectDefinePropertyBuiltin ctxAddr objGetByNameAddr objSetPropFlagsAddr objGetPropFlagsAddr) 4 |> ignore
    compileSingleBuiltin jit (createJsObjectGetOwnPropertyDescriptorBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createReflectDefinePropertyBuiltin()) 3 |> ignore
    let methodArrIndexOfAddr = Js.Runtime.BuiltinRegistry.getAddress "method_arr_indexOf"
    let methodArrIndexOfFromAddr = Js.Runtime.BuiltinRegistry.getAddress "method_arr_indexOf_from"
    compileSingleBuiltin jit (createJsArrayIndexOfBuiltin methodArrIndexOfAddr methodArrIndexOfFromAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsArrayIsArrayBuiltin ()) 2 |> ignore
    compileSingleBuiltin jit (createJsArrayIsArrayStaticBuiltin ()) 1 |> ignore
    compileSingleBuiltin jit (createJsonStringifyFastBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createJsObjectGetOwnPropertySymbolsBuiltin ()) 1 |> ignore
    compileSingleBuiltin jit (createObjPreventExtensionsBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createObjIsExtensibleBuiltin ctxAddr) 1 |> ignore
    let proxyBaselineNamedGetSlot = Js.Runtime.FuncTable.allocSlot()
    let fnApplyAddr = compileFnApply jit proxyBaselineNamedGetSlot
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
    let proxyGetTargetAddr = Js.Runtime.BuiltinRegistry.getAddress "proxy_get_target"
    let proxyGetHandlerAddr = Js.Runtime.BuiltinRegistry.getAddress "proxy_get_handler"
    compileBatchBuiltins jit [
        for b in createBaselineNamedAccessBuiltins objGetByNameAddr objSetPropAddr proxyGetTargetAddr proxyGetHandlerAddr (Js.Runtime.BuiltinRegistry.getAddress "js_same_value") fnApplyAddr invokeAccessorGetterAddr invokeAccessorSetterAddr do
            yield (b, List.length b.Parameters)
    ]
    Js.Runtime.FuncTable.patch proxyBaselineNamedGetSlot (Js.Runtime.BuiltinRegistry.getAddress "baseline_named_get")
    // Reading an ownKeys trap may itself invoke a handler Proxy's get trap.
    compileBatchBuiltins jit [
        for b in createProxyOwnKeysBuiltins fnApplyAddr (Js.Runtime.BuiltinRegistry.getAddress "baseline_named_get") Js.Runtime.BuiltinRegistry.getAddress do
            yield (b, List.length b.Parameters)
    ]
    compileSingleBuiltin jit (createJsObjectGetOwnPropertySymbolsBuiltin ()) 1 |> ignore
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
    compileSingleBuiltin jit (createJsConstructApplyBuiltin fnApplyAddr (Js.Runtime.BuiltinRegistry.getAddress "baseline_named_get") (Js.Runtime.BuiltinRegistry.getAddress "hidden_slot_get") (Js.Runtime.BuiltinRegistry.getAddress "hidden_slot_set") (Js.Runtime.BuiltinRegistry.getAddress "fn_is_constructor")) 3 |> ignore
    compileSingleBuiltin jit (createReflectConstructBuiltin()) 3 |> ignore
    let jsGetByValAddr = Js.Runtime.BuiltinRegistry.getAddress "js_get_by_val"
    compileSingleBuiltin jit (createJsArrayBufferConstructorCallBuiltin ()) 2 |> ignore
    compileSingleBuiltin jit (createJsArrayBufferConstructorBuiltin jsGetByValAddr) 3 |> ignore
    compileSingleBuiltin jit (createJsArrayBufferChangeBuiltin ()) 4 |> ignore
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
    Js.Runtime.Builtins.setShapeShareFloor 0L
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
        Js.Compile.BaselineV4.drainCompletedPageTiers ()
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
                Js.Compile.BaselineV4.drainCompletedPageTiers ()
                jitThreadProbe 1
                result <- func.Invoke(contextPtr)
                jitThreadProbe 2
                Js.Compile.BaselineV4.drainCompletedPageTiers ()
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
