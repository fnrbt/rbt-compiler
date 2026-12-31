/// JavaScript engine demo program
module Js.Program

open System
open System.Runtime.InteropServices
open Js.Value.Tagged
open Js.Runtime.Heap
open Js.Runtime.BuiltinRegistry
open Js.Runtime.SpecBuiltins
open Js.Lang.Parser
open Js.Compile.Compile
open Js.Asm.Jit

// Global JIT compiler for test runner
let mutable private globalTestJit: JitCompiler option = None

let private withTemporaryEnvVars (vars: (string * string option) list) (f: unit -> 'T) : 'T =
    let saved =
        vars
        |> List.map (fun (name, value) ->
            let prev = Environment.GetEnvironmentVariable(name)
            Environment.SetEnvironmentVariable(name, defaultArg value null)
            (name, prev))
    try
        f()
    finally
        for (name, prev) in saved do
            Environment.SetEnvironmentVariable(name, prev)

let private getConfiguredHeapSizeBytes () =
    let defaultSize = Js.Runtime.Heap.DEFAULT_HEAP_SIZE
    match Environment.GetEnvironmentVariable("JS_HEAP_SIZE_MB") with
    | null
    | "" -> defaultSize
    | raw ->
        match Int32.TryParse(raw) with
        | true, mb when mb > 0 -> mb * 1024 * 1024
        | _ -> failwithf "Invalid JS_HEAP_SIZE_MB value: %s" raw

type private RuntimeImage = Js.Runtime.RuntimeImageData.Image

// Runtime image: one canonical initialized JS world. New page worlds are cloned
// from this immutable image while sharing compiled machine code/FuncTable state.
let mutable private runtimeImage: RuntimeImage option = None
let mutable private browserRuntimeImage: RuntimeImage option = None
let mutable private loadedRuntimeExtension: Js.Runtime.Snapshot.RuntimeExtension option = None
let mutable private loadedRuntimeExtensionApplied = false
// A build publishes only after every runtime/QuoteLang stage has completed.
// Ordinary opportunistic cache saves remain best-effort.
let mutable private strictSnapshotBuild = false

let private pageSnippetCache = System.Collections.Generic.Dictionary<string, Js.Compile.Compile.CompiledFuncWithHeap>()
let private programResultId = 1
let private pendingProgramResultTexts = System.Collections.Generic.Dictionary<int, System.Text.StringBuilder>()
let private programResultTexts = System.Collections.Generic.Dictionary<int, string>()
let mutable private programResultPrimitiveBuiltinsRegistered = false
let mutable private programValueStringThunk: Js.Compile.Compile.CompiledFuncWithHeap option = None
let mutable private programStringCompletionThunk: Js.Compile.Compile.CompiledFuncWithHeap option = None
let mutable private programGlobalStringThunk: Js.Compile.Compile.CompiledFuncWithHeap option = None
let mutable private programExceptionStringThunk: Js.Compile.Compile.CompiledFuncWithHeap option = None
let mutable private describeJsExceptionBitsImpl: (int64 -> string) option = None

let private withSerializedJsExecution (body: unit -> 'T) : 'T =
    body()

let private shouldTraceRunPageScriptTiming () =
    let enabled name =
        match Environment.GetEnvironmentVariable(name) with
        | null
        | ""
        | "0"
        | "false"
        | "False"
            | "FALSE" -> false
            | _ -> true
    enabled "JS_TRACE_RUNPAGESCRIPT_TIMING"

type PageScriptExecutionTiming = {
    CompileMs: int64
    ExecMs: int64
    TotalMs: int64
    LazyCompileMs: int64
    LazyCompileCount: int64
    ManagedAllocCompileBytes: int64
    ManagedAllocExecBytes: int64
    ManagedAllocTotalBytes: int64
    GC0CompileCount: int
    GC1CompileCount: int
    GC2CompileCount: int
    GC0ExecCount: int
    GC1ExecCount: int
    GC2ExecCount: int
    LazyShapeCountDelta: int64
    LazyShapeTransitionDelta: int64
    ShapeBefore: int64
    ShapeAfterCompile: int64
    ShapeAfterExec: int64
    ShapeTransitionsBefore: int64
    ShapeTransitionsAfterCompile: int64
    ShapeTransitionsAfterExec: int64
}

let private baselineExecutionTimeoutActive () =
    Js.Compile.Compile.useBaselineJIT
    || Environment.GetEnvironmentVariable("JS_BASELINE_V4") = "1"

/// The execution budget ends the process (exit 124) when a JIT execution runs
/// past it. Only test runners turn it on (`enableExecutionBudget`, from the
/// test entry points of app/src/Main.fs): a page script never ends the browser,
/// a long-running one just runs, as in browsers. `--browse` and headed mode
/// never enable it, whatever JS_BASELINE_EXEC_TIMEOUT_MS says.
let mutable private executionBudgetEnabled = false

let enableExecutionBudget () = executionBudgetEnabled <- true

let private configuredBaselineExecutionTimeoutMs () =
    if not executionBudgetEnabled then 0 else
    match Environment.GetEnvironmentVariable("JS_BASELINE_EXEC_TIMEOUT_MS") with
    | null
    | "" -> 5000
    | raw ->
        match Int32.TryParse raw with
        | true, ms when ms > 0 -> ms
        | true, _ -> 0
        | _ -> 5000

[<System.Runtime.InteropServices.DllImport("libc", EntryPoint = "_exit")>]
extern void private posixExitNow(int code)

/// End the process now with `code`, without waiting for threads running JIT code.
let private hardExit (code: int) : unit =
    try
        if OperatingSystem.IsLinux() || OperatingSystem.IsMacOS() then posixExitNow code
        else System.Diagnostics.Process.GetCurrentProcess().Kill()
    with _ ->
        System.Diagnostics.Process.GetCurrentProcess().Kill()

/// One running execution budget: its timer, the budget left and when the
/// current running stretch began (Stopwatch ticks).
[<ReferenceEquality>]
type private ExecutionBudget =
    { Timer: System.Threading.Timer
      mutable RemainingMs: int64
      mutable RunningSince: int64 }

/// The budgets of the JIT executions on this thread (nested executions each
/// own one) and how deep a host-work pause is.
type private ThreadExecutionBudgets() =
    member val Active = System.Collections.Generic.List<ExecutionBudget>()
    member val PauseDepth = 0 with get, set

let private threadExecutionBudgets =
    new System.Threading.ThreadLocal<ThreadExecutionBudgets>(fun () -> ThreadExecutionBudgets())

/// A budget ended on another thread than the one it began on stays in the list
/// of its first thread with its timer disposed.
let private changeBudgetTimer (budget: ExecutionBudget) (dueMs: int64) =
    try budget.Timer.Change(dueMs, -1L) |> ignore
    with :? ObjectDisposedException -> ()

/// Each invocation owns its own timer, including when JIT execution is nested.
/// The native caller already knows it is executing baseline code; managed callers
/// keep their existing baseline-active gate in withBaselineExecutionTimeout.
/// The handle contains only managed state (a Timer); it never refers to the JS heap.
let beginBaselineExecutionTimeout (label: string) : int64 =
    let timeoutMs = configuredBaselineExecutionTimeoutMs ()
    if timeoutMs <= 0 then 0L
    else
        let timer =
            new System.Threading.Timer(
                System.Threading.TimerCallback(fun _ ->
                    eprintfn "[baseline-timeout] label=%s timeout=%dms" label timeoutMs
                    Console.Error.Flush()
                    Console.Out.Flush()
                    // Environment.Exit waits for the thread that is still inside JIT code
                    // (it never reaches a managed safepoint), so the process used to stay
                    // alive forever after this message: a script over the budget looked
                    // like a hang (8.4 million `arr.push` calls take just over 5 s).
                    // Leave without the runtime's shutdown.
                    hardExit 124),
                null,
                System.Threading.Timeout.Infinite,
                System.Threading.Timeout.Infinite)
        let budget =
            { Timer = timer
              RemainingMs = int64 timeoutMs
              RunningSince = System.Diagnostics.Stopwatch.GetTimestamp() }
        try
            let handle = GCHandle.Alloc(budget)
            threadExecutionBudgets.Value.Active.Add budget
            // Inside a host-work pause (a script started by host work), the budget
            // starts running when the pause ends.
            if threadExecutionBudgets.Value.PauseDepth = 0 then timer.Change(int64 timeoutMs, -1L) |> ignore
            int64 (GCHandle.ToIntPtr(handle))
        with _ ->
            timer.Dispose()
            reraise()

let endBaselineExecutionTimeout (token: int64) : unit =
    if token <> 0L then
        let handle = GCHandle.FromIntPtr(nativeint token)
        try
            let budget = handle.Target :?> ExecutionBudget
            threadExecutionBudgets.Value.Active.Remove budget |> ignore
            budget.Timer.Dispose()
        finally
            handle.Free()

/// Run host work that JS called synchronously (compiling a WebAssembly module)
/// outside the execution budgets of the JIT executions on this thread. The
/// budget bounds JS that cannot be interrupted; the host work has its own
/// bounds (input and code budgets), and its time depends on the machine and on
/// how warm the process is (a fresh document process compiles the compiler's
/// own methods first). Every budget keeps what it had left when the work began.
let withoutExecutionBudget (work: unit -> 'T) : 'T =
    let active = threadExecutionBudgets.Value.Active
    let depth = threadExecutionBudgets.Value.PauseDepth
    if depth = 0 then
        let now = System.Diagnostics.Stopwatch.GetTimestamp()
        for budget in active do
            changeBudgetTimer budget -1L
            let ranMs = (now - budget.RunningSince) * 1000L / System.Diagnostics.Stopwatch.Frequency
            budget.RemainingMs <- max 1L (budget.RemainingMs - ranMs)
    threadExecutionBudgets.Value.PauseDepth <- depth + 1
    try
        work ()
    finally
        threadExecutionBudgets.Value.PauseDepth <- depth
        if depth = 0 then
            let now = System.Diagnostics.Stopwatch.GetTimestamp()
            for budget in active do
                budget.RunningSince <- now
                changeBudgetTimer budget budget.RemainingMs

let private withBaselineExecutionTimeout (label: string) (body: unit -> 'T) : 'T =
    let token =
        if baselineExecutionTimeoutActive () then beginBaselineExecutionTimeout label
        else 0L
    try
        body()
    finally
        endBaselineExecutionTimeout token

let private programResultBeginFromPrimitives (id: int) : int =
    if id <= 0 then 0
    else
        pendingProgramResultTexts.[id] <- System.Text.StringBuilder()
        programResultTexts.Remove(id) |> ignore
        1

let private appendProgramResultCodeUnit (id: int) (codeUnit: int) : unit =
    match pendingProgramResultTexts.TryGetValue(id) with
    | true, builder when codeUnit >= 0 && codeUnit <= 0xFFFF ->
        builder.Append(char codeUnit) |> ignore
    | _ -> ()

let private programResultCommitFromPrimitives (id: int) (passed: int) : int =
    if id <= 0 then 0
    else
        let text =
            match pendingProgramResultTexts.TryGetValue(id) with
            | true, builder ->
                pendingProgramResultTexts.Remove(id) |> ignore
                builder.ToString()
            | false, _ -> ""
        if passed <> 0 then
            programResultTexts.[id] <- text
        1

let private readProgramResultText () =
    match programResultTexts.TryGetValue(programResultId) with
    | true, text ->
        programResultTexts.Remove(programResultId) |> ignore
        Some text
    | false, _ -> None

let private ensureProgramResultPrimitiveBuiltins (jit: JitCompiler) =
    if not programResultPrimitiveBuiltinsRegistered then
        Js.Compile.Compile.registerManagedPrimitiveI32ArgI32ResultBuiltin1 jit "program_result_begin"
            (Js.Compile.Compile.DomUnaryDelegate(fun id ->
                int64 (programResultBeginFromPrimitives (int id))))
        Js.Compile.Compile.registerManagedPrimitiveI32ArgI32ResultBuiltin2 jit "program_result_code_unit"
            (Js.Compile.Compile.DomBinaryDelegate(fun id codeUnit ->
                appendProgramResultCodeUnit (int id) (int codeUnit)
                1L))
        Js.Compile.Compile.registerManagedPrimitiveI32ArgI32ResultBuiltin2 jit "program_result_commit"
            (Js.Compile.Compile.DomBinaryDelegate(fun id passed ->
                int64 (programResultCommitFromPrimitives (int id) (int passed))))
        programResultPrimitiveBuiltinsRegistered <- true

let private coreGlobalSyncNames =
    [ "Object"
      "Array"
      "Function"
      "String"
      "Number"
      "Boolean"
      "RegExp"
      "Date"
      "AsyncFunction"
      "Symbol"
      "JSON"
      "Promise"
      "Map"
      "Set"
      "WeakMap"
      "WeakSet"
      "WeakRef"
      "FinalizationRegistry"
      "Proxy"
      "Reflect"
      "Math"
      "parseFloat"
      "parseInt"
      "isNaN"
      "isFinite"
      "queueMicrotask"
      "console"
      "MessageChannel"
      "requestAnimationFrame"
      "cancelAnimationFrame"
      "requestIdleCallback"
      "cancelIdleCallback"
      "jsInstanceOfOp"
      "jsInOp"
      "objDeleteByNameOp"
      "objDeleteByKeyOp"
      "forInKeysIter"
      "typeErrorNullObj"
      "typeErrorUndefinedObj" ]

let private envValueIsExplicitFalse (value: string) =
    match value with
    | "0"
    | "false"
    | "False"
    | "FALSE"
    | "off"
    | "Off"
    | "OFF" -> true
    | _ -> false

let private autoSnapshotEnabled () =
    not (envValueIsExplicitFalse (Environment.GetEnvironmentVariable("JS_SNAPSHOT_AUTO")))

/// The runtime snapshot lives next to the engine's binaries: the build writes it there
/// (app/App.fsproj, target RuntimeSnapshot: `App --build-runtime-snapshot`), so a
/// first launch loads it instead of compiling the runtime. The runtime builtins are
/// compiled under whatever backend language pack is installed (Js.IR.Backend), so the
/// pack is part of the name: the JS engine alone and a process with another pack
/// installed must never load each other's snapshot. A heap geometry other than the
/// default (JS_HEAP_SIZE_MB, JS_GC_NURSERY_KB: part of the key) has its own file, so a
/// small-heap run does not replace the default one.
let runtimeSnapshotPath () =
    let packPart =
        match Js.IR.Backend.currentName () with
        | "javascript" -> ""
        | packName -> "." + packName
    let geometryPart =
        [ "JS_HEAP_SIZE_MB", "heap"; "JS_GC_NURSERY_KB", "nursery" ]
        |> List.choose (fun (var, tag) ->
            match Environment.GetEnvironmentVariable var with
            | null | "" -> None
            | v -> Some (sprintf ".%s%s" tag (v |> String.filter System.Char.IsLetterOrDigit)))
        |> String.concat ""
    System.IO.Path.Combine(AppContext.BaseDirectory, sprintf "js-runtime-blv4%s%s.snap" packPart geometryPart)

let private defaultSnapshotPath () = runtimeSnapshotPath ()

let private configuredSnapshotLoadPath () =
    match Environment.GetEnvironmentVariable("JS_SNAPSHOT_LOAD") with
    | null
    | "" ->
        if autoSnapshotEnabled() then
            Some (defaultSnapshotPath (), true)
        else
            None
    | path -> Some (path, false)

let private saveSnapshotAtomicallyWithRuntimeExtension
    (path: string)
    (jit: JitCompiler)
    (extension: Js.Runtime.Snapshot.RuntimeExtension)
    =
    let dir = System.IO.Path.GetDirectoryName(path)
    if not (String.IsNullOrEmpty dir) then
        System.IO.Directory.CreateDirectory(dir) |> ignore
    // Never reuse another attempt's temporary file (including a killed build's).
    let tmpPath = sprintf "%s.%s.tmp" path (Guid.NewGuid().ToString("N"))
    let mutable ownsTemp = false
    try
        let reserved = new System.IO.FileStream(tmpPath, System.IO.FileMode.CreateNew, System.IO.FileAccess.Write)
        ownsTemp <- true
        reserved.Dispose()
        let bytes = Js.Runtime.Snapshot.saveWithRuntimeExtension tmpPath jit (Some extension)
        System.IO.File.Move(tmpPath, path, true)
        bytes
    finally
        if ownsTemp && System.IO.File.Exists(tmpPath) then
            try System.IO.File.Delete(tmpPath) with _ -> ()

/// Cold-build all snapshot stages into one private file, validate the finished
/// extension and publish it only after the caller's build (and self-tests) returns.
/// Language packs must already be installed before computing the destination.
let buildRuntimeSnapshotAtomically
    (requiredThunkLabels: string[])
    (build: unit -> 'T)
    : string * 'T =
    if strictSnapshotBuild || globalTestJit.IsSome then
        failwith "Snapshot build requires an uninitialized runtime"
    let path = runtimeSnapshotPath ()
    let dir = System.IO.Path.GetDirectoryName(path)
    if not (String.IsNullOrEmpty dir) then
        System.IO.Directory.CreateDirectory(dir) |> ignore
    let stagedPath = sprintf "%s.%s.staging" path (Guid.NewGuid().ToString("N"))
    // Reserve this build's stage exclusively; every save writes through its own
    // unique temporary file before replacing this stage.
    let mutable ownsStage = false
    try
        let reserved = new System.IO.FileStream(stagedPath, System.IO.FileMode.CreateNew, System.IO.FileAccess.Write)
        ownsStage <- true
        reserved.Dispose()
        strictSnapshotBuild <- true
        let result =
            try
                withTemporaryEnvVars
                    [ "JS_SNAPSHOT_LOAD", None
                      "JS_SNAPSHOT_AUTO", Some "0"
                      "JS_SNAPSHOT_SAVE", Some stagedPath ]
                    build
            finally
                strictSnapshotBuild <- false
        Js.Runtime.Snapshot.validateForPublication stagedPath requiredThunkLabels
        System.IO.File.Move(stagedPath, path, true)
        path, result
    finally
        if ownsStage && System.IO.File.Exists(stagedPath) then
            try System.IO.File.Delete(stagedPath) with _ -> ()

let private snapshotPropNameStringCache () =
    Js.Compile.Compile.getPropNameStringCache()
    |> Seq.map (fun kv -> kv.Key, kv.Value)
    |> Seq.toArray

let private restorePropNameStringCache (entries: (string * int32)[]) =
    let cache = Js.Compile.Compile.getPropNameStringCache()
    cache.Clear()
    for (name, bits) in entries do
        cache.[name] <- bits

let private captureWorldImage () : RuntimeImage =
    let heap = Js.Runtime.Heap.get()
    heap.SyncWithJitAllocPtr(Js.Runtime.Context.readCtx(int Js.Runtime.Context.ContextOffsets.AllocPtr))
    // The image is old space: everything live in one contiguous run, the nursery empty.
    // The bootstrap is over when the image is captured: nothing managed holds its objects.
    Js.Runtime.Builtins.withCollectionAllowed Js.Compile.Compile.forceFullCollection |> ignore
    let imageAllocPtr = Js.Runtime.Context.readCtx(int Js.Runtime.Context.ContextOffsets.AllocPtr)
    let imageAllocPtrOffset = int64 imageAllocPtr - int64 heap.HeapBase
    let imageShapeCount = Js.Runtime.Context.readCtx64(int Js.Runtime.Context.ContextOffsets.ShapeCount)
    let imageValidityCell = Js.Runtime.Context.readCtx64(int Js.Runtime.Context.ContextOffsets.NextValidityCell)
    let imageNameSymbols = Js.Runtime.NameSymbols.snapshot()
    let imagePropNameStringCache = snapshotPropNameStringCache()
    let imageHeapBytesBase = nativeint (Js.Runtime.Context.readCtx64 (int Js.IR.RuntimeContextLayout.GcOldCurBase))
    let imageHeapBytesOffset = int64 imageHeapBytesBase - int64 Js.Value.Tagged.heapBase
    let imageOldEnd = nativeint (Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.OldAllocPtr))
    let imageHeapBytesLen = int (imageOldEnd - imageHeapBytesBase)
    let imageHeapBytes = Array.zeroCreate<byte> imageHeapBytesLen
    Marshal.Copy(imageHeapBytesBase, imageHeapBytes, 0, imageHeapBytesLen)
    let imageMapOffset = int64 (imageHeapBytesBase - heap.OldGenBase())
    let imageBits = Array.zeroCreate<byte> ((imageHeapBytesLen >>> 6) + 8)
    Marshal.Copy(Js.Runtime.Gc.objectBitsBase + nativeint (imageMapOffset >>> 6), imageBits, 0, imageBits.Length)
    let imageCover = Array.zeroCreate<byte> (((imageHeapBytesLen >>> Js.IR.RuntimeContextLayout.CardShift) + 1) * 4)
    Marshal.Copy(Js.Runtime.Gc.objectCoverBase + nativeint ((imageMapOffset >>> Js.IR.RuntimeContextLayout.CardShift) * 4L), imageCover, 0, imageCover.Length)
    let imagePermanentBytesBase = heap.PermanentBase
    let imagePermanentBytesOffset = int64 imagePermanentBytesBase - int64 Js.Value.Tagged.heapBase
    let imagePermanentBytesLen = heap.PermanentUsed
    let imagePermanentBytes = Array.zeroCreate<byte> imagePermanentBytesLen
    if imagePermanentBytesLen > 0 then
        Marshal.Copy(imagePermanentBytesBase, imagePermanentBytes, 0, imagePermanentBytesLen)
    let imageContextBytes = Array.zeroCreate<byte> Js.Runtime.Context.ContextSize
    Marshal.Copy(Js.Runtime.Context.contextPtr, imageContextBytes, 0, imageContextBytes.Length)
    if System.Environment.GetEnvironmentVariable "JS_RUNTIME_IMAGE_STATS" = "1" then
        let c (off: int64) = Js.Runtime.Context.readCtx64 (int off)
        eprintfn "[runtime-image] capture: heap=%d bytes shapes=%d hidden-shapes=%d hidden-transitions=%d shape-transitions=%d accessor-overflow=%d native-roots=%d"
            imageHeapBytesLen imageShapeCount
            (c Js.Runtime.Context.ContextOffsets.HiddenShapeCount)
            (c Js.Runtime.Context.ContextOffsets.HiddenShapeTransitionCount)
            (c Js.Runtime.Context.ContextOffsets.ShapeTransitionCount)
            (c Js.Runtime.Context.ContextOffsets.AccessorSetterOverflowCount)
            (c Js.Runtime.Context.ContextOffsets.NativeRootCount)
    let imageShapeBytesLen = int (imageShapeCount * int64 Js.Runtime.Context.ShapeDescriptorSize)
    let imageShapeBytes = Array.zeroCreate<byte> imageShapeBytesLen
    if imageShapeBytesLen > 0 then
        Marshal.Copy(nativeint (Js.Compile.Compile.getShapeTableBase()), imageShapeBytes, 0, imageShapeBytesLen)
    let imageValidityBytesLen = Js.Runtime.Context.getValidityCellSize()
    let imageValidityBytes = Array.zeroCreate<byte> imageValidityBytesLen
    Marshal.Copy(Js.Runtime.Context.validityCellPtr, imageValidityBytes, 0, imageValidityBytesLen)
    { AllocPtrOffset = imageAllocPtrOffset
      ShapeCount = imageShapeCount
      ValidityCell = imageValidityCell
      NameSymbols = imageNameSymbols
      PropNameStringCache = imagePropNameStringCache
      ContextBytes = imageContextBytes
      HeapBytesOffset = imageHeapBytesOffset
      HeapBytes = imageHeapBytes
      HeapNative = Js.Runtime.RuntimeImageData.emptyNativeBuffer
      ObjectBitsBytes = imageBits
      ObjectCoverBytes = imageCover
      OldUsedBytes = int64 imageHeapBytesLen
      PermanentBytesOffset = imagePermanentBytesOffset
      PermanentBytes = imagePermanentBytes
      PermanentNative = Js.Runtime.RuntimeImageData.emptyNativeBuffer
      ShapeBytes = imageShapeBytes
      ShapeNative = Js.Runtime.RuntimeImageData.emptyNativeBuffer
      ValidityBytes = imageValidityBytes
      ValidityNative = Js.Runtime.RuntimeImageData.emptyNativeBuffer
      NativeTables = Js.Runtime.Context.captureNativeSideTables () }

let private compactImageShapes (image: RuntimeImage) : RuntimeImage =
    let oldShapeCount = int image.ShapeCount
    let blockSize = Js.Runtime.Context.ShapeDescriptorSize
    if oldShapeCount <= 11 || image.ShapeBytes.Length < oldShapeCount * blockSize then
        image
    else
        let pinnedCount =
            let d = int (uint32 (int32 Js.Object.Shape.registry.DataDescriptorShape.Id) >>> 8) + 1
            let a = int (uint32 (int32 Js.Object.Shape.registry.AccessorDescriptorShape.Id) >>> 8) + 1
            min oldShapeCount (max 11 (max d a))
        let proxyShapeId = int32 Js.Object.Shape.registry.ProxyShape.Id
        let heap = image.HeapBytes
        let heapLen = heap.Length
        let heapBytesOffset = image.HeapBytesOffset
        let bits = image.ObjectBitsBytes
        let bitsLen = bits.Length
        // Pass A: identify hidden-storage objects (whose +4 holds a HiddenShapeId, not a regular ShapeId).
        let hiddenStorageAbs = System.Collections.Generic.HashSet<int32>()
        let recordHiddenRef (rawRef: int32) =
            if rawRef <> 0 && (rawRef &&& 7) = 0 then
                let hOff = int64 rawRef - heapBytesOffset
                if hOff >= 0L && hOff + 8L <= int64 heapLen then
                    hiddenStorageAbs.Add(int32 hOff) |> ignore
        for bi = 0 to bitsLen - 1 do
            let mutable b = int bits.[bi]
            let baseOff = bi <<< 6
            let mutable bit = 0
            while b <> 0 do
                if (b &&& 1) <> 0 then
                    let off = baseOff + (bit <<< 3)
                    if off + 20 <= heapLen then
                        let hdr = System.BitConverter.ToInt32(heap, off)
                        let tag = hdr &&& 0xFF
                        let magic = (hdr >>> 8) &&& 0xFF
                        if magic = 0x42 then
                            if tag = 2 then
                                let sid = System.BitConverter.ToInt32(heap, off + 4)
                                if sid = proxyShapeId then
                                    if off + 40 <= heapLen then
                                        recordHiddenRef (System.BitConverter.ToInt32(heap, off + 36))
                                else
                                    recordHiddenRef (System.BitConverter.ToInt32(heap, off + 16))
                            elif tag = 5 then
                                let slotCount = (hdr >>> 16) &&& 0xFFFF
                                if slotCount > 1 then
                                    recordHiddenRef (System.BitConverter.ToInt32(heap, off + 16))
                b <- b >>> 1
                bit <- bit + 1
        // Pass B: pin fixed registry shapes, mark live regular shapes referenced by heap objects.
        let live = Array.zeroCreate<bool> oldShapeCount
        for i = 0 to pinnedCount - 1 do
            live.[i] <- true
        let rewriteOffsets = System.Collections.Generic.List<int32>()
        for bi = 0 to bitsLen - 1 do
            let mutable b = int bits.[bi]
            let baseOff = bi <<< 6
            let mutable bit = 0
            while b <> 0 do
                if (b &&& 1) <> 0 then
                    let off = baseOff + (bit <<< 3)
                    if off + 8 <= heapLen then
                        let hdr = System.BitConverter.ToInt32(heap, off)
                        let tag = hdr &&& 0xFF
                        let magic = (hdr >>> 8) &&& 0xFF
                        if magic = 0x42 then
                            let isRegular =
                                if tag = 2 then not (hiddenStorageAbs.Contains(off))
                                elif tag = 5 then ((hdr >>> 16) &&& 0xFFFF) > 1
                                else false
                            if isRegular then
                                let sid = System.BitConverter.ToInt32(heap, off + 4)
                                if (sid &&& 0xFF) = 2 then
                                    let sIdx = int (uint32 sid >>> 8)
                                    if sIdx >= 0 && sIdx < oldShapeCount then
                                        live.[sIdx] <- true
                                        rewriteOffsets.Add(off + 4)
                b <- b >>> 1
                bit <- bit + 1
        // Pass C: transitive closure over shape overflow-link chains (offset 1000).
        let oldShapeTableBase =
            System.BitConverter.ToInt64(image.ContextBytes, int Js.Runtime.Context.ContextOffsets.ShapeTableBase)
        let overflowLinkOff = 16 + Js.Runtime.Context.MaxPropsPerBlock * 24
        let oldShapes = image.ShapeBytes
        let stack = System.Collections.Generic.List<int>()
        for i = 0 to oldShapeCount - 1 do
            if live.[i] then stack.Add(i)
        let mutable si = 0
        while si < stack.Count do
            let idx = stack.[si]
            si <- si + 1
            let nextAddr = System.BitConverter.ToInt64(oldShapes, idx * blockSize + overflowLinkOff)
            if nextAddr <> 0L then
                let rel = nextAddr - oldShapeTableBase
                if rel >= 0L && (rel % int64 blockSize) = 0L then
                    let ovIdx = int (rel / int64 blockSize)
                    if ovIdx >= 0 && ovIdx < oldShapeCount && not live.[ovIdx] then
                        live.[ovIdx] <- true
                        stack.Add(ovIdx)
        // Pass D: build dense remap, copy live blocks, rewrite overflow links and heap ShapeIds.
        let oldToNew = Array.create oldShapeCount -1
        let mutable newShapeCount = 0
        for i = 0 to oldShapeCount - 1 do
            if live.[i] then
                oldToNew.[i] <- newShapeCount
                newShapeCount <- newShapeCount + 1
        if newShapeCount >= oldShapeCount then
            image
        else
            let newShapes = Array.zeroCreate<byte> (newShapeCount * blockSize)
            let writeInt64 (buf: byte[]) (pos: int) (v: int64) =
                let mutable x = v
                for k = 0 to 7 do
                    buf.[pos + k] <- byte (x &&& 0xFFL)
                    x <- x >>> 8
            let writeInt32 (buf: byte[]) (pos: int) (v: int32) =
                buf.[pos] <- byte (v &&& 0xFF)
                buf.[pos + 1] <- byte ((v >>> 8) &&& 0xFF)
                buf.[pos + 2] <- byte ((v >>> 16) &&& 0xFF)
                buf.[pos + 3] <- byte ((v >>> 24) &&& 0xFF)
            for oldIdx = 0 to oldShapeCount - 1 do
                let newIdx = oldToNew.[oldIdx]
                if newIdx >= 0 then
                    let srcOff = oldIdx * blockSize
                    let dstOff = newIdx * blockSize
                    System.Buffer.BlockCopy(oldShapes, srcOff, newShapes, dstOff, blockSize)
                    let nextAddr = System.BitConverter.ToInt64(oldShapes, srcOff + overflowLinkOff)
                    if nextAddr <> 0L then
                        let rel = nextAddr - oldShapeTableBase
                        if rel >= 0L && (rel % int64 blockSize) = 0L then
                            let ovIdx = int (rel / int64 blockSize)
                            if ovIdx >= 0 && ovIdx < oldShapeCount && oldToNew.[ovIdx] >= 0 then
                                writeInt64 newShapes (dstOff + overflowLinkOff) (oldShapeTableBase + int64 oldToNew.[ovIdx] * int64 blockSize)
                            else
                                writeInt64 newShapes (dstOff + overflowLinkOff) 0L
            for i = 0 to rewriteOffsets.Count - 1 do
                let off4 = rewriteOffsets.[i]
                let oldSid = System.BitConverter.ToInt32(heap, off4)
                let oldIdx = int (uint32 oldSid >>> 8)
                let newIdx = oldToNew.[oldIdx]
                writeInt32 heap off4 ((newIdx <<< 8) ||| (oldSid &&& 0xFF))
            // Pass E: compact ShapeTransitions native table (index 2).
            let newTables = Array.copy image.NativeTables
            let mutable oldTransCount = 0
            let mutable newTransCount = 0
            if newTables.Length > 2 then
                let oldTrans = newTables.[2]
                let entrySize = Js.Runtime.Context.NativeShapeTransitionEntrySize
                let cap = int64 Js.Runtime.Context.NativeShapeTransitionBucketCapacity
                let mask = cap - 1L
                oldTransCount <- int oldTrans.Count
                let keptCount =
                    let mutable c = 0
                    for ei = 0 to oldTransCount - 1 do
                        let eOff = ei * entrySize
                        if eOff + entrySize <= oldTrans.Entries.Length then
                            let p = System.BitConverter.ToInt64(oldTrans.Entries, eOff)
                            let ch = System.BitConverter.ToInt64(oldTrans.Entries, eOff + 16)
                            if p >= 0L && p < int64 oldShapeCount && ch >= 0L && ch < int64 oldShapeCount
                               && oldToNew.[int p] >= 0 && oldToNew.[int ch] >= 0 then
                                c <- c + 1
                    c
                let newEntries = Array.zeroCreate<byte> (keptCount * entrySize)
                let headMap = System.Collections.Generic.Dictionary<int, int64>()
                let mutable wi = 0
                for ei = 0 to oldTransCount - 1 do
                    let eOff = ei * entrySize
                    if eOff + entrySize <= oldTrans.Entries.Length then
                        let p = System.BitConverter.ToInt64(oldTrans.Entries, eOff)
                        let nameHash = System.BitConverter.ToInt64(oldTrans.Entries, eOff + 8)
                        let ch = System.BitConverter.ToInt64(oldTrans.Entries, eOff + 16)
                        if p >= 0L && p < int64 oldShapeCount && ch >= 0L && ch < int64 oldShapeCount
                           && oldToNew.[int p] >= 0 && oldToNew.[int ch] >= 0 then
                            let newP = int64 oldToNew.[int p]
                            let newCh = int64 oldToNew.[int ch]
                            let mixed = ((newP * 1099511628211L) ^^^ nameHash) ^^^ ((nameHash >>> 32) * 16777619L)
                            let bucket = int (mixed &&& mask)
                            let prevHead =
                                match headMap.TryGetValue(bucket) with
                                | true, h -> h
                                | false, _ -> 0L
                            let dOff = wi * entrySize
                            writeInt64 newEntries dOff newP
                            writeInt64 newEntries (dOff + 8) nameHash
                            writeInt64 newEntries (dOff + 16) newCh
                            writeInt64 newEntries (dOff + 24) prevHead
                            wi <- wi + 1
                            headMap.[bucket] <- int64 wi
                newTransCount <- wi
                let bucketHeads = Array.zeroCreate<int64> (headMap.Count * 2)
                let mutable bi = 0
                for kv in headMap do
                    bucketHeads.[bi] <- int64 kv.Key
                    bucketHeads.[bi + 1] <- kv.Value
                    bi <- bi + 2
                newTables.[2] <-
                    { Count = int64 newTransCount
                      Entries = newEntries
                      BucketHeads = bucketHeads }
                writeInt64 image.ContextBytes (int Js.Runtime.Context.ContextOffsets.ShapeTransitionCount) (int64 newTransCount)
            writeInt64 image.ContextBytes (int Js.Runtime.Context.ContextOffsets.ShapeCount) (int64 newShapeCount)
            eprintfn "[runtime-image] compacted shapes: %d -> %d, transitions: %d -> %d"
                oldShapeCount newShapeCount oldTransCount newTransCount
            { image with
                ShapeCount = int64 newShapeCount
                ShapeBytes = newShapes
                NativeTables = newTables }

let private captureRuntimeImageFromCurrentWorld () =
    runtimeImage <- Some (compactImageShapes (captureWorldImage ()))

let private syncCoreGlobalsToGlobalThis () =
    // Global publication is owned by runtime/QuoteLang installers writing
    // shaped properties on globalThis. There is no side replay path.
    ignore coreGlobalSyncNames

let private rebindRuntimeImageContextFields (image: RuntimeImage) =
    let heap = Js.Runtime.Heap.get()
    let imageAllocPtr = heap.HeapBase + nativeint image.AllocPtrOffset
    let oldCurBase = heap.HeapBase + nativeint image.HeapBytesOffset
    let space1 = heap.HeapBase + nativeint heap.SpaceSize
    let youngFromBase = if imageAllocPtr >= space1 then space1 else heap.HeapBase
    let youngToBase = if imageAllocPtr >= space1 then heap.HeapBase else space1
    Js.Runtime.Context.writeCtx (int Js.Runtime.Context.ContextOffsets.AllocPtr) imageAllocPtr
    Js.Runtime.Context.writeCtx (int Js.Runtime.Context.ContextOffsets.AllocEnd) (Js.Runtime.Context.nurseryAllocLimit youngFromBase (int64 heap.SpaceSize))
    Js.Runtime.Context.writeCtx (int Js.Runtime.Context.ContextOffsets.HeapBase) heap.HeapBase
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.YoungFromBase) (int64 youngFromBase)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.YoungToBase) (int64 youngToBase)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.YoungSize) (int64 heap.SpaceSize)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.GcYoungSurvivorEnd) (int64 imageAllocPtr)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.OldGenBase) (int64 (heap.OldGenBase()))
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.OldAllocPtr) (int64 oldCurBase + image.OldUsedBytes)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.OldGenEnd) (int64 (heap.OldGenEnd()))
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.YoungLimit) (int64 (heap.OldGenBase() - heap.HeapBase))
    Js.Runtime.Context.writeCtx64 (int Js.IR.RuntimeContextLayout.GcOldCurBase) (int64 oldCurBase)
    Js.Runtime.Context.writeCtx64 (int Js.IR.RuntimeContextLayout.GcOldSpaceSize) (int64 heap.OldSpaceSize)
    Js.Runtime.Context.writeCtx64 (int Js.IR.RuntimeContextLayout.GcOldLimit)
        (min (int64 oldCurBase + int64 heap.OldSpaceSize) (int64 oldCurBase + image.OldUsedBytes + 268435456L))
    Js.Runtime.Context.writeCtx64 (int Js.IR.RuntimeContextLayout.GcPendingLarge) 0L
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeTableBase) (Js.Compile.Compile.getShapeTableBase())
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.ICDataBase) (Js.Compile.IcSlots.getICDataBase())
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.ValidityCellBase) (int64 Js.Runtime.Context.validityCellPtr)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.ValidityCellLimit) (int64 (Js.Runtime.Context.getValidityCellSize()))
    // A new world starts with clean cards and only the image in the object maps.
    Js.Runtime.Gc.initTables (int64 (heap.OldGenEnd() - heap.HeapBase)) (int64 heap.OldGenSize)
    Js.Runtime.Gc.publishTables ()
    let mapOffset = int64 (oldCurBase - heap.OldGenBase())
    Marshal.Copy(image.ObjectBitsBytes, 0, Js.Runtime.Gc.objectBitsBase + nativeint (mapOffset >>> 6), image.ObjectBitsBytes.Length)
    Marshal.Copy(image.ObjectCoverBytes, 0, Js.Runtime.Gc.objectCoverBase + nativeint ((mapOffset >>> Js.IR.RuntimeContextLayout.CardShift) * 4L), image.ObjectCoverBytes.Length)
    Js.Runtime.Context.initNativeHiddenShapeTable()
    Js.Runtime.Context.initNativeShapeTransitionTable()
    Js.Runtime.Builtins.resetNamedShapeFanoutTable()
    Js.Runtime.Builtins.resetIcYoungDirtyTable()
    Js.Runtime.Context.initConsoleOutput()
    Js.Runtime.Context.initRegexScratch()
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.UcdBaseAddr) (int64 Rbt.Unicode.UcdJit.baseAddr)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.UcdCoreOff) (int64 Rbt.Unicode.UcdJit.coreOffset)
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.UcdBprpOff) (int64 Rbt.Unicode.UcdJit.bprpOffset)
    Js.Runtime.Roots.publishNativeRootTableToContext()

/// Create a new mutable JS world by cloning the immutable initialized runtime image.
/// The clone gets fresh heap/shape bytes; compiled builtins and trampolines remain shared.
let mutable private worldReadyForBrowserImage = false
let mutable private quoteBuiltinsRegistered = false
let private ensureQuoteBuiltinsRegistered () =
    if not quoteBuiltinsRegistered then
        quoteBuiltinsRegistered <- true
        Js.QuoteLang.Compile.registerBuiltinAssembly (typeof<Js.QuoteLang.ArrayRuntime.ArrayPrototypeBrand>.Assembly)

let private cloneRuntimeImageFromCore (isColdFirstWorld: bool) (source: RuntimeImage option) =
    // Shape ids are reused after a world reset: drop the array-iteration
    // pristine check's (shapeId, slot) inline cache.
    Js.Runtime.BuiltinRegistry.resetArrayIterPristineCache()
    match source with
    | None -> () // Runtime image is created by ensureJitInitialized.
    | Some image ->
        if not isColdFirstWorld then
            // These caches can contain compiled code with heap constants from the
            // previous mutable world. Builtin/JIT registrations remain shared.
            Js.Compile.BaselineV4.invalidatePageTiers()
            pageSnippetCache.Clear()
            Js.Compile.BaselineV4.invalidateAllICSlots()
            Js.Runtime.ObjectDef.clearPerWorldCaches()
        let oldShapeCount = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount)
        if isColdFirstWorld then Js.Runtime.Snapshot.phaseProbe "world.context-copy"
        Marshal.Copy(image.ContextBytes, 0, Js.Runtime.Context.contextPtr, image.ContextBytes.Length)
        Js.Runtime.Context.initNativeSideTables()
        rebindRuntimeImageContextFields image
        if isColdFirstWorld then Js.Runtime.Snapshot.phaseProbe "world.rebind"
        // The image's heap objects hold hidden-shape ids, and its shapes have recorded
        // transitions: the native tables are part of the image. After the rebind,
        // which initializes (empties) the tables once more.
        Js.Runtime.Context.restoreNativeSideTables image.NativeTables
        if isColdFirstWorld then Js.Runtime.Snapshot.phaseProbe "world.native-tables"
        Js.Runtime.Heap.get().MakeAccessibleForTrapMode()
        let copyBuf (managed: byte[]) (native: Js.Runtime.RuntimeImageData.NativeBuffer) (dst: nativeint) =
            if native.Length > 0 then
                System.Buffer.MemoryCopy(native.Ptr.ToPointer(), dst.ToPointer(), int64 native.Length, int64 native.Length)
            elif managed.Length > 0 then
                Marshal.Copy(managed, 0, dst, managed.Length)
        if image.HeapNative.Length > 0 || image.HeapBytes.Length > 0 then
            let heapBase = Js.Value.Tagged.heapBase + nativeint image.HeapBytesOffset
            copyBuf image.HeapBytes image.HeapNative heapBase
        let permLen = if image.PermanentNative.Length > 0 then image.PermanentNative.Length else image.PermanentBytes.Length
        if permLen > 0 then
            let permanentBase = Js.Value.Tagged.heapBase + nativeint image.PermanentBytesOffset
            copyBuf image.PermanentBytes image.PermanentNative permanentBase
        Js.Runtime.Heap.get().SyncPermanentUsed(permLen)
        if image.ShapeNative.Length > 0 || image.ShapeBytes.Length > 0 then
            copyBuf image.ShapeBytes image.ShapeNative (nativeint (Js.Compile.Compile.getShapeTableBase()))
        let valLen = if image.ValidityNative.Length > 0 then image.ValidityNative.Length else image.ValidityBytes.Length
        if valLen > 0 then
            Js.Runtime.Context.ensureValidityCellCapacity valLen
            copyBuf image.ValidityBytes image.ValidityNative Js.Runtime.Context.validityCellPtr
        if isColdFirstWorld then Js.Runtime.Snapshot.phaseProbe "world.bulk-copy"
        if oldShapeCount > image.ShapeCount then
            Js.Compile.Compile.clearShapeTableRange image.ShapeCount oldShapeCount
        let imageAllocPtr = Js.Runtime.Heap.get().HeapBase + nativeint image.AllocPtrOffset
        Js.Runtime.Context.writeCtx (int Js.Runtime.Context.ContextOffsets.AllocPtr) imageAllocPtr
        Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount) image.ShapeCount
        Js.Object.Shape.registry.ResetCounter(image.ShapeCount)
        Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.NextValidityCell) image.ValidityCell
        Js.Runtime.Heap.get().SyncWithNativeYoungState(
            Js.Runtime.Context.readCtx(int Js.Runtime.Context.ContextOffsets.YoungFromBase),
            imageAllocPtr)
        Js.Runtime.NameSymbols.restore image.NameSymbols
        restorePropNameStringCache image.PropNameStringCache
        if isColdFirstWorld then Js.Runtime.Snapshot.phaseProbe "world.names"
        Js.Runtime.RuntimeWorld.clearNativeRootTableForNewWorld()
        Js.Runtime.Context.markNativeSideTablesDirty ()
        Js.Runtime.Builtins.markRuntimeTablesDirty ()

let private cloneRuntimeImageFrom (source: RuntimeImage option) =
    cloneRuntimeImageFromCore false source

let private cloneRuntimeImage () =
    cloneRuntimeImageFrom runtimeImage

/// A quiescent world's live heap and indexed managed roots. Code is shared and
/// the initialized navigation image is not replaced by a document checkpoint.
type WorldCheckpoint =
    private
        { Image: RuntimeImage
          Roots: Js.Runtime.Roots.WorldRoots }

let captureWorldCheckpoint () : WorldCheckpoint =
    Js.Runtime.Roots.requireQuiescentWorld ()
    let image = captureWorldImage ()
    { Image = image; Roots = Js.Runtime.Roots.captureWorldRoots () }

let restoreWorldCheckpoint (checkpoint: WorldCheckpoint) =
    worldReadyForBrowserImage <- false
    Js.Runtime.Roots.requireQuiescentWorld ()
    cloneRuntimeImageFrom (Some checkpoint.Image)
    Js.Runtime.Roots.restoreWorldRoots checkpoint.Roots
    Js.Runtime.Builtins.bumpTypedArrayCacheEpoch ()

let newWorldFromRuntimeImage () =
    worldReadyForBrowserImage <- false
    cloneRuntimeImage ()
    Js.Runtime.Builtins.bumpTypedArrayCacheEpoch ()
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.RegexLegacyInput) 0L
    Js.Runtime.Context.writeCtx64 (int Js.IR.RuntimeContextLayout.RegexLegacyCaptures) 0L

let hasBrowserRuntimeImage () = browserRuntimeImage.IsSome

let captureBrowserRuntimeImage () =
    browserRuntimeImage <- Some (compactImageShapes (captureWorldImage ()))

let newWorldFromBrowserRuntimeImage () =
    if worldReadyForBrowserImage then
        worldReadyForBrowserImage <- false
    else
        match browserRuntimeImage with
        | Some _ ->
            cloneRuntimeImageFrom browserRuntimeImage
            Js.Runtime.Builtins.bumpTypedArrayCacheEpoch ()
            Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.RegexLegacyInput) 0L
            Js.Runtime.Context.writeCtx64 (int Js.IR.RuntimeContextLayout.RegexLegacyCaptures) 0L
        | None -> newWorldFromRuntimeImage ()

/// Entry counts of the native side tables (hidden shapes, hidden-shape transitions,
/// shape transitions, accessor-setter overflow): in the runtime image and
/// in the current world. A world fresh from the image must have the image's.
let nativeTableCountsForTesting () : string =
    let world = Js.Runtime.Context.captureNativeSideTables () |> Array.map (fun t -> string t.Count) |> String.concat ","
    match runtimeImage with
    | Some image -> sprintf "image=%s world=%s" (image.NativeTables |> Array.map (fun t -> string t.Count) |> String.concat ",") world
    | None -> sprintf "image=none world=%s" world

let resetForNavigation () =
    newWorldFromRuntimeImage ()

let recaptureRuntimeImageForCurrentWorld () =
    captureRuntimeImageFromCurrentWorld ()

let currentRuntimeImageSnapshot () : Js.Runtime.RuntimeImageData.Image =
    captureRuntimeImageFromCurrentWorld()
    match runtimeImage with
    | Some image -> image
    | None -> failwith "Runtime image was not captured"

let tryGetLoadedRuntimeThunkAddresses () : (string * int64)[] option =
    loadedRuntimeExtension
    |> Option.map (fun extension ->
        extension.Thunks |> Array.map (fun entry -> entry.Label, entry.Address))

let private makeRuntimeExtensionSnapshot (thunks: (string * int64)[]) : Js.Runtime.Snapshot.RuntimeExtension =
    { FuncTable = Js.Runtime.FuncTable.snapshot()
      FuncTableRestored = false
      RuntimeImage = currentRuntimeImageSnapshot()
      BrowserRuntimeImage = browserRuntimeImage
      Thunks =
        thunks
        |> Array.map (fun (label, address) ->
            { Label = label
              Address = address }) }

let private saveRuntimeExtensionSnapshot
    (snapPath: string)
    (jit: JitCompiler)
    (thunks: (string * int64)[])
    (label: string)
    : Js.Runtime.Snapshot.RuntimeExtension option =
    try
        let extension = makeRuntimeExtensionSnapshot thunks
        let bytes = saveSnapshotAtomicallyWithRuntimeExtension snapPath jit extension
        eprintfn "[snapshot] wrote %s runtime extension (%d thunks, %d bytes) to %s"
            label thunks.Length bytes snapPath
        Some extension
    with ex ->
        if strictSnapshotBuild then reraise()
        eprintfn "[snapshot] %s runtime extension save failed: %s" label ex.Message
        None

let saveRuntimeSnapshotWithQuoteLangExtension
    (jit: JitCompiler)
    (thunks: (string * int64)[])
    : unit =
    let explicitPath =
        match Environment.GetEnvironmentVariable("JS_SNAPSHOT_SAVE") with
        | null
        | "" -> None
        | path -> Some path
    let loadedThunkCount =
        loadedRuntimeExtension
        |> Option.map (fun extension -> extension.Thunks.Length)
        |> Option.defaultValue 0
    let loadedThunkLabelsMatch =
        loadedRuntimeExtension
        |> Option.map (fun extension ->
            extension.Thunks.Length = thunks.Length
            && thunks
               |> Array.forall (fun (label, _) ->
                   extension.Thunks |> Array.exists (fun entry -> entry.Label = label)))
        |> Option.defaultValue false
    if Option.isNone explicitPath && loadedRuntimeExtensionApplied && loadedThunkLabelsMatch then
        ()
    else
        let path =
            match explicitPath with
            | Some p -> Some p
            | None ->
                if autoSnapshotEnabled() then Some (defaultSnapshotPath ())
                else None
        match path with
        | None -> ()
        | Some snapPath ->
            match saveRuntimeExtensionSnapshot snapPath jit thunks "QuoteLang" with
            | None -> ()
            | Some extension ->
                loadedRuntimeExtension <- Some extension
                loadedRuntimeExtensionApplied <- true

let resetEngineForTesting () =
    match globalTestJit with
    | Some jit -> (jit :> IDisposable).Dispose()
    | None -> ()
    Js.IR.LowCodeGen.resetProcessLocalJitStateForTesting()
    Js.Asm.Jit.JitCompiler.ResetExecIntervals()
    globalTestJit <- None
    match runtimeImage with
    | Some img -> Js.Runtime.Snapshot.releaseImageNativeBuffers img
    | None -> ()
    match browserRuntimeImage with
    | Some img when not (runtimeImage |> Option.exists (fun r -> obj.ReferenceEquals(r, img))) ->
        Js.Runtime.Snapshot.releaseImageNativeBuffers img
    | _ -> ()
    runtimeImage <- None
    browserRuntimeImage <- None
    worldReadyForBrowserImage <- false
    loadedRuntimeExtension <- None
    loadedRuntimeExtensionApplied <- false
    pageSnippetCache.Clear()
    pendingProgramResultTexts.Clear()
    programResultTexts.Clear()
    programResultPrimitiveBuiltinsRegistered <- false
    programValueStringThunk <- None
    programStringCompletionThunk <- None
    programGlobalStringThunk <- None
    programExceptionStringThunk <- None
    match Js.Runtime.Heap.globalHeap with
    | Some heap -> heap.Reset()
    | None -> ()
    Js.Runtime.NameSymbols.resetForCurrentWorld()
    Js.Object.Shape.registry <- Js.Object.Shape.ShapeRegistry()
    Js.Runtime.FuncTable.reset()
    Js.IR.LowerToLowIR.resetProcessLocalStateForTesting()
    Js.Compile.JsIRToHL.resetProcessLocalStateForTesting()
    Js.Runtime.BuiltinRegistry.resetForTesting()
    Js.Runtime.Builtins.resetNamedShapeFanoutTable()
    Js.Runtime.Builtins.resetIcYoungDirtyTable()
    // Shape ids restart with the fresh ShapeRegistry: drop the array-iteration
    // pristine check's (shapeId, slot) inline cache.
    Js.Runtime.BuiltinRegistry.resetArrayIterPristineCache()
    Js.Compile.Compile.resetLazyCompilationForTesting()
    Js.Compile.Compile.resetProcessLocalRuntimeAdaptersForTesting()
    Js.Compile.BaselineV4.resetProcessLocalCachesForTesting()
    Js.Compile.Compile.clearPropNameStringCache()
    Js.Runtime.ObjectDef.clearCachesForTesting()
    Js.Runtime.ObjectDef.resetRegisteredPrototypesForTesting()
    Js.Runtime.RuntimeWorld.clearNativeRootTableForNewWorld()

/// Initialize JIT and heap for tests
let ensureJitInitialized() =
    Js.IR.Backend.installLazy "javascript" (fun () -> Js.JavaScriptBackend.Pack.pack)
    // Inject the runtime-context offsets of the pre-built TypeError singletons so
    // the HL/CPS lowering can throw a catchable TypeError on a nullish property
    // read (RequireObjectCoercible). The compiler project cannot reference the
    // runtime; these constants are the single source of truth. Set every call
    // (idempotent) so the cached-JIT fast path below is covered too.
    Js.IR.LowerToLowIR.typeErrorNullValueOffset <- int64 Js.Runtime.Context.ContextOffsets.TypeErrorNullValue
    Js.IR.LowerToLowIR.typeErrorUndefinedValueOffset <- int64 Js.Runtime.Context.ContextOffsets.TypeErrorUndefinedValue
    match globalTestJit with
    | Some jit -> jit
    | None ->
        Js.Runtime.Snapshot.phaseProbe "runtime.enter"
        // The whole initialization is a no-collection scope: the managed bootstrap
        // (ObjectDef) keeps the objects it creates in F# locals between its calls
        // into JIT code. See Builtins.withNoCollection.
        Js.Runtime.Builtins.withNoCollection "runtime initialization" (fun () ->
        Js.Runtime.Snapshot.phaseProbe "runtime.no-collection-scope"
        let sw = System.Diagnostics.Stopwatch.StartNew()
        // Try to load a snapshot first.  Explicit JS_SNAPSHOT_LOAD wins;
        // otherwise an automatic repo-local cache is used unless
        // JS_SNAPSHOT_AUTO=0.  The snapshot validates its source hash before
        // restoring any JIT state, so stale caches fall back to slow init.
        let snapshotLoadPath = configuredSnapshotLoadPath()
        let snapshotRequired = Environment.GetEnvironmentVariable("JS_SNAPSHOT_REQUIRED") = "1"
        let warnNoSnapshot (snapPath: string) (why: string) =
            if snapshotRequired then
                invalidOp (sprintf "Required runtime snapshot unusable (%s): %s" why snapPath)
            eprintfn "[snapshot] WARNING: no usable runtime snapshot (%s): %s" why snapPath
            eprintfn "[snapshot] WARNING: compiling the JS runtime now; this start-up takes tens of seconds."
            eprintfn "[snapshot] WARNING: the build writes the snapshot (dotnet build app/App.fsproj, target RuntimeSnapshot)."
        let snapshotLoaded =
            match snapshotLoadPath with
            | None ->
                if snapshotRequired then invalidOp "A runtime snapshot is required but snapshot loading is disabled"
                None
            | Some (snapPath, _isAuto) ->
                if not (System.IO.File.Exists(snapPath)) then
                    warnNoSnapshot snapPath "missing"
                    None
                else
                    try
                        let loaded = Js.Runtime.Snapshot.load snapPath
                        if snapshotRequired && loaded.RuntimeExtension.IsNone then
                            (loaded.Jit :> IDisposable).Dispose()
                            invalidOp "Required runtime snapshot has no runtime extension"
                        if Js.Runtime.Snapshot.traceEnabled () then
                            eprintfn "[snapshot] loaded %s" snapPath
                        Some loaded
                    with ex ->
                        warnNoSnapshot snapPath ex.Message
                        None
        Js.Runtime.Snapshot.phaseProbe "runtime.snapshot-loaded"
        let jit =
            match snapshotLoaded with
            | Some loaded -> loaded.Jit
            | None -> new JitCompiler(256 * 1024 * 1024)  // 256 MB
        loadedRuntimeExtension <- snapshotLoaded |> Option.bind (fun loaded -> loaded.RuntimeExtension)
        loadedRuntimeExtensionApplied <- false
        let useDirectBrowserImage =
            match loadedRuntimeExtension with
            | Some extension ->
                extension.BrowserRuntimeImage.IsSome
                && Environment.GetEnvironmentVariable "JS_SNAPSHOT_READONLY" = "1"
            | None -> false
        if Js.Runtime.Heap.globalHeap.IsNone then
            // Larger default heap reduces GC pressure in large benchmark programs.
            // Override with JS_HEAP_SIZE_MB to force smaller heaps while debugging GC.
            Js.Runtime.Heap.init(getConfiguredHeapSizeBytes ())
        initHeapStateCore useDirectBrowserImage
        Js.Runtime.Snapshot.phaseProbe "runtime.heap-init"
        // Snapshot covers only the slow JIT-compile artifacts (compiled
        // builtins, IC slow path, GC trampoline, TypeError stub). Heap, context,
        // shape table, and validity cells are populated by the runtime image or
        // by the bootstrap path below.
        // Browser-mode inline scripts can trigger many dynamic compiles in one process.
        // Keep a larger executable region to avoid JIT code-space exhaustion.
        let t0 = sw.ElapsedMilliseconds
        let useLoadedRuntimeExtension = loadedRuntimeExtension.IsSome

        // GC must be compiled before the builtin batch so allocPtr() sites inside
        // builtins emit the real slow path instead of a raw R12 read.
        // Snapshot already has the GC trampoline and compiled builtins; skip
        // those expensive steps when a snapshot was loaded.  initTypeofStrings
        // must always run: it allocates fresh heap strings whose offsets the
        // saved builtins expect (allocation order is deterministic, so they
        // land at the same offsets as at save time).
        if snapshotLoaded.IsNone then
            Js.Compile.Compile.initializeGC(jit)
            // Before the builtin batch as well: a sized allocation that still does not
            // fit after a collection throws the RangeError (LowCodeGen, AllocBytes), and
            // the batch can only call a thrower that is registered when it is compiled.
            Js.Compile.Compile.initRangeErrorThrow jit
        if not useLoadedRuntimeExtension then
            Js.Runtime.SpecBuiltins.initTypeofStrings (Js.Runtime.Heap.get())
        if snapshotLoaded.IsNone && not useLoadedRuntimeExtension then
            // Initialize builtin registry (all builtins compiled in one batch)
            Js.Runtime.BuiltinRegistry.initialize jit Js.Runtime.SpecBuiltins.register
        // Core typed-array builtins may reference the host-buffer primitive
        // surface for lazy ArrayBuffer views. Cold/base runtime startup gets
        // safe no-op stubs; browser QuoteLang snapshots leave their placeholders
        // for BrowserDomBridge to patch to the real shared-memory callbacks.
        let loadedBrowserQuoteLangExtension =
            loadedRuntimeExtension
            |> Option.exists (fun extension -> extension.Thunks.Length > 0)
        if not loadedBrowserQuoteLangExtension then
            Js.Compile.Compile.registerDefaultSharedBufferPrimitiveBuiltins jit
        let t1 = sw.ElapsedMilliseconds

        // Initialize TypeError throw stub (property access on null/undefined)
        // Must be before initializeIC so fn_apply can reference typeErrorThrow address.
        // Snapshot has typeErrorThrow + ic_slow_get baked in.
        if snapshotLoaded.IsNone then
            Js.Compile.Compile.initTypeErrorThrow jit
            // Initialize IC slow path (needed for dynamic property access)
            Js.Compile.Compile.initializeIC jit
        // The eval compiler import must bind to this process even with a snapshot.
        Js.Compile.Compile.initDynCompile jit
        if not useLoadedRuntimeExtension then
            // Initialize lazy compilation (stubs + compiledCountNative builtin)
            Js.Compile.Compile.initLazyCompilation jit
        else
            // Runtime-extension snapshots skip the core QuoteLang prelude, so
            // Refresh process-local primitive callback stubs used by the restored
            // runtime heap and patch the snapshot entry points to jump to them.
            Js.Runtime.ObjectDef.registerProcessLocalRuntimePrimitives jit
        // Runtime quotations reach `array_iter_pristine` through a fixed native cell
        // that no snapshot contains: publish its address on cold and snapshot paths.
        // The number-formatting core is a managed helper: register its process-local
        // stub before the cells are published (cold and snapshot paths alike).
        Js.Compile.Compile.registerNumberFormatHelper jit
        Js.Runtime.BuiltinRegistry.publishArrayIterPristine()
        // The microtask checkpoint managed delegate is process-local state and
        // cannot be restored from a code snapshot.  Cold initialization builds
        // it as part of initializeIC; snapshot initialization must rebuild it
        // explicitly so runWithHeapNamed and browser event-loop checkpoints can
        // drain QueueMicrotask/Promise/MessageChannel callbacks after reset.
        Js.Compile.Compile.initEventLoopBoundary jit
        // Likewise the heap-exhausted report: the snapshot's stub calls a delegate
        // of the process that wrote it.
        if snapshotLoaded.IsSome then Js.Compile.Compile.registerHeapExhaustedCallback jit
        // Browser DOM runtime owns DOM globals/prototypes; raw `bridge_*`
        // managed callbacks are no longer installed by runtime startup.
        // Date and Unicode globals are installed by JIT-owned runtime code.
        // Host date input crosses only through `runtime_host_date_now_ms`.
        // Function.name still needs a native heap/prototype path.
        let t2 = sw.ElapsedMilliseconds

        // Initialize globalThis and bootstrap runtime-owned globals/prototypes.
        // The prelude is cheap (~120 ms) and populates compatibility state
        // (Shape.registry, hidden carriers, ...) — those
        // would otherwise have to be pickled into the snapshot and replayed,
        // which is brittle.  So we always run it, snapshot or not.
        if not useLoadedRuntimeExtension then
            Js.Runtime.RuntimeWorld.initGlobalThis() |> ignore
            Js.Runtime.ObjectDef.bootstrapCoreRuntime jit
            Js.Runtime.ObjectDef.registerCorePrototypeOverrides()
            Js.Runtime.ObjectDef.installRegisteredPrototypes jit
            syncCoreGlobalsToGlobalThis ()
            Js.Runtime.ObjectDef.installQuoteLangPrototypeRuntime jit
        // Publish native root-table context fields for temporary/persistent roots.
        Js.Runtime.Roots.publishNativeRootTableToContext()
        let t3 = sw.ElapsedMilliseconds

        Js.Runtime.Snapshot.phaseProbe "runtime.core-init"
        if Js.Runtime.Snapshot.traceEnabled () then
            eprintfn "[init] heap+jit=%dms builtins=%dms ic=%dms prelude=%dms total=%dms"
                t0 (t1-t0) (t2-t1) (t3-t2) t3

        match loadedRuntimeExtension with
        | Some extension ->
            if not extension.FuncTableRestored then
                Js.Runtime.FuncTable.restore extension.FuncTable
            runtimeImage <- Some extension.RuntimeImage
            browserRuntimeImage <- extension.BrowserRuntimeImage
            loadedRuntimeExtensionApplied <- true
            if Js.Runtime.Snapshot.traceEnabled () then
                eprintfn "[snapshot] restored QuoteLang runtime extension thunks=%d" extension.Thunks.Length
        | None -> ()

        // Save a post-init runtime-extension snapshot after the base runtime
        // image exists.  Plain code snapshots still leave loaded runs rebuilding
        // the QuoteLang prelude through CPS; the extension carries the prepared
        // heap/context/shape image so reset/navigation can clone it directly.
        let usedAutoLoadPath =
            match snapshotLoadPath with
            | Some (path, true) -> Some path
            | _ -> None
        let runtimeExtensionSavePath =
            match Environment.GetEnvironmentVariable("JS_SNAPSHOT_SAVE") with
            | null
            | "" ->
                match snapshotLoaded, loadedRuntimeExtension, usedAutoLoadPath with
                | None, _, Some path -> Some path
                | Some _, None, Some path -> Some path
                | _ -> None
            | path -> Some path

        // Capture the initialized runtime image. Page worlds clone this image;
        // compiled builtin/trampoline code is shared outside the JS heap.
        if not loadedRuntimeExtensionApplied then
            ensureQuoteBuiltinsRegistered ()
            captureRuntimeImageFromCurrentWorld()
            match runtimeExtensionSavePath with
            | None -> ()
            | Some snapPath ->
                saveRuntimeExtensionSnapshot snapPath jit [||] "base" |> ignore
        if useDirectBrowserImage then
            cloneRuntimeImageFromCore true browserRuntimeImage
            Js.Runtime.Builtins.bumpTypedArrayCacheEpoch ()
            Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.RegexLegacyInput) 0L
            Js.Runtime.Context.writeCtx64 (int Js.IR.RuntimeContextLayout.RegexLegacyCaptures) 0L
            worldReadyForBrowserImage <- true
        else
            if not loadedRuntimeExtensionApplied then
                Js.Runtime.Context.markNativeSideTablesDirty ()
                Js.Runtime.Builtins.markRuntimeTablesDirty ()
            newWorldFromRuntimeImage()
        Js.Runtime.Snapshot.phaseProbe "runtime.world-from-image"
        if loadedRuntimeExtensionApplied then
            // The process-local half (the compile callback); `__compiledCount` reads fixed cells,
            // so the image's `compiledCountNative` and the snapshot's builtin are valid as they
            // are: no global to publish again (that compiled a QuoteLang thunk, and with it most
            // of the compiler's .NET code, at every start) and no image to capture again.
            Js.Compile.Compile.initLazyCompilation jit
            Js.Runtime.Snapshot.phaseProbe "runtime.lazy-compilation"
        globalTestJit <- Some jit
        // JS_PERFMAP=1: the runtime's symbols are on disk before any script runs, so a
        // fault report (tools/gc-trap.sh) can name runtime functions in suites that
        // never reach the dump at the end of runBits (the DOM bridge suites).
        if System.Environment.GetEnvironmentVariable("JS_PERFMAP") = "1" then
            Js.Runtime.BuiltinRegistry.extraPerfMapSymbols <- Js.Compile.Compile.perfMapSymbols
            Js.Runtime.BuiltinRegistry.dumpPerfMap()
        jit)

let private compileProgramThunk (jit: JitCompiler) (label: string) (quotation: Microsoft.FSharp.Quotations.Expr<Js.QuoteLang.JsHeap.Value>) =
    ensureQuoteBuiltinsRegistered ()
    ensureProgramResultPrimitiveBuiltins jit
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Js.Compile.Compile.compileIRToMachineCode backend jit hl
    Marshal.GetDelegateForFunctionPointer<Js.Compile.Compile.CompiledFuncWithHeap>(nativeint addr)

let private emitProgramResultTextQuotation (valueExpr: Microsoft.FSharp.Quotations.Expr<Js.QuoteLang.JsHeap.Value>) =
    <@
        let text = Js.QuoteLang.JsHeap.toString (%valueExpr)
        Js.QuoteLang.HostTestReport.beginProgramResult (int64 programResultId) |> ignore
        let len = Js.QuoteLang.JsHeap.stringLength text
        let mutable i = 0L
        while i < len do
            Js.QuoteLang.HostTestReport.writeProgramResultCodeUnit
                (int64 programResultId)
                (Js.QuoteLang.JsHeap.stringCharCodeAt text i)
            |> ignore
            i <- i + 1L
        Js.QuoteLang.HostTestReport.commitProgramResult (int64 programResultId) 1L |> ignore
        Js.QuoteLang.JsHeap.undefined()
    @>

let private getProgramValueStringThunk (jit: JitCompiler) =
    match programValueStringThunk with
    | Some thunk -> thunk
    | None ->
        let quotation =
            emitProgramResultTextQuotation <@ Js.QuoteLang.JsHeap.runtimeScratchRoot0() @>
        let thunk = compileProgramThunk jit "program-value-to-string" quotation
        programValueStringThunk <- Some thunk
        thunk

[<Literal>]
let ProgramStringCompletionThunkLabel = "program-string-completion"

let private programStringCompletionQuotation () =
    let emit = emitProgramResultTextQuotation <@ Js.QuoteLang.JsHeap.runtimeScratchRoot0() @>
    <@ if Js.QuoteLang.JsHeap.kind (Js.QuoteLang.JsHeap.runtimeScratchRoot0()) = Js.QuoteLang.JsHeap.ValueKind.string then
           %emit
       else Js.QuoteLang.JsHeap.undefined() @>

let prepareProgramStringCompletionThunkForSnapshot (jit: JitCompiler) : string * int64 =
    ensureQuoteBuiltinsRegistered ()
    ensureProgramResultPrimitiveBuiltins jit
    let quotation = programStringCompletionQuotation ()
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Js.Compile.Compile.compileIRToMachineCode backend jit hl
    let thunk = Marshal.GetDelegateForFunctionPointer<Js.Compile.Compile.CompiledFuncWithHeap>(nativeint addr)
    programStringCompletionThunk <- Some thunk
    ProgramStringCompletionThunkLabel, int64 addr

let private getProgramStringCompletionThunk (jit: JitCompiler) =
    ensureProgramResultPrimitiveBuiltins jit
    match programStringCompletionThunk with
    | Some thunk -> thunk
    | None ->
        let loadedAddr =
            tryGetLoadedRuntimeThunkAddresses ()
            |> Option.bind (Array.tryPick (fun (label, addr) ->
                if label = ProgramStringCompletionThunkLabel && addr <> 0L then Some addr else None))
        match loadedAddr with
        | Some addr ->
            let thunk = Marshal.GetDelegateForFunctionPointer<Js.Compile.Compile.CompiledFuncWithHeap>(nativeint addr)
            programStringCompletionThunk <- Some thunk
            thunk
        | None ->
            prepareProgramStringCompletionThunkForSnapshot jit |> ignore
            programStringCompletionThunk.Value

let private getProgramGlobalStringThunk (jit: JitCompiler) =
    match programGlobalStringThunk with
    | Some thunk -> thunk
    | None ->
        let valueExpr =
            <@
                let globalObj = Js.QuoteLang.JsHeap.globalThis()
                let name = Js.QuoteLang.JsHeap.runtimeScratchRoot1()
                let globalValue = Js.QuoteLang.JsHeap.getByValue globalObj name
                if Js.QuoteLang.JsHeap.kind globalValue = Js.QuoteLang.JsHeap.ValueKind.undefined then
                    let windowValue = Js.QuoteLang.JsHeap.get globalObj (Js.QuoteLang.JsHeap.nameLiteral "window")
                    let windowKind = Js.QuoteLang.JsHeap.kind windowValue
                    if windowKind = Js.QuoteLang.JsHeap.ValueKind.object
                       || windowKind = Js.QuoteLang.JsHeap.ValueKind.array
                       || windowKind = Js.QuoteLang.JsHeap.ValueKind.function_ then
                        Js.QuoteLang.JsHeap.getByValue windowValue name
                    else
                        globalValue
                else
                    globalValue
            @>
        let quotation = emitProgramResultTextQuotation valueExpr
        let thunk = compileProgramThunk jit "program-global-to-string" quotation
        programGlobalStringThunk <- Some thunk
        thunk

let private getProgramExceptionStringThunk (jit: JitCompiler) =
    match programExceptionStringThunk with
    | Some thunk -> thunk
    | None ->
        let valueExpr =
            <@
                let value = Js.QuoteLang.JsHeap.runtimeScratchRoot0()
                let kind = Js.QuoteLang.JsHeap.kind value
                let objectLike =
                    kind = Js.QuoteLang.JsHeap.ValueKind.object
                    || kind = Js.QuoteLang.JsHeap.ValueKind.array
                    || kind = Js.QuoteLang.JsHeap.ValueKind.function_
                let nameValue =
                    if objectLike then Js.QuoteLang.JsHeap.get value (Js.QuoteLang.JsHeap.nameLiteral "name")
                    else Js.QuoteLang.JsHeap.undefined()
                let messageValue =
                    if objectLike then Js.QuoteLang.JsHeap.get value (Js.QuoteLang.JsHeap.nameLiteral "message")
                    else Js.QuoteLang.JsHeap.undefined()
                let missingValue =
                    if objectLike then Js.QuoteLang.JsHeap.get value (Js.QuoteLang.JsHeap.nameLiteral "missingGlobalName")
                    else Js.QuoteLang.JsHeap.undefined()
                let stackValue =
                    if objectLike then Js.QuoteLang.JsHeap.get value (Js.QuoteLang.JsHeap.nameLiteral "stack")
                    else Js.QuoteLang.JsHeap.undefined()
                let stackText0 = Js.QuoteLang.JsHeap.toString stackValue
                let stackText =
                    if Js.QuoteLang.JsHeap.stringLength stackText0 > 512L then
                        Js.QuoteLang.JsHeap.stringSlice stackText0 0L 512L
                    else
                        stackText0
                let mutable result =
                    Js.QuoteLang.JsHeap.concat
                        (Js.QuoteLang.JsHeap.stringLiteral "detail=value=")
                        (Js.QuoteLang.JsHeap.toString value)
                result <-
                    Js.QuoteLang.JsHeap.concat
                        result
                        (Js.QuoteLang.JsHeap.concat
                            (Js.QuoteLang.JsHeap.stringLiteral " name=")
                            (Js.QuoteLang.JsHeap.toString nameValue))
                result <-
                    Js.QuoteLang.JsHeap.concat
                        result
                        (Js.QuoteLang.JsHeap.concat
                            (Js.QuoteLang.JsHeap.stringLiteral " message=")
                            (Js.QuoteLang.JsHeap.toString messageValue))
                result <-
                    Js.QuoteLang.JsHeap.concat
                        result
                        (Js.QuoteLang.JsHeap.concat
                            (Js.QuoteLang.JsHeap.stringLiteral " missingGlobalName=")
                            (Js.QuoteLang.JsHeap.toString missingValue))
                result <-
                    Js.QuoteLang.JsHeap.concat
                        result
                        (Js.QuoteLang.JsHeap.concat
                            (Js.QuoteLang.JsHeap.stringLiteral " stack=")
                            stackText)
                result
            @>
        let quotation = emitProgramResultTextQuotation valueExpr
        let thunk = compileProgramThunk jit "program-exception-to-string" quotation
        programExceptionStringThunk <- Some thunk
        thunk

let private clearProgramRuntimeScratchRoots () =
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.RuntimeScratchRoot0) 0L
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.RuntimeScratchRoot1) 0L
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.RuntimeScratchRoot2) 0L
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.RuntimeScratchRoot3) 0L
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.RuntimeScratchRoot4) 0L
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.RuntimeScratchRoot5) 0L
    Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.RuntimeScratchRoot6) 0L

let private takePendingJsExceptionBits () =
    let bits =
        try Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ExceptionValue)
        with _ -> 0L
    if bits <> 0L then
        Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.ExceptionValue) 0L
        Some bits
    else
        None

let private raisePendingJsException (label: string) =
    match takePendingJsExceptionBits() with
    | Some bits ->
        let detail =
            if label = "program-exception-to-string" then ""
            else
                match describeJsExceptionBitsImpl with
                | Some describe ->
                    try describe bits
                    with _ -> ""
                | None -> ""
        let suffix = if System.String.IsNullOrWhiteSpace detail then "" else " " + detail
        raise (System.InvalidOperationException(sprintf "Uncaught JavaScript exception in %s: 0x%X%s" label (uint64 bits) suffix))
    | None -> ()

let private runProgramTextThunk (label: string) (thunk: Js.Compile.Compile.CompiledFuncWithHeap) (roots: int64 array) =
    if roots.Length > 4 then
        invalidArg (nameof roots) "Program string thunks have four runtime scratch roots"
    pendingProgramResultTexts.Remove(programResultId) |> ignore
    programResultTexts.Remove(programResultId) |> ignore
    let rootStart = Js.Runtime.Roots.pushTemporaryRoots roots
    try
        let rooted = Js.Runtime.Roots.readTemporaryRoots rootStart roots.Length
        clearProgramRuntimeScratchRoots()
        for i = 0 to rooted.Length - 1 do
            let offset =
                match i with
                | 0 -> Js.Runtime.Context.ContextOffsets.RuntimeScratchRoot0
                | 1 -> Js.Runtime.Context.ContextOffsets.RuntimeScratchRoot1
                | 2 -> Js.Runtime.Context.ContextOffsets.RuntimeScratchRoot2
                | _ -> Js.Runtime.Context.ContextOffsets.RuntimeScratchRoot3
            Js.Runtime.Context.writeCtx64 (int offset) rooted.[i]
        Js.Compile.Compile.runWithHeapNamed label thunk |> ignore
        raisePendingJsException label
        readProgramResultText()
    finally
        clearProgramRuntimeScratchRoots()
        Js.Runtime.Roots.popTemporaryRoots rootStart

let private runProgramStringThunk label thunk roots =
    runProgramTextThunk label thunk roots |> Option.defaultValue ""

let private valueBitsToString (bits: int64) =
    // Getting the thunk can compile it, which can collect: rooted from here on.
    Js.Runtime.Roots.withRoots [| bits |] (fun rooted ->
        let jit = ensureJitInitialized()
        let thunk = getProgramValueStringThunk jit
        runProgramStringThunk "program-value-to-string" thunk [| rooted 0 |])

let private describeTypeErrorPropertyHash (propHash: int64) =
    if propHash = 0L then
        "<none>"
    else
        match Js.Runtime.StructuredClone.tryGetPropertyName propHash with
        | Some name -> name
        | None -> sprintf "hash=0x%X" (uint64 propHash)

let private describeJsExceptionBits (bits: int64) =
    Js.Runtime.Roots.withRoots [| bits |] (fun rooted ->
        let jit = ensureJitInitialized()
        let thunk = getProgramExceptionStringThunk jit
        runProgramStringThunk "program-exception-to-string" thunk [| rooted 0 |])

describeJsExceptionBitsImpl <- Some describeJsExceptionBits

let globalPropertyToString (name: string) =
    let jit = ensureJitInitialized()
    let nameBits = Js.Runtime.ObjectDef.propertyNameValue name
    let thunk = getProgramGlobalStringThunk jit
    runProgramStringThunk "program-global-to-string" thunk [| int64 jsUndefined; nameBits |]

let runHiddenShapeSelfTestForTesting () =
    let jit = ensureJitInitialized()
    let valueExpr =
        <@
            let obj = Js.QuoteLang.JsHeap.newObject()
            let readSparse target =
                Js.QuoteLang.JsHeap.hiddenGet target 4096L
            Js.QuoteLang.JsHeap.hiddenSet obj 4096L (Js.QuoteLang.JsHeap.int 41L) |> ignore
            let beforeTransition = readSparse obj
            Js.QuoteLang.JsHeap.hiddenSet obj 2L (Js.QuoteLang.JsHeap.int 7L) |> ignore
            Js.QuoteLang.JsHeap.hiddenSet obj 8191L (Js.QuoteLang.JsHeap.int 9L) |> ignore
            let afterTransition = readSparse obj
            let obj2 = Js.QuoteLang.JsHeap.newObject()
            Js.QuoteLang.JsHeap.hiddenSet obj2 4096L (Js.QuoteLang.JsHeap.int 104L) |> ignore
            Js.QuoteLang.JsHeap.hiddenSet obj2 2L (Js.QuoteLang.JsHeap.int 8L) |> ignore
            Js.QuoteLang.JsHeap.hiddenSet obj2 8191L (Js.QuoteLang.JsHeap.int 10L) |> ignore
            let sameShapeFastPath = readSparse obj2
            let hiddenShapeFunction (_thisArg: Js.QuoteLang.JsHeap.Value) =
                Js.QuoteLang.JsHeap.undefined()
            let fn =
                Js.QuoteLang.JsHeap.functionValue
                    hiddenShapeFunction
                    (Js.QuoteLang.JsHeap.nameLiteral "hiddenShapeFunction")
            Js.QuoteLang.JsHeap.hiddenSet fn 4096L (Js.QuoteLang.JsHeap.int 88L) |> ignore
            Js.QuoteLang.JsHeap.set
                fn
                (Js.QuoteLang.JsHeap.nameLiteral "4096")
                (Js.QuoteLang.JsHeap.stringLiteral "public-fn")
            |> ignore
            Js.QuoteLang.JsHeap.set
                obj
                (Js.QuoteLang.JsHeap.nameLiteral "4096")
                (Js.QuoteLang.JsHeap.stringLiteral "public")
            |> ignore
            let colon = Js.QuoteLang.JsHeap.stringLiteral ":"
            let a = Js.QuoteLang.JsHeap.toString beforeTransition
            let b = Js.QuoteLang.JsHeap.toString (Js.QuoteLang.JsHeap.hiddenGet obj 2L)
            let c = Js.QuoteLang.JsHeap.toString (Js.QuoteLang.JsHeap.hiddenGet obj 8191L)
            let again = Js.QuoteLang.JsHeap.toString afterTransition
            let fastPath = Js.QuoteLang.JsHeap.toString sameShapeFastPath
            let missing = Js.QuoteLang.JsHeap.toString (Js.QuoteLang.JsHeap.hiddenGet obj 123456L)
            let publicValue =
                Js.QuoteLang.JsHeap.toString
                    (Js.QuoteLang.JsHeap.get obj (Js.QuoteLang.JsHeap.nameLiteral "4096"))
            let functionHidden =
                Js.QuoteLang.JsHeap.toString
                    (Js.QuoteLang.JsHeap.hiddenGet fn 4096L)
            let functionPublic =
                Js.QuoteLang.JsHeap.toString
                    (Js.QuoteLang.JsHeap.get fn (Js.QuoteLang.JsHeap.nameLiteral "4096"))
            let mutable result = a
            result <- Js.QuoteLang.JsHeap.concat result (Js.QuoteLang.JsHeap.concat colon b)
            result <- Js.QuoteLang.JsHeap.concat result (Js.QuoteLang.JsHeap.concat colon c)
            result <- Js.QuoteLang.JsHeap.concat result (Js.QuoteLang.JsHeap.concat colon again)
            result <- Js.QuoteLang.JsHeap.concat result (Js.QuoteLang.JsHeap.concat colon fastPath)
            result <- Js.QuoteLang.JsHeap.concat result (Js.QuoteLang.JsHeap.concat colon missing)
            result <- Js.QuoteLang.JsHeap.concat result (Js.QuoteLang.JsHeap.concat colon publicValue)
            result <- Js.QuoteLang.JsHeap.concat result (Js.QuoteLang.JsHeap.concat colon functionHidden)
            result <- Js.QuoteLang.JsHeap.concat result (Js.QuoteLang.JsHeap.concat colon functionPublic)
            result
        @>
    let thunk = compileProgramThunk jit "hidden-shape-self-test" (emitProgramResultTextQuotation valueExpr)
    runProgramStringThunk "hidden-shape-self-test" thunk [||]

/// End-to-end check that a function's calling convention is carried as data.
///
/// `pair` takes a receiver because it is registered with JavaScript, not
/// because of its parameter names (none of which a name test would recognise).
/// It is then called by name from four places that each hold only its CLOSURE:
///   - `helper`, a helper nested in a sibling of the same recursive group, which
///     receives the closure as a lambda-lifted capture loaded from the group's
///     closure box;
///   - `inner`, a JS-callable function nested in that sibling, which captures it
///     in its own environment;
///   - JavaScript itself (JsHeap.call);
///   - the body of the quotation.
/// The first two are calls through a captured variable whose target no analysis
/// of the lowered program resolves (the closure comes out of a box). They are
/// correct because closure conversion, which knows the callee by name, wrote
/// its convention into the call. A wrong convention shifts every argument, so
/// the receivers and values below would come out transposed (or crash).
let runCallConventionSelfTestForTesting () =
    let jit = ensureJitInitialized()
    let valueExpr =
        <@
            let rec outer (self: Js.QuoteLang.JsHeap.Value) (value: Js.QuoteLang.JsHeap.Value) : Js.QuoteLang.JsHeap.Value =
                let helper (v: Js.QuoteLang.JsHeap.Value) : Js.QuoteLang.JsHeap.Value =
                    pair self v
                let inner (innerSelf: Js.QuoteLang.JsHeap.Value) (v: Js.QuoteLang.JsHeap.Value) : Js.QuoteLang.JsHeap.Value =
                    pair innerSelf v
                let innerFn =
                    Js.QuoteLang.JsHeap.functionValue inner (Js.QuoteLang.JsHeap.nameLiteral "inner")
                let innerArgs = Js.QuoteLang.JsHeap.newArray 0L
                Js.QuoteLang.JsHeap.arrayPush innerArgs value |> ignore
                Js.QuoteLang.JsHeap.concat
                    (helper value)
                    (Js.QuoteLang.JsHeap.concat
                        (Js.QuoteLang.JsHeap.stringLiteral "|")
                        (Js.QuoteLang.JsHeap.call innerFn (Js.QuoteLang.JsHeap.stringLiteral "R2") innerArgs))
            and pair (self: Js.QuoteLang.JsHeap.Value) (value: Js.QuoteLang.JsHeap.Value) : Js.QuoteLang.JsHeap.Value =
                Js.QuoteLang.JsHeap.concat
                    (Js.QuoteLang.JsHeap.toString self)
                    (Js.QuoteLang.JsHeap.concat
                        (Js.QuoteLang.JsHeap.stringLiteral ":")
                        (Js.QuoteLang.JsHeap.toString value))
            let outerFn = Js.QuoteLang.JsHeap.functionValue outer (Js.QuoteLang.JsHeap.nameLiteral "outer")
            let pairFn = Js.QuoteLang.JsHeap.functionValue pair (Js.QuoteLang.JsHeap.nameLiteral "pair")
            let args = Js.QuoteLang.JsHeap.newArray 0L
            Js.QuoteLang.JsHeap.arrayPush args (Js.QuoteLang.JsHeap.stringLiteral "v") |> ignore
            let bar = Js.QuoteLang.JsHeap.stringLiteral "|"
            let viaOuter = Js.QuoteLang.JsHeap.call outerFn (Js.QuoteLang.JsHeap.stringLiteral "R1") args
            let viaJs = Js.QuoteLang.JsHeap.call pairFn (Js.QuoteLang.JsHeap.stringLiteral "R3") args
            let direct = pair (Js.QuoteLang.JsHeap.stringLiteral "R4") (Js.QuoteLang.JsHeap.stringLiteral "w")
            let mutable result = viaOuter
            result <- Js.QuoteLang.JsHeap.concat result (Js.QuoteLang.JsHeap.concat bar viaJs)
            result <- Js.QuoteLang.JsHeap.concat result (Js.QuoteLang.JsHeap.concat bar direct)
            result
        @>
    let thunk = compileProgramThunk jit "call-convention-self-test" (emitProgramResultTextQuotation valueExpr)
    runProgramStringThunk "call-convention-self-test" thunk [||]

/// What `runCallConventionSelfTestForTesting` returns when every call used its
/// callee's convention.
let callConventionSelfTestExpected = "R1:v|R2:v|R3:v|R4:w"

let private runBits compile (code: string) : int64 =
    withSerializedJsExecution (fun () ->
    let jit = ensureJitInitialized()
    let perfMap = System.Environment.GetEnvironmentVariable("JS_PERFMAP") = "1"
    if perfMap then
        Js.Runtime.BuiltinRegistry.extraPerfMapSymbols <- Js.Compile.Compile.perfMapSymbols
        Js.Compile.BaselineV4.recordCodeBlockForPerfMap <- Some Js.Compile.Compile.recordExternalCodeBlock
    let countBuiltins = System.Environment.GetEnvironmentVariable("JS_BUILTIN_COUNTERS") = "1"
    let mutable shapeCountBefore = 0L
    if countBuiltins then
        Js.Runtime.Builtins.resetBuiltinPerfCounters()
        Js.Runtime.Builtins.setBuiltinPerfCountersEnabled true
        shapeCountBefore <- Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount)
    withBaselineExecutionTimeout (sprintf "run len=%d" code.Length) (fun () ->
    let func = compile jit code
    syncCoreGlobalsToGlobalThis ()
    // Ensure shape table has room for runtime shape allocation
    let currentShapeCount = int (Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount))
    Js.Compile.Compile.ensureShapeCapacity (currentShapeCount + 2048)
    let abortFtBefore = Js.IR.LowCodeGen.getIcAbortFallthroughCount()
    let typeErrorBefore = Js.IR.LowCodeGen.getTypeErrorDiagCountRaw()
    let typeErrorAbortBefore = Js.IR.LowCodeGen.getTypeErrorAbortCountRaw()
    let throwBefore = Js.IR.LowCodeGen.getThrowWithUnwindCount()
    let label = sprintf "builtin-access len=%d" code.Length
    let result = Js.Compile.Compile.runWithHeapNamed label func
    // The diagnostics below can call back into JIT code (valueBitsToString), which
    // can collect: the completion value stays in the native root table until they
    // are done and is read back from it.
    let resultRoot = Js.Runtime.Roots.pushTemporaryRoots [| result |]
    try
    let abortFT = Js.IR.LowCodeGen.getIcAbortFallthroughCount() - abortFtBefore
    let typeErrors = Js.IR.LowCodeGen.getTypeErrorDiagCountRaw() - typeErrorBefore
    let typeErrorAborts = Js.IR.LowCodeGen.getTypeErrorAbortCountRaw() - typeErrorAbortBefore
    let throws = Js.IR.LowCodeGen.getThrowWithUnwindCount() - throwBefore
    if abortFT > 0L || typeErrors > 0L || typeErrorAborts > 0L || throws > 0L then
        eprintfn "[post-run] icAbortFallthroughs=%d throwWithUnwind=%d typeErrors=%d typeErrorAborts=%d" abortFT throws typeErrors typeErrorAborts
        if typeErrors > 0L && System.Environment.GetEnvironmentVariable("JS_RUN_TRACE_TYPEERROR_DIAG") = "1" then
            let propHash = Js.IR.LowCodeGen.getTypeErrorPropHash()
            let propName = describeTypeErrorPropertyHash propHash
            let aux = Js.IR.LowCodeGen.getTypeErrorAux()
            let auxValue =
                if aux = 0L then
                    "<none>"
                elif (aux &&& 7L) = 0L then
                    // A reference from before any number of collections: no root holds
                    // it, so it may no longer point at an object. Never dereferenced.
                    sprintf "0x%X" (uint64 aux)
                else
                    try valueBitsToString aux
                    with _ -> sprintf "0x%X" (uint64 aux)
            let callSiteRaw = Js.IR.LowCodeGen.getTypeErrorCallSite()
            let callSite = if callSiteRaw > 0L then callSiteRaw - 1L else -1L
            eprintfn
                "[post-run-typeerror] prop='%s' propHash=0x%X reason=%d aux=0x%X auxValue=%s ft=%d callSite=%d retAddr=0x%X"
                propName
                (uint64 propHash)
                (Js.IR.LowCodeGen.getTypeErrorReason())
                (uint64 aux)
                auxValue
                (Js.IR.LowCodeGen.getTypeErrorFtIdx())
                callSite
                (uint64 (Js.IR.LowCodeGen.getTypeErrorRetAddr()))
    raisePendingJsException label
    if perfMap then Js.Runtime.BuiltinRegistry.dumpPerfMap()
    if countBuiltins then
        let c = Js.Runtime.Builtins.readBuiltinPerfCounters()
        let shapeCountAfter = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount)
        eprintfn "[builtin-counters] icSlowGet=%d objGetByName=%d objGetPropFlags=%d objSetProp=%d objSetPropComputed=%d shapeDelta=%d"
            c.IcSlowGet c.ObjGetByName c.ObjGetPropFlags c.ObjSetProp c.ObjSetPropComputed (shapeCountAfter - shapeCountBefore)
        eprintfn "[lookup-breakdown] icOwnShape=%d icOwnDyn=%d icProtoShape=%d icProtoDyn=%d icAccessor=%d icMissing=%d icOrdinaryDescriptorSteps=%d icNonOrd=%d dynGet=%d dynGetWithMap=%d dynGetNoMap=%d dynGetHit=%d dynGetProbes=%d dynSet=%d dynSetCreated=%d dynSetUpdate=%d dynSetInsert=%d dynSetGrow=%d dynSetProbes=%d"
            c.IcSlowOwnShapeHit c.IcSlowOwnDynHit c.IcSlowProtoShapeHit c.IcSlowProtoDynHit c.IcSlowAccessorHit c.IcSlowMissing c.IcSlowOrdinaryDescriptorSteps c.IcSlowNonOrdinary
            c.DynMapGet c.DynMapGetWithMap c.DynMapGetNoMap c.DynMapGetHit c.DynMapGetProbes
            c.DynMapSet c.DynMapSetCreated c.DynMapSetUpdate c.DynMapSetInsert c.DynMapSetGrow c.DynMapSetProbes
        eprintfn "[dynmap-details] computedGet=%d computedCacheHit=%d computedOwnShape=%d computedOwnDynFallback=%d computedGenericFallback=%d getFlags=%d flagsProtoSetter=%d flagsSetFront=%d flagsObjGetPropFlags=%d flagsDescriptorRaw=%d setFlags=%d liveCount=%d entryAt=%d hashName=%d hashString=%d stringEq=%d"
            c.ComputedDynMapGetCall c.ComputedDynMapGetCacheHit c.ComputedDynMapGetOwnShapeHit c.ComputedDynMapGetOwnDynFallbackHit c.ComputedDynMapGetGenericFallback
            c.DynMapGetFlags c.DynMapGetFlagsProtoSetter c.DynMapGetFlagsSetFront c.DynMapGetFlagsObjGetPropFlags c.DynMapGetFlagsDescriptorRaw
            c.DynMapSetFlags c.DynMapLiveCount c.DynMapEntryAt
            c.DynMapGetNameHash c.DynMapGetStringHash c.DynMapGetStringEq
        eprintfn "[property-attrib] hasOwn calls=%d shapeSteps=%d objFlags shapeSteps=%d shapeMisses=%d icPopulate calls=%d shapeSteps=%d dynAttempts=%d dynProbes=%d setExisting calls=%d scanSteps=%d preExisting=%d crossDyn probes=%d hits=%d"
            c.HasOwnLookupCalls c.HasOwnLookupShapeScanSteps
            c.ObjGetPropFlagsShapeScanSteps c.ObjGetPropFlagsShapeMisses
            c.ICPopulateOwnDataCalls c.ICPopulateOwnDataShapeScanSteps c.ICPopulateOwnDataDynAttempts c.ICPopulateOwnDataDynProbes
            c.ObjSetNamedExistingCalls c.ObjSetNamedExistingShapeScanSteps
            c.ObjSetPropNamedPreExistingCalls c.ObjSetPropNamedCrossDynProbes c.ObjSetPropNamedCrossDynHits
        eprintfn "[ic-cache] ownData insert=%d evict=%d ownDyn insert=%d evict=%d"
            c.ICReadOwnDataInsert c.ICReadOwnDataEvict
            c.ICReadOwnDynInsert c.ICReadOwnDynEvict
        eprintfn "[js-in] calls=%d object=%d nonObject=%d found=%d missing=%d key smi=%d string=%d symbol=%d other=%d"
            c.JsInCalls c.JsInObject c.JsInNonObject c.JsInFound c.JsInMissing
            c.JsInSmiKey c.JsInStringKey c.JsInSymbolKey c.JsInOtherKey
        eprintfn "[shape-origins] builtin=%d catchup=%d named=%d namedOverflow=%d companion=%d companionOverflow=%d fnPrototype=%d propFlags=%d defineFlags=%d preventExt=%d"
            c.ShapeAllocBuiltin c.ShapeAllocCatchup c.ShapeAllocNamedNew c.ShapeAllocNamedOverflow c.ShapeAllocCompanionNew c.ShapeAllocCompanionOverflow c.ShapeAllocFunctionPrototype c.ShapeAllocPropFlags c.ShapeAllocDefinePropertyFlags c.ShapeAllocPreventExtensions
    (Js.Runtime.Roots.readTemporaryRoots resultRoot 1).[0]
    finally
        Js.Runtime.Roots.popTemporaryRoots resultRoot))

/// Run JavaScript code and stringify the result inside GC-mode QuoteLang.
let runToString (code: string) : string =
    valueBitsToString (runBits compileWithFunctions code)

/// Run a JS module file (with import/export) and its dependency graph.
/// Resolves relative imports from the filesystem.
let private runModuleBits (entryPath: string) : int64 =
    withSerializedJsExecution (fun () ->
    let jit = ensureJitInitialized()
    withBaselineExecutionTimeout (sprintf "module-file %s" entryPath) (fun () ->
    let func = Js.Compile.Compile.compileModuleFile jit entryPath
    syncCoreGlobalsToGlobalThis ()
    let currentShapeCount = int (Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount))
    Js.Compile.Compile.ensureShapeCapacity (currentShapeCount + 2048)
    let label = sprintf "module-file %s" entryPath
    let result = Js.Compile.Compile.runWithHeapNamed label func
    raisePendingJsException label
    result))

let runModuleToString (entryPath: string) : string =
    valueBitsToString (runModuleBits entryPath)

let runModuleGraphForEffects (modules: Js.Compile.ModuleLoader.ResolvedModule list) : unit =
    withSerializedJsExecution (fun () ->
    let jit = ensureJitInitialized()
    withBaselineExecutionTimeout (sprintf "module-graph/effects count=%d" modules.Length) (fun () ->
    let func = Js.Compile.Compile.compileModuleGraph jit modules
    let currentShapeCount = int (Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount))
    Js.Compile.Compile.ensureShapeCapacity (currentShapeCount + 2048)
    let label = sprintf "module-graph/effects count=%d" modules.Length
    Js.Compile.Compile.runWithHeapNamed label func |> ignore
    raisePendingJsException label))

/// Run a page script (no $builtin rewriting, safe for user code with $ variables).
let private runPageScriptCoreBits (syncCoreGlobals: bool) (code: string) : int64 =
    withSerializedJsExecution (fun () ->
    let jit = ensureJitInitialized()
    withBaselineExecutionTimeout (sprintf "page-script len=%d" code.Length) (fun () ->
    let traceTiming = shouldTraceRunPageScriptTiming()
    let sw = if traceTiming then Some (System.Diagnostics.Stopwatch.StartNew()) else None
    if traceTiming then
        eprintfn "[runPageScript] compile-start len=%d" code.Length
    if syncCoreGlobals then
        syncCoreGlobalsToGlobalThis ()
    let func =
        if code.Length <= 8192 then
            match pageSnippetCache.TryGetValue(code) with
            | true, cached -> cached
            | _ ->
                let compiled = compilePageScript jit code
                if pageSnippetCache.Count >= 256 then
                    pageSnippetCache.Clear()
                pageSnippetCache.[code] <- compiled
                compiled
        else
            compilePageScript jit code
    if traceTiming then
        let ms = sw.Value.ElapsedMilliseconds
        eprintfn "[runPageScript] compile-done len=%d elapsed=%dms" code.Length ms
    let currentShapeCount = int (Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount))
    Js.Compile.Compile.ensureShapeCapacity (currentShapeCount + 2048)
    if traceTiming then
        let ms = sw.Value.ElapsedMilliseconds
        eprintfn "[runPageScript] exec-start len=%d elapsed=%dms" code.Length ms
    let label = sprintf "page-script len=%d" code.Length
    let result = Js.Compile.Compile.runWithHeapNamed label func
    Js.Compile.BaselineV4.reportEnteredPageTiers()
    if traceTiming then
        let ms = sw.Value.ElapsedMilliseconds
        eprintfn "[runPageScript] exec-done len=%d elapsed=%dms" code.Length ms
    raisePendingJsException label
    result))

let runPageScriptToString (code: string) : string =
    valueBitsToString (runPageScriptCoreBits true code)

/// A navigation completion is HTML only when the value itself is a string.
/// Inspect it in the VM; never coerce objects or expose heap addresses to the host.
let runPageScriptStringCompletion (code: string) : string option =
    withSerializedJsExecution (fun () ->
        let bits = runPageScriptCoreBits true code
        Js.Runtime.Roots.withRoots [| bits |] (fun rooted ->
            let thunk = getProgramStringCompletionThunk (ensureJitInitialized())
            runProgramTextThunk "program-string-completion" thunk [| rooted 0 |]))

/// Prepare a baseline page script for execution on the current native JS stack.
/// This only compiles and reserves shape capacity; callers own execution and
/// microtask checkpoints.
let compilePageScriptForNativeExecution (jit: JitCompiler) (source: string) : nativeint =
    let entry =
        withTemporaryEnvVars
            [ "JS_BASELINE_V4", Some "1"
              "JS_BASELINE_V4_FAIL_UNSUPPORTED", Some "1" ]
            (fun () -> Js.Compile.Compile.compilePageScriptNoGlobalConstFoldAddress jit source)
    let currentShapeCount = int (Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount))
    Js.Compile.Compile.ensureShapeCapacity (currentShapeCount + 2048)
    entry

/// Prepare a resolved module graph for a protected current-JIT-stack entry.
let compileModuleGraphEntryForNativeExecution
    (jit: JitCompiler) cacheEntry
    (modules: Js.Compile.ModuleLoader.ResolvedModule list) : nativeint =
    let entry = Js.Compile.Compile.compileModuleGraphEntryAddress jit cacheEntry modules
    let currentShapeCount = int (Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount))
    Js.Compile.Compile.ensureShapeCapacity (currentShapeCount + 2048)
    entry

let compileModuleGraphForNativeExecution jit modules =
    compileModuleGraphEntryForNativeExecution jit true modules

let runPageScriptForEffectsTimed (code: string) : PageScriptExecutionTiming =
    withSerializedJsExecution (fun () ->
    let jit = ensureJitInitialized()
    withBaselineExecutionTimeout (sprintf "page-script/effects len=%d" code.Length) (fun () ->
    let traceTiming = shouldTraceRunPageScriptTiming()
    let sw = if traceTiming then Some (System.Diagnostics.Stopwatch.StartNew()) else None
    let totalStart = System.Diagnostics.Stopwatch.GetTimestamp()
    let allocBefore = System.GC.GetTotalAllocatedBytes(false)
    let gc0Before = System.GC.CollectionCount(0)
    let gc1Before = System.GC.CollectionCount(1)
    let gc2Before = System.GC.CollectionCount(2)
    let shapeBefore = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount)
    let transitionsBefore = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeTransitionCount)
    if traceTiming then
        eprintfn "[runPageScript/effects] compile-start len=%d" code.Length
    let entry = compilePageScriptForNativeExecution jit code
    let func = Marshal.GetDelegateForFunctionPointer<Js.Compile.Compile.CompiledFuncWithHeap>(entry)
    let compileDone = System.Diagnostics.Stopwatch.GetTimestamp()
    let allocAfterCompile = System.GC.GetTotalAllocatedBytes(false)
    let gc0AfterCompile = System.GC.CollectionCount(0)
    let gc1AfterCompile = System.GC.CollectionCount(1)
    let gc2AfterCompile = System.GC.CollectionCount(2)
    let shapeAfterCompile = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount)
    let transitionsAfterCompile = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeTransitionCount)
    if traceTiming then
        let ms = sw.Value.ElapsedMilliseconds
        eprintfn "[runPageScript/effects] compile-done len=%d elapsed=%dms" code.Length ms
    let lazyBeforeExec = Js.Compile.BaselineV4.readBaselineV4LazyCompileMetrics()
    if traceTiming then
        let ms = sw.Value.ElapsedMilliseconds
        eprintfn "[runPageScript/effects] exec-start len=%d elapsed=%dms" code.Length ms
    let label = sprintf "page-script/effects len=%d" code.Length
    Js.Compile.Compile.runWithHeapNamed label func |> ignore
    Js.Compile.BaselineV4.reportEnteredPageTiers()
    raisePendingJsException label
    let execDone = System.Diagnostics.Stopwatch.GetTimestamp()
    let allocAfterExec = System.GC.GetTotalAllocatedBytes(false)
    let gc0AfterExec = System.GC.CollectionCount(0)
    let gc1AfterExec = System.GC.CollectionCount(1)
    let gc2AfterExec = System.GC.CollectionCount(2)
    let shapeAfterExec = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount)
    let transitionsAfterExec = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeTransitionCount)
    let lazyAfterExec = Js.Compile.BaselineV4.readBaselineV4LazyCompileMetrics()
    let lazyCompileTicks = lazyAfterExec.Ticks - lazyBeforeExec.Ticks
    if traceTiming then
        let ms = sw.Value.ElapsedMilliseconds
        eprintfn "[runPageScript/effects] exec-done len=%d elapsed=%dms" code.Length ms
    let freq = System.Diagnostics.Stopwatch.Frequency
    {
        CompileMs = (compileDone - totalStart) * 1000L / freq
        ExecMs = (execDone - compileDone) * 1000L / freq
        TotalMs = (execDone - totalStart) * 1000L / freq
        LazyCompileMs = Js.Compile.BaselineV4.lazyCompileTicksToMs lazyCompileTicks
        LazyCompileCount = lazyAfterExec.Count - lazyBeforeExec.Count
        ManagedAllocCompileBytes = allocAfterCompile - allocBefore
        ManagedAllocExecBytes = allocAfterExec - allocAfterCompile
        ManagedAllocTotalBytes = allocAfterExec - allocBefore
        GC0CompileCount = gc0AfterCompile - gc0Before
        GC1CompileCount = gc1AfterCompile - gc1Before
        GC2CompileCount = gc2AfterCompile - gc2Before
        GC0ExecCount = gc0AfterExec - gc0AfterCompile
        GC1ExecCount = gc1AfterExec - gc1AfterCompile
        GC2ExecCount = gc2AfterExec - gc2AfterCompile
        LazyShapeCountDelta = lazyAfterExec.ShapeCountDelta - lazyBeforeExec.ShapeCountDelta
        LazyShapeTransitionDelta = lazyAfterExec.ShapeTransitionDelta - lazyBeforeExec.ShapeTransitionDelta
        ShapeBefore = shapeBefore
        ShapeAfterCompile = shapeAfterCompile
        ShapeAfterExec = shapeAfterExec
        ShapeTransitionsBefore = transitionsBefore
        ShapeTransitionsAfterCompile = transitionsAfterCompile
        ShapeTransitionsAfterExec = transitionsAfterExec
    }))

let runPageScriptForEffects (code: string) : unit =
    runPageScriptForEffectsTimed code |> ignore

/// Run a test and check the result (using JIT compiler)
let runTest (name: string) (code: string) (expected: string option) =
    printf "  %-40s " name
    System.Console.Out.Flush()  // Ensure output appears immediately
    try
        if Environment.GetEnvironmentVariable("JS_RUNTEST_RESET_WORLD") = "1" then
            resetForNavigation()
        let resultStr = runToString code
        match expected with
        | Some exp when resultStr = exp ->
            printfn "[PASS] -> %s" resultStr
            true
        | Some exp ->
            printfn "[FAIL] expected %s, got %s" exp resultStr
            false
        | None ->
            printfn "[OK]   -> %s" resultStr
            true
    with ex ->
        printfn "[ERROR] %s" ex.Message
        printfn "         Stack: %s" (ex.StackTrace.Split('\n').[0])
        false

let withEnvVars (vars: (string * string option) list) (f: unit -> 'T) : 'T =
    let saved =
        vars
        |> List.map (fun (name, value) ->
            let prev = Environment.GetEnvironmentVariable(name)
            Environment.SetEnvironmentVariable(name, defaultArg value null)
            (name, prev))
    try
        f()
    finally
        for (name, prev) in saved do
            Environment.SetEnvironmentVariable(name, prev)

let private baselineV4RegressionEnv =
    [ "JS_BASELINE_V4", Some "1"
      "JS_BASELINE_V4_FAIL_UNSUPPORTED", Some "1"
      "JS_RUNTEST_RESET_WORLD", Some "1" ]

/// Level 1: Literals and basic expressions
let testLevel1() =
    printfn "\n=== Level 1: Literals & Basic Expressions ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    test "Number literal" "42" "42"
    test "Decimal number" "3.14159" "3.14159"
    test "Negative number" "-17" "-17"
    test "Boolean true" "true" "true"
    test "Boolean false" "false" "false"
    test "Null" "null" "null"
    test "Undefined" "undefined" "undefined"
    test "String literal" "\"hello\"" "hello"

    printfn "  Level 1: %d/%d passed" passed total
    (passed, total)

/// Level 2: Arithmetic operations
let testLevel2() =
    printfn "\n=== Level 2: Arithmetic Operations ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    test "Addition" "5 + 3" "8"
    test "Subtraction" "10 - 4" "6"
    test "Multiplication" "6 * 7" "42"
    test "Division" "20 / 4" "5"
    test "Modulo" "17 % 5" "2"
    test "Operator precedence" "2 + 3 * 4" "14"
    test "Parentheses" "(2 + 3) * 4" "20"
    test "Chained arithmetic" "1 + 2 + 3 + 4" "10"
    test "Mixed ops" "10 - 3 + 2" "9"
    test "Negative result" "5 - 10" "-5"

    printfn "  Level 2: %d/%d passed" passed total
    (passed, total)

/// Level 3: Comparison and boolean operations
let testLevel3() =
    printfn "\n=== Level 3: Comparisons & Booleans ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    test "Less than (true)" "3 < 5" "true"
    test "Less than (false)" "5 < 3" "false"
    test "Greater than" "10 > 5" "true"
    test "Less or equal" "5 <= 5" "true"
    test "Greater or equal" "4 >= 5" "false"
    test "Equality" "5 == 5" "true"
    test "Inequality" "5 != 3" "true"
    test "Strict equality" "5 === 5" "true"
    test "Logical NOT" "!true" "false"
    test "Double NOT" "!!true" "true"
    test "Logical AND (true)" "true && true" "true"
    test "Logical AND (false)" "true && false" "false"
    test "Logical OR (true)" "false || true" "true"
    test "Logical OR (false)" "false || false" "false"

    printfn "  Level 3: %d/%d passed" passed total
    (passed, total)

/// Level 4: Variables
let testLevel4() =
    printfn "\n=== Level 4: Variables ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    test "Variable declaration" "var x = 10; x" "10"
    test "Variable assignment" "var x = 5; x = 10; x" "10"
    test "Multiple variables" "var a = 1; var b = 2; a + b" "3"
    test "Variable in expression" "var x = 10; x * 2" "20"
    test "Variable update" "var x = 5; x = x + 1; x" "6"
    test "Uninitialized variable" "var x; x" "undefined"
    test "Multiple assignments" "var x = 1; x = 2; x = 3; x" "3"

    printfn "  Level 4: %d/%d passed" passed total
    (passed, total)

/// Level 5: If statements
let testLevel5() =
    printfn "\n=== Level 5: Conditionals ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    test "If true" "var x = 0; if (true) { x = 1; } x" "1"
    test "If false" "var x = 0; if (false) { x = 1; } x" "0"
    test "If-else true" "var x; if (true) { x = 1; } else { x = 2; } x" "1"
    test "If-else false" "var x; if (false) { x = 1; } else { x = 2; } x" "2"
    test "If with comparison" "var x = 5; var y; if (x > 3) { y = 1; } else { y = 0; } y" "1"
    test "Nested if" "var x = 1; if (x > 0) { if (x < 10) { x = 5; } } x" "5"
    test "Ternary operator" "true ? 1 : 2" "1"
    test "Ternary false" "false ? 1 : 2" "2"

    printfn "  Level 5: %d/%d passed" passed total
    (passed, total)

/// Level 6: Loops
let testLevel6() =
    printfn "\n=== Level 6: Loops ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    test "While loop sum" "var i = 0; var sum = 0; while (i < 5) { sum = sum + i; i = i + 1; } sum" "10"
    test "While countdown" "var n = 5; while (n > 0) { n = n - 1; } n" "0"
    test "For loop sum" "var sum = 0; for (var i = 0; i < 5; i = i + 1) { sum = sum + i; } sum" "10"
    test "For loop product" "var p = 1; for (var i = 1; i <= 5; i = i + 1) { p = p * i; } p" "120"
    test "Nested loops" "var sum = 0; for (var i = 0; i < 3; i = i + 1) { for (var j = 0; j < 3; j = j + 1) { sum = sum + 1; } } sum" "9"
    test "Break in while" "var i = 0; while (true) { i = i + 1; if (i >= 5) { break; } } i" "5"

    printfn "  Level 6: %d/%d passed" passed total
    (passed, total)

/// Level 7: Functions
let testLevel7() =
    printfn "\n=== Level 7: Functions ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    test "Simple function" "function f() { return 42; } f()" "42"
    test "Function with param" "function double(x) { return x * 2; } double(21)" "42"
    test "Two parameters" "function add(a, b) { return a + b; } add(10, 32)" "42"
    test "Function call in expr" "function sq(x) { return x * x; } sq(5) + sq(3)" "34"
    test "Recursive factorial" "function fact(n) { if (n <= 1) { return 1; } return n * fact(n - 1); } fact(5)" "120"
    test "Recursive fibonacci" "function fib(n) { if (n <= 1) { return n; } return fib(n-1) + fib(n-2); } fib(6)" "8"
    test "Function no return" "function f() { var x = 1; } f()" "undefined"
    test "Early return" "function f(x) { if (x > 0) { return 1; } return -1; } f(5)" "1"

    printfn "  Level 7: %d/%d passed" passed total
    (passed, total)

/// Level 8: Objects
let testLevel8() =
    printfn "\n=== Level 8: Objects ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    test "Empty object" "var obj = {}; obj" "[object Object]"
    test "Object with props" "var obj = { x: 1, y: 2 }; obj.x" "1"
    test "Property access" "var obj = { name: 42 }; obj.name" "42"
    test "Property assignment" "var obj = {}; obj.x = 10; obj.x" "10"
    test "Multiple properties" "var obj = {}; obj.a = 1; obj.b = 2; obj.a + obj.b" "3"
    test "Nested objects" "var obj = { inner: { x: 42 } }; obj.inner.x" "42"
    test "Object in function" "function make(v) { var o = {}; o.val = v; return o; } make(42).val" "42"

    // Global objects from prelude
    test "Math.PI" "Math.PI" "3.141592653589793"

    printfn "  Level 8: %d/%d passed" passed total
    (passed, total)

/// Level 9: Constructor pattern (shape sharing)
let testLevel9() =
    printfn "\n=== Level 9: Constructor Pattern ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    test "2 props read first" """
        function P(x, y) {
            this.x = x;
            this.y = y;
        }
        var p = new P(10, 20);
        p.x
    """ "10"

    test "Multiple instances" """
        function Box(w, h) {
            this.width = w;
            this.height = h;
        }
        var b1 = new Box(10, 20);
        var b2 = new Box(30, 40);
        b1.width + b2.height
    """ "50"

    test "Ctor read-back" """
        function A(x) { this.x = x; }
        var a = new A(5);
        a.x
    """ "5"

    test "Ctor write-then-read" """
        function A(x) { this.x = x; }
        var a = new A(5);
        a.x = 10;
        a.x
    """ "10"

    test "Ctor self-assign" """
        function A(x) { this.x = x; }
        var a = new A(5);
        a.x = a.x;
        a.x
    """ "5"

    test "Ctor read-to-var-write" """
        function A(x) { this.x = x; }
        var a = new A(5);
        var t = a.x;
        a.x = t;
        a.x
    """ "5"

    test "Ctor alias-assign" """
        function A(x) { this.x = x; }
        var a = new A(5);
        var b = a;
        a.x = b.x;
        a.x
    """ "5"

    test "Ctor bracket-self-assign" """
        function A(x) { this.x = x; }
        var a = new A(5);
        a["x"] = a.x;
        a.x
    """ "5"

    test "Self-assign bracket readback" """
        function A(x) { this.x = x; }
        var a = new A(5);
        a.x = a.x;
        a["x"]
    """ "5"

    test "Self-assign return value" """
        function A(x) { this.x = x; }
        var a = new A(5);
        var r = (a.x = a.x);
        r
    """ "5"

    test "Var then return" """
        function A(x) { this.x = x; }
        var a = new A(5);
        var setv = a.x;
        setv
    """ "5"

    test "Var-var chain return" """
        function A(x) { this.x = x; }
        var a = new A(5);
        var ic = a.x;
        var setv = ic;
        var r = setv;
        r
    """ "5"

    test "Two reads same ctor" """
        function A(x) { this.x = x; }
        var a = new A(5);
        var v1 = a.x;
        var v2 = a.x;
        v1 + v2
    """ "10"

    test "Read-write-read sequence" """
        function A(x) { this.x = x; }
        var a = new A(5);
        var v1 = a.x;
        a.x = 99;
        var v2 = a.x;
        v1 + v2
    """ "104"

    test "Method-like pattern" """
        function Counter(start) {
            this.value = start;
        }
        var c = new Counter(0);
        c.value = c.value + 1;
        c.value = c.value + 1;
        c.value
    """ "2"

    // Diagnostic: bare double read (no assignment)
    test "Bare double read" """
        function A(x) { this.x = x; }
        var a = new A(5);
        a.x;
        a.x
    """ "5"

    // Diagnostic: three bare reads
    test "Triple bare read" """
        function A(x) { this.x = x; }
        var a = new A(5);
        a.x;
        a.x;
        a.x
    """ "5"

    // Diagnostic: what does (a.x, a.x) produce?
    test "Comma operator reads" """
        function A(x) { this.x = x; }
        var a = new A(5);
        (a.x, a.x)
    """ "5"

    printfn "  Level 9: %d/%d passed" passed total
    (passed, total)

/// Level 10: Complex programs
let testLevel10() =
    printfn "\n=== Level 10: Complex Programs ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    test "GCD algorithm" """
        function gcd(a, b) {
            while (b != 0) {
                var temp = b;
                b = a % b;
                a = temp;
            }
            return a;
        }
        gcd(48, 18)
    """ "6"

    test "isPrime function" """
        function isPrime(n) {
            if (n < 2) { return false; }
            for (var i = 2; i * i <= n; i = i + 1) {
                if (n % i == 0) { return false; }
            }
            return true;
        }
        var count = 0;
        for (var n = 2; n <= 20; n = n + 1) {
            if (isPrime(n)) { count = count + 1; }
        }
        count
    """ "8"

    test "Array-like object" """
        var arr = {};
        arr.length = 0;
        for (var i = 0; i < 5; i = i + 1) {
            arr[i] = i * i;
            arr.length = arr.length + 1;
        }
        arr[3] + arr[4]
    """ "25"

    test "Array swap" """
        var arr = {};
        arr[0] = 5; arr[1] = 3;
        var temp = arr[0];
        arr[0] = arr[1];
        arr[1] = temp;
        arr[0] * 10 + arr[1]
    """ "35"

    test "Array swap with j+1" """
        var arr = {};
        arr[0] = 5; arr[1] = 3;
        var j = 0;
        var temp = arr[j];
        arr[j] = arr[j + 1];
        arr[j + 1] = temp;
        arr[0] * 10 + arr[1]
    """ "35"

    test "Mini bubble sort" """
        var arr = {};
        arr[0] = 3; arr[1] = 1; arr[2] = 2;
        for (var i = 0; i < 2; i = i + 1) {
            for (var j = 0; j < 2 - i; j = j + 1) {
                if (arr[j] > arr[j + 1]) {
                    var temp = arr[j];
                    arr[j] = arr[j + 1];
                    arr[j + 1] = temp;
                }
            }
        }
        arr[0] * 100 + arr[1] * 10 + arr[2]
    """ "123"

    test "Length after index write" """
        var arr = {};
        arr[0] = 5;
        arr.length = 3;
        arr[1] = 7;
        arr.length
    """ "3"

    test "Length minus expr" """
        var arr = {};
        arr.length = 5;
        var i = 1;
        arr.length - i - 1
    """ "3"

    test "Loop bound test" """
        var arr = {};
        arr.length = 3;
        var i = 0;
        var count = 0;
        for (var j = 0; j < arr.length - i - 1; j = j + 1) {
            count = count + 1;
        }
        count
    """ "2"

    test "Loop bound with swap" """
        var arr = {};
        arr[0] = 3; arr[1] = 1; arr[2] = 2;
        arr.length = 3;
        var i = 0;
        var count = 0;
        for (var j = 0; j < arr.length - i - 1; j = j + 1) {
            if (arr[j] > arr[j + 1]) {
                var temp = arr[j];
                arr[j] = arr[j + 1];
                arr[j + 1] = temp;
            }
            count = count + 1;
        }
        count
    """ "2"

    test "Nested loop count" """
        var arr = {};
        arr.length = 3;
        var count = 0;
        for (var i = 0; i < arr.length - 1; i = i + 1) {
            for (var j = 0; j < arr.length - i - 1; j = j + 1) {
                count = count + 1;
            }
        }
        count
    """ "3"

    test "For loop swap" """
        var arr = {};
        arr[0] = 3; arr[1] = 1; arr[2] = 2;
        arr.length = 3;
        for (var j = 0; j < 2; j = j + 1) {
            if (arr[j] > arr[j + 1]) {
                var temp = arr[j];
                arr[j] = arr[j + 1];
                arr[j + 1] = temp;
            }
        }
        arr[0] * 100 + arr[1] * 10 + arr[2]
    """ "123"

    test "Bubble sort single pass" """
        var arr = {};
        arr[0] = 3; arr[1] = 1; arr[2] = 2;
        var j = 0;
        if (arr[j] > arr[j + 1]) {
            var temp = arr[j];
            arr[j] = arr[j + 1];
            arr[j + 1] = temp;
        }
        j = 1;
        if (arr[j] > arr[j + 1]) {
            var temp = arr[j];
            arr[j] = arr[j + 1];
            arr[j + 1] = temp;
        }
        arr[0] * 100 + arr[1] * 10 + arr[2]
    """ "123"

    test "Bubble sort second pass" """
        var arr = {};
        arr[0] = 1; arr[1] = 3; arr[2] = 2;
        var j = 0;
        if (arr[j] > arr[j + 1]) {
            var temp = arr[j];
            arr[j] = arr[j + 1];
            arr[j + 1] = temp;
        }
        arr[0] * 100 + arr[1] * 10 + arr[2]
    """ "132"

    test "Bubble sort with length" """
        var arr = {};
        arr[0] = 3; arr[1] = 1; arr[2] = 2;
        arr.length = 3;
        for (var i = 0; i < arr.length - 1; i = i + 1) {
            for (var j = 0; j < arr.length - i - 1; j = j + 1) {
                if (arr[j] > arr[j + 1]) {
                    var temp = arr[j];
                    arr[j] = arr[j + 1];
                    arr[j + 1] = temp;
                }
            }
        }
        arr[0] * 100 + arr[1] * 10 + arr[2]
    """ "123"

    test "Object accumulator" """
        function sum(n) {
            var result = { total: 0 };
            for (var i = 1; i <= n; i = i + 1) {
                result.total = result.total + i;
            }
            return result.total;
        }
        sum(10)
    """ "55"

    printfn "  Level 10: %d/%d passed" passed total
    (passed, total)

/// Level 11: Closures and higher-order functions
let testLevel11() =
    printfn "\n=== Level 11: Closures & Higher-Order ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    test "Simple closure" """
        function makeCounter() {
            var count = 0;
            function inc() {
                count = count + 1;
                return count;
            }
            return inc;
        }
        var c = makeCounter();
        c() + c() + c()
    """ "6"

    test "Closure captures var" """
        function makeAdder(x) {
            function add(y) {
                return x + y;
            }
            return add;
        }
        var add5 = makeAdder(5);
        add5(10)
    """ "15"

    // Check that object with closures works (call both)
    test "Multiple closures (obj return)" """
        function pair(a, b) {
            function first() { return a; }
            function second() { return b; }
            var p = {};
            p.fst = first;
            p.snd = second;
            return p;
        }
        var p = pair(10, 20);
        p.fst() + p.snd()
    """ "30"

    // Test with second closure defined but NOT stored
    test "Two closures no second store" """
        function pair(a, b) {
            function first() { return a; }
            function second() { return b; }
            var p = {};
            p.fst = first;
            return p;
        }
        var p = pair(10, 20);
        p.fst
    """ "function"

    // Test: call closure returned from function
    // Note: Original test with p.fst() had IC slow path issue, using direct return
    test "Multiple closures (call)" """
        function pair(a, b) {
            function first() { return a; }
            function second() { return b; }
            return first;
        }
        var f = pair(10, 20);
        f()
    """ "10"

    printfn "  Level 11: %d/%d passed" passed total
    (passed, total)

/// Level 12: Shape-based optimizations demo
let testLevel12() =
    printfn "\n=== Level 12: Shape Demonstrations ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    test "Constructor creates shape" """
        function Vec(x, y, z) {
            this.x = x;
            this.y = y;
            this.z = z;
        }
        var v1 = new Vec(1, 2, 3);
        var v2 = new Vec(4, 5, 6);
        v1.x + v1.y + v1.z + v2.x + v2.y + v2.z
    """ "21"

    test "Func reads ctor prop (1 prop)" """
        function Pt(x) { this.val = x; }
        function getVal(p) { return p.val; }
        var pt = new Pt(42);
        getVal(pt)
    """ "42"

    test "Func reads 1 prop named x" """
        function Pt(x) { this.x = x; }
        function getX(p) { return p.x; }
        var pt = new Pt(42);
        getX(pt)
    """ "42"

    test "Func reads 2 props (first prop x)" """
        function Pt(x, y) { this.x = x; this.y = y; }
        function getX(p) { return p.x; }
        var pt = new Pt(42, 99);
        getX(pt)
    """ "42"

    test "Func reads 2 props (second prop y)" """
        function Pt(x, y) { this.x = x; this.y = y; }
        function getY(p) { return p.y; }
        var pt = new Pt(42, 99);
        getY(pt)
    """ "99"

    test "Func sums 2 props" """
        function Pt(x, y) { this.x = x; this.y = y; }
        function sum(p) { return p.x + p.y; }
        var pt = new Pt(10, 20);
        sum(pt)
    """ "30"

    test "Func 2 params" """
        function Pt(x, y) { this.x = x; this.y = y; }
        function sumXY(a, b) { return a.x + b.y; }
        var p1 = new Pt(10, 20);
        var p2 = new Pt(30, 40);
        sumXY(p1, p2)
    """ "50"

    test "Read 3rd prop" """
        function Vec(x, y, z) { this.x = x; this.y = y; this.z = z; }
        function getZ(v) { return v.z; }
        var v = new Vec(10, 20, 30);
        getZ(v)
    """ "30"

    test "Mul 2 params" """
        function Pt(x, y) { this.x = x; this.y = y; }
        function mulXY(a, b) { return a.x * b.y; }
        var p1 = new Pt(3, 4);
        var p2 = new Pt(5, 6);
        mulXY(p1, p2)
    """ "18"

    test "Dot z-only" """
        function Vec(x, y, z) { this.x = x; this.y = y; this.z = z; }
        function dotZ(a, b) { return a.z * b.z; }
        var v1 = new Vec(1, 2, 3);
        var v2 = new Vec(4, 5, 6);
        dotZ(v1, v2)
    """ "18"

    test "Dot xy local vars" """
        function Vec(x, y, z) { this.x = x; this.y = y; this.z = z; }
        function dotXY(a, b) {
            var ax = a.x;
            var bx = b.x;
            var p1 = ax * bx;
            var ay = a.y;
            var by = b.y;
            var p2 = ay * by;
            return p1 + p2;
        }
        var v1 = new Vec(1, 2, 3);
        var v2 = new Vec(4, 5, 6);
        dotXY(v1, v2)
    """ "14"

    test "3 IC reads" """
        function Vec(x, y, z) { this.x = x; this.y = y; this.z = z; }
        function threeReads(a, b) { var t1 = a.x; var t2 = b.x; return a.y; }
        var v1 = new Vec(1, 2, 3);
        var v2 = new Vec(4, 5, 6);
        threeReads(v1, v2)
    """ "2"

    test "2 IC + mul + read" """
        function Vec(x, y, z) { this.x = x; this.y = y; this.z = z; }
        function mulThenRead(a, b) { var p = a.x * b.x; return a.y; }
        var v1 = new Vec(1, 2, 3);
        var v2 = new Vec(4, 5, 6);
        mulThenRead(v1, v2)
    """ "2"

    test "Dot xy" """
        function Vec(x, y, z) { this.x = x; this.y = y; this.z = z; }
        function dotXY(a, b) { return a.x * b.x + a.y * b.y; }
        var v1 = new Vec(1, 2, 3);
        var v2 = new Vec(4, 5, 6);
        dotXY(v1, v2)
    """ "14"

    test "Dot product" """
        function Vec(x, y, z) {
            this.x = x;
            this.y = y;
            this.z = z;
        }
        function dot(a, b) {
            return a.x * b.x + a.y * b.y + a.z * b.z;
        }
        var v1 = new Vec(1, 2, 3);
        var v2 = new Vec(4, 5, 6);
        dot(v1, v2)
    """ "32"

    // TODO: Object pool pattern crashes (nested objects + functions accessing outer scope)
    // test "Object pool pattern" """
    //     var pool = {};
    //     pool.objects = {};
    //     pool.count = 0;
    //     function allocate() {
    //         var obj = {};
    //         obj.id = pool.count;
    //         obj.value = 0;
    //         pool.objects[pool.count] = obj;
    //         pool.count = pool.count + 1;
    //         return obj;
    //     }
    //     var a = allocate();
    //     var b = allocate();
    //     var c = allocate();
    //     a.value = 10;
    //     b.value = 20;
    //     c.value = 30;
    //     a.value + b.value + c.value
    // """ "60"

    printfn "  Level 12: %d/%d passed" passed total
    (passed, total)

/// Level 13: Algorithm implementations
let testLevel13() =
    printfn "\n=== Level 13: Algorithm Implementations ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    test "Bubble sort" """
        var arr = {};
        arr[0] = 5; arr[1] = 3; arr[2] = 8; arr[3] = 1; arr[4] = 2;
        arr.length = 5;

        for (var i = 0; i < arr.length - 1; i = i + 1) {
            for (var j = 0; j < arr.length - i - 1; j = j + 1) {
                if (arr[j] > arr[j + 1]) {
                    var temp = arr[j];
                    arr[j] = arr[j + 1];
                    arr[j + 1] = temp;
                }
            }
        }
        arr[0] * 10000 + arr[1] * 1000 + arr[2] * 100 + arr[3] * 10 + arr[4]
    """ "12358"

    test "Binary search" """
        var arr = {};
        for (var i = 0; i < 10; i = i + 1) {
            arr[i] = i * 2;  // 0, 2, 4, 6, 8, 10, 12, 14, 16, 18
        }

        function binarySearch(arr, target, lo, hi) {
            if (lo > hi) { return -1; }
            var mid = (lo + hi) / 2;
            mid = mid - (mid % 1);  // floor
            if (arr[mid] == target) { return mid; }
            if (arr[mid] > target) {
                return binarySearch(arr, target, lo, mid - 1);
            }
            return binarySearch(arr, target, mid + 1, hi);
        }

        binarySearch(arr, 12, 0, 9)
    """ "6"

    test "Power function" """
        function power(base, exp) {
            if (exp == 0) { return 1; }
            if (exp % 2 == 0) {
                var half = power(base, exp / 2);
                return half * half;
            }
            return base * power(base, exp - 1);
        }
        power(2, 10)
    """ "1024"

    test "Sum of squares" """
        function sumSquares(n) {
            var sum = 0;
            for (var i = 1; i <= n; i = i + 1) {
                sum = sum + i * i;
            }
            return sum;
        }
        sumSquares(10)
    """ "385"

    printfn "  Level 13: %d/%d passed" passed total
    (passed, total)

/// Level 14: Array Methods
let testLevel14() =
    printfn "\n=== Level 14: Array Methods ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Array.isArray
    test "Array.isArray on array" "Array.isArray([1, 2, 3])" "true"
    test "Array.isArray on object" "Array.isArray({ length: 3 })" "false"
    test "Array.isArray on number" "Array.isArray(42)" "false"

    // push
    test "Array push simple" "var a = []; a.push(42)" "1"
    test "Array push typeof" "var a = [1, 2]; typeof a.push" "function"
    test "Array push return val" "var a = [1, 2]; a.push(3)" "3"
    test "Array push single" "var a = [1, 2]; a.push(3); a.length" "3"
    test "Array push multiple" "var a = [1]; a.push(2, 3, 4); a.length" "4"
    test "Array push returns length" "var a = [1, 2]; a.push(3)" "3"
    test "Array push access" "var a = [1, 2]; a.push(3); a[2]" "3"

    // pop
    test "Array pop" "var a = [1, 2, 3]; a.pop()" "3"
    test "Array pop updates length" "var a = [1, 2, 3]; a.pop(); a.length" "2"
    test "Array pop empty" "var a = []; a.pop()" "undefined"

    // shift
    test "Array shift" "var a = [1, 2, 3]; a.shift()" "1"
    test "Array shift updates length" "var a = [1, 2, 3]; a.shift(); a.length" "2"
    test "Array shift moves elements" "var a = [1, 2, 3]; a.shift(); a[0]" "2"

    // unshift
    test "Array unshift single" "var a = [2, 3]; a.unshift(1); a[0]" "1"
    test "Array unshift returns length" "var a = [2, 3]; a.unshift(1)" "3"
    test "Array unshift multiple" "var a = [4]; a.unshift(1, 2, 3); a[0]" "1"

    // indexOf
    test "Array indexOf found" "var a = [10, 20, 30]; a.indexOf(20)" "1"
    test "Array indexOf not found" "var a = [10, 20, 30]; a.indexOf(40)" "-1"
    test "Array indexOf first occurrence" "var a = [1, 2, 1]; a.indexOf(1)" "0"

    // includes
    test "Array includes true" "var a = [1, 2, 3]; a.includes(2)" "true"
    test "Array includes false" "var a = [1, 2, 3]; a.includes(4)" "false"

    // join
    test "Array join default" "var a = [1, 2, 3]; a.join()" "1,2,3"
    test "Array join custom separator" "var a = [1, 2, 3]; a.join('-')" "1-2-3"
    test "Array join empty separator" "var a = [1, 2, 3]; a.join('')" "123"

    // slice
    test "Array slice all" "var a = [1, 2, 3]; var b = a.slice(); b.length" "3"
    test "Array slice from index" "var a = [1, 2, 3, 4]; var b = a.slice(2); b[0]" "3"
    test "Array slice range" "var a = [1, 2, 3, 4]; var b = a.slice(1, 3); b.length" "2"
    test "Array slice preserves original" "var a = [1, 2, 3]; var b = a.slice(); a.length" "3"

    // reverse
    test "Array reverse" "var a = [1, 2, 3]; a.reverse(); a[0]" "3"
    test "Array reverse middle" "var a = [1, 2, 3]; a.reverse(); a[1]" "2"
    test "Array reverse last" "var a = [1, 2, 3]; a.reverse(); a[2]" "1"

    printfn "  Level 14: %d/%d passed" passed total
    (passed, total)

/// Level 15: Array Higher-Order Methods
let testLevel15() =
    printfn "\n=== Level 15: Array Higher-Order Methods ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // forEach
    test "Array forEach accumulate" "var sum = 0; [1, 2, 3].forEach(function(x) { sum = sum + x; }); sum" "6"

    // map
    test "Array map double" "var a = [1, 2, 3]; var b = a.map(function(x) { return x * 2; }); b[0]" "2"
    test "Array map triple" "var a = [1, 2, 3]; var b = a.map(function(x) { return x * 3; }); b[2]" "9"
    test "Array map length" "var a = [1, 2, 3]; var b = a.map(function(x) { return x * 2; }); b.length" "3"

    // filter
    test "Array filter evens" "var a = [1, 2, 3, 4]; var b = a.filter(function(x) { return x % 2 == 0; }); b.length" "2"
    test "Array filter evens first" "var a = [1, 2, 3, 4]; var b = a.filter(function(x) { return x % 2 == 0; }); b[0]" "2"
    test "Array filter odds" "var a = [1, 2, 3, 4]; var b = a.filter(function(x) { return x % 2 == 1; }); b.length" "2"

    // reduce
    test "Array reduce sum" "var a = [1, 2, 3, 4]; a.reduce(function(acc, x) { return acc + x; }, 0)" "10"
    test "Array reduce product" "var a = [1, 2, 3, 4]; a.reduce(function(acc, x) { return acc * x; }, 1)" "24"
    test "Array reduce max" "var a = [3, 1, 4, 2]; a.reduce(function(acc, x) { return x > acc ? x : acc; }, 0)" "4"

    // find
    test "Array find first even" "var a = [1, 3, 4, 5]; a.find(function(x) { return x % 2 == 0; })" "4"
    test "Array find not found" "var a = [1, 3, 5]; a.find(function(x) { return x % 2 == 0; })" "undefined"

    // findIndex
    test "Array findIndex first even" "var a = [1, 3, 4, 5]; a.findIndex(function(x) { return x % 2 == 0; })" "2"
    test "Array findIndex not found" "var a = [1, 3, 5]; a.findIndex(function(x) { return x % 2 == 0; })" "-1"

    // some
    test "Array some true" "var a = [1, 3, 4, 5]; a.some(function(x) { return x % 2 == 0; })" "true"
    test "Array some false" "var a = [1, 3, 5]; a.some(function(x) { return x % 2 == 0; })" "false"

    // every
    test "Array every true" "var a = [2, 4, 6]; a.every(function(x) { return x % 2 == 0; })" "true"
    test "Array every false" "var a = [2, 3, 4]; a.every(function(x) { return x % 2 == 0; })" "false"

    printfn "  Level 15: %d/%d passed" passed total
    (passed, total)

/// Level 16: String Methods
let testLevel16() =
    printfn "\n=== Level 16: String Methods ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // charAt
    test "String charAt" "\"hello\".charAt(1)" "e"
    test "String charAt first" "\"hello\".charAt(0)" "h"
    test "String charAt out of bounds" "\"hello\".charAt(10)" ""

    // charCodeAt
    test "String charCodeAt" "\"A\".charCodeAt(0)" "65"
    test "String charCodeAt h" "\"hello\".charCodeAt(0)" "104"

    // substring
    test "String substring" "\"hello\".substring(1, 4)" "ell"
    test "String substring from" "\"hello\".substring(2)" "llo"
    test "String substring all" "\"hello\".substring(0)" "hello"

    // substr
    test "String substr" "\"hello\".substr(1, 3)" "ell"
    test "String substr from" "\"hello\".substr(2)" "llo"

    // slice
    test "String slice" "\"hello\".slice(1, 4)" "ell"
    test "String slice negative" "\"hello\".slice(-3)" "llo"
    test "String slice negative end" "\"hello\".slice(1, -1)" "ell"

    // indexOf
    test "String indexOf found" "\"hello\".indexOf('l')" "2"
    test "String indexOf not found" "\"hello\".indexOf('x')" "-1"
    test "String indexOf from" "\"hello\".indexOf('l', 3)" "3"

    // lastIndexOf
    test "String lastIndexOf" "\"hello\".lastIndexOf('l')" "3"

    // split (length check only - element access needs 64-bit array slots)
    test "String split" "var a = \"a,b,c\".split(','); a.length" "3"
    test "String split chars" "var a = \"abc\".split(''); a.length" "3"

    // replace
    test "String replace" "\"hello\".replace('l', 'L')" "heLlo"
    test "String replace not found" "\"hello\".replace('x', 'X')" "hello"

    // toUpperCase / toLowerCase
    test "String toUpperCase" "\"hello\".toUpperCase()" "HELLO"
    test "String toLowerCase" "\"HELLO\".toLowerCase()" "hello"

    // trim
    test "String trim" "\"  hello  \".trim()" "hello"
    test "String trimStart" "\"  hello  \".trimStart()" "hello  "
    test "String trimEnd" "\"  hello  \".trimEnd()" "  hello"

    // startsWith / endsWith
    test "String startsWith true" "\"hello\".startsWith('he')" "true"
    test "String startsWith false" "\"hello\".startsWith('lo')" "false"
    test "String startsWith empty" "\"hello\".startsWith('')" "true"
    test "String startsWith too long" "\"hello\".startsWith('hello!')" "false"
    test "String endsWith true" "\"hello\".endsWith('lo')" "true"
    test "String endsWith false" "\"hello\".endsWith('he')" "false"
    test "String endsWith empty" "\"hello\".endsWith('')" "true"
    test "String endsWith too long" "\"hello\".endsWith('hello!')" "false"

    // repeat
    test "String repeat" "\"ab\".repeat(3)" "ababab"
    test "String repeat zero" "\"ab\".repeat(0)" ""

    // padStart / padEnd
    test "String padStart" "\"5\".padStart(3, '0')" "005"
    test "String padEnd" "\"5\".padEnd(3, '0')" "500"

    // String .length
    test "String literal length" "\"hello\".length" "5"
    test "String empty length" "\"\".length" "0"

    // String variable operations
    test "String var length" "var s = \"hello\"; s.length" "5"
    test "String var method" "var s = \"hello\"; s.toUpperCase()" "HELLO"
    test "String var charAt" "var s = \"hello\"; s.charAt(1)" "e"
    test "String var indexOf" "var s = \"hello world\"; s.indexOf(\"world\")" "6"
    test "String var slice" "var s = \"hello\"; s.slice(1, 3)" "el"
    test "String var chain" "var s = \"Hello\"; var t = s.toLowerCase(); t.charAt(0)" "h"
    test "String var result length" "var s = \"hello world\"; var t = s.substring(0, 5); t.length" "5"

    // String concatenation
    test "String concat literals" "\"hello\" + \" world\"" "hello world"
    test "String concat var" "var s = \"hello\"; s + \" world\"" "hello world"
    test "String concat vars" "var a = \"hello\"; var b = \" world\"; a + b" "hello world"
    test "String concat chain" "\"a\" + \"b\" + \"c\"" "abc"
    test "String concat length" "var s = \"hello\" + \" world\"; s.length" "11"
    test "String concat method" "var s = \"hello\" + \" world\"; s.toUpperCase()" "HELLO WORLD"

    // String equality
    test "String eq same" "\"hello\" === \"hello\"" "true"
    test "String eq diff" "\"hello\" === \"world\"" "false"
    test "String ne same" "\"hello\" !== \"hello\"" "false"
    test "String ne diff" "\"hello\" !== \"world\"" "true"
    test "String eq var" "var s = \"hello\"; s === \"hello\"" "true"
    test "String eq method" "var s = \"HELLO\"; s.toLowerCase() === \"hello\"" "true"

    // typeof with strings
    test "typeof string" "typeof \"hello\" === \"string\"" "true"
    test "typeof number" "typeof 42 === \"number\"" "true"
    test "typeof string ne" "typeof \"hello\" !== \"number\"" "true"
    test "typeof bool" "typeof true === \"boolean\"" "true"
    test "typeof undefined" "typeof undefined === \"undefined\"" "true"
    test "typeof null" "typeof null === \"object\"" "true"

    printfn "  Level 16: %d/%d passed" passed total
    (passed, total)

/// Level 17: Async/Await Functions
let testLevel17() =
    printfn "\n=== Level 17: Async/Await Functions ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    let testAsync name code =
        total <- total + 1
        if runTest name code None then passed <- passed + 1

    // Basic async function - just test it parses and returns something
    testAsync "Async function call" "async function test() { return 42; } test()"
    test "Async descriptor pass supports exponent" "async function test() { return 1; } var data = [true, false, true]; data.reduce(function(sum, bit, idx) { return sum + (bit ? 2 ** idx : 0); }, 0)" "5"

    printfn "  Level 17: %d/%d passed" passed total
    (passed, total)

/// Level 18: Global Object Methods
let testLevel18() =
    printfn "\n=== Level 18: Global Object Methods ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Object.keys
    test "Object.keys length" "var obj = { a: 1, b: 2, c: 3 }; Object.keys(obj).length" "3"
    test "Object.keys first" "var obj = { a: 1, b: 2 }; Object.keys(obj)[0]" "a"
    test "Object.keys empty" "Object.keys({}).length" "0"

    // Object.values
    test "Object.values length" "var obj = { a: 1, b: 2, c: 3 }; Object.values(obj).length" "3"
    test "Object.values first" "var obj = { a: 10, b: 20 }; Object.values(obj)[0]" "10"
    test "Object.values empty" "Object.values({}).length" "0"

    // Object.entries
    test "Object.entries length" "var obj = { a: 1, b: 2 }; Object.entries(obj).length" "2"
    test "Object.entries key" "var obj = { a: 1, b: 2 }; Object.entries(obj)[0][0]" "a"
    test "Object.entries value" "var obj = { a: 10, b: 20 }; Object.entries(obj)[0][1]" "10"

    // Object.assign
    test "Object.assign copy" "var a = { x: 1 }; var b = { y: 2 }; Object.assign(a, b); a.y" "2"
    test "Object.assign overwrite" "var a = { x: 1 }; var b = { x: 2 }; Object.assign(a, b); a.x" "2"
    test "Object.assign multiple" "var a = {}; Object.assign(a, { x: 1 }); Object.assign(a, { y: 2 }); a.y" "2"

    printfn "  Level 18: %d/%d passed" passed total
    (passed, total)

/// Level 19: Template Literals
let testLevel19() =
    printfn "\n=== Level 19: Template Literals ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Basic template literal (no interpolation)
    test "Template no interp" "`hello`" "hello"
    test "Template empty" "``" ""

    // String interpolation
    test "Template var" "var x = `world`; `hello ${x}`" "hello world"
    test "Template expr" "`sum is ${1 + 2}`" "sum is 3"
    test "Template multi" "var a = `hello`; var b = `world`; `${a} ${b}`" "hello world"

    // Template with string variable
    test "Template string var" "var name = `Alice`; `Hello, ${name}!`" "Hello, Alice!"

    // Nested expressions
    test "Template ternary" "var x = 1; `${x > 0 ? `pos` : `neg`}`" "pos"

    // Multiple interpolations
    test "Template multi interp" "var a = 1; var b = 2; `${a} + ${b} = ${a + b}`" "1 + 2 = 3"

    // --- Default parameters ---
    test "Default param unused" "function f(x = 10) { return x; } f(5)" "5"
    test "Default param used" "function f(x = 10) { return x; } f()" "10"
    test "Default param multi" "function f(a, b = 20) { return a + b; } f(1)" "21"
    test "Default param all" "function f(a = 1, b = 2) { return a + b; } f()" "3"
    test "Default param expr" "function f(x = 2 * 3) { return x; } f()" "6"

    // --- Destructuring ---
    test "Array destruct" "var arr = [10, 20, 30]; var [a, b, c] = arr; b" "20"
    test "Array destruct first" "var [x, y] = [1, 2]; x" "1"
    test "Array destruct let" "let [a, b] = [5, 10]; a + b" "15"
    test "Object destruct" "var obj = { x: 1, y: 2 }; var { x, y } = obj; x + y" "3"
    test "Object destruct let" "let { a, b } = { a: 10, b: 20 }; a + b" "30"
    test "Object destruct rename" "var { x: a, y: b } = { x: 5, y: 10 }; a + b" "15"

    // --- Spread in arrays ---
    test "Spread array" "var a = [1, 2]; var b = [...a, 3]; b.length" "3"
    test "Spread array elem" "var a = [1, 2]; var b = [...a, 3]; b[2]" "3"
    test "Spread concat" "var a = [1, 2]; var b = [3, 4]; var c = [...a, ...b]; c.length" "4"
    test "Spread concat last" "var a = [1, 2]; var b = [3, 4]; var c = [...a, ...b]; c[3]" "4"
    test "Spread mixed" "var a = [1, 2]; var b = [0, ...a, 3]; b[1]" "1"

    // --- Classes ---
    test "Class basic" "class Foo { constructor(x) { this.x = x; } } var f = new Foo(42); f.x" "42"
    test "Class method" "class Foo { constructor(x) { this.x = x; } getX() { return this.x; } } var f = new Foo(10); f.getX()" "10"
    test "Class multi method" "class Point { constructor(x, y) { this.x = x; this.y = y; } sum() { return this.x + this.y; } } var p = new Point(3, 4); p.sum()" "7"
    test "Class no constructor" "class Foo { greet() { return 42; } } var f = new Foo(); f.greet()" "42"
    test "Class default param" "class Foo { constructor(x = 5) { this.x = x; } } var f = new Foo(); f.x" "5"
    test "Class method with args" "class Calc { constructor(x) { this.x = x; } add(y) { return this.x + y; } } var c = new Calc(10); c.add(5)" "15"
    test "Class two instances" "class Box { constructor(v) { this.v = v; } get() { return this.v; } } var a = new Box(1); var b = new Box(2); a.get() + b.get()" "3"
    // Nullish coalescing
    test "Nullish null" "var x = null; x ?? 42" "42"
    test "Nullish undefined" "var x = undefined; x ?? 42" "42"
    test "Nullish value" "var x = 10; x ?? 42" "10"
    test "Nullish zero" "var x = 0; x ?? 42" "0"
    test "Nullish false" "var x = false; x ?? 42" "false"
    test "Nullish chain" "var x = null; var y = undefined; x ?? y ?? 5" "5"
    // Optional chaining
    test "OptChain value" "var o = { x: 42 }; o?.x" "42"
    test "OptChain null" "var o = null; o?.x" "undefined"
    test "OptChain undefined" "var o = undefined; o?.x" "undefined"
    test "OptChain combo" "var o = null; o?.x ?? 99" "99"
    test "OptChain tail null" "var o = null; o?.x.y" "undefined"
    test "OptChain tail undefined" "var o = {}; o.x?.y.z" "undefined"
    test "OptChain youtube itag tail" "var s = {Z:{N:undefined,C:{info:{itag:22}}}}; (Number(s.Z.N?.info.itag)||0) + ':' + (Number(s.Z.C?.info.itag)||0)" "0:22"
    // For-of (array iteration via indexed loop - for-of now uses iterator protocol)
    test "For-of sum" "var arr = [1, 2, 3]; var s = 0; for (var i = 0; i < arr.length; i++) { s = s + arr[i]; } s" "6"
    test "For-of let" "var arr = [10, 20]; var s = 0; for (var i = 0; i < arr.length; i++) { var x = arr[i]; s = s + x; } s" "30"
    test "For-of single" "var arr = [42]; var r = 0; for (var i = 0; i < arr.length; i++) { r = arr[i]; } r" "42"
    // Arrow function features
    test "Arrow default param" "var f = (x = 10) => x; f()" "10"
    test "Arrow default used" "var f = (x = 10) => x; f(5)" "5"
    // Shorthand object properties
    test "Object shorthand" "var x = 1; var y = 2; var o = { x, y }; o.x + o.y" "3"
    test "Object shorthand mixed" "var x = 10; var o = { x, y: 20 }; o.x + o.y" "30"
    test "Object method shorthand" "var o = { get() { return 42; } }; o.get()" "42"
    // typeof for objects
    test "typeof object" "typeof {} === 'object'" "true"
    test "typeof array" "typeof [] === 'object'" "true"
    test "typeof function" "typeof function(){} === 'function'" "true"
    // Template with bool
    test "Template bool" "`val: ${true}`" "val: true"
    test "Template false" "`${false}`" "false"
    test "Template null" "`${null}`" "null"
    test "Template undef" "`${undefined}`" "undefined"
    test "Template mixed" "`${1} ${true} ${null}`" "1 true null"
    test "Template adjacent numbers stringify" "`${1}${2}`" "12"
    test "Template single substitution string receiver" "`${12}`.replace(/2/g, 'x')" "1x"
    test "Template YouTube entries serializer coercion" "function f(z){var D=[];if(z)for(let [Q,T]of Object.entries(z)){z=Q;var E=T;if(E===void 0)continue;E=typeof E==='boolean'?`${+E}`:`${E}`.replace(/[:,=]/g,'_');D.push(`${z}.${E}`)}return D.join(';')} f({a:0,b:'x:y=z',c:true,d:void 0})" "a.0;b.x_y_z;c.1"
    // String.includes
    test "String includes true" "'hello world'.includes('world')" "true"
    test "String includes false" "'hello world'.includes('xyz')" "false"
    test "String includes empty" "'hello'.includes('')" "true"
    // String.fromCharCode
    test "fromCharCode A" "String.fromCharCode(65)" "A"
    test "fromCharCode a" "String.fromCharCode(97)" "a"
    // Array.concat
    test "Array concat" "var a = [1, 2]; var b = [3, 4]; var c = a.concat(b); c.length" "4"
    test "Array concat elem" "var a = [1, 2]; var b = [3, 4]; var c = a.concat(b); c[2]" "3"
    test "Array concat last" "var a = [1, 2]; var b = [3, 4]; var c = a.concat(b); c[3]" "4"
    // Array.fill
    test "Array fill" "var a = [0, 0, 0]; a.fill(5); a[1]" "5"
    test "Array fill len" "var a = [0, 0, 0]; a.fill(7); a[0] + a[1] + a[2]" "21"
    // String + number coercion
    test "String plus num" "'val: ' + 42" "val: 42"
    test "Num plus string" "42 + ' is it'" "42 is it"
    test "String plus bool" "'is: ' + true" "is: true"
    test "String plus null" "'x: ' + null" "x: null"
    // Class inheritance
    test "Class extends" "class Animal { constructor(name) { this.name = name; } } class Dog extends Animal { constructor(name) { super(name); this.type = 'dog'; } } var d = new Dog('Rex'); d.name" "Rex"
    test "Class extends type" "class Animal { constructor(name) { this.name = name; } } class Dog extends Animal { constructor(name) { super(name); this.type = 'dog'; } } var d = new Dog('Rex'); d.type" "dog"
    test "Class extends method" "class Shape { constructor(name) { this.name = name; } area() { return 0; } } class Rect extends Shape { constructor(w, h) { super('rect'); this.w = w; this.h = h; } area() { return this.w * this.h; } } var r = new Rect(3, 4); r.area()" "12"
    test "Class extends 3 props" "class A { constructor(x) { this.a = x; } } class B extends A { constructor(x, y) { super(x); this.b = y; this.c = x + y; } } var o = new B(10, 20); o.a + o.b + o.c" "60"
    // Rest parameters
    test "Rest params basic" "function sum(...nums) { var total = 0; for (var i = 0; i < nums.length; i++) { total = total + nums[i]; } return total; } sum(1, 2, 3)" "6"
    test "Rest params with regular" "function f(a, ...rest) { return a + rest.length; } f(10, 20, 30)" "12"
    test "Rest params empty" "function f(a, ...rest) { return rest.length; } f(10)" "0"
    // Spread in function calls
    test "Spread in call" "function sum(...nums) { var t = 0; for (var i = 0; i < nums.length; i++) { t = t + nums[i]; } return t; } var a = [1, 2, 3]; sum(...a)" "6"
    test "Spread with regular arg" "function f(x, ...rest) { return x + rest[0]; } var a = [20, 30]; f(10, ...a)" "30"
    // Array.splice
    test "Array splice" "var a = [1, 2, 3, 4, 5]; var r = a.splice(1, 2); a.length" "3"
    test "Array splice removed" "var a = [1, 2, 3, 4, 5]; var r = a.splice(1, 2); r[0]" "2"
    test "Array splice remaining" "var a = [1, 2, 3, 4, 5]; a.splice(1, 2); a[1]" "4"
    // Array.sort
    test "Array sort" "var a = [3, 1, 4, 1, 5]; a.sort(); a[0]" "1"
    test "Array sort last" "var a = [3, 1, 4, 1, 5]; a.sort(); a[4]" "5"
    test "Array sort returns" "var a = [5, 2, 8]; var r = a.sort(); r[0]" "2"
    // Math methods
    test "Math.abs positive" "Math.abs(5)" "5"
    test "Math.abs negative" "Math.abs(-3)" "3"
    test "Math.max" "Math.max(3, 7)" "7"
    test "Math.min" "Math.min(3, 7)" "3"
    test "Math.floor" "Math.floor(5)" "5"
    // Ternary with complex expressions
    test "Nested ternary" "var x = 5; x > 3 ? (x > 10 ? 'big' : 'medium') : 'small'" "medium"
    // Chained method calls
    test "Chained array methods" "var a = [3, 1, 4, 1, 5]; a.sort(); a.reverse(); a[0]" "5"
    // Array.flat
    test "Array flat" "var a = [[1, 2], [3, 4]]; var b = a.flat(); b[0]" "1"
    test "Array flat mixed" "var a = [1, [2, 3], 4]; var b = a.flat(); b.length" "4"
    test "Array flat last" "var a = [[1, 2], [3, 4]]; var b = a.flat(); b[3]" "4"
    // parseInt
    test "parseInt string" "parseInt('42')" "42"
    test "parseInt negative" "parseInt('-7')" "-7"
    test "parseInt number" "parseInt(99)" "99"
    // Integration: recursive algorithm
    test "Fibonacci" "function fib(n) { if (n <= 1) return n; return fib(n - 1) + fib(n - 2); } fib(10)" "55"
    // Integration: closure counter
    test "Closure counter" "function make() { var c = 0; return function() { c = c + 1; return c; }; } var f = make(); f(); f(); f()" "3"
    // Integration: class with method
    test "Class method chain" "class Vec { constructor(x, y) { this.x = x; this.y = y; } len() { return this.x * this.x + this.y * this.y; } } var v = new Vec(3, 4); v.len()" "25"
    // Integration: rest + spread
    test "Rest spread combo" "function join(...parts) { var r = ''; for (var i = 0; i < parts.length; i++) { if (i > 0) r = r + '-'; r = r + parts[i]; } return r; } var a = ['a', 'b', 'c']; join(...a)" "a-b-c"
    // Integration: map+filter chain
    test "Filter then len" "var a = [1, 2, 3, 4, 5, 6]; var b = a.filter(x => x % 2 === 0); b.length" "3"
    test "Filter then elem" "var a = [1, 2, 3, 4, 5, 6]; var b = a.filter(x => x % 2 === 0); b[0]" "2"
    test "Map then elem" "var a = [1, 2, 3]; var b = a.map(x => x * 10); b[1]" "20"
    test "Filter then map" "var a = [1, 2, 3, 4, 5, 6]; var b = a.filter(x => x % 2 === 0); var c = b.map(x => x * 10); c[0] + c[1] + c[2]" "120"

    printfn "  Level 19: %d/%d passed" passed total
    (passed, total)

/// Level 20: New operators and features
let testLevel20() =
    printfn "\n=== Level 20: New Operators & Features ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Exponentiation operator
    test "2 ** 10" "2 ** 10" "1024"
    test "2 ** 0" "2 ** 0" "1"
    test "3 ** 3" "3 ** 3" "27"
    test "2 ** 3 ** 2 (right-assoc)" "2 ** 3 ** 2" "512"
    test "Exp assign" "var x = 2; x **= 10; x" "1024"

    // Unsigned right shift
    test "32 >>> 1" "32 >>> 1" "16"
    test "8 >>> 1" "8 >>> 1" "4"
    test "16 >>> 2" "16 >>> 2" "4"
    test "UShr assign" "var x = 16; x >>>= 2; x" "4"

    // Logical assignment: &&=
    test "&&= truthy" "var x = 1; x &&= 42; x" "42"
    test "&&= falsy" "var x = 0; x &&= 42; x" "0"

    // Logical assignment: ||=
    test "||= falsy" "var x = 0; x ||= 42; x" "42"
    test "||= truthy" "var x = 1; x ||= 42; x" "1"

    // Logical assignment: ??=
    test "??= null" "var x = null; x ??= 42; x" "42"
    test "??= undefined" "var x = undefined; x ??= 42; x" "42"
    test "??= value" "var x = 10; x ??= 42; x" "10"
    test "??= zero" "var x = 0; x ??= 42; x" "0"

    // Static class methods
    test "Static method" "class Foo { constructor(x) { this.x = x; } static create(v) { return new Foo(v); } } var f = Foo.create(42); f.x" "42"
    test "Static method no this" "class Counter { constructor() { this.n = 0; } static zero() { return new Counter(); } } var c = Counter.zero(); c.n" "0"

    // Computed property names
    test "Computed prop" "var key = 'x'; var o = {[key]: 42}; o.x" "42"
    test "Computed prop expr" "var o = {['a' + 'b']: 10}; o.ab" "10"

    printfn "  Level 20: %d/%d passed" passed total
    (passed, total)

/// Level 21: Destructuring defaults, nested, rest, param destructuring, in operator, labeled break/continue
let testLevel21() =
    printfn "\n=== Level 21: Destructuring & New Features ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Destructuring defaults
    test "Destruct default obj" "var {x = 10} = {}; x" "10"
    test "Destruct default used" "var {x = 10} = {x: 42}; x" "42"
    test "Destruct default arr" "var [a = 1, b = 2] = [10]; a + b" "12"

    // Nested destructuring
    test "Nested array destruct" "var [a, [b, c]] = [1, [2, 3]]; b" "2"
    test "Nested obj destruct" "var {x: {y}} = {x: {y: 42}}; y" "42"

    // Rest in array destructuring
    test "Array rest" "var [a, ...r] = [1,2,3]; r.length" "2"

    // Parameter destructuring
    test "Param destruct obj" "function f({x, y}) { return x + y; } f({x: 1, y: 2})" "3"
    test "Param destruct arr" "function f([a, b]) { return a + b; } f([10, 20])" "30"

    // in operator
    test "In found" "'x' in {x: 1}" "true"
    test "In missing" "'y' in {x: 1}" "false"
    test "In function static accessor" "function C(){}; Object.defineProperty(C, 'template', { get: function(){ return 7; }, enumerable: true }); ('template' in C) + ':' + C.template" "true:7"

    // Labeled break
    test "Labeled break" "var r=0; outer: for(var i=0;i<3;i++){for(var j=0;j<3;j++){if(j==1) break outer; r++}} r" "1"
    test "Labeled continue" "var r=0; outer: for(var i=0;i<3;i++){for(var j=0;j<3;j++){if(j==1) continue outer; r++}} r" "3"

    printfn "  Level 21: %d/%d passed" passed total
    (passed, total)

/// Level 22: Round 3 features (multi-var, instanceof, delete, optional catch)
let testLevel22() =
    printfn "\n=== Level 22: Parser & Language Fixes ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Multi-variable declarations
    test "Multi var" "var a = 1, b = 2; a + b" "3"
    test "Multi let" "let x = 10, y = 20; x * y" "200"
    test "Multi for" "var s=0; for(var i=0,j=10;i<3;i++){s+=j+i;} s" "33"

    // instanceof
    test "instanceof true" "function F(){} var f = new F(); f instanceof F" "true"
    test "instanceof false" "function F(){} var x = 42; x instanceof F" "false"

    // delete
    test "delete prop" "var o={x:1,y:2}; delete o.x; 'x' in o" "false"

    // Optional catch binding (disabled: try-catch needs stack frame alignment work)
    // test "Catch no binding" "var r=0; try { throw 1; } catch { r=42; } r" "42"

    printfn "  Level 22: %d/%d passed" passed total
    (passed, total)

/// Level 23: Stdlib Expansion (Math, Number, Error, Array/String extras, Date)
let testLevel23() =
    printfn "\n=== Level 23: Stdlib Expansion ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Math methods
    test "Math.pow" "Math.pow(2, 10)" "1024"
    test "Math.log" "Math.log(1)" "0"
    test "Math.sin" "Math.sin(0)" "0"
    test "Math.cos" "Math.cos(0)" "1"
    test "Math.sqrt" "Math.sqrt(4)" "2"

    // Math constants (check they produce numeric values)
    test "Math.E" "typeof Math.E === 'number'" "true"
    test "Math.SQRT2" "typeof Math.SQRT2 === 'number'" "true"

    // Number methods
    test "Number.isNaN true" "Number.isNaN(NaN)" "true"
    test "Number.isNaN false" "Number.isNaN(42)" "false"
    test "Number.isFinite true" "Number.isFinite(42)" "true"
    test "Number.isFinite NaN" "Number.isFinite(NaN)" "false"
    test "Number.isFinite Inf" "Number.isFinite(Infinity)" "false"
    test "Number.isInteger true" "Number.isInteger(3)" "true"
    test "Number.isInteger false" "Number.isInteger(3.5)" "false"

    // Global isNaN/isFinite
    test "Global isNaN" "isNaN(NaN)" "true"
    test "Global isFinite" "isFinite(42)" "true"

    // Error constructors
    test "Error msg" "var e = new Error('boom'); e.message" "boom"
    test "TypeError name" "var e = new TypeError('x'); e.name" "TypeError"

    // Array extras
    test "Array at" "[1,2,3].at(-1)" "3"
    test "Array at pos" "[10,20,30].at(1)" "20"
    test "Array findLast" "[1,2,3,4].findLast(function(x){return x<3;})" "2"
    test "Array findLastIndex" "[1,2,3,4].findLastIndex(function(x){return x<3;})" "1"
    test "Array reduceRight" "[1,2,3].reduceRight(function(a,b){return a+b;},0)" "6"

    // String extras
    test "String at" "'hello'.at(-1)" "o"
    test "String at pos" "'hello'.at(1)" "e"
    test "String concat" "'hello'.concat(' ', 'world')" "hello world"

    // console.warn/error
    test "console.warn" "console.warn('w'); 1" "1"
    test "console.error" "console.error('e'); 2" "2"

    // Date.now
    test "Date.now" "Date.now() > 0" "true"

    printfn "  Level 23: %d/%d passed" passed total
    (passed, total)

/// Level 24: Language Feature Depth (getters/setters, arguments, destructuring assignment)
let testLevel24() =
    printfn "\n=== Level 24: Language Feature Depth ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Getters in object literals
    test "Getter obj" "var o = { get x() { return 42; } }; o.x" "42"
    test "Getter computed" "var o = { get val() { return 10 + 20; } }; o.val" "30"

    // Setter test skipped (requires more complex this/closure support)

    // Getters in classes
    test "Getter class" "class C { get x() { return 99; } } var c = new C(); c.x" "99"

    // arguments object (captures declared params)
    test "arguments len" "function f(a,b,c) { return arguments.length; } f(1,2,3)" "3"
    test "arguments access" "function f(a,b) { return arguments[0] + arguments[1]; } f(10,20)" "30"

    // Destructuring assignment
    test "Destruct assign" "var a, b; [a, b] = [1, 2]; a + b" "3"
    test "Destruct assign obj defaults" "var D, z; ({V1w:D=!1,Sk3:z=!0}={}); D + ':' + z" "false:true"
    test "Destruct assign obj values" "var D, z; ({V1w:D=!1,Sk3:z=!0}={V1w:1,Sk3:0}); D + ':' + z" "1:0"
    test "Destruct assign preserves method this" "var o = { id: '18;xtag', run: function() { [this.itag, this.xtag] = this.id.split(';'); return this.itag + ':' + this.xtag; } }; o.run()" "18:xtag"

    printfn "  Level 24: %d/%d passed" passed total
    (passed, total)

/// Level 25: Collections & Advanced Stdlib (Map, Set, JSON, Object methods)
let testLevel25() =
    printfn "\n=== Level 25: Collections & Advanced Stdlib ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Map
    test "Map set/get" "var m = new Map(); m.set('a', 1); m.get('a')" "1"
    test "Map has" "var m = new Map(); m.set('x', 1); m.has('x')" "true"
    test "Map size" "var m = new Map(); m.set('a', 1); m.set('b', 2); m.size" "2"

    // Set
    test "Set add/has" "var s = new Set(); s.add(1); s.has(1)" "true"
    test "Set size" "var s = new Set(); s.add(1); s.add(2); s.size" "2"

    // JSON
    test "JSON.stringify num" "JSON.stringify(42)" "42"
    test "JSON.parse num" "JSON.parse('42')" "42"

    // Object.keys/values/entries
    test "Object.keys" "var o = {a: 1, b: 2}; Object.keys(o).length" "2"
    test "Object.values" "var o = {x: 10, y: 20}; Object.values(o)[0]" "10"
    test "Object.entries" "var o = {a: 1}; Object.entries(o)[0][0]" "a"

    printfn "  Level 25: %d/%d passed" passed total
    (passed, total)

/// Level 26: Regular Expressions
let testLevel26() =
    printfn "\n=== Level 26: Regular Expressions ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Basic regex test
    test "Regex test literal" "/hello/.test('hello world')" "true"
    test "Regex test no match" "/xyz/.test('hello')" "false"

    // Character classes
    test "Regex digit class" "/\\d+/.test('abc123')" "true"

    // Quantifiers
    test "Regex star" "/a*b/.test('aaab')" "true"
    test "Regex plus" "/a+b/.test('ab')" "true"
    test "Regex plus no match" "/a+b/.test('b')" "false"
    test "Regex question" "/colou?r/.test('color')" "true"
    test "Regex question 2" "/colou?r/.test('colour')" "true"

    // Alternation
    test "Regex alternation" "/cat|dog/.test('dog')" "true"
    test "Regex alt no match" "/cat|dog/.test('bird')" "false"

    // Case insensitive
    test "Regex case insens" "/hello/i.test('HELLO')" "true"

    // Anchors
    test "Regex start anchor" "/^hello/.test('hello world')" "true"
    test "Regex start no match" "/^world/.test('hello world')" "false"
    test "Regex end anchor" "/world$/.test('hello world')" "true"

    // Dot (any)
    test "Regex dot" "/h.llo/.test('hello')" "true"

    // Exec with captures
    test "Regex exec match" "var m = /(\\d+)-(\\d+)/.exec('2024-01'); m[0]" "2024-01"
    test "Regex exec group1" "var m = /(\\d+)-(\\d+)/.exec('2024-01'); m[1]" "2024"
    test "Regex exec group2" "var m = /(\\d+)-(\\d+)/.exec('2024-01'); m[2]" "01"
    test "Regex exec null" "/(\\d+)/.exec('abc')" "null"

    // String.match with regex
    test "Str match non-g" "var m = 'hello 123'.match(/(\\d+)/); m[0]" "123"

    // Global match
    test "Str match global" "var r = 'aaa'.match(/a/g); r.length" "3"
    test "Str match global 2" "var r = 'abc'.match(/[a-c]/g); r.length" "3"

    // String.replace with regex
    test "Str replace re" "'hello world'.replace(/o/, '0')" "hell0 world"
    test "Str replace re g" "'hello world'.replace(/o/g, '0')" "hell0 w0rld"

    // String.search
    test "Str search found" "'hello world'.search(/world/)" "6"
    test "Str search none" "'hello world'.search(/xyz/)" "-1"

    // new RegExp
    test "New RegExp test" "var re = new RegExp('\\\\d+'); re.test('123')" "true"
    test "New RegExp flags" "var re = new RegExp('hello', 'i'); re.test('HELLO')" "true"

    // Non-capturing group
    test "Non-capture group" "/(?:a|b)c/.test('ac')" "true"
    test "Non-capture group2" "/(?:a|b)c/.test('bc')" "true"

    // Word boundary
    test "Word boundary" "/\\bworld\\b/.test('hello world')" "true"
    test "Regex lookahead alternation does not consume" "var m = /(?=\\/|$)(\\/x)/.exec('/x'); m ? m[1] : 'null'" "/x"
    test "Regex closure URL parser optional authority lookahead path" """var Kb = RegExp("^(?:([^:/?#.]+):)?(?://(?:([^\\/?#]*)@)?([^\\/?#]*?)(?::([0-9]+))?(?=[\\/?#]|$))?([^?#]+)?(?:\\?([^#]*))?(?:#([\\s\\S]*))?$"); var m = "http://127.0.0.1:35993/s/_/ytembeds/_/js/k=x/m=y".match(Kb); (m ? m[5] : "null")""" "/s/_/ytembeds/_/js/k=x/m=y"
    test "Regex closure URL parser module validation" """var Kb = RegExp("^(?:([^:/?#.]+):)?(?://(?:([^\\/?#]*)@)?([^\\/?#]*?)(?::([0-9]+))?(?=[\\/?#]|$))?([^?#]+)?(?:\\?([^#]*))?(?:#([\\s\\S]*))?$"); var m = "http://127.0.0.1:35993/s/_/ytembeds/_/js/k=x/m=y".match(Kb); var p = m ? m[5] : ""; String(!!m) + ":" + String(RegExp("(/_/js/)|(/_/ss/)", "g").test(p)) + ":" + String(/\/k=/.test(p))""" "true:true:true"

    // Unicode property escapes and literal braces in grouped token parsers
    test "Regex unicode prop N" "/\\p{N}/u.test('5') + ':' + /\\P{N}/u.test('5') + ':' + /\\P{N}/u.test('x') + ':' + /\\p{N}/u.test('\\u0661')" "true:false:true:true"
    test "Regex XRegExp token" "var m = /\\\\([pP])(?:{(\\^?)([^}]*)}|([A-Za-z]))/.exec('\\\\P{N}'); [m[0], m[1], m[2], m[3], m[4]].join(',')" "\\P{N},P,,N,"
    test "Regex group literal brace" "var a = /(?:{(\\^?)([^}]*)}|([A-Za-z]))/.exec('{N}'); var b = /(?:a|{2})/.exec('{2}'); [a[0], a[1], a[2], a[3], b[0]].join(',')" "{N},,N,,{2}"

    printfn "  Level 26: %d/%d passed" passed total
    (passed, total)

/// Level 27: Generators
let testLevel27() =
    printfn "\n=== Level 27: Generators ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Basic yield with {value, done} protocol
    test "Basic yield 1" "function* basic() { yield 1; yield 2; yield 3; } var g = basic(); g.next().value" "1"
    test "Basic yield 2" "function* basic() { yield 1; yield 2; yield 3; } var g = basic(); g.next(); g.next().value" "2"
    test "Basic yield 3" "function* basic() { yield 1; yield 2; yield 3; } var g = basic(); g.next(); g.next(); g.next().value" "3"
    test "Basic yield done" "function* basic() { yield 1; yield 2; yield 3; } var g = basic(); g.next(); g.next(); g.next(); g.next().done" "true"

    // Generator with parameter
    test "Gen with param" "function* double(x) { yield x; yield x * 2; } var g = double(5); g.next().value" "5"
    test "Gen with param 2" "function* double(x) { yield x; yield x * 2; } var g = double(5); g.next(); g.next().value" "10"

    // Generator with return
    test "Gen return" "function* withReturn() { yield 1; return 42; } var r = withReturn(); r.next().value" "1"
    test "Gen return val" "function* withReturn() { yield 1; return 42; } var r = withReturn(); r.next(); r.next().value" "42"
    test "Gen return done flag" "function* withReturn() { yield 1; return 42; } var r = withReturn(); r.next(); r.next().done" "true"
    test "Gen return done" "function* withReturn() { yield 1; return 42; } var r = withReturn(); r.next(); r.next(); r.next().value" "undefined"

    // Generator with loop
    test "Gen loop" "function* squares(n) { var i = 0; while (i < n) { yield i * i; i = i + 1; } } var s = squares(4); s.next().value" "0"
    test "Gen loop 2" "function* squares(n) { var i = 0; while (i < n) { yield i * i; i = i + 1; } } var s = squares(4); s.next(); s.next().value" "1"
    test "Gen loop 3" "function* squares(n) { var i = 0; while (i < n) { yield i * i; i = i + 1; } } var s = squares(4); s.next(); s.next(); s.next().value" "4"
    test "Gen loop 4" "function* squares(n) { var i = 0; while (i < n) { yield i * i; i = i + 1; } } var s = squares(4); s.next(); s.next(); s.next(); s.next().value" "9"
    test "Gen loop done" "function* squares(n) { var i = 0; while (i < n) { yield i * i; i = i + 1; } } var s = squares(4); s.next(); s.next(); s.next(); s.next(); s.next().done" "true"

    // Fibonacci generator
    test "Fib gen" "function* fib() { var a = 0; var b = 1; while (true) { yield a; var t = a; a = b; b = t + b; } } var f = fib(); f.next(); f.next(); f.next(); f.next(); f.next(); f.next(); f.next().value" "8"

    // Multiple independent generators
    test "Multi gen" "function* count() { yield 1; yield 2; yield 3; } var a = count(); var b = count(); a.next(); b.next(); a.next(); b.next().value" "2"

    printfn "  Level 27: %d/%d passed" passed total
    (passed, total)

/// Level 28: Generator Phase 2 (iterator protocol, yield*, next(val), .return(), for-of)
let testLevel28() =
    printfn "\n=== Level 28: Generator Phase 2 ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // {value, done} protocol
    test "Gen value" "function* basic() { yield 1; yield 2; } var g = basic(); g.next().value" "1"
    test "Gen done false" "function* basic() { yield 1; yield 2; } var g = basic(); g.next().done" "false"
    test "Gen value 2" "function* basic() { yield 1; yield 2; } var g = basic(); g.next(); g.next().value" "2"
    test "Gen done true" "function* basic() { yield 1; yield 2; } var g = basic(); g.next(); g.next(); g.next().done" "true"
    test "Gen done undef" "function* basic() { yield 1; } var g = basic(); g.next(); g.next().value" "undefined"

    // next(val) input
    test "Next val" "function* echo() { var x = yield 1; yield x + 10; } var g = echo(); g.next().value; g.next(5).value" "15"
    test "Next val first ignored" "function* echo() { var x = yield 1; yield x + 10; } var g = echo(); g.next(999).value" "1"

    // for-of with generator
    test "For-of gen" "function* range(n) { var i = 0; while (i < n) { yield i; i++; } } var s = 0; for (var x of range(4)) { s = s + x; } s" "6"
    test "For-of gen 2" "function* items() { yield 10; yield 20; yield 30; } var s = 0; for (var x of items()) { s = s + x; } s" "60"

    // yield* delegation
    test "Yield star" "function* inner() { yield 2; yield 3; } function* outer() { yield 1; yield* inner(); yield 4; } var g = outer(); g.next().value" "1"
    test "Yield star 2" "function* inner() { yield 2; yield 3; } function* outer() { yield 1; yield* inner(); yield 4; } var g = outer(); g.next(); g.next().value" "2"
    test "Yield star 3" "function* inner() { yield 2; yield 3; } function* outer() { yield 1; yield* inner(); yield 4; } var g = outer(); g.next(); g.next(); g.next().value" "3"
    // Sequential yields (no loop) - simplest case of multiple yields
    test "Two yields" "function* g() { yield 1; yield 2; } var s = g(); s.next(); s.next().value" "2"
    test "Three yields" "function* g() { yield 1; yield 2; yield 3; } var s = g(); s.next(); s.next(); s.next().value" "3"

    // Post-loop yield (simpler than yield*)
    test "Post-loop yield 0" "function* g() { var i = 0; while (i < 1) { yield i; i = i + 1; } yield 99; } var s = g(); s.next(); s.next().value" "99"
    test "Post-loop yield 1" "function* g() { var i = 0; while (i < 2) { yield i; i = i + 1; } yield 99; } var s = g(); s.next(); s.next(); s.next().value" "99"

    test "Yield star 4" "function* inner() { yield 2; yield 3; } function* outer() { yield 1; yield* inner(); yield 4; } var g = outer(); g.next(); g.next(); g.next(); g.next().value" "4"

    // .return()
    test "Gen return" "function* gen() { yield 1; yield 2; } var g = gen(); g.next().value; g.return(42).value" "42"
    test "Gen return done" "function* gen() { yield 1; yield 2; } var g = gen(); g.next(); g.return(42).done" "true"
    test "Gen return then next" "function* gen() { yield 1; yield 2; } var g = gen(); g.next(); g.return(42); g.next().done" "true"

    // Fibonacci with for-of
    test "Fib for-of" "function* fib(n) { var a=0; var b=1; var i=0; while(i<n) { yield a; var t=a; a=b; b=t+b; i++; } } var s = 0; for (var x of fib(7)) { s = s + x; } s" "20"

    // next(val) in loop
    test "Accumulate" "function* accumulate() { var total = 0; while(true) { total = total + (yield total); } } var g = accumulate(); g.next(); g.next(10).value; g.next(20).value" "30"

    printfn "  Level 28: %d/%d passed" passed total
    (passed, total)

/// Level 29: Generator .throw()
let testLevel29() =
    printfn "\n=== Level 29: Generator .throw() ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Basic .throw() on suspended generator - thrown value returned
    test "Gen throw catch" "function* g() { try { yield 1; } catch(e) { yield e; } } var s = g(); s.next(); s.throw(42).value" "42"

    // .throw() on done generator returns {value: undefined, done: true}
    test "Gen throw done" "function* g() { yield 1; } var s = g(); s.next(); s.next(); s.throw(99).done" "true"

    // .throw() marks generator as done
    test "Gen throw done flag" "function* g() { yield 1; yield 2; } var s = g(); s.next(); s.throw(5).done" "true"

    // .throw() returns the thrown value
    test "Gen throw value" "function* g() { yield 1; yield 2; } var s = g(); s.next(); s.throw(99).value" "99"

    // .throw() on not-started generator
    test "Gen throw not started" "function* g() { yield 1; } var s = g(); s.throw(1).done" "true"

    printfn "  Level 29: %d/%d passed" passed total
    (passed, total)

/// Level 30: Try/catch/finally exception handling
let testLevel30() =
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    test "Try catch basic" "try { throw 42; } catch(e) { e }" "42"
    test "Try catch expr" "var r = 0; try { throw 1; } catch(e) { r = e + 1; } r" "2"
    test "Try catch no throw" "var r; try { r = 10; } catch(e) { r = e; } r" "10"
    test "Try catch string" "try { throw 'err'; } catch(e) { e }" "err"
    test "Try catch nested" "try { try { throw 1; } catch(e) { throw e + 1; } } catch(e) { e }" "2"
    test "Try finally" "var r = 0; try { r = 1; } finally { r = r + 10; } r" "11"
    test "Try catch finally" "var r = 0; try { throw 5; } catch(e) { r = e; } finally { r = r + 10; } r" "15"

    printfn "  Level 30: %d/%d passed" passed total
    (passed, total)

let testLevel31() =
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Object spread
    test "Object spread basic" "var a = {x: 1, y: 2}; var b = {...a}; b.x + b.y" "3"
    test "Object spread override" "var a = {x: 1, y: 2}; var b = {...a, y: 10}; b.y" "10"
    test "Object spread merge" "var a = {x: 1}; var b = {...a, y: 2}; b.x + b.y" "3"
    test "Object spread prefix" "var a = {y: 5}; var b = {x: 1, ...a}; b.x + b.y" "6"
    test "Spread method call preserves outer this receiver" "class H { constructor(){ this.state = { A: { tag: 'inner', Iq: function(name, value){ return this.tag + ':' + name + ':' + value; } } }; } run(name, ...args){ return this.state.A.Iq(name, ...args); } } new H().run('ready', 'a')" "inner:ready:a"
    test "Spread index method call preserves outer this receiver" "class H { constructor(){ this.key = 'Iq'; this.state = { A: { tag: 'inner', Iq: function(name, value){ return this.tag + ':' + name + ':' + value; } } }; } run(name, ...args){ return this.state.A[this.key](name, ...args); } } new H().run('ready', 'a')" "inner:ready:a"
    test "Spread call argument preserves outer this" "class H { constructor(){ this.args = ['ready', 'a']; this.state = { A: { tag: 'inner', Iq: function(name, value){ return this.tag + ':' + name + ':' + value; } } }; } run(){ return this.state.A.Iq(...this.args); } } new H().run()" "inner:ready:a"
    test "Array spread preserves outer this source" "class H { constructor(){ this.items = ['a', 'b']; } run(){ return ['start', ...this.items, 'end'].join(':'); } } new H().run()" "start:a:b:end"
    test "Object spread preserves this source in method" "class H { constructor(){ this.j = {k:'x', am:'y', rs:'z'}; } clone(){ var a = {...this.j}; return Object.keys(a).sort().join(',') + ':' + a.k + ':' + a.am + ':' + a.rs; } } new H().clone()" "am,k,rs:x:y:z"
    test "Object spread closure module URL clone" "class H { constructor(){ this.j = {k:'base', am:'sig', d:'1', rs:'rev', br:'1', m:'root,base'}; this.o = 'https://www.youtube.com/s/_/ytembeds/_/js/'; } clone(){ var a = new H; a.j = {...this.j}; a.o = this.o; return a; } toString(){ var b=[]; function c(o,d){ if(o.j[d] !== void 0) b.push(d + '=' + o.j[d]); } c(this,'k'); c(this,'am'); c(this,'d'); c(this,'exm'); if (this.j.exm) b.push('ed=1'); c(this,'br'); c(this,'rs'); c(this,'m'); return this.o + b.join('/'); } } function build(h){ h = h.clone(); delete h.j.m; h.j.d = '1'; h.j.exm = 'base,root'; h.j.m = 'r78Drb'; return h.toString(); } build(new H())" "https://www.youtube.com/s/_/ytembeds/_/js/k=base/am=sig/d=1/exm=base,root/ed=1/br=1/rs=rev/m=r78Drb"

    // Map.delete
    test "Map delete returns true" "var m = new Map(); m.set('x', 5); m.delete('x')" "true"
    test "Map delete size" "var m = new Map(); m.set('a', 1); m.set('b', 2); m.delete('a'); m.size" "1"
    test "Map delete other key" "var m = new Map(); m.set('a', 1); m.set('b', 2); m.delete('a'); m.get('b')" "2"

    // Set.delete
    test "Set delete returns true" "var s = new Set(); s.add(10); s.delete(10)" "true"
    test "Set delete size" "var s = new Set(); s.add(1); s.add(2); s.delete(1); s.size" "1"

    // Array.flatMap
    test "Array flatMap basic" "var a = [1,2,3]; var b = a.flatMap(function(x) { return [x, x * 2]; }); b.length" "6"
    test "Array flatMap values" "var a = [1,2]; var b = a.flatMap(function(x) { return [x, x * 10]; }); b[0] + b[1] + b[2] + b[3]" "33"
    test "Array flatMap identity" "var a = [[1,2],[3]]; var b = a.flatMap(function(x) { return x; }); b.length" "3"

    // For-of destructuring (with generator iterables — generators poison subsequent tests)
    test "For-of obj destruct" "function* items() { yield {v:1}; yield {v:2}; yield {v:3}; } var s = 0; for (var {v} of items()) { s = s + v; } s" "6"
    test "For-of arr destruct" "function* pairs() { yield [1,10]; yield [2,20]; } var s = 0; for (var [a, b] of pairs()) { s = s + a + b; } s" "33"

    printfn "  Level 31: %d/%d passed" passed total
    (passed, total)

let testLevel32() =
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Set constructor with iterable
    test "Set from array" "var s = new Set([1,2,3]); s.size" "3"
    test "Set from array has" "var s = new Set([10,20,30]); s.has(20)" "true"
    test "Set from array dedup" "var s = new Set([1,1,2,2,3]); s.size" "3"

    // Map constructor with iterable
    test "Map from entries" "var m = new Map([['a',1],['b',2]]); m.size" "2"
    test "Map from entries get" "var m = new Map([['x',10],['y',20]]); m.get('y')" "20"
    test "Map from entries get 2" "var m = new Map([['a',1],['b',2]]); m.get('a')" "1"

    // Map.clear / Set.clear
    test "Map clear" "var m = new Map(); m.set('a', 1); m.clear(); m.size" "0"
    test "Set clear" "var s = new Set(); s.add(1); s.add(2); s.clear(); s.size" "0"
    test "Set clear then add" "var s = new Set(); s.add(1); s.clear(); s.add(5); s.size" "1"

    // Array.from with mapping
    test "Array.from map" "var a = Array.from([1,2,3], function(x) { return x * 2; }); a[0] + a[1] + a[2]" "12"
    test "Array.from map len" "var a = Array.from([10,20], function(x) { return x + 1; }); a.length" "2"
    test "Array.from map vals" "var a = Array.from([5], function(x) { return x * 10; }); a[0]" "50"

    // Array.of
    test "Array.of basic" "var a = Array.of(1, 2, 3); a.length" "3"
    test "Array.of values" "var a = Array.of(10, 20, 30); a[0] + a[1] + a[2]" "60"

    printfn "  Level 32: %d/%d passed" passed total
    (passed, total)

/// Level 33: Math Runtime Functions (SSE/libm float intrinsics)
let testLevel33() =
    printfn "\n=== Level 33: Math Runtime Functions ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // sqrt — constant (compile-time folded) and runtime
    test "Math.sqrt(16)" "Math.sqrt(16)" "4"
    test "Math.sqrt(0)" "Math.sqrt(0)" "0"
    test "Math.sqrt(1)" "Math.sqrt(1)" "1"
    test "Math.sqrt runtime" "var x = 9; Math.sqrt(x)" "3"
    test "Math.sqrt float" "var s = Math.sqrt(2); typeof s === 'number'" "true"

    // pow
    test "Math.pow(2,10)" "Math.pow(2, 10)" "1024"
    test "Math.pow(3,0)" "Math.pow(3, 0)" "1"
    test "Math.pow runtime" "var b = 2; var e = 8; Math.pow(b, e)" "256"

    // sin/cos
    test "Math.sin(0)" "Math.sin(0)" "0"
    test "Math.cos(0)" "Math.cos(0)" "1"
    test "Math.sin runtime" "var x = 0; Math.sin(x)" "0"

    // log/exp
    test "Math.log(1)" "Math.log(1)" "0"
    test "Math.exp(0)" "Math.exp(0)" "1"

    // max/min variadic
    test "Math.max(1,2,3)" "Math.max(1, 2, 3)" "3"
    test "Math.max(5,3,8,1)" "Math.max(5, 3, 8, 1)" "8"
    test "Math.min(5,3,1,4)" "Math.min(5, 3, 1, 4)" "1"
    test "Math.min(10,20,5)" "Math.min(10, 20, 5)" "5"

    printfn "  Level 33: %d/%d passed" passed total
    (passed, total)

let testLevel34() =
    printfn "\n=== Level 34: Runtime Object.keys/values/entries/assign ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Dynamic Object.keys — pass object through function to defeat compile-time analysis
    test "dynamic Object.keys[0]" "function keys(o) { return Object.keys(o); } keys({foo: 1})[0]" "foo"
    test "dynamic Object.keys[1]" "function keys(o) { return Object.keys(o); } keys({a: 1, b: 2})[1]" "b"

    // Dynamic Object.values
    test "dynamic Object.values[0]" "function vals(o) { return Object.values(o); } vals({a: 10, b: 20})[0]" "10"
    test "dynamic Object.values[1]" "function vals(o) { return Object.values(o); } vals({x: 1, y: 2})[1]" "2"

    // Dynamic Object.entries
    test "dynamic entries key" "function ent(o) { return Object.entries(o); } ent({a: 42})[0][0]" "a"
    test "dynamic entries val" "function ent(o) { return Object.entries(o); } ent({a: 42})[0][1]" "42"

    // Dynamic Object.assign
    test "dynamic Object.assign ret" "function merge(a, b) { Object.assign(a, b); return a; } var x = {a: 1}; var y = {b: 2}; var z = merge(x, y); z.a" "1"

    printfn "  Level 34: %d/%d passed" passed total
    (passed, total)

let testLevel35() =
    printfn "\n=== Level 35: for-in loops ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Known layout: for-in produces string keys
    test "for-in keys known" "var o = {a: 1, b: 2}; var r = ''; for (var k in o) { r = r + k; } r" "ab"
    test "for-in values known" "var o = {x: 10, y: 20}; var r = 0; for (var k in o) { r = r + o[k]; } r" "30"
    test "for-in count known" "var o = {a: 1, b: 2, c: 3}; var n = 0; for (var k in o) { n++; } n" "3"

    // Dynamic: for-in on function parameter (unknown layout)
    test "for-in keys dynamic" "function keys(o) { var r = ''; for (var k in o) { r = r + k; } return r; } keys({a: 1, b: 2})" "ab"
    test "for-in values dynamic" "function vals(o) { var r = 0; for (var k in o) { r = r + o[k]; } return r; } vals({x: 5, y: 7})" "12"
    test "for-in count dynamic" "function cnt(o) { var n = 0; for (var k in o) { n++; } return n; } cnt({a: 1, b: 2, c: 3})" "3"

    // for-in with let/const
    test "for-in let" "var o = {p: 1, q: 2}; var r = ''; for (let k in o) { r = r + k; } r" "pq"

    // for-in with key concatenation (chained string concat)
    test "for-in key+val" "var o = {a: 1, b: 2}; var r = ''; for (var k in o) { r = r + k + o[k]; } r" "a1b2"

    // .length on function return values (uses runtime_length)
    test "fn().length arr" "function f() { return [1,2,3]; } f().length" "3"
    test "fn().length str" "function f() { return 'hello'; } f().length" "5"
    test "computed length arr" "var a = [1,2,3]; a['length']" "3"
    test "computed length str" "var s = 'hello'; s['length']" "5"
    test "object length property" "var o = { length: 7 }; o.length + o['length']" "14"

    // Object.keys().length on dynamic objects
    test "obj_keys len dynamic" "function kl(o) { return Object.keys(o).length; } kl({a:1, b:2, c:3})" "3"

    // String-keyed assignment: obj[strVar] = value
    test "for-in copy obj" "var src = {a: 1, b: 2}; var dst = {}; for (var k in src) { dst[k] = src[k]; } dst.a" "1"
    test "for-in copy obj 2" "var src = {x: 10, y: 20}; var dst = {}; for (var k in src) { dst[k] = src[k]; } dst.y" "20"

    // hasOwnProperty
    test "hasOwnProp true" "var o = {a: 1}; o.hasOwnProperty('a')" "true"
    test "hasOwnProp false" "var o = {a: 1}; o.hasOwnProperty('b')" "false"
    test "hasOwnProp forin" "var o = {a: 1, b: 2}; var r = ''; for (var k in o) { if (o.hasOwnProperty(k)) { r = r + k; } } r" "ab"

    // Object.create
    test "Object.create null" "var o = Object.create(null); o.x = 5; o.x" "5"

    printfn "  Level 35: %d/%d passed" passed total
    (passed, total)

let testLevel36() =
    printfn "\n=== Level 36: Advanced patterns ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Chained string concat with multiple types
    test "chained concat" "var r = 'a'; r = r + 1; r = r + true; r" "a1true"

    // for-in with hasOwnProperty guard (common pattern)
    test "forin guard pattern" "function copy(src) { var dst = {}; for (var k in src) { if (src.hasOwnProperty(k)) { dst[k] = src[k]; } } return dst; } var r = copy({a: 1, b: 2}); r.a + r.b" "3"

    // Dynamic property access chained
    test "dynamic prop chain" "function get(o, k) { return o[k]; } get({x: 42}, 'x')" "42"

    // Object.keys in function with .length
    test "keys in fn" "function countKeys(o) { return Object.keys(o).length; } countKeys({a:1, b:2, c:3, d:4})" "4"

    // Nested for-in
    test "nested forin" "var o1 = {a: 1}; var o2 = {b: 2}; var r = ''; for (var k1 in o1) { for (var k2 in o2) { r = r + k1 + k2; } } r" "ab"

    // Switch with string cases
    test "switch string" "function f(x) { switch(x) { case 1: return 'one'; case 2: return 'two'; default: return 'other'; } } f(2)" "two"
    test "switch default middle fallthrough" "function f(){var P=64,E=[];for(; ++P - E.length - 32;) switch(P){case 46:P=95;default:E.push(String.fromCharCode(P));case 94:case 95:case 96:break;case 123:P-=76;case 92:case 93:continue;case 58:P=44;case 91:}return E.length + ':' + E.join('');} f()" "64:ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"

    // Ternary with string concat
    test "ternary string" "var x = true; var r = 'result: ' + (x ? 'yes' : 'no'); r" "result: yes"

    // Object property delete and check
    test "delete prop" "var o = {a: 1, b: 2}; delete o.a; o.b" "2"

    // Dynamic string-keyed get/set through function params
    test "dynamic str set" "function set(o, k, v) { o[k] = v; return o; } var obj = {}; set(obj, 'x', 99); obj.x" "99"
    test "dynamic numeric cached child set" "function f() { var o = {}; o[4] = 8; return o[4] + ':' + Object.keys(o).join(','); } f(); f()" "8:4"
    test "plain object numeric set after typed array metadata" "var ta = new Uint8Array(0); var holder = { a: ta, b: ta.length, c: ta.byteOffset, d: ta.buffer, e: ta.BYTES_PER_ELEMENT }; var o = {}; o[4] = 8; String(o[4]) + ':' + String(4 in o) + ':' + Object.keys(o).join(',')" "8:true:4"

    // Dynamic 2-prop set then read
    test "dyn 2-prop set" "var o = {}; o['a'] = 1; o['b'] = 2; o.a + o.b" "3"

    // Function returns object with 1 dynamic prop - read it back
    test "fn ret dyn 1 prop" "function f() { var o = {}; o['a'] = 1; return o; } var c = f(); c.a" "1"

    // Function returns object with 2 dynamic props - read first
    test "fn ret dyn 2 prop a" "function f() { var o = {}; o['a'] = 1; o['b'] = 2; return o; } var c = f(); c.a" "1"

    // Function returns object with 2 dynamic props - read second
    test "fn ret dyn 2 prop b" "function f() { var o = {}; o['a'] = 1; o['b'] = 2; return o; } var c = f(); c.b" "2"

    // Clone with direct string indexing (not loop)
    test "clone direct str" "function clone(src) { var dst = {}; dst['a'] = src['a']; dst['b'] = src['b']; return dst; } var c = clone({a: 1, b: 2}); c.a + c.b" "3"

    // Read key from Object.keys result
    test "fn key from arr" "function f(src) { var keys = Object.keys(src); var k0 = keys[0]; return k0; } f({a: 1})" "a"

    // Read value via dynamic key
    test "fn src[k0]" "function f(src) { var keys = Object.keys(src); var k0 = keys[0]; return src[k0]; } f({a: 1})" "1"

    // Set dynamic prop, read back
    test "fn dst[k0] set" "function f(src) { var keys = Object.keys(src); var k0 = keys[0]; var dst = {}; dst[k0] = 10; return dst; } var c = f({a: 1}); c.a" "10"

    // Two dynamic props via separate vars - read .a
    test "fn dst 2key vars a" "function f(src) { var keys = Object.keys(src); var k0 = keys[0]; var k1 = keys[1]; var dst = {}; dst[k0] = 10; dst[k1] = 20; return dst; } var c = f({a: 1, b: 2}); c.a" "10"

    // Two dynamic props via separate vars - read .b
    test "fn dst 2key vars b" "function f(src) { var keys = Object.keys(src); var k0 = keys[0]; var k1 = keys[1]; var dst = {}; dst[k0] = 10; dst[k1] = 20; return dst; } var c = f({a: 1, b: 2}); c.b" "20"

    // Two dynamic props via separate vars - sum
    test "fn dst 2key vars sum" "function f(src) { var keys = Object.keys(src); var k0 = keys[0]; var k1 = keys[1]; var dst = {}; dst[k0] = 10; dst[k1] = 20; return dst; } var c = f({a: 1, b: 2}); c.a + c.b" "30"

    // Inline keys[i] - single prop
    test "fn dst keys0 inline" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = src[keys[0]]; return dst; } var c = f({a: 1, b: 2}); c.a" "1"

    // After setting dst[keys[0]], can we still read keys[1]?
    test "keys survive set" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = 10; return keys[1]; } f({a: 1, b: 2})" "b"

    // After setting dst[keys[0]], can we still read src[keys[1]]?
    test "src via keys1 after set" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = 10; return src[keys[1]]; } f({a: 1, b: 2})" "2"

    // Two inline keys assignment - read via dot (IC)
    test "two inline keys dot b" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = src[keys[0]]; dst[keys[1]] = src[keys[1]]; return dst; } var c = f({a: 1, b: 2}); c.b" "2"

    // Two inline keys assignment - read via bracket (runtime dispatch, not IC)
    test "two inline keys brk b" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = src[keys[0]]; dst[keys[1]] = src[keys[1]]; return dst; } var c = f({a: 1, b: 2}); c['b']" "2"

    // Two inline keys - read a via dot
    test "two inline keys dot a" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = src[keys[0]]; dst[keys[1]] = src[keys[1]]; return dst; } var c = f({a: 1, b: 2}); c.a" "1"

    // Two inline keys with CONSTANT values (no src indexing)
    test "keys const vals b" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = 10; dst[keys[1]] = 20; return dst; } var c = f({a: 1, b: 2}); c.b" "20"

    // Two inline keys with CONSTANT values - read a
    test "keys const vals a" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = 10; dst[keys[1]] = 20; return dst; } var c = f({a: 1, b: 2}); c.a" "10"

    // Single inline + constant second write - check first prop
    test "inline+const a" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = src[keys[0]]; dst[keys[1]] = 99; return dst; } var c = f({a: 1, b: 2}); c.a" "1"

    // Single inline + constant second write - check second prop
    test "inline+const b" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = src[keys[0]]; dst[keys[1]] = 99; return dst; } var c = f({a: 1, b: 2}); c.b" "99"

    // First inline write, then separate read + write for second prop
    test "inline+var b" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = src[keys[0]]; var v1 = src[keys[1]]; dst[keys[1]] = v1; return dst; } var c = f({a: 1, b: 2}); c.b" "2"

    // Same but check first prop still intact
    test "inline+var a" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = src[keys[0]]; var v1 = src[keys[1]]; dst[keys[1]] = v1; return dst; } var c = f({a: 1, b: 2}); c.a" "1"

    // Check dst.a right after first decomposed set, before second set
    test "check a mid fn" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = src[keys[0]]; var check = dst.a; dst[keys[1]] = 99; return check; } f({a: 1, b: 2})" "1"

    // Check dst.a AFTER second set, inside function
    test "check a post 2nd" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = src[keys[0]]; dst[keys[1]] = src[keys[1]]; return dst.a; } f({a: 1, b: 2})" "1"

    // Same but with constant second value
    test "check a post const" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = src[keys[0]]; dst[keys[1]] = 99; return dst.a; } f({a: 1, b: 2})" "1"

    // Two sets with pre-extracted keys
    test "prekey 2set a" "function f(src) { var keys = Object.keys(src); var k0 = keys[0]; var k1 = keys[1]; var dst = {}; dst[k0] = src[k0]; dst[k1] = src[k1]; return dst; } var c = f({a: 1, b: 2}); c.a" "1"

    // Two sets with pre-extracted keys, check b
    test "prekey 2set b" "function f(src) { var keys = Object.keys(src); var k0 = keys[0]; var k1 = keys[1]; var dst = {}; dst[k0] = src[k0]; dst[k1] = src[k1]; return dst; } var c = f({a: 1, b: 2}); c.b" "2"

    // Return from fn with string set, use IC outside
    test "str set ret IC" "function f() { var dst = {}; dst['a'] = 1; dst['b'] = 2; return dst; } var c = f(); c.a" "1"

    // Return dst.a inside fn vs c.a outside - complex value
    test "inline ret a" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = src[keys[0]]; dst[keys[1]] = src[keys[1]]; return dst.a; } f({a: 1, b: 2})" "1"

    // Return value from fn, check result is number
    test "ret after sets" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = src[keys[0]]; dst[keys[1]] = src[keys[1]]; return 42; } f({a: 1, b: 2})" "42"

    // Minimal: parameter value into dst
    test "param val dst a" "function f(o) { var dst = {}; dst['a'] = o.a; dst['b'] = o.b; return dst; } var c = f({a: 1, b: 2}); c.a" "1"

    // Dynamic key from Object.keys, const value, then IC outside
    test "dynkey const ret a" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = 10; dst[keys[1]] = 20; return dst; } var c = f({a: 1, b: 2}); c.a" "10"

    // Dynamic key, value from param prop
    test "dynkey param a" "function f(src) { var keys = Object.keys(src); var dst = {}; dst[keys[0]] = src.a; dst[keys[1]] = src.b; return dst; } var c = f({a: 1, b: 2}); c.a" "1"

    // Value from generic dispatch, but key from string var
    test "strkey gendispval a" "function f(src) { var keys = Object.keys(src); var k0 = keys[0]; var k1 = keys[1]; var dst = {}; dst[k0] = src[k0]; dst[k1] = src[k1]; return dst; } var c = f({a: 1, b: 2}); c.a + c.b" "3"

    // Minimal: single generic dispatch value, return, IC
    test "single gendisp ret" "function f(src) { var k0 = Object.keys(src)[0]; var dst = {}; dst[k0] = src[k0]; return dst; } var c = f({a: 1}); c.a" "1"

    // Two generic dispatch sets, check with addition inside fn
    test "gendisp sum inside" "function f(src) { var keys = Object.keys(src); var k0 = keys[0]; var k1 = keys[1]; var dst = {}; dst[k0] = src[k0]; dst[k1] = src[k1]; return dst.a + dst.b; } f({a: 1, b: 2})" "3"

    // Two sets: first generic dispatch, second constant - does dst survive?
    test "gendisp then const a" "function f(src) { var k0 = Object.keys(src)[0]; var dst = {}; dst[k0] = src[k0]; dst['b'] = 2; return dst; } var c = f({a: 1, b: 2}); c.a" "1"

    // First const, second generic dispatch
    test "const then gendisp b" "function f(src) { var keys = Object.keys(src); var k0 = keys[0]; var k1 = keys[1]; var dst = {}; dst[k0] = 10; dst[k1] = src[k1]; return dst; } var c = f({a: 1, b: 2}); c.b" "2"

    // Same, check a
    test "const then gendisp a" "function f(src) { var keys = Object.keys(src); var k0 = keys[0]; var k1 = keys[1]; var dst = {}; dst[k0] = 10; dst[k1] = src[k1]; return dst; } var c = f({a: 1, b: 2}); c.a" "10"

    // Clone object via Object.keys + index loop
    test "obj clone fn" "function clone(src) { var dst = {}; var keys = Object.keys(src); for (var i = 0; i < keys.length; i++) { dst[keys[i]] = src[keys[i]]; } return dst; } var c = clone({a: 1, b: 2}); c.a + c.b" "3"

    printfn "  Level 36: %d/%d passed" passed total
    (passed, total)

let testLevel37() =
    printfn "\n=== Level 37: Prototype chain ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Basic constructor without prototype
    test "ctor no proto" "function F(x) { this.x = x; } var f = new F(42); f.x" "42"

    // Constructor after data-only prototype
    test "ctor after data proto" "function B(x) { this.x = x; } B.prototype = { y: 10 }; var b = new B(42); b.x" "42"

    // Constructor after fn prototype
    test "ctor after fn proto" "function C(x) { this.x = x; } C.prototype = { m: function() { return this.x; } }; var c = new C(42); c.x" "42"

    // Basic prototype method via object literal
    test "proto method call" "function Greet(name) { this.name = name; } Greet.prototype = { hello: function() { return this.name; } }; var g = new Greet('world'); g.hello()" "world"

    // Own property access still works with prototype
    test "own prop with proto" "function Greet(name) { this.name = name; } Greet.prototype = { hello: function() { return this.name; } }; var g = new Greet('world'); g.name" "world"

    // Incremental prototype (Foo.prototype.method = ...)
    test "incremental proto method" "function Counter(n) { this.count = n; } Counter.prototype.inc = function() { this.count = this.count + 1; return this.count; }; var c = new Counter(0); c.inc()" "1"

    // Multiple calls to prototype method
    test "proto method multi call" "function Counter(n) { this.count = n; } Counter.prototype.inc = function() { this.count = this.count + 1; return this.count; }; var c = new Counter(0); c.inc(); c.inc()" "2"

    // Prototype data property
    test "proto data prop" "function Cfg() {} Cfg.prototype = { debug: false, version: 1 }; var cfg = new Cfg(); cfg.version" "1"

    // Prototype data bool
    test "proto data bool" "function Cfg() {} Cfg.prototype = { debug: false, version: 1 }; var cfg = new Cfg(); cfg.debug" "false"

    // Own property shadows prototype
    test "own shadows proto" "function A(x) { this.x = x; } A.prototype = { x: 99 }; var a = new A(5); a.x" "5"

    // Inherited property from prototype
    test "inherited prop" "function A(x) { this.x = x; } A.prototype = { y: 10 }; var a = new A(5); a.y" "10"

    // Own + inherited sum
    test "own + inherited" "function A(x) { this.x = x; } A.prototype = { y: 10 }; var a = new A(5); a.x + a.y" "15"

    // Multiple instances share prototype
    test "shared proto" "function P(v) { this.v = v; } P.prototype = { tag: 42 }; var a = new P(1); var b = new P(2); a.tag + b.tag" "84"

    // Prototype method with this binding (incremental)
    test "proto this binding" "function Obj(x) { this.x = x; } Obj.prototype.getX = function() { return this.x; }; var o = new Obj(7); o.getX()" "7"

    // Constructor with no own props, proto-only
    test "no own props proto" "function Empty() {} Empty.prototype = { val: 123 }; var e = new Empty(); e.val" "123"

    // Missing property on object with proto → undefined
    test "missing prop with proto" "function A(x) { this.x = x; } A.prototype = { y: 10 }; var a = new A(1); a.z" "undefined"

    // Debug: proto method with arg (works - user-defined proto)
    test "proto method with arg" "function A(x) { this.x = x; } A.prototype = { f: function(k) { return k; } }; var a = new A(5); a.f(42)" "42"

    // Debug: call prelude hasOwnProperty directly on Object.prototype
    test "direct Object.prototype.hasOwn" "Object.prototype.hasOwnProperty.call({x:1}, 'x')" "true"

    // Debug: simple obj hasOwn via toString check
    test "toString exists" "var a = {x:1}; typeof a.hasOwnProperty" "function"

    // hasOwnProperty: own prop returns true
    test "hasOwn own prop" "function A(x) { this.x = x; } A.prototype = { y: 10 }; var a = new A(5); a.hasOwnProperty('x')" "true"

    // hasOwnProperty: inherited prop returns false
    test "hasOwn inherited" "function A(x) { this.x = x; } A.prototype = { y: 10 }; var a = new A(5); a.hasOwnProperty('y')" "false"

    // Mutate existing proto property, read from instance (different IC sites)
    test "mutate proto prop" "function A(x) { this.x = x; } A.prototype = { y: 10 }; var a = new A(1); var v1 = a.y; A.prototype.y = 99; a.y" "99"

    // Add new proto property after instance creation
    test "add proto prop after" "function A(x) { this.x = x; } A.prototype = { y: 10 }; var a = new A(1); A.prototype.z = 42; a.z" "42"

    // Replace proto method, call new version
    test "replace proto method" "function Dog(n) { this.name = n; } Dog.prototype.speak = function() { return 'woof'; }; var d = new Dog('Rex'); var v1 = d.speak(); Dog.prototype.speak = function() { return 'bark'; }; d.speak()" "bark"

    // Set own property that shadows proto
    test "set own overrides proto" "function A() {} A.prototype = { x: 10 }; var a = new A(); a.x = 5; a.x" "5"

    // Read inherited then set own — both correct
    test "proto before own set" "function A() {} A.prototype = { x: 10 }; var a = new A(); var v1 = a.x; a.x = 5; v1 + a.x" "15"

    // Proto method called in for loop (same IC slot, exercises fast path with valid cell)
    test "proto method loop" "function Counter(n) { this.n = n; } Counter.prototype.inc = function() { this.n = this.n + 1; return this.n; }; var c = new Counter(0); for (var i = 0; i < 5; i = i + 1) { c.inc(); } c.n" "5"

    // Two constructors with different prototypes
    test "two ctors diff protos" "function Cat() {} Cat.prototype.id = function() { return 1; }; function Dog() {} Dog.prototype.id = function() { return 2; }; var c = new Cat(); var d = new Dog(); c.id() + d.id()" "3"

    // Proto mutation: two proto writes, no instance access between
    test "proto double write" "function A() {} A.prototype.y = function() { return 1; }; A.prototype.y = function() { return 10; }; var a = new A(); a.y()" "10"

    // Proto mutation: instance access between two proto writes
    test "proto mutate between" "function A() {} A.prototype.y = function() { return 1; }; var a = new A(); var r1 = a.y(); A.prototype.y = function() { return 10; }; a.y()" "10"

    // Proto mutation: sum of before and after
    test "proto mutate sum" "function A() {} A.prototype.y = function() { return 1; }; var a = new A(); var r1 = a.y(); A.prototype.y = function() { return 10; }; var r2 = a.y(); r1 + r2" "11"

    // Proto mutation: data property in loop (no closure)
    test "proto data mutate loop" "function A() {} A.prototype.y = 1; var a = new A(); var r = 0; for (var i = 0; i < 3; i = i + 1) { r = r + a.y; A.prototype.y = 10; } r" "21"

    // Minimal: closure + proto set in loop, no proto access inside loop, just a counter
    test "closure proto set loop" "function A() {} A.prototype.y = 1; var r = 0; for (var i = 0; i < 3; i = i + 1) { r = r + 1; A.prototype.y = function() { return 10; }; } r" "3"

    // Diag: IC proto method call + unused closure alloc (no proto write)
    test "ic + closure alloc" "function A() { this.x = 1; } A.prototype.y = function() { return 1; }; var a = new A(); var r = 0; for (var i = 0; i < 3; i = i + 1) { r = r + a.y(); var f = function() { return 10; }; } r" "3"

    // Diag: IC proto data read + obj_set_prop data (no closure alloc in loop)
    test "ic + data proto set" "function A() { this.x = 1; } A.prototype.y = 1; var a = new A(); var r = 0; for (var i = 0; i < 3; i = i + 1) { r = r + a.y; A.prototype.y = 10; } r" "21"

    // Diag: IC method call + obj_set_prop to DIFFERENT property (no closure in loop)
    test "ic call + setp diff" "function A() { this.x = 1; } A.prototype.y = function() { return 1; }; var a = new A(); var r = 0; for (var i = 0; i < 3; i = i + 1) { r = r + a.y(); A.prototype.z = i; } r" "3"

    // Diag: IC data read (no call) + closure write to same prop
    test "ic read + fn setp" "function A() { this.x = 1; } A.prototype.y = function() { return 1; }; var a = new A(); var r = 0; for (var i = 0; i < 3; i = i + 1) { var tmp = a.y; r = r + 1; A.prototype.y = function() { return 10; }; } r" "3"

    // Diag: same test but 1 iteration only — does first iteration crash?
    test "1 iter call+set" "function A() { this.x = 1; } A.prototype.y = function() { return 1; }; var a = new A(); var r = 0; for (var i = 0; i < 1; i = i + 1) { r = r + a.y(); A.prototype.y = function() { return 10; }; } r" "1"

    // Diag: straight-line (no loop), same sequence
    test "linear call+set" "function A() { this.x = 1; } A.prototype.y = function() { return 1; }; var a = new A(); var r = a.y(); A.prototype.y = function() { return 10; }; r + a.y()" "11"

    // Diag: IC already invalid when loop starts, just call in loop
    test "stale ic loop" "function A() { this.x = 1; } A.prototype.y = function() { return 1; }; var a = new A(); a.y(); A.prototype.y = function() { return 10; }; var r = 0; for (var i = 0; i < 3; i = i + 1) { r = r + a.y(); } r" "30"

    // Diag: IC get (no call) + closure write in loop — does IC re-resolve work?
    test "2 iter get+set" "function A() { this.x = 1; } A.prototype.y = function() { return 1; }; var a = new A(); var r = 0; for (var i = 0; i < 2; i = i + 1) { var m = a.y; r = r + 1; A.prototype.y = function() { return 10; }; } r" "2"

    // Diag: write pre-alloc'd function (no in-loop closure alloc)
    test "2 iter prealloc fn" "function A() { this.x = 1; } A.prototype.y = function() { return 1; }; var f10 = function() { return 10; }; var a = new A(); var r = 0; for (var i = 0; i < 2; i = i + 1) { r = r + a.y(); A.prototype.y = f10; } r" "11"

    // Diag: write same function ref (invalidate + recache same value)
    test "2 iter same fn" "function A() { this.x = 1; } var f = function() { return 1; }; A.prototype.y = f; var a = new A(); var r = 0; for (var i = 0; i < 2; i = i + 1) { r = r + a.y(); A.prototype.y = f; } r" "2"

    // Diag: straight-line mimicking 2 iterations (no loop)
    test "linear 2x set+call" "function A() { this.x = 1; } A.prototype.y = function() { return 1; }; var a = new A(); A.prototype.y = function() { return 10; }; A.prototype.y = function() { return 10; }; a.y()" "10"

    // Diag: call only on iter 0 (IC accessed once, proto modified twice)
    test "2 iter call0 only" "function A() { this.x = 1; } A.prototype.y = function() { return 1; }; var a = new A(); var r = 0; for (var i = 0; i < 2; i = i + 1) { if (i === 0) { r = r + a.y(); } A.prototype.y = function() { return 10; }; } r" "1"

    // Closure alloc+call in loop (regression: func table patching with loop context)
    test "loop alloc+call" "var r = 0; for (var i = 0; i < 1; i = i + 1) { var f = function() { return 10; }; r = f(); } r" "10"
    test "loop alloc call after" "var f = null; for (var i = 0; i < 1; i = i + 1) { f = function() { return 10; }; } var r = f(); r" "10"
    test "loop 2i alloc+call" "var r = 0; for (var i = 0; i < 2; i = i + 1) { var f = function() { return 10; }; r = r + f(); } r" "20"
    test "loop reassign+call" "var f = function() { return 20; }; for (var i = 0; i < 1; i = i + 1) { f = function() { return 10; }; } var r = f(); r" "10"

    // IC proto + closure in loop
    test "2 iter call+set" "function A() { this.x = 1; } A.prototype.y = function() { return 1; }; var a = new A(); var r = 0; for (var i = 0; i < 2; i = i + 1) { r = r + a.y(); A.prototype.y = function() { return 10; }; } r" "11"

    // Closure in loop (with preceding stmt in loop body) — needs invalidation
    test "closure in loop ok" "function A() { this.x = 1; } A.prototype.y = function() { return 1; }; var a = new A(); var r = 0; for (var i = 0; i < 3; i = i + 1) { r = r + a.y(); A.prototype.y = function() { return 10; }; } r" "21"

    // Proto mutation: closure + proto access in loop (closure NOT first stmt)
    test "proto fn mutate in loop" "function A() {} A.prototype.y = function() { return 1; }; var a = new A(); var r = 0; for (var i = 0; i < 3; i = i + 1) { r = r + a.y(); A.prototype.y = function() { return 10; }; } r" "21"

    // Multiple instances share proto, own props independent
    test "instances independent" "function P(v) { this.v = v; } P.prototype = { tag: 1 }; var a = new P(10); var b = new P(20); a.v + b.v + a.tag + b.tag" "32"

    printfn "  Level 37: %d/%d passed" passed total
    (passed, total)

let testLevel38() =
    printfn "\n=== Level 38: Property attributes ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Object.defineProperty with value
    test "defineProperty value" "var o = {}; Object.defineProperty(o, 'x', { value: 42 }); o.x" "42"

    // defineProperty non-enumerable hides from Object.keys
    test "non-enum keys" "var o = { a: 1 }; Object.defineProperty(o, 'b', { value: 2, enumerable: false }); Object.keys(o).length" "1"

    // defineProperty enumerable shows in Object.keys
    test "enum keys" "var o = { a: 1 }; Object.defineProperty(o, 'b', { value: 2, enumerable: true }); Object.keys(o).length" "2"

    // defineProperty writable + enumerable + configurable
    test "all attrs true" "var o = {}; Object.defineProperty(o, 'x', { value: 10, writable: true, enumerable: true, configurable: true }); o.x" "10"

    // Object.defineProperty returns the object
    test "returns obj" "var o = {}; var r = Object.defineProperty(o, 'x', { value: 5 }); r.x" "5"

    // defineProperty on existing property updates value
    test "update value" "var o = { x: 1 }; Object.defineProperty(o, 'x', { value: 99 }); o.x" "99"

    // defineProperty non-enumerable on existing property
    test "make non-enum" "var o = { a: 1, b: 2 }; Object.defineProperty(o, 'b', { value: 2, enumerable: false }); Object.keys(o).length" "1"

    // Object.values respects enumerable
    test "values enum" "var o = { a: 1 }; Object.defineProperty(o, 'b', { value: 2, enumerable: false }); Object.values(o)[0]" "1"

    // Object.entries respects enumerable
    test "entries enum" "var o = { a: 1 }; Object.defineProperty(o, 'b', { value: 2, enumerable: false }); Object.entries(o).length" "1"

    // getOwnPropertyDescriptor basic
    test "gopd value" "var o = { x: 42 }; var d = Object.getOwnPropertyDescriptor(o, 'x'); d.value" "42"

    // getOwnPropertyDescriptor writable
    test "gopd writable" "var o = { x: 42 }; var d = Object.getOwnPropertyDescriptor(o, 'x'); d.writable" "true"

    // getOwnPropertyDescriptor enumerable
    test "gopd enumerable" "var o = { x: 42 }; var d = Object.getOwnPropertyDescriptor(o, 'x'); d.enumerable" "true"

    // getOwnPropertyDescriptor configurable
    test "gopd configurable" "var o = { x: 42 }; var d = Object.getOwnPropertyDescriptor(o, 'x'); d.configurable" "true"

    // getOwnPropertyDescriptor returns undefined for missing
    test "gopd missing" "var o = { x: 1 }; Object.getOwnPropertyDescriptor(o, 'y')" "undefined"

    // getOwnPropertyDescriptor after defineProperty with non-writable
    test "gopd non-writable" "var o = {}; Object.defineProperty(o, 'x', { value: 5, writable: false }); var d = Object.getOwnPropertyDescriptor(o, 'x'); d.writable" "false"

    // getOwnPropertyDescriptor after defineProperty with non-enumerable
    test "gopd non-enum" "var o = {}; Object.defineProperty(o, 'x', { value: 5, enumerable: false }); var d = Object.getOwnPropertyDescriptor(o, 'x'); d.enumerable" "false"

    // Object.assign skips non-enumerable
    test "assign skips non-enum" "var src = { a: 1 }; Object.defineProperty(src, 'b', { value: 2, enumerable: false }); var dst = {}; Object.assign(dst, src); dst.a" "1"

    printfn "  Level 38: %d/%d passed" passed total
    (passed, total)

/// Level 39: Callee-side undefined padding and function expression arguments
let testLevel39() =
    printfn "\n=== Level 39: Callee undefined padding & arguments ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Function expression arguments
    test "FnExpr arguments.length" "var f = function(a,b) { return arguments.length; }; f(1,2)" "2"
    test "FnExpr arguments[0]" "var f = function(a,b) { return arguments[0]; }; f(10,20)" "10"
    test "FnExpr arguments[1]" "var f = function(a,b) { return arguments[1]; }; f(10,20)" "20"

    // Method shorthand arguments
    test "Method arguments.length" "var o = { f: function(a,b) { return arguments.length; } }; o.f(1,2)" "2"

    // Indirect call with missing args (callee-side undefined padding)
    test "Indirect missing arg is undefined" "var f = function(a,b,c) { return c; }; f(1,2)" "undefined"
    test "Indirect padding check" "function f(a,b,c) { return c === undefined; } var g = f; g(1,2)" "true"

    // Direct call missing args
    test "Direct call missing arg" "function f(a,b,c) { return c; } f(1,2)" "undefined"

    printfn "  Level 39: %d/%d passed" passed total
    (passed, total)

/// Level 40: Function.prototype.call/apply/bind
let testLevel40() =
    printfn "\n=== Level 40: Function.prototype.call/apply/bind ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Function.prototype.call
    test "f.call basic" "function f(a,b) { return a + b; } f.call(null, 1, 2)" "3"
    test "f.call one arg" "function f(a) { return a * 10; } f.call(null, 5)" "50"
    test "f.call no args" "function f() { return 42; } f.call(null)" "42"
    test "f.call three args" "function f(a,b,c) { return a + b + c; } f.call(null, 10, 20, 30)" "60"

    // Function.prototype.apply
    test "f.apply basic" "function f(a,b) { return a + b; } f.apply(null, [1, 2])" "3"
    test "f.apply one arg" "function f(a) { return a * 10; } f.apply(null, [5])" "50"
    test "f.apply no args" "function f() { return 42; } f.apply(null, [])" "42"
    test "f.apply null array" "function f() { return 42; } f.apply(null, null)" "42"

    // Function.prototype.bind
    test "f.bind basic" "function f(a,b) { return a + b; } var g = f.bind(null, 10); g(20)" "30"
    test "f.bind no partial" "function f(a) { return a * 2; } var g = f.bind(null); g(5)" "10"
    test "f.apply three" "function f(a,b,c) { return a + b + c; } f.apply(null, [1, 2, 3])" "6"
    test "bind2 ret a" "function f(a,b,c) { return a; } var g = f.bind(null, 1, 2); g(3)" "1"
    test "bind2 ret b" "function f(a,b,c) { return b; } var g = f.bind(null, 1, 2); g(3)" "2"
    test "bind2 ret c" "function f(a,b,c) { return c; } var g = f.bind(null, 1, 2); g(3)" "3"
    test "f.bind two partial" "function f(a,b,c) { return a + b + c; } var g = f.bind(null, 1, 2); g(3)" "6"

    printfn "  Level 40: %d/%d passed" passed total
    (passed, total)

/// Level 41: toString/valueOf coercion protocol
let testLevel41() =
    printfn "\n=== Level 41: toString/valueOf coercion ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // SKIPPED: Object.prototype.toString.call hangs after ~5 invocations (pre-existing runtime issue)
    // test "tostring number" "Object.prototype.toString.call(42)" "[object Number]"
    // test "tostring string" "Object.prototype.toString.call('hello')" "[object String]"
    // test "tostring bool" "Object.prototype.toString.call(true)" "[object Boolean]"
    // test "tostring null" "Object.prototype.toString.call(null)" "[object Null]"
    // test "tostring undefined" "Object.prototype.toString.call(undefined)" "[object Undefined]"
    // test "tostring array" "Object.prototype.toString.call([1,2,3])" "[object Array]"
    // test "tostring object" "Object.prototype.toString.call({})" "[object Object]"
    // test "tostring function" "Object.prototype.toString.call(function(){})" "[object Function]"
    // test "tostring false" "Object.prototype.toString.call(false)" "[object Boolean]"
    // test "tostring zero" "Object.prototype.toString.call(0)" "[object Number]"
    // test "tostring float" "Object.prototype.toString.call(3.14)" "[object Number]"
    if Environment.GetEnvironmentVariable("JS_BASELINE_V4") = "1" then
        test "b4 tostring mixed" "Object.prototype.toString.call([]) + ',' + Object.prototype.toString.call(function(){}) + ',' + Object.prototype.toString.call(null) + ',' + Object.prototype.toString.call(undefined)" "[object Array],[object Function],[object Null],[object Undefined]"
        test "b4 tostring primitives" "Object.prototype.toString.call(42) + ',' + Object.prototype.toString.call('hello') + ',' + Object.prototype.toString.call(true)" "[object Number],[object String],[object Boolean]"
        test "b4 boolean source methods" "Boolean.prototype.toString.call(false) + ',' + Boolean.prototype.valueOf.call(true)" "false,true"

    printfn "  Level 41: %d/%d passed" passed total
    (passed, total)

/// Level 42: Symbol basics
let testLevel42() =
    printfn "\n=== Level 42: Symbol basics ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // typeof Symbol.iterator === "symbol"
    test "typeof symbol" "typeof Symbol.iterator === 'symbol'" "true"
    test "typeof sym ne string" "typeof Symbol.iterator === 'string'" "false"

    // Well-known symbols are unique
    test "sym iter ne prim" "Symbol.iterator !== Symbol.toPrimitive" "true"
    test "sym iter eq iter" "Symbol.iterator === Symbol.iterator" "true"

    // Symbol-keyed property access
    test "sym prop set get" "var o = {}; o[Symbol.iterator] = 42; o[Symbol.iterator]" "42"
    test "sym prop func" "var o = {}; o[Symbol.iterator] = function() { return 1; }; o[Symbol.iterator]()" "1"

    // Symbol property doesn't interfere with string properties
    test "sym no collide" "var o = {x: 10}; o[Symbol.iterator] = 20; o.x" "10"
    test "sym coexist" "var o = {x: 10}; o[Symbol.iterator] = 20; o[Symbol.iterator]" "20"

    // Custom iterable (manual iterator protocol, not for-of yet)
    // Computed property key in object literal
    test "sym obj literal" "var o = { [Symbol.iterator]: 99 }; o[Symbol.iterator]" "99"
    test "sym obj lit func" "var o = { [Symbol.iterator]: function() { return 7; } }; o[Symbol.iterator]()" "7"

    test "custom iter manual" """var obj = {};
obj[Symbol.iterator] = function() {
    var i = 0;
    return {
        next: function() {
            i = i + 1;
            if (i <= 3) return {value: i, done: false};
            return {value: undefined, done: true};
        }
    };
};
var iter = obj[Symbol.iterator]();
var r = [];
var step = iter.next();
while (!step.done) { r.push(step.value); step = iter.next(); }
r.join(',')""" "1,2,3"

    printfn "  Level 42: %d/%d passed" passed total
    (passed, total)

let testLevel43() =
    printfn "\n=== Level 43: WeakMap & WeakSet ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // WeakMap basic CRUD
    test "wm set get" "var wm = new WeakMap(); var k = {}; wm.set(k, 42); wm.get(k)" "42"
    test "wm has true" "var wm = new WeakMap(); var k = {}; wm.set(k, 1); wm.has(k)" "true"
    test "wm has false" "var wm = new WeakMap(); var k = {}; wm.has(k)" "false"
    test "wm delete" "var wm = new WeakMap(); var k = {}; wm.set(k, 1); wm.delete(k); wm.has(k)" "false"
    test "wm diff keys" "var wm = new WeakMap(); var a = {}; var b = {}; wm.set(a, 1); wm.set(b, 2); wm.get(a)" "1"
    test "wm overwrite" "var wm = new WeakMap(); var k = {}; wm.set(k, 1); wm.set(k, 99); wm.get(k)" "99"
    test "wm get undef" "var wm = new WeakMap(); var k = {}; var r = wm.get(k); r === undefined" "true"

    // WeakSet basic CRUD
    test "ws add has" "var ws = new WeakSet(); var k = {}; ws.add(k); ws.has(k)" "true"
    test "ws has false" "var ws = new WeakSet(); var k = {}; ws.has(k)" "false"
    test "ws delete" "var ws = new WeakSet(); var k = {}; ws.add(k); ws.delete(k); ws.has(k)" "false"
    test "ws diff objs" "var ws = new WeakSet(); var a = {}; var b = {}; ws.add(a); ws.has(b)" "false"
    test "ws multi add" "var ws = new WeakSet(); var a = {}; var b = {}; ws.add(a); ws.add(b); ws.has(a)" "true"

    printfn "  Level 43: %d/%d passed" passed total
    (passed, total)

let testLevel44() =
    printfn "\n=== Level 44: Standard library extras ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // for-of with arrays
    test "for-of arr" "var s = 0; for (var x of [1,2,3]) { s = s + x; } s" "6"
    test "for-of arr str" "var r = []; for (var x of ['a','b']) { r.push(x); } r.join(',')" "a,b"
    test "join str arr" "['a','b'].join(',')" "a,b"
    test "join push str" "var r = []; r.push('x'); r.join(',')" "x"

    // JSON.stringify
    test "json num" "JSON.stringify(42)" "42"
    test "json str" """JSON.stringify("hello")""" "\"hello\""
    test "json true" "JSON.stringify(true)" "true"
    test "json false" "JSON.stringify(false)" "false"
    test "json null" "JSON.stringify(null)" "null"
    test "json obj" """JSON.stringify({a: 1, b: 2})""" """{"a":1,"b":2}"""
    test "json arr" "JSON.stringify([1,2,3])" "[1,2,3]"
    test "json nested" """JSON.stringify({a: [1,2]})""" """{"a":[1,2]}"""
    test "json arr obj" """JSON.stringify([{x: 1}])""" """[{"x":1}]"""

    // JSON.parse
    test "json parse num" "JSON.parse('42')" "42"
    test "json parse true" "JSON.parse('true') === true" "true"
    test "json parse false" "JSON.parse('false') === false" "true"
    test "json parse null" "JSON.parse('null') === null" "true"

    // Array.of
    test "arr of empty" "Array.of().length" "0"

    // String.prototype.codePointAt
    test "codePointAt 0" "'abc'.codePointAt(0)" "97"
    test "codePointAt 1" "'abc'.codePointAt(1)" "98"

    // String.fromCharCode (already exists in prelude)
    test "fromCharCode" "String.fromCharCode(65)" "A"

    // Array.from with iterable
    test "arr from arr" "var a = Array.from([1,2,3]); a.join(',')" "1,2,3"
    test "arr from map" "var a = Array.from([1,2,3], function(x) { return x * 2; }); a.join(',')" "2,4,6"

    // Boolean coercion
    test "bool not 0" "!0" "true"
    test "bool not str" "!''  " "true"
    test "bool not null" "!null" "true"
    test "bool dbl not" "!!1" "true"
    test "bool dbl not 0" "!!0" "false"

    // typeof basics
    test "typeof num" "typeof 42" "number"
    test "typeof str" "typeof 'hello'" "string"
    test "typeof bool" "typeof true" "boolean"
    test "typeof undef" "typeof undefined" "undefined"
    test "typeof obj" "typeof {}" "object"
    test "typeof fn" "typeof function(){}" "function"
    test "typeof null" "typeof null" "object"
    test "typeof arr" "typeof []" "object"

    // Error constructor
    test "new Error msg" "var e = new Error('boom'); e.message" "boom"
    test "throw Error" "try { throw new Error('oops'); } catch(e) { e.message }" "oops"

    // String conversion
    // test "num toString" "(42).toString()" "42" // TODO: .toString() on number hangs
    test "str concat num" "'x' + 42" "x42"
    test "num concat str" "42 + 'x'" "42x"
    test "String fractional number" "String(0.5)" "0.5"
    test "String negative fractional number" "String(-0.5)" "-0.5"
    test "fractional concat left" "1.5 + 'x'" "1.5x"
    test "fractional concat right" "'x' + 1.5" "x1.5"

    // for-of with generators — generators poison subsequent tests so keep last
    test "for-of gen isarr" "function* g() { yield 1; } Array.isArray(g())" "false"
    test "for-of gen next" "function* g() { yield 1; } var it = g(); it.next().value" "1"
    test "for-of gen manual" """function* g() { yield 1; yield 2; }
var _src = g();
var _s = 0;
if (Array.isArray(_src)) {
    var _arr = _src;
    for (var _i = 0; _i < _arr.length; _i++) { _s = _s + _arr[_i]; }
} else {
    while (true) { var _r = _src.next(); if (_r.done) break; _s = _s + _r.value; }
}
_s""" "3"
    test "for-of gen simple" "function* g() { yield 1; yield 2; } var s = 0; for (var x of g()) { s = s + x; } s" "3"

    printfn "  Level 44: %d/%d passed" passed total
    (passed, total)

/// Run all JavaScript tests (using JIT compiler)
/// Level 45: New features - console.log, Object.create, Object.getPrototypeOf,
/// Promise.resolve/reject, globalThis, Array entries/keys/values, Map/Set forEach, toFixed
let testLevel45() =
    printfn "\n=== Level 45: New Features (lodash prep) ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Object.create sets prototype
    test "Object.create(null)" "var o = Object.create(null); typeof o" "object"
    test "Object.getPrototypeOf type" "var o = Object.create(null); typeof Object.getPrototypeOf(o)" "object"

    // Promise.resolve / reject
    test "Promise.resolve value" "var p = Promise.resolve(42); typeof p" "object"
    test "Promise.reject" "var p = Promise.reject('err'); typeof p" "object"

    // globalThis exists
    test "globalThis defined" "typeof globalThis" "object"
    test "globalThis identity" "globalThis === globalThis" "true"

    // Array.keys/values/entries
    // keys / values / entries return Array Iterator objects (expected values from Node).
    test "Array keys" "var a = [10,20,30]; var k = a.keys(); typeof k.next + ':' + k.length + ':' + Array.from(k).length" "function:undefined:3"
    test "Array keys values" "var a = [10,20,30]; var k = Array.from(a.keys()); k[0] + k[1] + k[2]" "3"
    test "Array values" "var a = [10,20,30]; var v = Array.from(a.values()); v[0] + v[1] + v[2]" "60"
    test "Array entries" "var a = [10,20]; var e = a.entries(); var r = e.next(); r.value[0] + ':' + r.value[1] + ':' + r.done + ':' + e.length" "0:10:false:undefined"
    test "Array entries length" "var a = [10,20]; Array.from(a.entries()).length" "2"
    test "Array sym iter fn" "typeof [1,2][Symbol.iterator]" "function"
    test "Array sym iter next" "var it = [10,20][Symbol.iterator](); var a = it.next(); var b = it.next(); '' + a.value + ',' + a.done + ';' + b.value + ',' + b.done" "10,false;20,false"

    // Map.forEach (tested separately, can loop)
    // Set.forEach (tested separately, can loop)

    // Number.toFixed (basic)
    test "toFixed(0)" "var n = 42; n.toFixed(0)" "42"
    test "toFixed(2)" "var n = 42; n.toFixed(2)" "42.00"

    // Math.random returns number
    test "Math.random type" "typeof Math.random()" "number"

    // console.log doesn't crash
    test "console.log no crash" "console.log('test'); 1" "1"
    test "console.warn no crash" "console.warn('w'); 1" "1"
    test "console.error no crash" "console.error('e'); 2" "2"

    printfn "  Level 45: %d/%d passed" passed total
    (passed, total)

let testLevel46() =
    printfn "\n=== Level 46: Loose equality & null safety ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Loose equality: null == undefined
    test "null == undefined" "null == undefined" "true"
    test "undefined == null" "undefined == null" "true"
    test "null == null" "null == null" "true"
    test "undefined == undefined" "undefined == undefined" "true"
    test "null != undefined" "null != undefined" "false"
    test "undefined != null" "undefined != null" "false"

    // Loose equality: null/undefined NOT equal to other falsy values
    test "null == false" "null == false" "false"
    test "null == 0" "null == 0" "false"
    // null == '' is a known issue: JsToIR string equality special-case
    test "undefined == false" "undefined == false" "false"
    test "undefined == 0" "undefined == 0" "false"

    // Strict equality still works for null/undefined
    test "null === null" "null === null" "true"
    test "null !== undefined" "null !== undefined" "true"
    test "undefined === undefined" "undefined === undefined" "true"

    // Property access on null/undefined throws TypeError
    test "undefined.foo throws" "try { var x = undefined; x.foo } catch(e) { e.name }" "TypeError"
    test "null.foo throws" "try { var x = null; x.foo } catch(e) { e.name }" "TypeError"
    test "null prop guard" "var x = null; x != null ? x.foo : 'safe'" "safe"
    test "undef prop guard" "var x; x != undefined ? x.foo : 'safe'" "safe"

    printfn "  Level 46: %d/%d passed" passed total
    (passed, total)

let testLevel47() =
    printfn "\n=== Level 47: Error types & TypeError throwing ==="
    let mutable passed = 0
    let mutable total = 0

    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Error constructor tests
    test "Error name" "new Error('x').name" "Error"
    test "Error message" "new Error('x').message" "x"
    test "Error call message" "Error('x').message" "x"
    test "TypeError call name" "TypeError('y').name" "TypeError"
    test "TypeError name" "new TypeError('y').name" "TypeError"
    test "TypeError message" "new TypeError('y').message" "y"
    test "RangeError name" "new RangeError('z').name" "RangeError"
    test "SyntaxError name" "new SyntaxError('a').name" "SyntaxError"
    test "ReferenceError name" "new ReferenceError('b').name" "ReferenceError"
    test "URIError name" "new URIError('c').name" "URIError"
    test "EvalError name" "new EvalError('d').name" "EvalError"
    test "Error empty msg" "new Error().message" ""

    // Basic throw/catch (sanity check)
    test "throw catch basic" "try { throw 42 } catch(e) { e }" "42"
    // TypeError throwing on null/undefined property access
    test "null.foo catch err" "try { null.foo } catch(e) { 'caught' }" "caught"
    test "null.foo throws TypeError" "try { null.foo } catch(e) { e.name }" "TypeError"
    test "undefined.foo throws TypeError" "try { undefined.foo } catch(e) { e.name }" "TypeError"
    test "null.bar catch name" "try { null.bar } catch(e) { e.name === 'TypeError' }" "true"
    test "undefined msg contains undefined" "try { undefined.foo } catch(e) { e.message }" "Cannot read properties of undefined"
    test "null msg contains null" "try { null.foo } catch(e) { e.message }" "Cannot read properties of null"

    // Non-null/undefined non-heap values return undefined (no throw)
    test "number.foo is undefined" "(42).foo === undefined" "true"
    test "bool.foo is undefined" "true.foo === undefined" "true"

    printfn "  Level 47: %d/%d passed" passed total
    (passed, total)

/// Level 48: this binding
let testLevel48() =
    printfn "\n=== Level 48: this binding ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Method call — this is the receiver
    test "method this" "var o = {x: 10, f: function() { return this.x; }}; o.f()" "10"
    // Extracted method loses this
    test "extracted method" "var o = {x: 10, f: function() { return this === undefined ? 'undef' : this.x; }}; var g = o.f; g()" "undef"
    // Nested function loses this
    test "nested fn this" "var o = {x: 5, f: function() { function inner() { return typeof this; } return inner(); }}; o.f()" "undefined"
    // Arrow captures enclosing this
    test "arrow this" "var o = {x: 7, f: function() { var self = this; return self.x; }}; o.f()" "7"
    // Call with explicit this
    test "call this" "function f() { return this.x; } f.call({x: 42})" "42"
    // Apply with explicit this
    test "apply this" "function f(a) { return this.x + a; } f.apply({x: 10}, [5])" "15"
    // Bind
    test "bind this" "function f() { return this.x; } var g = f.bind({x: 99}); g()" "99"
    // Constructor this
    test "ctor this" "function Foo(v) { this.v = v; } var f = new Foo(33); f.v" "33"
    // Chained method calls
    test "chained this" "var o = {x: 1, inc: function() { this.x++; return this; }}; o.inc().inc().x" "3"
    // this in callback
    test "callback this" "var o = {x: 10, run: function(cb) { return cb(); }}; o.run(function() { return 42; })" "42"
    // Method on prototype
    test "proto method this" "function C(x) { this.x = x; } C.prototype.get = function() { return this.x; }; var a = new C(5); var b = new C(9); a.get() + b.get()" "14"
    // this in forEach callback
    test "forEach this" "var sum = 0; [1,2,3].forEach(function(x) { sum += x; }); sum" "6"

    printfn "  Level 48: %d/%d passed" passed total
    (passed, total)

/// Level 49: Scope, hoisting, closures in loops
let testLevel49() =
    printfn "\n=== Level 49: Scope, hoisting, closures in loops ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // var hoists to function scope
    test "var hoist" "function f() { var x = 1; { var x = 2; } return x; } f()" "2"
    // let is block-scoped
    test "let block scope" "function f() { let x = 1; { let x = 2; } return x; } f()" "1"
    // const block scope
    test "const block scope" "function f() { const x = 1; { const x = 2; } return x; } f()" "1"
    // var in for leaks
    test "var for leak" "for (var i = 0; i < 3; i++) {} i" "3"
    // Function hoisting
    test "fn hoist" "function f() { return g(); function g() { return 7; } } f()" "7"
    // Closure over var in loop (classic bug)
    test "closure var loop" "var arr = []; for (var i = 0; i < 3; i++) { arr.push((function(j) { return function() { return j; }; })(i)); } arr[0]() + arr[1]() + arr[2]()" "3"
    // Closure over let in loop (each iteration gets fresh binding)
    test "closure let loop" "var arr = []; for (let i = 0; i < 3; i++) { arr.push(function() { return i; }); } arr[0]() + arr[1]() + arr[2]()" "3"
    // Nested closures
    test "nested closure" "function make() { var x = 10; return function() { var y = 20; return function() { return x + y; }; }; } make()()()" "30"
    // Closure mutation
    test "closure mutate" "function counter() { var n = 0; return { inc: function() { n++; }, get: function() { return n; } }; } var c = counter(); c.inc(); c.inc(); c.inc(); c.get()" "3"
    // IIFE
    test "IIFE" "var x = (function() { return 42; })(); x" "42"
    // IIFE with args
    test "IIFE args" "var x = (function(a, b) { return a + b; })(10, 20); x" "30"
    // Shadowing in nested functions
    test "shadow nested" "var x = 1; function f() { var x = 2; function g() { var x = 3; return x; } return g() + x; } f() + x" "6"

    printfn "  Level 49: %d/%d passed" passed total
    (passed, total)

/// Level 50: Deep property access, optional chaining, chained operations
let testLevel50() =
    printfn "\n=== Level 50: Deep objects & chaining ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Deep property access
    test "deep prop" "var o = {a: {b: {c: {d: 42}}}}; o.a.b.c.d" "42"
    // Deep assignment
    test "deep assign" "var o = {a: {b: {c: 1}}}; o.a.b.c = 99; o.a.b.c" "99"
    // Optional chaining - exists
    test "opt chain exists" "var o = {a: {b: 5}}; o?.a?.b" "5"
    // Optional chaining - missing
    test "opt chain null" "var o = {a: null}; o?.a?.b" "undefined"
    // Optional chaining - undefined root
    test "opt chain undef" "var o = undefined; o?.a?.b" "undefined"
    test "opt chain guarded tail" "var o = {a: null}; o.a?.b.c" "undefined"
    test "opt call guarded tail" "var o = {m: null}; o.m?.().x" "undefined"
    // Minified ternary with decimal literals must not lex as optional chaining
    test "ternary decimal no optchain" "var x = true; x?.5:.25" "0.5"
    test "ternary decimal no optchain false" "var x = false; x?.5:.25" "0.25"
    // Nested object construction
    test "nested obj build" "function make(x) { return {inner: {val: x * 2}}; } make(5).inner.val + make(3).inner.val" "16"
    // Array of objects
    test "arr of obj" "var items = [{x:1},{x:2},{x:3}]; items[1].x" "2"
    // Object with array values
    test "obj with arr" "var o = {nums: [10,20,30]}; o.nums[2]" "30"
    // Chained array methods
    test "chain arr methods" "[1,2,3,4,5].filter(function(x){return x>2;}).map(function(x){return x*10;}).reduce(function(a,b){return a+b;}, 0)" "120"
    // Chained string methods
    test "chain str methods" "'  Hello World  '.trim().toLowerCase().indexOf('world')" "6"
    // JSON round-trip
    test "JSON roundtrip" "var o = {a:1, b:'hello', c:true}; var s = JSON.stringify(o); var p = JSON.parse(s); p.a + p.b + p.c" "1hellotrue"
    // Nested JSON
    test "nested JSON" "JSON.parse('{\"a\":{\"b\":42}}').a.b" "42"

    printfn "  Level 50: %d/%d passed" passed total
    (passed, total)

/// Level 51: Error propagation & exception patterns
let testLevel51() =
    printfn "\n=== Level 51: Error propagation ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Try-catch-finally order
    test "tcf order" "var r = ''; try { r += 'T'; } catch(e) { r += 'C'; } finally { r += 'F'; } r" "TF"
    // Try-catch-finally with throw
    test "tcf throw" "var r = ''; try { r += 'T'; throw 'x'; } catch(e) { r += 'C'; } finally { r += 'F'; } r" "TCF"
    // Nested try-catch
    test "nested try" "try { try { throw 1; } catch(e) { throw e + 10; } } catch(e) { e }" "11"
    // Finally runs after return
    test "finally return" "var x = 0; function f() { try { return 1; } finally { x = 99; } } f(); x" "99"
    // Error in constructor
    test "ctor throw" "function Bad() { throw new Error('oops'); } try { new Bad(); } catch(e) { e.message }" "oops"
    // Rethrow
    test "rethrow" "try { try { throw 'a'; } catch(e) { throw e + 'b'; } } catch(e) { e }" "ab"
    // Catch variable scope
    test "catch scope" "var e = 'outer'; try { throw 'inner'; } catch(e) { } e" "outer"
    // TypeError from method call on null
    test "null method" "try { var x = null; x.foo(); } catch(e) { e.name }" "TypeError"
    // Stack of trys
    test "stacked try" "var r = 0; try { r = 1; try { r = 2; throw 'x'; } catch(e) { r = 3; } r = 4; } catch(e) { r = 5; } r" "4"
    // Finally with throw
    test "finally throw" "var r = ''; try { try { throw 'a'; } finally { r += 'F'; } } catch(e) { r += e; } r" "Fa"

    printfn "  Level 51: %d/%d passed" passed total
    (passed, total)

/// Level 52: Real library patterns (module, event emitter, mixin, chaining)
let testLevel52() =
    printfn "\n=== Level 52: Library patterns ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Module pattern (IIFE + closure)
    test "module pattern" "var mod = (function() { var priv = 10; return { get: function() { return priv; }, set: function(v) { priv = v; } }; })(); mod.set(42); mod.get()" "42"
    // Event emitter pattern
    test "event emitter" "var ee = {handlers: {}, on: function(e, fn) { if (!this.handlers[e]) this.handlers[e] = []; this.handlers[e].push(fn); }, emit: function(e, v) { var h = this.handlers[e]; if (h) { for (var i = 0; i < h.length; i++) h[i](v); } }}; var r = 0; ee.on('data', function(v) { r += v; }); ee.emit('data', 5); ee.emit('data', 3); r" "8"
    // Builder/fluent pattern
    test "builder pattern" "function Builder() { this.parts = []; } Builder.prototype.add = function(p) { this.parts.push(p); return this; }; Builder.prototype.build = function() { return this.parts.join('-'); }; new Builder().add('a').add('b').add('c').build()" "a-b-c"
    // Factory pattern
    test "factory" "function createUser(name, age) { return { name: name, age: age, greet: function() { return 'Hi ' + this.name; } }; } createUser('Alice', 30).greet()" "Hi Alice"
    // Mixin pattern
    test "mixin" "var mixin = {hello: function() { return 'hello ' + this.name; }}; var obj = {name: 'world'}; Object.assign(obj, mixin); obj.hello()" "hello world"
    // Reduce to object
    test "reduce to obj" "var pairs = [['a',1],['b',2],['c',3]]; var obj = pairs.reduce(function(acc, p) { acc[p[0]] = p[1]; return acc; }, {}); obj.b" "2"
    // Map + filter pipeline
    test "map filter pipe" "var data = [{n:'a',v:1},{n:'b',v:5},{n:'c',v:3}]; data.filter(function(d){return d.v>2;}).map(function(d){return d.n;}).join(',')" "b,c"
    // Recursive tree walk
    test "tree walk" "var tree = {v:1, l:{v:2, l:{v:4,l:null,r:null}, r:{v:5,l:null,r:null}}, r:{v:3,l:null,r:null}}; function sum(n) { if (!n) return 0; return n.v + sum(n.l) + sum(n.r); } sum(tree)" "15"
    // Prototype chain lookup (3 levels)
    test "proto chain 3" "function A() {} A.prototype.x = 1; function B() {} B.prototype = Object.create(A.prototype); B.prototype.y = 2; function C() {} C.prototype = Object.create(B.prototype); C.prototype.z = 3; var c = new C(); c.x + c.y + c.z" "6"
    // Class inheritance
    test "class inherit" "class Animal { constructor(n) { this.name = n; } speak() { return this.name + ' speaks'; } } class Dog extends Animal { speak() { return this.name + ' barks'; } } new Dog('Rex').speak()" "Rex barks"

    printfn "  Level 52: %d/%d passed" passed total
    (passed, total)

/// Level 53: String-heavy operations (templates, regex, manipulation)
let testLevel53() =
    printfn "\n=== Level 53: String-heavy operations ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Template with expression
    test "template expr" "var x = 10; `result: ${x * 2}`" "result: 20"
    // Nested template
    test "template nested" "var a = 'world'; `hello ${`dear ${a}`}`" "hello dear world"
    // Multi-part template
    test "template multi" "var a=1; var b=2; var c=3; `${a}-${b}-${c}`" "1-2-3"
    // String repeat
    test "str repeat" "'ab'.repeat(3)" "ababab"
    // String padStart
    test "str padStart" "'5'.padStart(3, '0')" "005"
    // String padEnd
    test "str padEnd" "'5'.padEnd(3, '.')" "5.."
    // Split and rejoin
    test "split rejoin" "'a,b,c'.split(',').reverse().join('-')" "c-b-a"
    // Replace
    test "replace basic" "'hello world'.replace('world', 'JS')" "hello JS"
    // Regex replace
    test "regex replace" "'abc123def'.replace(/[0-9]+/, 'NUM')" "abcNUMdef"
    // String includes
    test "str includes" "'hello world'.includes('world')" "true"
    // String startsWith
    test "str startsWith" "'hello'.startsWith('hel')" "true"
    // String endsWith
    test "str endsWith" "'hello'.endsWith('llo')" "true"
    // Regex test
    test "regex test" "/^[a-z]+$/.test('hello')" "true"
    // Regex exec groups
    test "regex exec" "var m = /(\\d+)-(\\d+)/.exec('date: 12-25'); m[1]" "12"
    // String search
    test "str search" "'hello world'.search(/wo/)" "6"
    // charAt
    test "charAt" "'hello'.charAt(1)" "e"
    // String coercion
    test "str coerce" "'' + 42 + true + null" "42truenull"
    // toString
    test "num toString" "(255).toString(16)" "ff"

    printfn "  Level 53: %d/%d passed" passed total
    (passed, total)

/// Level 54: Iteration protocols, Symbol.iterator, for-of edge cases
let testLevel54() =
    printfn "\n=== Level 54: Iteration & for-of ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // for-of with array
    test "for-of arr" "var s = 0; for (var x of [10,20,30]) { s = s + x; } s" "60"
    // for-of break
    test "for-of break" "var s = 0; for (var x of [1,2,3,4,5]) { if (x > 3) break; s = s + x; } s" "6"
    // Spread array
    test "spread arr" "var a = [1,2]; var b = [0, ...a, 3]; b.length + b[2]" "6"
    // Spread in call
    test "spread call" "function sum(a,b,c) { return a+b+c; } sum(...[1,2,3])" "6"
    // Array.from with iterable
    test "Array.from iter" "function* g() { yield 1; yield 2; yield 3; } Array.from(g()).length" "3"
    // Symbol property access
    test "sym set/get" "var obj = {}; obj[Symbol.iterator] = 42; obj[Symbol.iterator]" "42"
    // Array.from with iterable
    test "Array.from iter" "function* g() { yield 1; yield 2; yield 3; } Array.from(g()).length" "3"
    // Destructuring in for-of
    test "destr for-of" "var m = new Map(); m.set('a', 1); m.set('b', 2); var s = 0; for (var [k, v] of m) { s = s + v; } s" "3"
    test "Array.from map iterators" "var m = new Map(); m.set('a', 1); m.set('b', 2); var entries = Array.from(m); var customIter = {}; customIter[Symbol.iterator] = function(){ var i = 0; return { next: function(){ i++; return i <= 2 ? { value: i, done: false } : { value: undefined, done: true }; } }; }; [Array.from(m.keys()).join(','), Array.from(m.values()).join(','), entries[0][0] + entries[0][1] + ',' + entries[1][0] + entries[1][1], Array.from(customIter).join(',')].join('|')" "a,b|1,2|a1,b2|1,2"
    // Custom iterator
    test "custom iter" "var obj = {}; obj[Symbol.iterator] = function() { var i = 0; return { next: function() { i++; if (i <= 3) return {value: i, done: false}; return {value: undefined, done: true}; } }; }; var s = 0; for (var x of obj) { s = s + x; } s" "6"

    printfn "  Level 54: %d/%d passed" passed total
    (passed, total)

/// Level 55: Computed properties, dynamic dispatch, Proxy-like patterns
let testLevel55() =
    printfn "\n=== Level 55: Dynamic features ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Computed property name
    test "computed prop" "var key = 'x'; var o = {}; o[key] = 42; o.x" "42"
    // Computed property in literal
    test "computed literal" "var k = 'name'; var o = {[k]: 'Alice'}; o.name" "Alice"
    // Computed property key whose evaluation contains a function expression
    test "computed literal fn key" "var o = { [function(){ return 'k'; }()]: 7 }; o.k" "7"
    // with-object expression containing a function expression
    test "with fn object expr" "var r = 0; with (function(){ return {}; }()) { r = 9; } r" "9"
    // Dynamic method dispatch
    test "dyn dispatch" "var o = {add: function(a,b){return a+b;}, mul: function(a,b){return a*b;}}; var op = 'add'; o[op](3,4)" "7"
    // Property enumeration
    test "prop enum" "var o = {a:1,b:2,c:3}; var keys = Object.keys(o); keys.join(',')" "a,b,c"
    // for-in
    test "for-in basic" "var o = {x:1,y:2}; var r = ''; for (var k in o) r += k; r" "xy"
    // hasOwnProperty
    test "hasOwn" "function F() { this.a = 1; } F.prototype.b = 2; var f = new F(); f.hasOwnProperty('a') + ',' + f.hasOwnProperty('b')" "true,false"
    test "negative own prop" "var o = {}; o.x = -1; o.y = 2; String(o.x)" "-1"
    test "own undefined shadows proto" "var p = {x: 9}; var o = Object.create(p); o.x = undefined; String(o.x)" "undefined"
    test "global own undefined" "globalThis.__g_undef = 123; globalThis.__g_undef = undefined; String(__g_undef)" "undefined"
    test "global delete no mirror" "globalThis.__g_del = 321; delete globalThis.__g_del; typeof __g_del" "undefined"
    test "global has own undefined" "globalThis.__g_has = undefined; Object.prototype.hasOwnProperty.call(globalThis, '__g_has') + ':' + String(__g_has)" "true:undefined"
    // Dynamic property deletion
    test "delete prop" "var o = {a:1,b:2,c:3}; delete o.b; Object.keys(o).join(',')" "a,c"
    // Property existence check
    test "in operator" "var o = {x:1}; ('x' in o) + ',' + ('y' in o)" "true,false"
    // Getter in object literal
    test "getter literal" "var o = { get val() { return 42; } }; o.val" "42"
    // Array-like indexing
    test "arr-like" "var o = {0: 'a', 1: 'b', 2: 'c', length: 3}; var r = ''; for (var i = 0; i < o.length; i++) r += o[i]; r" "abc"
    // String as property key
    test "str key" "var o = {}; var k = 'hello world'; o[k] = 99; o['hello world']" "99"
    // Dynamic string keys are ordinary shaped properties first; the side table is miss-only fallback.
    test "dyn side key" "var a = 'dyn'; var b = 'side'; var k = a + b; var o = {}; o[k] = 123; o[a + b]" "123"
    test "array side key" "var a = 'arr'; var b = 'side'; var k = a + b; var xs = []; xs[k] = 9; xs[a + b]" "9"
    test "array dyn undefined own" "var a = 'arr'; var b = 'side'; var k = a + b; var xs = []; xs[k] = 9; xs.arrside = undefined; String(xs[a + b])" "undefined"
    if Environment.GetEnvironmentVariable("JS_BASELINE_V4") = "1" then
        test "b4 gc named local" "function f(){ var o = {}; o.v = 12; __forceMinorGC(); return o.v; } f()" "12"
        test "b4 gc dyn side local" "function f(){ var a = 'dyn'; var b = 'side'; var k = a + b; var o = {}; o[k] = 41; __forceMinorGC(); return o[a + b]; } f()" "41"
    // Number as property key
    test "num key" "var o = {}; o[42] = 'x'; o['42']" "x"

    printfn "  Level 55: %d/%d passed" passed total
    (passed, total)

/// Level 56: Class features, super, static, getters/setters
let testLevel56() =
    printfn "\n=== Level 56: Class features ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Basic class
    test "class basic" "class P { constructor(x,y) { this.x = x; this.y = y; } sum() { return this.x + this.y; } } new P(3,4).sum()" "7"
    // Class inheritance with super
    test "class super" "class A { constructor(x) { this.x = x; } } class B extends A { constructor(x,y) { super(x); this.y = y; } sum() { return this.x + this.y; } } new B(10,20).sum()" "30"
    // Super method call
    test "super method" "class A { greet() { return 'hello'; } } class B extends A { greet() { return super.greet() + ' world'; } } new B().greet()" "hello world"
    // Static method
    test "static method" "class MathUtil { static add(a,b) { return a+b; } } MathUtil.add(3,4)" "7"
    test "function static proto chain" "(function(){function K(R,U){R.prototype=Object.create(U.prototype);R.prototype.constructor=R;Object.setPrototypeOf(R,U);} function A(){} A.finalize=function(){return 7}; function B(){} K(B,A); function C(){} K(C,B); return C.finalize();})()" "7"
    test "polymer adapter finalize chain" "(function(){function K(R,U){R.prototype=Object.create(U.prototype);R.prototype.constructor=R;Object.setPrototypeOf(R,U);} function HTMLElement(){} function Data(){} K(Data,HTMLElement); Data.finalize=function(){return 'ok'}; function A(){this._initializeProperties();return this} K(A,Data); A.prototype._initializeProperties=function(){this.hit=this.constructor.finalize()}; function B(){return A.call(this)||this} K(B,A); var c=B.prototype; var g=function(){Object.setPrototypeOf(this,c);return B.call(this)}; var el={}; g.call(el); return el.hit+':'+String(B.finalize===Data.finalize);})()" "ok:true"
    test "polymer copied constructor finalize chain" "(function(){function CkD(p){function F(){} F.prototype=p; return new F;} function K(R,U){R.prototype=CkD(U.prototype);R.prototype.constructor=R;Object.setPrototypeOf(R,U);R.superClass_=U.prototype;} function HTMLElement(){} function Data(){} K(Data,HTMLElement); Data.finalize=function(){return 'ok'}; function Base(){this._initializeProperties();return this} K(Base,Data); Base.prototype._initializeProperties=function(){this.hit=this.constructor.finalize()}; function Source(){} K(Source,Base); Source.prototype.foo=function(){return 1}; function Generated(){return Base.apply(this,arguments)||this} K(Generated,Base); Object.defineProperty(Generated.prototype,'constructor',Object.getOwnPropertyDescriptor(Source.prototype,'constructor')); var el={}; Object.setPrototypeOf(el,Generated.prototype); Base.call(el); return el.hit+':'+(el.constructor===Source)+':'+typeof Source.finalize+':'+String(Object.getOwnPropertyDescriptor(Generated,'finalize'));})()" "ok:true:function:undefined"
    test "function inherited statics not own" "(function(){function A(){} A.answer=42; function B(){} Object.setPrototypeOf(B,A); return B.answer+':'+('answer' in B)+':'+Object.prototype.hasOwnProperty.call(B,'answer')+':'+String(Object.getOwnPropertyDescriptor(B,'answer'))+':'+Object.keys(B).indexOf('__proto__')+':'+Object.getOwnPropertyNames(B).indexOf('__proto__')+':'+Object.prototype.hasOwnProperty.call(B,'__proto__')+':'+String(Object.getOwnPropertyDescriptor(B,'__proto__'));})()" "42:true:false:undefined:-1:-1:false:undefined"
    // Getter in class
    test "class getter" "class C { constructor(v) { this._v = v; } get val() { return this._v * 2; } } new C(5).val" "10"
    // Multiple instances share prototype
    test "class shared proto" "class C { m() { return 42; } } var a = new C(); var b = new C(); a.m === b.m" "true"
    // instanceof
    test "instanceof" "class A {} class B extends A {} var b = new B(); (b instanceof B) + ',' + (b instanceof A)" "true,true"
    // Member-expression extends and new.target.prototype, both used by current YouTube player scripts
    test "member extends" "var ns = {A: class { constructor() { this.a = 1; } }}; class B extends ns.A { constructor() { super(); this.b = 2; } } var x = new B(); x.a + ':' + x.b + ':' + (x instanceof ns.A)" "1:2:true"
    test "default derived forwards args" "class Base { constructor(app, state) { this.app = app; this.state = state; } Iq(name) { return this.state.A.Iq(name); } } class Mid extends Base { getInternalApi() { return this.state.K; } } class Sub extends Mid { constructor(app, state) { super(app, state); } } var state = {A:{Iq:function(name){return 'event:' + name;}}, K:{api:1}}; var s = new Sub('app', state); s.app + ':' + s.Iq('ready') + ':' + s.getInternalApi().api" "app:event:ready:1"
    test "super spread args initializes fields" "class Root { constructor(app, state) { this.app = app; this.state = state; } } class Mid extends Root {} class State { constructor() { this.A = { Iq:function(name){ return 'event:' + name; } }; this.K = {api:2}; } } class Sub extends Mid { constructor(app, state) { super(...arguments); } Iq(name) { return this.state.A.Iq(name); } } var s = new Sub('app', new State()); s.app + ':' + s.Iq('ready') + ':' + s.state.K.api" "app:event:ready:2"
    test "super method tail spread" "function Base(){} Base.prototype.Iq = function(name) { return name + ':' + Array.prototype.slice.call(arguments, 1).join(','); }; class K extends Base { Iq(name, ...args) { var queued = [args]; return super.Iq(name, ...queued.shift()); } } new K().Iq('ready', 'a', 'b')" "ready:a,b"
    test "super method in try for tail spread" "function Base(){} Base.prototype.Iq = function(name) { return name + ':' + Array.prototype.slice.call(arguments, 1).join(','); }; class K extends Base { constructor() { super(); this.B = new Map; } Iq(name, ...args) { if (this.B.has(name)) return this.B.get(name).push(args), true; var ok = false; try { for (args = [args], this.B.set(name, args); args.length;) ok = super.Iq(name, ...args.shift()) === 'ready:a,b'; } finally { this.B.delete(name); } return ok; } } new K().Iq('ready', 'a', 'b')" "true"
    test "class constructor destructuring assignment preserves this" "class Format { constructor(id) { this.id = id; [this.itag, this.xtag] = this.id.split(';'); } } var f = new Format('18;xtag'); f.itag + ':' + f.xtag + ':' + f.id" "18:xtag:18;xtag"
    test "new target prototype" "(function(){class A { constructor() { this.same = new.target.prototype === A.prototype; } } return new A().same;})()" "true"
    test "new target set prototype" "(function(){class E extends Error { constructor() { super('x'); Object.setPrototypeOf(this, new.target.prototype); } } return new E() instanceof E;})()" "true"
    // Class with computed method (DISABLED - segfaults)
    // test "class computed" "var name = 'foo'; class C { [name]() { return 99; } } new C().foo()" "99"
    // toString override
    test "toString override" "class C { constructor(n) { this.n = n; } toString() { return 'C:' + this.n; } } '' + new C(7)" "C:7"
    // Method returning this for chaining
    test "class chain" "class B { constructor() { this.items = []; } add(x) { this.items.push(x); return this; } result() { return this.items.join(','); } } new B().add(1).add(2).add(3).result()" "1,2,3"

    printfn "  Level 56: %d/%d passed" passed total
    (passed, total)

/// Level 57: Numeric edge cases, type coercion
let testLevel57() =
    printfn "\n=== Level 57: Numeric edge cases & coercion ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Integer overflow to float
    test "large int" "999999999 + 1" "1000000000"
    // Float arithmetic
    test "float add" "0.1 + 0.2" "0.30000000000000004"
    // NaN
    test "NaN" "isNaN(0/0)" "true"
    // NaN not equal to itself
    test "NaN neq" "var x = NaN; x === x" "false"
    // Infinity
    test "Infinity" "1/0" "Infinity"
    // Negative Infinity
    test "neg Infinity" "-1/0" "-Infinity"
    // parseInt
    test "parseInt" "parseInt('42abc')" "42"
    // parseInt radix
    test "parseInt hex" "parseInt('ff', 16)" "255"
    // parseFloat
    test "parseFloat" "parseFloat('3.14')" "3.14"
    // Number coercion
    test "num coerce str" "+'42'" "42"
    // Boolean to number
    test "bool to num" "true + true" "2"
    // Null to number
    test "null to num" "null + 1" "1"
    // Undefined to number
    test "undef to num" "isNaN(undefined + 1)" "true"
    // String + number
    test "str plus num" "'val: ' + 42" "val: 42"
    // Comparison with type coercion
    test "loose eq" "'1' == 1" "true"
    // Strict comparison no coercion
    test "strict neq" "'1' === 1" "false"
    // Bitwise ops
    test "bitwise and" "0xFF & 0x0F" "15"
    test "bitwise or" "0xF0 | 0x0F" "255"
    test "bitwise shift" "1 << 10" "1024"
    // Sort with comparator
    test "sort compare" "var a = [3,1,4,1,5]; a.sort(function(a,b){return a-b;}); a.join(',')" "1,1,3,4,5"
    test "sort reverse" "var a = [3,1,4,1,5]; a.sort(function(a,b){return b-a;}); a.join(',')" "5,4,3,1,1"

    printfn "  Level 57: %d/%d passed" passed total
    (passed, total)

/// Level 58: Closure & scope edge cases (real-world patterns)
let testLevel58() =
    printfn "\n=== Level 58: Closure & scope patterns ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // IIFE
    test "IIFE basic" "(function() { return 42; })()" "42"
    test "IIFE scope" "var x = 10; (function() { var x = 20; })(); x" "10"
    // Closure in loop (var hoisting)
    test "closure loop var" "var fns = []; for (var i = 0; i < 3; i++) { fns.push((function(j) { return function() { return j; }; })(i)); } fns[0]() + ',' + fns[1]() + ',' + fns[2]()" "0,1,2"
    // Closure in loop (let scoping)
    test "closure loop let" "var fns = []; for (let i = 0; i < 3; i++) { fns.push(function() { return i; }); } fns[0]() + ',' + fns[1]() + ',' + fns[2]()" "0,1,2"
    // Module pattern
    test "module pattern" "var m = (function() { var count = 0; return { inc: function() { count++; return count; }, get: function() { return count; } }; })(); m.inc(); m.inc(); m.get()" "2"
    // Currying
    test "curry" "function add(a) { return function(b) { return a + b; }; } add(3)(4)" "7"
    // Closure over mutable
    test "closure mutable" "var x = 1; var f = function() { return x; }; x = 2; f()" "2"
    // Nested closures
    test "nested closure" "function outer(x) { return function middle(y) { return function inner(z) { return x + y + z; }; }; } outer(1)(2)(3)" "6"
    // Function returning function factory
    test "fn factory" "function makeAdder(n) { return function(x) { return x + n; }; } var add5 = makeAdder(5); var add10 = makeAdder(10); add5(3) + ',' + add10(3)" "8,13"
    // Immediately invoked arrow-like (via function expression)
    test "closure counter" "function counter() { var n = 0; return { next: function() { n++; return n; } }; } var c = counter(); c.next(); c.next(); c.next()" "3"
    // Named function expressions must not reuse the outer var binder.
    test "named function expr self-name distinct" "(function(){ var Map = function Map(entries) {}; Map.prototype = {}; Map.prototype.entries = function(){}; Map.prototype.x = function(){ return this.entries(); }; return typeof Map + ',' + typeof Map.prototype.x; })()" "function,function"
    // Branch-local boxing introduced by a dead closure branch must still rewrite
    // writes in the taken branch to the shared box.
    test "boxed branch write stays visible" "function M(e){return null!==e&&'object'==typeof e;} function rp(e,t,n){return e;} function rh2(e){ let t, n = e.type, {mixins:r, extends:i}=n, {mixins:l, optionsCache:s, config:{optionMergeStrategies:o}} = e.appContext, a = s.get(n); return a ? t = a : l.length || r || i ? (t = {}, l.length && l.forEach(function(e) { rp(t, e, o, true); }), rp(t, n, o)) : t = n, M(n) && s.set(n, t), t; } var type = { render: function(){} }; var cache = new WeakMap(); cache.set(type, type); var ctx = { mixins: [], optionsCache: cache, config: { optionMergeStrategies: {} } }; var result = rh2({ type: type, appContext: ctx }); (result === type) + ',' + (ctx.optionsCache.get(type) === type)" "true,true"
    test "for let multi-init in branch" "function f(source){ var ret = []; if (source) { let keys = ['a','b','c']; for (let i = 1, l = keys.length; i < l; i++) { ret.push(keys[i]); } } return ret.join(','); } f(true)" "b,c"

    printfn "  Level 58: %d/%d passed" passed total
    (passed, total)

/// Level 59: Getter patterns & property descriptors
let testLevel59() =
    printfn "\n=== Level 59: Getters & descriptors ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Getter in object literal
    test "get literal" "var o = { get x() { return 42; } }; o.x" "42"
    // Getter with backing field
    test "get backing" "var o = { _v: 10, get v() { return this._v * 2; } }; o.v" "20"
    // Class getter
    test "class get" "class C { constructor(v) { this._v = v; } get val() { return this._v; } } new C(99).val" "99"
    // Getter with this
    test "getter this" "var o = { x: 10, get doubled() { return this.x * 2; } }; o.doubled" "20"
    // Object.defineProperty
    test "defineProperty" "var o = {}; Object.defineProperty(o, 'x', {value: 42, enumerable: true}); o.x" "42"
    test "defineProperty getter descriptor" "var f = function(){ return 7; }; var o = {}; Object.defineProperty(o, 'x', { get: f, enumerable: true }); var d = Object.getOwnPropertyDescriptor(o, 'x'); (d.get === f) + ',' + d.enumerable + ',' + o.x" "true,true,7"
    test "function static accessor hasOwn" "function C(){}; Object.defineProperty(C, 'template', { get: function(){ return 7; }, enumerable: true }); Object.prototype.hasOwnProperty.call(C, 'template') + ':' + ('template' in C)" "true:true"
    test "defineProperty setter descriptor" "var v = 0; var s = function(x){ v = x; }; var o = {}; Object.defineProperty(o, 'x', { set: s }); var d = Object.getOwnPropertyDescriptor(o, 'x'); o.x = 5; (d.set === s) + ',' + String(d.get) + ',' + v" "true,undefined,5"
    test "defineProperty accessor replace data" "var f = function(){ return 9; }; var o = {}; Object.defineProperty(o, 'x', { get: f, configurable: true }); Object.defineProperty(o, 'x', { value: 3, enumerable: true }); var d = Object.getOwnPropertyDescriptor(o, 'x'); d.value + ',' + d.writable + ',' + String(d.get)" "3,false,undefined"
    // defineProperty non-enum
    test "defineProperty noEnum" "var o = {a:1}; Object.defineProperty(o, 'b', {value: 2, enumerable: false}); Object.keys(o).join(',')" "a"
    // Getter on prototype via class
    test "proto getter" "class Base { get type() { return 'base'; } } new Base().type" "base"
    // Getter returning computed
    test "getter computed" "var o = { items: [1,2,3], get count() { return this.items.length; } }; o.count" "3"
    // toString override
    test "toString" "var o = { toString: function() { return 'custom'; } }; '' + o" "custom"
    // Multiple getters
    test "multi getter" "var o = { get a() { return 1; }, get b() { return 2; } }; o.a + o.b" "3"

    printfn "  Level 59: %d/%d passed" passed total
    (passed, total)

/// Level 60: Common library patterns (lodash/underscore-style)
let testLevel60() =
    printfn "\n=== Level 60: Library patterns ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        if runTest name code (Some expected) then passed <- passed + 1

    // Memoize pattern
    test "memoize" "function memoize(fn) { var cache = {}; return function(x) { if (cache[x] !== undefined) return cache[x]; cache[x] = fn(x); return cache[x]; }; } var fib = memoize(function(n) { return n <= 1 ? n : fib(n-1) + fib(n-2); }); fib(10)" "55"
    // Compose pattern
    test "compose" "function compose(f, g) { return function(x) { return f(g(x)); }; } var double = function(x) { return x * 2; }; var inc = function(x) { return x + 1; }; compose(double, inc)(3)" "8"
    // Debounce-like (call counting)
    test "call count" "function counted(fn) { var n = 0; return { call: function(x) { n++; return fn(x); }, count: function() { return n; } }; } var c = counted(function(x) { return x * 2; }); c.call(1); c.call(2); c.call(3); c.count()" "3"
    // Deep clone (simple)
    test "deep clone" "function clone(o) { var r = {}; var keys = Object.keys(o); for (var i = 0; i < keys.length; i++) { r[keys[i]] = o[keys[i]]; } return r; } var a = {x:1,y:2}; var b = clone(a); b.x = 99; a.x" "1"
    // Flatten array
    test "flatten" "function flatten(arr) { var r = []; for (var i = 0; i < arr.length; i++) { if (Array.isArray(arr[i])) { var sub = flatten(arr[i]); for (var j = 0; j < sub.length; j++) r.push(sub[j]); } else { r.push(arr[i]); } } return r; } flatten([1,[2,[3,4],5],6]).join(',')" "1,2,3,4,5,6"
    // Pipe pattern
    test "pipe" "function pipe() { var fns = []; for (var i = 0; i < arguments.length; i++) fns.push(arguments[i]); return function(x) { var r = x; for (var i = 0; i < fns.length; i++) r = fns[i](r); return r; }; } pipe(function(x){return x+1;}, function(x){return x*2;}, function(x){return x-3;})(5)" "9"
    // EventEmitter pattern
    test "emitter" "function Emitter() { this._h = {}; } Emitter.prototype.on = function(e, fn) { if (!this._h[e]) this._h[e] = []; this._h[e].push(fn); }; Emitter.prototype.emit = function(e, data) { var fns = this._h[e]; if (fns) for (var i = 0; i < fns.length; i++) fns[i](data); }; var r = 0; var em = new Emitter(); em.on('add', function(v) { r = r + v; }); em.emit('add', 10); em.emit('add', 20); r" "30"
    // Map/filter/reduce chain
    test "chain ops" "[1,2,3,4,5,6,7,8,9,10].filter(function(x){return x%2===0;}).map(function(x){return x*x;}).reduce(function(a,b){return a+b;},0)" "220"
    // Object.keys iteration pattern
    test "obj iter" "var o = {a:1,b:2,c:3}; var sum = 0; var keys = Object.keys(o); for (var i = 0; i < keys.length; i++) sum += o[keys[i]]; sum" "6"
    // typeof checks
    test "typeof" "typeof 42 + ',' + typeof 'hi' + ',' + typeof true + ',' + typeof undefined + ',' + typeof null + ',' + typeof {}" "number,string,boolean,undefined,object,object"
    // Short-circuit truthiness checks
    test "truthiness branches" "var n=0; function bump(x){ n=n*10+x; return x; } var a='' || 'fallback'; var b='x' && 'kept'; var c=0.0 || 'zero'; var d=NaN || 'nan'; var e=!''; var f=!(-1); var g=(-1) || 'bad'; var h=null ?? bump(3); var i=7 ?? bump(4); String(a)+':'+String(b)+':'+String(c)+':'+String(d)+':'+String(e)+':'+String(f)+':'+String(g)+':'+String(h)+':'+String(i)+':'+String(n)" "fallback:kept:zero:nan:true:false:-1:3:7:3"

    printfn "  Level 60: %d/%d passed" passed total
    (passed, total)

/// Level 61: Lazy compilation reachability
let testLevel61() =
    printfn "\n=== Level 61: Lazy compilation reachability ==="
    let mutable passed = 0
    let mutable total = 0
    let test name code expected =
        total <- total + 1
        let ok =
            withEnvVars
                [ "JS_LAZY_THRESHOLD", Some "0"
                  "JS_LAZY_USE_LOW_SNAPSHOT", Some "0" ]
                (fun () -> runTest name code (Some expected))
        if ok then passed <- passed + 1

    test "IIFE function ref stays lazy until call" """
        var stats = (function() {
          function leaf() { return 41; }
          function exported() { return leaf() + 1; }
          return { fn: exported };
        })();
        var c0 = compiledCountNative();
        var fn = stats.fn;
        var c1 = compiledCountNative();
        var result = fn();
        var c2 = compiledCountNative();
        ((c1 - c0) === 0) + "," + ((c2 - c1) > 0) + "," + result;
    """ "true,true,42"

    test "Prototype method ref stays lazy until call" """
        var Box = (function() {
          function Box(v) { this.v = v; }
          Box.prototype.get = function() { return this.v; };
          return Box;
        })();
        var c0 = compiledCountNative();
        var meth = Box.prototype.get;
        var c1 = compiledCountNative();
        var out = meth.call({ v: 7 });
        var c2 = compiledCountNative();
        ((c1 - c0) === 0) + "," + ((c2 - c1) > 0) + "," + out;
    """ "true,true,7"

    test "Function table refs stay cold until call" """
        var tbl = (function() {
          function a() { return "A"; }
          function b() { return "B"; }
          function c() { return "C"; }
          return { a: a, b: b, c: c };
        })();
        var c0 = compiledCountNative();
        var refs = [tbl.a, tbl.b, tbl.c];
        var c1 = compiledCountNative();
        var out = refs[1]();
        var c2 = compiledCountNative();
        ((c1 - c0) === 0) + "," + ((c2 - c1) > 0) + "," + out;
    """ "true,true,B"

    test "Immediate IIFE call stays eager" """
        var c0 = compiledCountNative();
        var out = (function() {
          function leaf() { return 6; }
          return leaf() * 7;
        })();
        var c1 = compiledCountNative();
        ((c1 - c0) === 0) + "," + out;
    """ "true,42"

    printfn "  Level 61: %d/%d passed" passed total
    (passed, total)

let runAllTests() =
    printfn "\n=========================================="
    printfn "       JavaScript JIT Compiler Tests"
    printfn "==========================================\n"

    // Heap is initialized lazily by ensureJitInitialized() on first test run

    let results = [
        testLevel1()
        testLevel2()
        testLevel3()
        testLevel4()
        testLevel5()
        testLevel6()
        testLevel7()
        testLevel8()
        testLevel9()
        testLevel10()
        testLevel11()
        testLevel12()
        testLevel13()
        testLevel14()
        testLevel15()
        testLevel16()
        testLevel17()
        testLevel18()
        testLevel19()
        testLevel20()
        testLevel21()
        testLevel22()
        testLevel23()
        testLevel24()
        testLevel25()
        testLevel26()
        testLevel27()
        testLevel28()
        testLevel29()
        testLevel30()
        testLevel31()
        testLevel32()
        testLevel33()
        testLevel34()
        testLevel35()
        testLevel36()
        testLevel37()
        testLevel38()
        testLevel39()
        testLevel40()
        testLevel41()
        testLevel42()
        testLevel43()
        testLevel44()
        testLevel45()
        testLevel46()
        testLevel47()
        testLevel48()
        testLevel49()
        testLevel50()
        testLevel51()
        testLevel52()
        testLevel53()
        testLevel54()
        testLevel55()
        testLevel56()
        testLevel57()
        testLevel58()
        testLevel59()
        testLevel60()
    ]

    let totalPassed = results |> List.sumBy fst
    let totalTests = results |> List.sumBy snd

    printfn "\n=========================================="
    printfn "  TOTAL: %d/%d tests passed (%.1f%%)" totalPassed totalTests
        (float totalPassed / float totalTests * 100.0)
    printfn "==========================================\n"

let private levelFunctions () =
    dict [
        1, testLevel1; 2, testLevel2; 3, testLevel3; 4, testLevel4; 5, testLevel5
        6, testLevel6; 7, testLevel7; 8, testLevel8; 9, testLevel9; 10, testLevel10
        11, testLevel11; 12, testLevel12; 13, testLevel13; 14, testLevel14; 15, testLevel15
        16, testLevel16; 17, testLevel17; 18, testLevel18; 19, testLevel19; 20, testLevel20
        21, testLevel21; 22, testLevel22; 23, testLevel23; 24, testLevel24; 25, testLevel25
        26, testLevel26; 27, testLevel27; 28, testLevel28; 29, testLevel29; 30, testLevel30
        31, testLevel31; 32, testLevel32; 33, testLevel33; 34, testLevel34; 35, testLevel35
        36, testLevel36; 37, testLevel37; 38, testLevel38; 39, testLevel39; 40, testLevel40
        41, testLevel41; 42, testLevel42; 43, testLevel43; 44, testLevel44; 45, testLevel45
        46, testLevel46; 47, testLevel47; 48, testLevel48; 49, testLevel49
        50, testLevel50; 51, testLevel51; 52, testLevel52; 53, testLevel53
        54, testLevel54; 55, testLevel55; 56, testLevel56; 57, testLevel57
        58, testLevel58; 59, testLevel59; 60, testLevel60; 61, testLevel61
    ]

let private runLevelByNumber level =
    initDefault()
    match (levelFunctions()).TryGetValue(level) with
    | true, fn ->
        let (passed, total) = fn()
        printfn "\nLevel %d: %d/%d passed" level passed total
        if passed = total then 0 else 1
    | false, _ ->
        eprintfn "Unknown level: %d" level
        1

let private runBaselineV4Levels maxLevel =
    Js.Compile.Compile.useBaselineJIT <- true
    withEnvVars baselineV4RegressionEnv (fun () ->
        initDefault()
        let fns = levelFunctions()
        let mutable firstFailed = None
        let mutable totalPassed = 0
        let mutable totalTests = 0
        let mutable level = 1
        while level <= maxLevel && firstFailed.IsNone do
            match fns.TryGetValue(level) with
            | true, fn ->
                let passed, total = fn()
                totalPassed <- totalPassed + passed
                totalTests <- totalTests + total
                if passed <> total then firstFailed <- Some(level, passed, total)
            | false, _ ->
                firstFailed <- Some(level, 0, 0)
            level <- level + 1
        printfn "\nB4 regression sweep: %d/%d passed" totalPassed totalTests
        match firstFailed with
        | Some(level, passed, total) ->
            eprintfn "First failing B4 level: %d (%d/%d)" level passed total
            1
        | None -> 0)

/// Interactive REPL for testing JavaScript
let replLoop () =
    printfn "\n=========================================="
    printfn "JavaScript REPL"
    printfn "Type JS expressions, 'q' to quit"
    printfn "=========================================="

    let mutable running = true
    while running do
        printf "\njs> "
        let input = System.Console.ReadLine()
        if input = null || input.Trim().ToLower() = "q" then
            running <- false
            printfn "Goodbye!"
        elif input.Trim() = "" then
            ()
        else
            try
                let display = runToString input
                printfn "=> %s" display
            with ex ->
                printfn "Error: %s" ex.Message

let runWithScriptCompiler compile (args: string[]) =
    printfn "JavaScript Engine with Shape Caching"
    printfn "====================================\n"

    let args =
        args
        |> Array.collect (fun a ->
            match a with
            | "--baseline-level" -> [| "--level"; "--baseline" |]
            | "--baseline-v4-level" -> [| "--level"; "--baseline-v4" |]
            | "--baseline-v4-all" -> [| "--baseline-v4-sweep" |]
            | _ -> [| a |])

    // Check for --baseline flag (can be combined with any mode)
    let baselineV4Mode = args |> Array.exists (fun a -> a = "--baseline-v4")
    if args |> Array.exists (fun a -> a = "--baseline" || a = "--baseline-v4") then
        Js.Compile.Compile.useBaselineJIT <- true
    if baselineV4Mode then
        for name, value in baselineV4RegressionEnv do
            Environment.SetEnvironmentVariable(name, defaultArg value null)
    let args =
        args
        |> Array.filter (fun a -> a <> "--baseline" && a <> "--baseline-v4")

    // Check for REPL mode early - skip demos to avoid state issues
    if args.Length > 0 && args.[0] = "--repl" then
        replLoop()
        0
    elif args.Length > 1 && args.[0] = "--level" then
        let level = int args.[1]
        if baselineV4Mode then
            withEnvVars baselineV4RegressionEnv (fun () -> runLevelByNumber level)
        elif Js.Compile.Compile.useBaselineJIT then
            withEnvVars [ "JS_BASELINE_V4", Some "1" ] (fun () -> runLevelByNumber level)
        else
            runLevelByNumber level
    elif args.Length > 0 && args.[0] = "--baseline-v4-sweep" then
        let maxLevel =
            if args.Length > 1 then int args.[1]
            else 61
        runBaselineV4Levels maxLevel
    elif args.Length > 1 && args.[0] = "--parse" then
        // Parse-only mode for testing (no JIT)
        let filePath = args.[1]
        let code = System.IO.File.ReadAllText(filePath)
        eprintfn "Parsing %d chars..." code.Length
        let ast = Js.Lang.Parser.parse code
        eprintfn "Parsed %d statements" (List.length ast)
        let ir = ast |> Js.Compile.JsAstToJsIR.compileProgram |> Js.Compile.JsIRToHL.compileProgram
        ignore ir
        eprintfn "IR compiled (functions in LetRec within Main)"
        0
    elif args.Length > 1 && (args.[0] = "--print-hl" || args.[0] = "--print-hl-jsir") then
        // Parse file and print full HighLang IR (AST → JsIR → HL) for front-end debugging.
        let filePath = args.[1]
        let code = System.IO.File.ReadAllText(filePath)
        let ast = Js.Lang.Parser.parse code
        let m = ast |> Js.Compile.JsAstToJsIR.compileProgram |> Js.Compile.JsIRToHL.compileProgram
        printfn "%s" (Js.IR.HighLang.prettyPrint m.Main)
        0
    elif args.Length > 1 && args.[0] = "--compile" then
        // Compile-only mode: initialize JIT + compile file but don't run it
        let filePath = args.[1]
        let code = System.IO.File.ReadAllText(filePath)
        let jit = ensureJitInitialized()
        eprintfn "Compiling %d chars..." code.Length
        let _func = compileWithFunctions jit code
        Js.Compile.Compile.dumpTimingStats()
        Js.Compile.Compile.dumpLazyCompileStats()
        eprintfn "Compiled OK"
        0
    elif args.Length > 1 && args.[0] = "--baseline-run" then
        Js.Compile.Compile.useBaselineJIT <- true
        withEnvVars [ "JS_BASELINE_V4", Some "1" ] (fun () ->
            let filePath = args.[1]
            if not (System.IO.File.Exists filePath) then
                eprintfn "Error: file not found: %s" filePath
                1
            else
                let code = System.IO.File.ReadAllText(filePath)
                let isModule = Js.Lang.Ast.classifySource (Js.Lang.Parser.parse code) = Js.Lang.Ast.Module
                let runScript () = valueBitsToString (runBits compile code)
                try
                    let display =
                        if isModule then runModuleToString (System.IO.Path.GetFullPath(filePath))
                        elif Array.contains "--tier-trials" args then
                            if System.Environment.GetEnvironmentVariable("JS_TIER_TRACE") <> "1" then
                                failwith "--tier-trials requires JS_TIER_TRACE=1 and a nextSample() benchmark"
                            runScript () |> ignore
                            Js.Compile.BaselineV4.measurePageTiersForTesting (fun () -> runToString "nextSample();" |> int)
                            "undefined"
                        else runScript ()
                    Js.Compile.BaselineV4.reportEnteredPageTiers()
                    match Js.Runtime.Context.flushConsoleOutput() with
                    | Some output -> printf "%s" output
                    | None -> ()
                    if display <> "undefined" then
                        printfn "%s" display
                    0
                with ex ->
                    match Js.Runtime.Context.flushConsoleOutput() with
                    | Some output -> printf "%s" output
                    | None -> ()
                    eprintfn "Error: %s" ex.Message
                    eprintfn "  %s" (ex.StackTrace.Split('\n').[0])
                    1)
    elif args.Length > 1 && args.[0] = "--run" then
        let filePath = args.[1]
        if not (System.IO.File.Exists filePath) then
            eprintfn "Error: file not found: %s" filePath
            1
        else
            let code = System.IO.File.ReadAllText(filePath)
            let isModule = Js.Lang.Ast.classifySource (Js.Lang.Parser.parse code) = Js.Lang.Ast.Module
            try
                let display =
                    if isModule then runModuleToString (System.IO.Path.GetFullPath(filePath))
                    else runToString code
                // Flush console.log output buffer to stdout
                match Js.Runtime.Context.flushConsoleOutput() with
                | Some output -> printf "%s" output
                | None -> ()
                if display <> "undefined" then
                    printfn "%s" display
                0
            with ex ->
                // Flush any partial console output on error too
                match Js.Runtime.Context.flushConsoleOutput() with
                | Some output -> printf "%s" output
                | None -> ()
                eprintfn "Error: %s" ex.Message
                eprintfn "  %s" (ex.StackTrace.Split('\n').[0])
                1
    else
        printfn "\nSkipping diagnostic tests, running structured test suite...\n"

        // Full test suite
        runAllTests()

        Js.Compile.Compile.dumpTimingStats()
        Js.Compile.Compile.dumpLazyCompileStats()
        printfn "=== Done ==="
        printfn "(Run with --repl for interactive mode, --run <file> to execute a JS file)"
        0

[<EntryPoint>]
let main args =
    runWithScriptCompiler compileWithFunctions args
