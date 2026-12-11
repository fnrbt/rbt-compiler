/// WASM Compiler - Main compilation pipeline
/// WASM binary -> Parse -> IR -> LinearCPS -> LowIR -> x64
module WasmEngine.Compile

// Bounded per-invocation Wasm argument and trap slots live on the managed stack.
#nowarn "9"

open System
open System.IO
open System.Security.Cryptography
open System.Runtime.InteropServices
open Microsoft.FSharp.NativeInterop
open Js.Asm.Encoding
open Js.Asm.X64Codec
open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.Asm.Jit
open WasmEngine.Parser
open WasmEngine.ToIR
open WasmEngine.Validation
open WasmEngine.WasmIR
open WasmEngine.TierUp
open Js.IR.Types
module Wasm = WasmEngine.Ast
module HL = Js.IR.HighLang
module LowIR = Js.IR.LowIR
module LowCodeGen = Js.IR.LowCodeGen
module Pipeline = Js.IR.Pipeline
module CpsConvert = Js.IR.CpsConvert
module Linearity = Js.IR.Linearity
module LowerToLowIR = Js.IR.LowerToLowIR

[<RequireQualifiedAccess>]
type Trap = OutOfBounds | FuelExhausted | Unreachable | DivideByZero | IntegerOverflow | TableBounds | NullElement | SignatureMismatch | InvalidConversion | CallDepth

/// Raised only after the native entry has returned to managed code.
exception WasmTrap of Trap

// ============================================================================
// Compiled Function Types
// ============================================================================

/// Compiled WASM function: contextPtr -> result
/// Uses the same calling convention as JS: takes RuntimeContext pointer in RDI
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type CompiledFunc = delegate of nativeint -> int64

// ============================================================================
// WASM Runtime State
// ============================================================================

/// Runtime state for WASM execution
type WasmRuntime = {
    Memory: byte[]
    MemoryHandle: System.Runtime.InteropServices.GCHandle
    MemoryPtr: nativeint
    Globals: int64[]
}

/// Create a WASM runtime with the specified memory size (in pages, 64KB each)
let createRuntime (memoryPages: int) =
    let memSize = memoryPages * 65536
    let memory = Array.zeroCreate<byte> memSize
    let handle = GCHandle.Alloc(memory, GCHandleType.Pinned)
    let ptr = handle.AddrOfPinnedObject()
    {
        Memory = memory
        MemoryHandle = handle
        MemoryPtr = ptr
        Globals = Array.zeroCreate 16  // Up to 16 globals
    }

/// Free runtime resources
let freeRuntime (rt: WasmRuntime) =
    rt.MemoryHandle.Free()

// ============================================================================
// Compilation Pipeline
// ============================================================================

let private compileProgramBytes builtins (backend: IBackend) (prog: HL.Module) =
    WasmEngine.WasmPack.install ()
    let cps = Pipeline.compile prog
    let linear = Linearity.linearizeProgram cps
    let low = LowerToLowIR.lowerProgram linear false false
    LowCodeGen.compileProgramToBytes backend builtins low false

let private profileCheckedCompilation = System.Environment.GetEnvironmentVariable("WASM_COMPILE_PROFILE") = "1"

// Charge emitted bytes before acquiring a module mapping. Implementation
// limit (the JS-API sets none): the native code of one module, held in managed
// arrays before it is mapped, and of the tier-up products published for it.
// The AVIF decoder (929 functions, 1.2 MB) emits about 15 MB on either tier;
// a module at the 1 GiB source limit would need more and fails here with a
// CompileError.
[<Literal>]
let private MaxEmittedBytes = 1024 * 1024 * 1024

// The native frame of one function body: its locals, operand slots and spills.
// Implementation limit (the JS-API bounds locals, not frames): 50,000 i64
// locals need 400 KB. The call depth a root entry allows is derived from the
// largest frame of the module and the stack left on the entering thread
// (stackDepthAllowance), so a large frame means fewer nested calls, never a
// write past the stack.
[<Literal>]
let private MaxNativeFrameBytes = 1024 * 1024

/// The largest frame of a tier-up product (CPS code for a hot baseline
/// function or loop); a larger one is declined and the baseline code stays.
[<Literal>]
let private TierUpFrameBytes = 8 * 1024

/// Stack kept free below the deepest Wasm frame for host code (import
/// dispatch, traps, the runtime's own calls) and signal delivery.
[<Literal>]
let private HostStackReserveBytes = 2L * 1024L * 1024L

/// The deepest root allowance, whatever the stack: about what engines allow
/// for small frames on a 1 MB stack, times ten.
[<Literal>]
let private MaxCallDepth = 200000L

module private StackNative =
    [<DllImport("libc", EntryPoint = "pthread_self")>]
    extern unativeint pthreadSelf()
    [<DllImport("libc", EntryPoint = "pthread_getattr_np")>]
    extern int pthreadGetattr(unativeint thread, nativeint attr)
    [<DllImport("libc", EntryPoint = "pthread_attr_getstack")>]
    extern int pthreadAttrGetstack(nativeint attr, nativeint& address, unativeint& size)
    [<DllImport("libc", EntryPoint = "pthread_attr_destroy")>]
    extern int pthreadAttrDestroy(nativeint attr)
    [<DllImport("kernel32", EntryPoint = "GetCurrentThreadStackLimits")>]
    extern void getCurrentThreadStackLimits(nativeint& low, nativeint& high)

/// The bounds of the current thread's stack, queried once per thread.
[<AbstractClass; Sealed>]
type private ThreadStack =
    [<ThreadStatic; DefaultValue>]
    static val mutable private low: nativeint
    static member private Query() =
        try
            if OperatingSystem.IsLinux() then
                // pthread_attr_t is 56 bytes on x86-64 glibc; allocate more.
                let attr = Marshal.AllocHGlobal 256
                try
                    if StackNative.pthreadGetattr(StackNative.pthreadSelf(), attr) <> 0 then -1n
                    else
                        try
                            let mutable address = 0n
                            let mutable size = 0un
                            if StackNative.pthreadAttrGetstack(attr, &address, &size) = 0 then address else -1n
                        finally StackNative.pthreadAttrDestroy attr |> ignore
                finally Marshal.FreeHGlobal attr
            elif OperatingSystem.IsWindows() then
                let mutable low = 0n
                let mutable high = 0n
                StackNative.getCurrentThreadStackLimits(&low, &high)
                low
            else -1n
        with _ -> -1n
    /// The lowest usable address of this thread's stack, or -1 when unknown.
    static member Low =
        if ThreadStack.low = 0n then ThreadStack.low <- ThreadStack.Query()
        ThreadStack.low

/// How many nested Wasm calls fit below `stackPointer` on this thread when each
/// costs `perCallBytes`, keeping HostStackReserveBytes free. Unknown stack
/// bounds allow 1 MiB, the smallest default thread stack of the platforms.
let private stackDepthAllowance (stackPointer: nativeint) (perCallBytes: int64) =
    let low = ThreadStack.Low
    let available =
        if low <= 0n || stackPointer <= low then 1024L * 1024L
        else int64 stackPointer - int64 low
    let usable = available - HostStackReserveBytes
    if usable <= 0L then 0L else min MaxCallDepth (usable / max 64L perCallBytes)

let inline private timed profile (ticks: int64[]) i ([<InlineIfLambda>] run: unit -> 'a) =
    if profile then
        let start = System.Diagnostics.Stopwatch.GetTimestamp()
        let result = run ()
        ticks.[i] <- ticks.[i] + System.Diagnostics.Stopwatch.GetTimestamp() - start
        result
    else run ()

let private checkAdapterSlot (bytes: byte[]) offset target =
    if uint offset > uint bytes.Length || bytes.Length - offset < 12 ||
       bytes.[offset] <> 0x48uy || bytes.[offset + 1] <> 0xB8uy ||
       BitConverter.ToInt64(bytes, offset + 2) <> target ||
       bytes.[offset + 10] <> 0xFFuy || bytes.[offset + 11] <> 0xD0uy then
        invalidOp "Invalid Wasm adapter call slot"

// The largest frame is always recorded: the call depth of an entry depends on it.
let private frameObserverFor (_profile: bool) (maxFrameBytes: int ref) =
    ValueSome (fun bytes ->
        if bytes > MaxNativeFrameBytes then
            invalidOp (sprintf "WebAssembly native frame limit exceeded: %d bytes (limit %d)" bytes MaxNativeFrameBytes)
        maxFrameBytes.Value <- max maxFrameBytes.Value bytes)

/// The code generator's output for one unit, before the checks that depend on
/// the units before it.
[<NoComparison; NoEquality>]
type private CompiledUnit =
    { Bytes: byte[]
      Patches: Js.Asm.StructuredAsm.AddrPatch list
      Labels: Map<string, int>
      Root: string }

// The stages of one unit, each in a method of its own: a stage's input lives
// in that method's frame and dies when it returns. A caller's local holding a
// stage's output would be reported live to the end of the caller under tier-0
// code (where every local is untracked), which kept the HL unit and the CPS,
// linear and LowIR programs of a large unit alive together while the later
// stages ran; compileUnitStages clears each one after its last use. (F# does
// not emit MethodImplOptions.AggressiveOptimization, so the methods cannot be
// made to skip tier-0.)
[<Runtime.CompilerServices.MethodImpl(Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let private translateAndConvert profile (ticks: int64[]) (units: ValidatedUnits) i =
    let unit = timed profile ticks 0 (fun () -> units.Translate i)
    timed profile ticks 1 (fun () -> Pipeline.compile unit)

[<Runtime.CompilerServices.MethodImpl(Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let private linearizeUnit profile (ticks: int64[]) cps =
    timed profile ticks 2 (fun () -> Linearity.linearizeProgram cps)

/// The unit's link entry and its LowIR program.
[<Runtime.CompilerServices.MethodImpl(Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let private lowerUnit profile (ticks: int64[]) (types: Wasm.FuncType[]) (typeIds: int[]) i (linear: Linearity.LProgram) =
    // The binding is closed; any continuations subsequently lifted by
    // LowIR lowering are local helpers, not callable Wasm entries.
    let root =
        match linear.Functions with
        | [f] -> Js.IR.Ident.toLabel f.Name
        | _ -> invalidOp "Expected one closed Wasm function in compilation unit"
    let contract = { ProgramOptimizationContract.openWorld with IsPinnedFunction = ((=) root) }
    let low = timed profile ticks 3 (fun () -> LowerToLowIR.lowerProgramWithOptimizationContract contract linear false false)
    let mutable found = false
    for f in low.Functions do
        if f.Name = root then
            // Only the checked stack-entry shape can be published. In
            // particular this must not be a register-specialized entry.
            if found || f.ThisParam || f.EnvParam || f.DirectCallAbi then invalidOp "Invalid Wasm link entry"
            match f.Params with
            | target :: instance :: depth :: args
                when target.Kind = ValueKind.Int && instance.Kind = ValueKind.RawAddr && depth.Kind = ValueKind.Int &&
                     args.Length = types.[typeIds.[i]].Params.Length && List.forall (fun (v: LowIR.VReg) -> v.Kind = ValueKind.Int) args ->
                found <- true
            | _ -> invalidOp "Wasm link entry parameters do not match its descriptor"
    if not found then invalidOp "Wasm link entry was eliminated"
    struct (root, low)

[<Runtime.CompilerServices.MethodImpl(Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let private generateUnit profile (ticks: int64[]) frameObserver backend builtins root low =
    let bytes, patches, labels =
        timed profile ticks 4 (fun () -> LowCodeGen.compileProgramToBytesWithLabelsAndFrameSizes backend builtins low false frameObserver)
    { Bytes = bytes; Patches = patches; Labels = labels; Root = root }

/// One closed unit, translated here, through the checked CPS pipeline to
/// native code. Everything checked here depends on the unit alone, so units
/// can be compiled in any order and on any thread: translation reads only the
/// validated module, and the passes keep their per-compilation state per thread.
let private compileUnitStages profile (ticks: int64[]) frameObserver backend builtins (types: Wasm.FuncType[]) (typeIds: int[]) (units: ValidatedUnits) i =
    let mutable cps = translateAndConvert profile ticks units i
    let mutable linear = linearizeUnit profile ticks cps
    cps <- Unchecked.defaultof<_>
    let struct (root, low) = lowerUnit profile ticks types typeIds i linear
    linear <- Unchecked.defaultof<_>
    generateUnit profile ticks frameObserver backend builtins root low

let private compileUnitCode profile (ticks: int64[]) frameObserver backend builtins types typeIds units i =
    LowerToLowIR.isolatedProgramTables (fun () ->
        compileUnitStages profile ticks frameObserver backend builtins types typeIds units i)

/// In unit order: charge the module's native code budget, check the unit's
/// relocations and entries, and emit it. Returns the new total.
let private emitUnit (output: BinaryWriter option) (chunks: struct (byte[] * int * int)[]) linkAddr importAddr total i (compiled: CompiledUnit) =
    let bytes, patches = compiled.Bytes, compiled.Patches
    if bytes.Length > MaxEmittedBytes - total then invalidOp "WebAssembly native code limit exceeded"
    // Intra-unit branches are already resolved. The only permissible
    // external relocation is a fully encoded far call to a fixed adapter.
    for patch in patches do
        if patch.Kind <> Js.Asm.StructuredAsm.CallRaxSlot ||
           (patch.Target <> linkAddr && patch.Target <> importAddr) then
            invalidOp "Unexpected external Wasm relocation"
        checkAdapterSlot bytes patch.Offset patch.Target
    let entry label =
        match Map.tryFind label compiled.Labels with
        | Some offset when uint offset < uint bytes.Length -> offset
        | _ -> invalidOp "Missing native Wasm function entry"
    let body, main = entry compiled.Root, entry "<main>"
    if body = main then invalidOp "Wasm host and link entries overlap"
    match output with
    | None -> chunks.[i] <- struct (bytes, body, main)
    | Some w ->
        w.Write(bytes.Length)
        w.Write(body)
        w.Write(main)
        w.Write(bytes)
        w.Write(patches.Length)
        for patch in patches do w.Write(patch.Offset)
    total + bytes.Length

/// Threads that compile the units of one module in a process with server GC
/// or without (WASM_COMPILE_WORKERS, 1 = the serial loop on the calling
/// thread). Units are emitted in unit order, so the output does not depend on
/// the count. With server GC (the bounded compiler job: one heap per worker,
/// EngineProcessSupervisor) the default stops at 8: there the AVIF decoder's
/// largest unit (348, started first) already sets the end of the compile
/// (about 4.7 s of 5 s), and each worker adds about 170 MB of peak memory
/// (1.7 GB at 8 under the job's 4 GB limit). With workstation GC it stops at 4:
/// the compiler allocates about 10 GB per AVIF decoder module, and its single
/// GC thread stops every worker for longer the more there are.
let compileWorkerCount serverGc =
    match Int32.TryParse(Environment.GetEnvironmentVariable "WASM_COMPILE_WORKERS") with
    | true, n when n >= 1 -> min n 64
    | _ -> max 1 (min Environment.ProcessorCount (if serverGc then 8 else 4))

let private compileWorkers = compileWorkerCount Runtime.GCSettings.IsServerGC

/// A large compile leaves the managed heap grown by its workers' allocation:
/// the AVIF decoder allocates about 10 GB, and the process kept about 400 MB
/// (DATAS) to 1.7 GB (8 fixed heaps) committed after it. Past this much
/// allocation one aggressive, compacting collection gives it back (about
/// 100 ms after a 3 to 5 s compile; RSS about 150 MB after it).
/// WASM_COMPILE_TRIM=0 keeps the heap as it is, =1 trims after every compile.
let private trimAfterAllocatedBytes =
    match Environment.GetEnvironmentVariable "WASM_COMPILE_TRIM" with
    | "0" -> Int64.MaxValue
    | "1" -> 0L
    | _ -> 1L <<< 30

// A worker has the stack of a JIT execution thread: no unit may need more
// stack on a worker than it does serially.
[<Literal>]
let private WorkerStackBytes = 256 * 1024 * 1024

/// Run `work` on a new thread with WorkerStackBytes of stack and return its
/// result (or rethrow its exception) on this one.
let private onCompileStack (work: unit -> 'a) : 'a =
    let result = ref Unchecked.defaultof<'a>
    let failure = ref (null: Runtime.ExceptionServices.ExceptionDispatchInfo)
    let thread =
        Threading.Thread((fun () ->
            try result.Value <- work ()
            with ex -> failure.Value <- Runtime.ExceptionServices.ExceptionDispatchInfo.Capture ex), WorkerStackBytes)
    thread.Name <- "wasm-compile"
    thread.Start()
    thread.Join()
    if not (isNull failure.Value) then failure.Value.Throw()
    result.Value

/// Process counters the stage profile reports as deltas over the compile.
let private processCounters () =
    struct (Diagnostics.Process.GetCurrentProcess().TotalProcessorTime.TotalMilliseconds,
            GC.GetTotalPauseDuration().TotalMilliseconds,
            Threading.Monitor.LockContentionCount)

let private printStageProfile (ticks: int64[]) total maxFrameBytes workers (wallMs: float) (struct (cpu0: float, pause0: float, contention0: int64)) =
    let stages = [| "translateValidatedUnit"; "Pipeline.compile"; "Linearity.linearizeProgram"; "LowerToLowIR.lowerProgramWithOptimizationContract"; "LowCodeGen.compileProgramToBytesWithLabels" |]
    for i = 0 to stages.Length - 1 do
        eprintfn "[wasm-compile] stage=%s ms=%.3f" stages.[i] (System.Diagnostics.Stopwatch.GetElapsedTime(0L, ticks.[i]).TotalMilliseconds)
    eprintfn "[wasm-compile] workers=%d wall_ms=%.3f (stage times are summed over workers)" workers wallMs
    let struct (cpu, pause, contention) = processCounters ()
    eprintfn "[wasm-compile] cpu_ms=%.0f gc_pause_ms=%.0f lock_contentions=%d" (cpu - cpu0) (pause - pause0) (contention - contention0)
    let info = GC.GetGCMemoryInfo()
    use self = Diagnostics.Process.GetCurrentProcess()
    eprintfn "[wasm-compile] memory server_gc=%b heap_count=%O datas=%O gcs=%d heap_mb=%d committed_mb=%d rss_mb=%d"
        Runtime.GCSettings.IsServerGC (AppContext.GetData "System.GC.HeapCount") (AppContext.GetData "System.GC.DynamicAdaptationMode") (GC.CollectionCount 0)
        (GC.GetTotalMemory false / 1048576L) (info.TotalCommittedBytes / 1048576L) (self.WorkingSet64 / 1048576L)
    eprintfn "[wasm-compile] emitted_bytes=%d max_native_frame_bytes=%d" total maxFrameBytes

/// Compile units on `workers` threads, largest first: the workers take the
/// units in decreasing order of their size estimate, each translating and
/// compiling its unit, so the longest units start at once and the small ones
/// fill the end. This thread emits the results strictly in unit order (a
/// compiled unit is small, so every result may wait for its turn). A failure
/// is reported for the lowest unit that fails, after every unit before it was
/// emitted, exactly as the serial loop would: the units after it are discarded
/// (and once a unit has failed, no unit after it is started).
let private parallelUnits profile (ticks: int64[]) (started: int64) workers (units: ValidatedUnits) count
                          (emit: int -> int -> CompiledUnit -> int) builtins (types: Wasm.FuncType[]) (typeIds: int[]) =
    let gate = obj()
    let sizes = Array.init count units.SizeEstimate
    let order = Array.init count id |> Array.sortBy (fun i -> struct (-sizes.[i], i))
    let results = Array.zeroCreate<CompiledUnit> count
    let failures = Array.zeroCreate<Runtime.ExceptionServices.ExceptionDispatchInfo> count
    let ready = Array.zeroCreate<bool> count
    let next = ref 0
    let lowestFailure = ref count
    let fatal = ref (null: Runtime.ExceptionServices.ExceptionDispatchInfo)
    let workerTicks = Array.init workers (fun _ -> if profile then Array.zeroCreate 5 else Array.empty)
    let maxFrames = Array.zeroCreate<int> workers
    // Profile only: when each unit ran and on which worker.
    let unitStart = if profile then Array.zeroCreate<int64> count else Array.empty
    let unitEnd = if profile then Array.zeroCreate<int64> count else Array.empty
    let unitWorker = if profile then Array.zeroCreate<int> count else Array.empty
    let scheduled = Diagnostics.Stopwatch.GetTimestamp()
    let mutable waitingFor = 0
    let work w () =
        try
            let ticks = workerTicks.[w]
            let maxFrame = ref 0
            let observer = frameObserverFor profile maxFrame
            let backend = X64Backend() :> IBackend
            let mutable running = true
            while running do
                let slot = Threading.Interlocked.Increment(&next.contents) - 1
                if slot >= count then running <- false
                else
                    let index = order.[slot]
                    let mutable compiled = Unchecked.defaultof<CompiledUnit>
                    let mutable failure = null
                    if index < Threading.Volatile.Read(&lowestFailure.contents) then
                        if profile then
                            unitStart.[index] <- Diagnostics.Stopwatch.GetTimestamp()
                            unitWorker.[index] <- w
                        try compiled <- compileUnitCode profile ticks observer backend builtins types typeIds units index
                        with ex -> failure <- Runtime.ExceptionServices.ExceptionDispatchInfo.Capture ex
                        if profile then unitEnd.[index] <- Diagnostics.Stopwatch.GetTimestamp()
                    lock gate (fun () ->
                        results.[index] <- compiled
                        failures.[index] <- failure
                        if not (isNull failure) && index < lowestFailure.Value then
                            Threading.Volatile.Write(&lowestFailure.contents, index)
                        ready.[index] <- true
                        if index = waitingFor || not (isNull failure) then
                            Threading.Monitor.PulseAll gate)
            maxFrames.[w] <- maxFrame.Value
        with ex ->
            lock gate (fun () ->
                if isNull fatal.Value then fatal.Value <- Runtime.ExceptionServices.ExceptionDispatchInfo.Capture ex
                Threading.Monitor.PulseAll gate)
    let threads = ResizeArray<Threading.Thread>(workers)
    let mutable total = 0
    let mutable emitTicks = 0L
    try
        for w = 0 to workers - 1 do
            let thread = Threading.Thread(work w, WorkerStackBytes)
            thread.IsBackground <- true
            thread.Name <- sprintf "wasm-compile-%d" w
            thread.Start()
            threads.Add thread
        for i = 0 to count - 1 do
            let mutable compiled = Unchecked.defaultof<CompiledUnit>
            let mutable failure = null
            Threading.Monitor.Enter gate
            try
                waitingFor <- i
                while not ready.[i] && isNull fatal.Value do
                    Threading.Monitor.Wait gate |> ignore
                if ready.[i] then
                    compiled <- results.[i]
                    failure <- failures.[i]
                    results.[i] <- Unchecked.defaultof<CompiledUnit>
                    failures.[i] <- null
                else failure <- fatal.Value
            finally Threading.Monitor.Exit gate
            if not (isNull failure) then failure.Throw()
            let emitStart = if profile then Diagnostics.Stopwatch.GetTimestamp() else 0L
            total <- emit total i compiled
            if profile then emitTicks <- emitTicks + Diagnostics.Stopwatch.GetTimestamp() - emitStart
    finally
        // Stop the workers: every unit not yet started is past the end.
        Threading.Interlocked.Exchange(&next.contents, count) |> ignore
        for thread in threads do thread.Join()
    if profile then
        for w in workerTicks do
            for s = 0 to ticks.Length - 1 do ticks.[s] <- ticks.[s] + w.[s]
        let ms (t: int64) = Diagnostics.Stopwatch.GetElapsedTime(started, t).TotalMilliseconds
        let dur i = Diagnostics.Stopwatch.GetElapsedTime(unitStart.[i], unitEnd.[i]).TotalMilliseconds
        let firstStart = Array.min unitStart
        let lastEnd = Array.max unitEnd
        let emitted = Diagnostics.Stopwatch.GetTimestamp()
        eprintfn "[wasm-compile] schedule: setup_ms=%.1f first_unit_start_ms=%.1f last_unit_end_ms=%.1f emit_done_ms=%.1f emit_busy_ms=%.1f"
            (ms scheduled) (ms firstStart) (ms lastEnd) (ms emitted)
            (Diagnostics.Stopwatch.GetElapsedTime(0L, emitTicks).TotalMilliseconds)
        for w = 0 to workers - 1 do
            let mine = [| for i in 0 .. count - 1 do if unitWorker.[i] = w && unitEnd.[i] <> 0L then yield i |]
            let busy = mine |> Array.sumBy dur
            let finish = if mine.Length = 0 then firstStart else mine |> Array.map (fun i -> unitEnd.[i]) |> Array.max
            eprintfn "[wasm-compile] worker=%d units=%d busy_ms=%.1f finished_ms=%.1f" w mine.Length busy (ms finish)
        let rank = Array.zeroCreate<int> count
        order |> Array.iteri (fun r i -> rank.[i] <- r)
        let slowest = Array.init count id |> Array.sortBy (fun i -> -dur i) |> Array.truncate 12
        for i in slowest do
            eprintfn "[wasm-compile] unit=%d size=%d size_rank=%d worker=%d start_ms=%.1f ms=%.1f"
                i sizes.[i] rank.[i] unitWorker.[i] (ms unitStart.[i]) (dur i)
    total, Array.max maxFrames

let inline private checkedUnits profile (output: BinaryWriter option) builtins linkAddr importAddr (types: Wasm.FuncType[]) (typeIds: int[]) (validated: WasmIR.Module) =
    WasmEngine.WasmPack.install ()
    let count = validated.CallableSignatures.Length
    if count <> typeIds.Length then invalidOp "Inconsistent Wasm function descriptors"
    let chunks = if output.IsSome then Array.empty else Array.zeroCreate<struct (byte[] * int * int)> count
    let ticks = if profile then Array.zeroCreate 5 else Array.empty
    let started = System.Diagnostics.Stopwatch.GetTimestamp()
    let counters = if profile then processCounters () else struct (0.0, 0.0, 0L)
    let allocated0 = GC.GetTotalAllocatedBytes false
    let units = timed profile ticks 0 (fun () -> ValidatedUnits validated)
    if units.Count <> count then invalidOp "Inconsistent Wasm function units"
    let workers = min compileWorkers (max 1 count)
    let total, maxFrameBytes =
        if workers = 1 then
            let backend = X64Backend() :> IBackend
            let maxFrame = ref 0
            let frameObserver = frameObserverFor profile maxFrame
            let mutable total = 0
            for i = 0 to count - 1 do
                let compiled = compileUnitCode profile ticks frameObserver backend builtins types typeIds units i
                total <- emitUnit output chunks linkAddr importAddr total i compiled
            total, maxFrame.Value
        else
            parallelUnits profile ticks started workers units count (emitUnit output chunks linkAddr importAddr) builtins types typeIds
    if profile then
        let wall = System.Diagnostics.Stopwatch.GetElapsedTime(started, System.Diagnostics.Stopwatch.GetTimestamp()).TotalMilliseconds
        printStageProfile ticks total maxFrameBytes workers wall counters
    if GC.GetTotalAllocatedBytes false - allocated0 >= trimAfterAllocatedBytes then
        let trimStarted = Diagnostics.Stopwatch.GetTimestamp()
        GC.Collect(2, GCCollectionMode.Aggressive, true, true)
        if profile then
            let info = GC.GetGCMemoryInfo()
            use self = Diagnostics.Process.GetCurrentProcess()
            eprintfn "[wasm-compile] trim_ms=%.1f heap_mb=%d committed_mb=%d rss_mb=%d"
                (Diagnostics.Stopwatch.GetElapsedTime(trimStarted).TotalMilliseconds)
                (GC.GetTotalMemory false / 1048576L) (info.TotalCommittedBytes / 1048576L) (self.WorkingSet64 / 1048576L)
    chunks, total, maxFrameBytes

let private unitTypeIds types (ast: Wasm.Module) =
    let canonical = canonicalTypeIds types
    [| for import in ast.Imports do
           match import.Desc with
           | Wasm.ImportFunc t -> yield canonical.[t]
           | _ -> invalidOp "Expected validated function import"
       for t in ast.Functions do yield canonical.[t] |]

// Only these symbolic immediates are ever presented to cold codegen.
// The artifact contains no compiler-process adapter addresses.
let private linkSymbol, importSymbol = 1L, 2L

/// The tier whose bytes an artifact carries. A forced tier selects one; the
/// unset/`cps` selection is the checked CPS product. The tag is part of the
/// artifact header, so a cache written for one tier is never read by another.
type private ArtifactTier =
    | CpsArtifact
    | BaselineArtifact

let private artifactTier (tier: WasmEngine.Baseline.Tier voption) =
    match tier with
    | ValueSome WasmEngine.Baseline.Tier.Baseline -> BaselineArtifact
    | _ -> CpsArtifact

let private artifactTag = function
    | CpsArtifact -> 1uy
    | BaselineArtifact -> 2uy

let private tagName = function
    | CpsArtifact -> "cps"
    | BaselineArtifact -> "baseline"

// Version tag plus every assembly whose emitted bytes the artifact contains.
// All Wasm front-end and baseline code lives in one assembly, so its module
// version id covers emitter changes; the shared IR and assembler are separate.
let private artifactStamp (tier: ArtifactTier) =
    Array.concat [
        "WASMUNIT2"B
        [| artifactTag tier |]
        typeof<WasmIR.Module>.Module.ModuleVersionId.ToByteArray()
        typeof<LowIR.VReg>.Module.ModuleVersionId.ToByteArray()
        typeof<X64Backend>.Module.ModuleVersionId.ToByteArray() ]

let private tierName (tier: WasmEngine.Baseline.Tier voption) =
    match tier with
    | ValueSome WasmEngine.Baseline.Tier.Baseline -> "baseline"
    | _ -> "cps"

/// Write one unit record in the format `readColdUnits` consumes. Patches name
/// only symbolic immediates present in `bytes`; each offset is the start of the
/// fixed adapter call slot.
let private writeColdUnit (w: BinaryWriter) (bytes: byte[]) (body: int) (main: int) (patches: struct (int * int64)[]) =
    if bytes.Length <= 0 || uint body >= uint bytes.Length || uint main >= uint bytes.Length then
        invalidOp "Invalid cold Wasm body"
    w.Write(bytes.Length)
    w.Write(body)
    w.Write(main)
    w.Write(bytes)
    w.Write(patches.Length)
    for struct (offset, symbol) in patches do
        if offset < 0 || offset > bytes.Length - 12 then invalidOp "Invalid cold Wasm relocation offset"
        if symbol <> linkSymbol && symbol <> importSymbol then invalidOp "Unknown cold Wasm adapter"
        checkAdapterSlot bytes offset symbol
        w.Write(offset)

/// Host compiler job only. Write checked units to the artifact as soon as they
/// are available, never allocating an executable region or running native
/// code. The artifact is tier-tagged and carries only symbolic adapter
/// references, so nothing in it names the compiler process.
let writeColdModule (source: byte[]) (output: Stream) =
    let tier = WasmEngine.Baseline.forcedTier ()
    let tag = artifactTier tier
    let started = System.Diagnostics.Stopwatch.GetTimestamp()
    let validated = validateCold source |> Result.defaultWith invalidOp
    let ast = moduleAst validated
    let types = List.toArray ast.Types
    let ids = unitTypeIds types ast
    use w = new BinaryWriter(output, Text.Encoding.UTF8, true)
    w.Write(artifactStamp tag)
    w.Write(SHA256.HashData source)
    w.Write(ids.Length)
    let total =
        match tier with
        | ValueSome WasmEngine.Baseline.Tier.Baseline ->
            // The baseline emitter names external calls symbolically and hands
            // each unit to the sink as it is emitted; the writer streams it to
            // the artifact without retaining the preceding bodies.
            let importCount = ast.Imports.Length
            WasmEngine.Baseline.compileUnitsTo validated MaxNativeFrameBytes MaxEmittedBytes (fun index unit ->
                let struct (bytes, body, main, patches) = unit
                if index < importCount && patches.Length <> 1 then
                    invalidOp "Baseline import unit must carry exactly one trampoline relocation"
                writeColdUnit w bytes body main patches)
        | _ ->
            let builtins = BuiltinRegistry.fromMap (Map.ofList [InstanceLayout.LinkBuiltin, linkSymbol; InstanceLayout.ImportBuiltin, importSymbol])
            let _, total, _ = checkedUnits profileCheckedCompilation (Some w) builtins linkSymbol importSymbol types ids validated
            total
    let elapsed = System.Diagnostics.Stopwatch.GetElapsedTime(started, System.Diagnostics.Stopwatch.GetTimestamp()).TotalMilliseconds
    eprintfn "[wasm-cold] tier=%s functions=%d emitted_bytes=%d elapsed_ms=%.1f"
        (tagName tag) ids.Length total elapsed

/// Compile HighLang Module to machine code
let compileProgramToMachineCode (backend: IBackend) (jit: JitCompiler) (prog: HL.Module) : nativeint =
    jit.WriteCode(compileProgramBytes BuiltinRegistry.empty backend prog)

/// Compile WASM bytes with test arguments, using a specific memory pointer baked into the IR
let compileWasmWithArgs (jit: JitCompiler) (wasmBytes: byte[]) (testArgs: int64 list) (memPtr: int64) : CompiledFunc =
    let backend = X64Backend() :> IBackend

    // Parse WASM binary
    let wasmModule = parse wasmBytes

    // Translate to IR with test args and baked-in memory pointer
    let irProgram = translateModuleWithArgs wasmModule testArgs memPtr

    // Compile through pipeline
    let addr = compileProgramToMachineCode backend jit irProgram

    // Create callable delegate (takes contextPtr, same as JS compiled functions)
    Marshal.GetDelegateForFunctionPointer<CompiledFunc>(addr)

/// Compile WASM bytes to executable function (no test args)
let compileWasm (jit: JitCompiler) (wasmBytes: byte[]) (memPtr: int64) : CompiledFunc =
    compileWasmWithArgs jit wasmBytes [] memPtr

/// Compile WASM bytes for callable exports.
/// Arguments are read from a pinned int64[] buffer at argsPtr:
///   slot 0 = function index to call, slots 1..N = arguments
let compileWasmCallable (jit: JitCompiler) (wasmBytes: byte[]) (memPtr: int64) (argsPtr: int64) : CompiledFunc =
    let backend = X64Backend() :> IBackend
    let wasmModule = parse wasmBytes
    let irProgram = translateModuleCallable wasmModule memPtr argsPtr
    let addr = compileProgramToMachineCode backend jit irProgram
    Marshal.GetDelegateForFunctionPointer<CompiledFunc>(addr)

/// Process-wide immutable, private builtins. The link adapter tail-jumps to
/// the compiler-loaded descriptor entry without changing its argument area.
let private checkedBuiltins = lazy (
    let arg = if System.OperatingSystem.IsWindows() then Reg.RCX else Reg.RDI
    let bytes = Array.concat [
        X64.push Reg.RBX
        X64.movRegReg Reg.RBX Reg.RSP
        movRegMemDisp8 arg Reg.RBX 16y // caller's sole stack argument: instance
        movRegMemDisp32 Reg.RAX arg InstanceLayout.ImportBridgeOffset
        andImm32 Reg.RSP -16
        if System.OperatingSystem.IsWindows() then X64.subImmBest Reg.RSP 32
        X64.callReg Reg.RAX
        X64.movRegReg Reg.RSP Reg.RBX
        X64.pop Reg.RBX
        X64.ret () ]
    let region = new Js.Asm.Memory.DualMappedRegion(4096)
    try
        let importAddr = int64 (region.Write(bytes))
        let linkAddr = int64 (region.Write(Array.append (movRegMemDisp8 Reg.RAX Reg.RSP 8y) (jmpReg Reg.RAX)))
        let builtins = BuiltinRegistry.fromMap (Map.ofList [InstanceLayout.ImportBuiltin, importAddr; InstanceLayout.LinkBuiltin, linkAddr])
        region, builtins, linkAddr, importAddr
    with _ ->
        (region :> System.IDisposable).Dispose()
        reraise())

/// Set only while calling the synchronous host. A nested entry, even into
/// another instance, spends the interrupted Wasm call chain's allowance.
[<AbstractClass; Sealed>]
type private ImportChain =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private context: nativeint
    static member Context with get() = ImportChain.context and set value = ImportChain.context <- value

/// Only installed by the host around a synchronous, supervised worker request.
/// A document may enter Wasm on either of its VM entry threads. One root at a
/// time borrows the operation's remaining units; nested imports use ImportChain.
[<Sealed; AllowNullLiteral>]
type private DocumentBudget private () =
    static let gate = obj()
    static let mutable current: DocumentBudget = null
    // Reference job: 68,038,374 entries/iterations and 1,301,609,154 work at
    // depth 26. Allow setup/teardown in the same request, not unbounded calls.
    let mutable fuel = 75_000_000L
    let mutable work = 1_450_000_000L
    let mutable state = 0 // idle, borrowed (1), closed (2)
    // Independent of the VM thread and imports. The parent normally kills a
    // wedged worker first (30 s); even a lost/misconfigured parent cannot
    // leave an elevated request executing without a process deadline.
    let watchdog = new System.Threading.Timer((fun _ ->
        System.Environment.FailFast("Supervised Wasm document operation exceeded its deadline")), null, 35_000, -1)

    static member Current = System.Threading.Volatile.Read(&current)
    static member Begin() =
        lock gate (fun () ->
            if not (isNull current) || ImportChain.Context <> 0n then
                invalidOp "Cannot nest supervised Wasm document operations"
            let budget = new DocumentBudget()
            System.Threading.Volatile.Write(&current, budget)
            budget :> System.IDisposable)

    member _.Borrow() =
        if System.Threading.Interlocked.CompareExchange(&state, 1, 0) <> 0 then
            invalidOp "Supervised Wasm document operation is closed or already executing"
        struct (fuel, work)
    member _.Return(unspentFuel, unspentWork) =
        fuel <- unspentFuel
        work <- unspentWork
        System.Threading.Volatile.Write(&state, 0)

    interface System.IDisposable with
        member _.Dispose() =
            lock gate (fun () ->
                match System.Threading.Interlocked.CompareExchange(&state, 2, 0) with
                | 0 -> System.Threading.Volatile.Write(&current, null); watchdog.Dispose()
                | 1 -> invalidOp "Cannot disarm the watchdog while Wasm is executing"
                | _ -> ())

/// Host-only. The scope has a non-configurable, process-terminating watchdog:
/// never use it in the browser process. Disposing it discards all remaining units.
let beginSupervisedDocumentOperation () = DocumentBudget.Begin()

/// Native hook invoked by opted-in baseline code. `request` packs
/// kind (bits 0-1), module function index (bits 2-31) and the module-global
/// loop ordinal (bits 32-63). The managed side never throws across the
/// boundary; the return value is the current published entry (or 0).
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private TierHook = delegate of nativeint * int64 -> int64

/// Compile one closed Wasm unit through the existing checked CPS pipeline.
/// The entry must have the checked internal parameter shape: a host/link body
/// carries [target; instance; depth; args...] and a side entry carries exactly
/// [target; instance; depth]. Only the same fixed adapters the module loader
/// accepts may appear as relocations. Returns the emitted bytes, the entry's
/// byte offset and the number of argument words the entry reads above
/// [target; instance; depth]; the caller owns mapping and budget accounting.
let private compileCpsUnit (unit: HL.Module) (entryLabel: string voption) (sideEntry: bool) : struct (byte[] * int * int) =
  LowerToLowIR.isolatedProgramTables (fun () ->
    WasmEngine.WasmPack.install ()
    let _, builtins, linkAddr, importAddr = checkedBuiltins.Value
    let backend = X64Backend() :> IBackend
    let cps = Pipeline.compile unit
    let linear = Linearity.linearizeProgram cps
    let root =
        match entryLabel with
        | ValueSome label -> label
        | ValueNone ->
            match linear.Functions with
            | [f] -> Js.IR.Ident.toLabel f.Name
            | _ -> invalidOp "Expected one closed Wasm tier-up function"
    let contract = { ProgramOptimizationContract.openWorld with IsPinnedFunction = ((=) root) }
    let low = LowerToLowIR.lowerProgramWithOptimizationContract contract linear false false
    let mutable found = false
    let mutable argumentWords = 0
    for f in low.Functions do
        if f.Name = root then
            if found || f.ThisParam || f.EnvParam || f.DirectCallAbi then invalidOp "Invalid Wasm tier-up entry"
            match f.Params with
            | target :: instance :: depth :: rest ->
                if target.Kind <> ValueKind.Int || instance.Kind <> ValueKind.RawAddr ||
                   depth.Kind <> ValueKind.Int then
                    invalidOp "Wasm tier-up entry parameters do not match its convention"
                if sideEntry && not rest.IsEmpty then
                    invalidOp "Wasm OSR entry must not declare arguments"
                if not sideEntry && List.exists (fun (v: LowIR.VReg) -> v.Kind <> ValueKind.Int) rest then
                    invalidOp "Wasm tier-up call entry parameters are not raw integers"
                argumentWords <- List.length rest
                found <- true
            | _ -> invalidOp "Wasm tier-up entry is missing its intercepted instance/depth prefix"
    if not found then invalidOp "Wasm tier-up entry was eliminated"
    // A product larger than TierUpFrameBytes is declined: the module's call
    // depth allowance was computed for at most that frame.
    let frameObserver =
        ValueSome (fun bytes ->
            if bytes > TierUpFrameBytes then
                invalidOp (sprintf "WebAssembly tier-up frame limit exceeded: %d bytes (limit %d)" bytes TierUpFrameBytes))
    let bytes, patches, labels =
        LowCodeGen.compileProgramToBytesWithLabelsAndFrameSizes backend builtins low false frameObserver
    for patch in patches do
        if patch.Kind <> Js.Asm.StructuredAsm.CallRaxSlot ||
           (patch.Target <> linkAddr && patch.Target <> importAddr) then
            invalidOp "Unexpected external Wasm tier-up relocation"
        checkAdapterSlot bytes patch.Offset patch.Target
    let offset =
        match Map.tryFind root labels with
        | Some offset when uint offset < uint bytes.Length -> offset
        | _ -> invalidOp "Missing native Wasm tier-up entry"
    struct (bytes, offset, argumentWords))

/// One speculative hot-call compilation. Bounded before any translation by
/// the function's validated entry work and the module's code budget.
let private compileCallUnit (validated: WasmIR.Module) (index: int) : struct (byte[] * int * int) voption =
    let charges = WasmEngine.Validation.functionCharges validated
    if index < 0 || index >= charges.Length then ValueNone
    elif charges.[index] <= 0 || charges.[index] > TierUp.MaxSpeculativeWork then ValueNone
    else
        let unit = WasmEngine.ToIR.translateValidatedUnit validated index
        ValueSome(compileCpsUnit unit ValueNone false)

/// One speculative OSR compilation keyed by the validated loop site. The
/// side-entry unit is selected by its own label because its `<main>` is a
/// dummy; the snapshot must fit the invocation packet the loader reserved.
let private compileOsrUnit (validated: WasmIR.Module) (site: LoopSite) (ordinal: int) (packetWords: int) :
        struct (byte[] * int * int) voption =
    let charges = WasmEngine.Validation.functionCharges validated
    if site.FunctionIndex < 0 || site.FunctionIndex >= charges.Length then ValueNone
    elif charges.[site.FunctionIndex] <= 0 || charges.[site.FunctionIndex] > TierUp.MaxSpeculativeWork then ValueNone
    else
        match WasmEngine.ToIR.translateOsrEntry validated site ordinal with
        | ValueSome entry when entry.SnapshotWords + 2 <= packetWords ->
            ValueSome(compileCpsUnit entry.Module (ValueSome entry.EntryLabel) true)
        | _ -> ValueNone

/// The entry adapter prepended to one published CPS entry. The entry is
/// reached by a tail transfer from the baseline body or the OSR trampoline
/// with the original checked call frame intact ([rsp]=return address,
/// [rsp+8]=target, [rsp+16]=instance, [rsp+24]=depth, [rsp+32+]=arguments).
///
/// The CPS body is code of the shared code generator: it reads the pinned
/// registers (heap base, allocation pointer: `Js.IR.JitConvention`) and does
/// not preserve the managed caller's registers, which only a `<main>` entry
/// establishes and saves. Baseline code establishes neither: at the transfer
/// they hold whatever the managed caller of the baseline trampoline left in
/// them (a write barrier through a stale heap base wrote a card byte at an
/// arbitrary address). So the adapter is a main entry of its own: it saves the
/// managed-preserved registers in the main frame layout, loads the pinned
/// registers from the instance (the instance is the CPS code's runtime
/// context), sets EntryRBP like a main entry (and puts the previous value
/// back on return), copies the checked frame and calls the body, then mirrors
/// the allocation pointer back and restores the managed registers.
type private TierEnter =
    { /// Tier-table word index of the (function or loop) record.
      RecordWord: int
      /// Trace notification kind: 2 for a call entry, 3 for an OSR side entry.
      Kind: int
      FunctionIndex: int
      Ordinal: int }

/// Emit the counter (and, with tracing on, the one-shot first-entry witness)
/// and the entry adapter at the actual published entry. The count is a native
/// atomic increment of the record's `EnterWord`, so several entry threads and
/// several instances share it without a managed call. Only when the atomic
/// result shows this is the first entry and `WASM_TIER_TRACE=1` is the managed
/// hook called. `bodyOffset` is the root label's offset inside the compiled
/// bytes that follow the prefix; `argumentWords` the argument words the entry
/// reads above [target; instance; depth] (0 for an OSR side entry).
let private tierEnterPrefix (trace: bool) (enter: TierEnter) (bodyOffset: int) (argumentWords: int) : byte[] =
    let chunk = WasmEngine.BaselineCore.Chunk()
    let through = "tier_enter_through"
    let firstEnter = "tier_enter_first"
    // Frame of a main entry: [rbp+8]=return address, [rbp+16]=target,
    // [rbp+24]=instance, [rbp+32]=depth, [rbp+40+8i]=argument i; the
    // managed-preserved registers at Frame.managedSaveSlot, the caller's
    // EntryRBP in the slot below them.
    let instanceSlot = 24
    let depthSlot = 32
    let targetSlot = 16
    let argumentSlot index = 40 + 8 * index
    let savedEntrySlot = Js.IR.JitConvention.Frame.managedSaveSlot Js.IR.JitConvention.managedPreserved.Length
    let enterDisp = int32 (enter.RecordWord * 8 + TierUp.EnterWord * 8)
    chunk.Emit(X64.push Reg.RBP)
    chunk.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    for reg in Js.IR.JitConvention.managedPreserved do chunk.Emit(X64.push reg)
    chunk.Emit(movRegMemDisp8 Reg.RAX Reg.RBP (int8 instanceSlot))
    chunk.Emit(movRegMemDisp32 Reg.RAX Reg.RAX (int32 WasmEngine.ToIR.InstanceLayout.HotOffset))
    chunk.Emit(testRegReg Reg.RAX Reg.RAX)
    chunk.Jump(X64.jeRel32 0, through)
    // Fast path once EnterWord > 0: plain increment avoids a per-call lock stall.
    chunk.Emit(movRegMemDisp32 Reg.RCX Reg.RAX enterDisp)
    chunk.Emit(testRegReg Reg.RCX Reg.RCX)
    chunk.Jump(X64.jeRel32 0, firstEnter)
    chunk.Emit(X64.addImmBest Reg.RCX 1)
    chunk.Emit(movMemDisp32Reg Reg.RAX enterDisp Reg.RCX)
    chunk.Jump(X64.jmpRel32 0, through)
    chunk.Label firstEnter
    // lock xadd qword [rax+disp32], rcx: rcx receives the pre-increment value.
    chunk.Emit(X64.movImm32 Reg.RCX 1u)
    chunk.Emit(Array.append [| 0xF0uy; 0x48uy; 0x0Fuy; 0xC1uy; 0x88uy |]
                           (BitConverter.GetBytes enterDisp))
    chunk.Emit(testRegReg Reg.RCX Reg.RCX)
    chunk.Jump(X64.jneRel32 0, through)
    if trace then
        chunk.Emit(movRegMemDisp8 Reg.RAX Reg.RBP (int8 instanceSlot))
        chunk.Emit(movRegMemDisp8 Reg.RAX Reg.RAX (int8 WasmEngine.ToIR.InstanceLayout.HotHookOffset))
        chunk.Emit(testRegReg Reg.RAX Reg.RAX)
        chunk.Jump(X64.jeRel32 0, through)
        let request =
            (int64 (enter.Kind &&& 3))
            ||| (int64 (enter.FunctionIndex &&& 0x3FFFFFFF) <<< 2)
            ||| (int64 enter.Ordinal <<< 32)
        if OperatingSystem.IsWindows() then
            chunk.Emit(movRegMemDisp8 Reg.RCX Reg.RBP (int8 instanceSlot))
            chunk.Emit(X64.movImm64 Reg.RDX (uint64 request))
        else
            chunk.Emit(movRegMemDisp8 Reg.RDI Reg.RBP (int8 instanceSlot))
            chunk.Emit(X64.movImm64 Reg.RSI (uint64 request))
        // The hook thunk aligns the stack itself.
        chunk.Emit(X64.callReg Reg.RAX)
    chunk.Label through
    // Pinned registers from the instance, the CPS code's runtime context
    // (`Context.loadPinnedRegsFrom`), then EntryRBP as a main entry sets it.
    let context = Js.IR.JitConvention.Context.loadFieldBytes
    chunk.Emit(movRegMemDisp8 Reg.RAX Reg.RBP (int8 instanceSlot))
    chunk.Emit(Js.IR.JitConvention.loadFromBaseBytes Js.IR.JitConvention.heapBase Reg.RAX Js.IR.JitConvention.Context.HeapBase)
    chunk.Emit(Js.IR.JitConvention.loadFromBaseBytes Js.IR.JitConvention.allocPtr Reg.RAX Js.IR.JitConvention.Context.AllocPtr)
    chunk.Emit(context Reg.RAX Js.IR.JitConvention.Context.EntryRBP)
    chunk.Emit(X64.push Reg.RAX)
    chunk.Emit(X64.cmpImmBest Reg.RAX 0)
    chunk.Emit(X64.cmove Reg.RAX Reg.RBP)
    chunk.Emit(Js.IR.JitConvention.Context.storeFieldBytes Js.IR.JitConvention.Context.EntryRBP Reg.RAX)
    // The copied frame: the body is called with rsp 16-byte aligned before
    // the call, as a main entry calls it.
    chunk.Emit(andImm32 Reg.RSP -16)
    if (argumentWords + 3) % 2 = 1 then chunk.Emit(X64.subImmBest Reg.RSP 8)
    for index in argumentWords - 1 .. -1 .. 0 do
        chunk.Emit(movRegMemDisp32 Reg.RAX Reg.RBP (int32 (argumentSlot index)))
        chunk.Emit(X64.push Reg.RAX)
    for slot in [ depthSlot; instanceSlot; targetSlot ] do
        chunk.Emit(movRegMemDisp8 Reg.RAX Reg.RBP (int8 slot))
        chunk.Emit(X64.push Reg.RAX)
    let callAt = chunk.Position
    chunk.Emit(X64.callRel32 0)
    // RAX holds the result from here on.
    chunk.Emit(Js.IR.JitConvention.Context.storeFieldBytes Js.IR.JitConvention.Context.AllocPtr Js.IR.JitConvention.allocPtr)
    chunk.Emit(movRegMemDisp8 Reg.RCX Reg.RBP (int8 savedEntrySlot))
    chunk.Emit(Js.IR.JitConvention.Context.storeFieldBytes Js.IR.JitConvention.Context.EntryRBP Reg.RCX)
    for bytes in Js.IR.JitConvention.Frame.restoreManagedPreservedFromBytes Js.IR.JitConvention.framePtr do
        chunk.Emit bytes
    for bytes in Js.IR.JitConvention.Frame.leaveBytes do chunk.Emit bytes
    chunk.Emit(X64.ret ())
    let _, bytes = chunk.Finish()
    // The prefix is prepended to the whole unit image, so the entry lives at
    // `bytes.Length + bodyOffset`; the displacement is independent of the
    // mapping base.
    System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(
        bytes.AsSpan(callAt + 1, 4), int32 (bytes.Length + bodyOffset - (callAt + 5)))
    bytes

/// What a root entry (a call from the host, not from inside an import) may spend.
[<RequireQualifiedAccess>]
type EntryPolicy =
    /// Engine tests and the supervised harness: 100,000 units of fuel and of
    /// work and 32 nested calls (or the supervised document's budget).
    | Bounded
    /// A page, as in other engines: no fuel or work bound (a long-running
    /// export is a long-running script; the document worker's operation
    /// deadline still applies), and as many nested calls as the entering
    /// thread's stack holds at the module's largest frame.
    | Page

/// Linear memory a module owns (not exported to JS): reserved at its capacity
/// (the declared maximum, at most 4 GiB) and committed by the system on first
/// touch, so a large maximum costs address space, not memory. Bounds checks
/// use the current length; growth only exposes more of the zeroed reservation.
module private LinearMemory =
    [<DllImport("libc", EntryPoint = "mmap", SetLastError = true)>]
    extern nativeint private mmap(nativeint address, unativeint length, int protection, int flags, int fd, nativeint offset)
    [<DllImport("libc", EntryPoint = "munmap")>]
    extern int private munmap(nativeint address, unativeint length)

    let reserve (bytes: int64) : nativeint =
        if bytes <= 0L then 0n
        elif OperatingSystem.IsLinux() then
            // PROT_READ | PROT_WRITE; MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE.
            let address = mmap(0n, unativeint bytes, 3, 0x02 ||| 0x20 ||| 0x4000, -1, 0n)
            if address = -1n then raise (OutOfMemoryException(sprintf "Cannot reserve %d bytes of WebAssembly memory" bytes))
            address
        else
            let address = NativeMemory.AllocZeroed(unativeint bytes)
            if NativePtr.isNullPtr (NativePtr.ofVoidPtr<byte> address) then
                raise (OutOfMemoryException(sprintf "Cannot allocate %d bytes of WebAssembly memory" bytes))
            NativePtr.toNativeInt (NativePtr.ofVoidPtr<byte> address)

    let release (address: nativeint) (bytes: int64) =
        if address <> 0n then
            if OperatingSystem.IsLinux() then munmap(address, unativeint bytes) |> ignore
            else NativeMemory.Free(address.ToPointer())

/// One executable region shared by a module and all of its live instances.
/// The module owns the initial reference; each instance owns another.
type internal CompiledCode(region: Js.Asm.Memory.DualMappedRegion option,
                           descriptors: nativeint,
                           entries: CompiledFunc[],
                           exports: ExportDescriptor[],
                           signatures: CallableSignature[],
                           imports: struct (string * string * CallableSignature)[],
                           usesMemoryGrow: bool,
                           initialMemoryBytes: int64,
                           memoryCapacityBytes: int64,
                           initialGlobals: int64[],
                           initialData: (uint64 * byte[])[],
                           initialTable: int[] option,
                           tier: string,
                           sites: LoopSite[],
                           hot: HotOptions voption,
                           validatedForTierUp: WasmIR.Module option,
                           argumentReserve: int,
                           baselineBytes: int,
                           policy: EntryPolicy,
                           perCallStackBytes: int64) =
    let sync = obj()
    let mutable references = 1
    let mutable exposedSlots = Array.empty<int>
    let mutable argumentSlots = 1
    let mutable exportedMemoryBytes = ValueNone
    let hotOptions = hot
    let hotEnabled = hot.IsSome && hot.Value.Enabled
    let functionCount = signatures.Length
    let loopCount = sites.Length
    let traceTier = Environment.GetEnvironmentVariable "WASM_TIER_TRACE" = "1"
    // One shared table: N function records then S loop records, four words
    // each. A disabled mechanism keeps countdown -1 so a baseline hook skips
    // it; a published entry is a single aligned 64-bit store. -2 means one
    // speculative attempt was made (success or decline).
    let tierTable =
        if hotEnabled then
            let size = max 8 (TierUp.tableBytes functionCount loopCount)
            let table = Marshal.AllocHGlobal size
            NativeMemory.Clear(table.ToPointer(), unativeint size)
            for f in 0 .. functionCount - 1 do
                let record = table + nativeint (TierUp.functionRecordWord f * 8)
                let countdown = if hot.Value.CallEnabled then int64 hot.Value.CallThreshold else -1L
                Marshal.WriteInt64(record, TierUp.CountdownWord * 8, countdown)
                Marshal.WriteInt64(record, TierUp.KeyWord * 8, int64 f)
            for ordinal in 0 .. loopCount - 1 do
                let site = sites.[ordinal]
                let record = table + nativeint (TierUp.loopRecordWord functionCount ordinal * 8)
                let countdown =
                    if hot.Value.BackedgeEnabled && site.Reachable then int64 hot.Value.BackedgeThreshold
                    else -1L
                Marshal.WriteInt64(record, TierUp.CountdownWord * 8, countdown)
                Marshal.WriteInt64(record, TierUp.KeyWord * 8, (int64 site.FunctionIndex <<< 32) ||| int64 site.SiteId)
            table
        else 0n
    let mutable hookDelegate : TierHook = null
    let mutable hookThunk : Js.Asm.Memory.DualMappedRegion option = None
    let mutable hookThunkAddress = 0L
    let promoted = ResizeArray<Js.Asm.Memory.DualMappedRegion>()
    let mutable promotedBytes = 0
    let mutable publicationCount = 0
    let compileGate = obj()
    // One speculative attempt per record, decided under compileGate. The
    // countdown is only a baseline hint (several entry threads may observe
    // zero at once) and its -2 marker is a diagnostic; neither may decide
    // whether a compilation is attempted, or a racing decline could retry.
    let attemptedCalls = if hotEnabled then Array.zeroCreate<bool> functionCount else Array.empty
    let attemptedBackedges = if hotEnabled then Array.zeroCreate<bool> loopCount else Array.empty
    let readWord (word: int) = Marshal.ReadInt64(tierTable + nativeint (word * 8))
    let writeWord (word: int) (value: int64) = Marshal.WriteInt64(tierTable + nativeint (word * 8), value)
    let functionBase f = TierUp.functionRecordWord f
    let loopBase ordinal = TierUp.loopRecordWord functionCount ordinal
    do
        for signature in signatures do
            argumentSlots <- max argumentSlots (signature.Arity + 1)
        for struct (_, _, signature) in imports do
            argumentSlots <- max argumentSlots (signature.Arity + 1)
        // OSR snapshots use the invocation packet, so it must hold the
        // largest locals-plus-header-prefix state of any admitted loop.
        argumentSlots <- max argumentSlots argumentReserve
        for descriptor in exports do
            match descriptor with
            | ExportDescriptor.Function _ -> ()
            | ExportDescriptor.Table _ -> exposedSlots <- Option.defaultValue Array.empty initialTable
            | ExportDescriptor.Memory _ -> exportedMemoryBytes <- ValueSome initialMemoryBytes
    let usesExportedMemoryGrow = exportedMemoryBytes.IsSome && usesMemoryGrow
    do
        if usesExportedMemoryGrow then argumentSlots <- max argumentSlots 2
    let ownedMemoryBytes =
        if exportedMemoryBytes.IsSome then initialMemoryBytes * int64 sizeof<int32> else memoryCapacityBytes
    let dataFits =
        initialData
        |> Array.forall (fun (offset, payload) ->
            let length = uint64 payload.Length
            length <= System.UInt64.MaxValue - offset
            && offset + length <= uint64 initialMemoryBytes)
    // The table is immutable, so instances retaining this code may share its native indices.
    let mutable tableHandle =
        match initialTable with
        | Some slots when slots.Length > 0 -> GCHandle.Alloc(slots, GCHandleType.Pinned)
        | _ -> Unchecked.defaultof<GCHandle>

    member _.Entry(index: int) = entries.[index]
    member _.CompilationTier = tier
    member _.Descriptors = descriptors
    member _.Exports = exports
    member _.ImportCount = imports.Length
    member _.ImportAt(index: int) = imports.[index]
    member _.InitialMemoryBytes = initialMemoryBytes
    member _.MemoryCapacityBytes = memoryCapacityBytes
    member _.OwnedMemoryBytes = ownedMemoryBytes
    member _.Policy = policy
    /// Native stack of one nested Wasm call at the module's largest frame.
    member _.PerCallStackBytes = perCallStackBytes
    member _.InitialGlobals = initialGlobals
    member _.InitialData = initialData
    member _.DataFits = dataFits
    member _.TableFits = initialTable.IsSome
    member _.TablePointer = if tableHandle.IsAllocated then tableHandle.AddrOfPinnedObject() else 0n
    member _.ArgumentSlots = argumentSlots
    member _.CallableSignature index =
        if uint index >= uint signatures.Length then invalidArg (nameof index) "Invalid function index"
        let signature = signatures.[index]
        if signature.Arity < 0 then invalidArg (nameof index) "Function is not exposed"
        signature
    member _.TableLength = exposedSlots.Length
    member _.TableFunction index =
        if uint index >= uint exposedSlots.Length then raise (WasmTrap Trap.TableBounds)
        exposedSlots.[index]
    member _.ExportedMemoryBytes = exportedMemoryBytes
    member _.UsesExportedMemoryGrow = usesExportedMemoryGrow

    // ========================================================================
    // Opt-in tier-up: shared table, speculative publication and witnesses
    // ========================================================================

    member _.HotEnabled = hotEnabled
    member _.TierTablePointer = if tierTable = 0n then 0L else int64 tierTable
    member _.TierPacketReserve = argumentReserve
    member _.TierUpMode =
        match hotOptions with
        | ValueSome options when options.HotCall && options.HotBackedge -> "both"
        | ValueSome options when options.HotCall -> "call"
        | ValueSome options when options.HotBackedge -> "backedge"
        | _ -> "off"
    member _.TierPublicationCount = lock compileGate (fun () -> publicationCount)
    member _.TierCallPublished(index: int) =
        hotEnabled && index >= 0 && index < functionCount &&
        readWord (functionBase index + TierUp.EntryWord) <> 0L
    member _.TierBackedgePublished(ordinal: int) =
        hotEnabled && ordinal >= 0 && ordinal < loopCount &&
        readWord (loopBase ordinal + TierUp.EntryWord) <> 0L
    member _.TierCallAttempted(index: int) =
        hotEnabled && index >= 0 && index < functionCount &&
        readWord (functionBase index + TierUp.CountdownWord) = -2L
    member _.TierBackedgeAttempted(ordinal: int) =
        hotEnabled && ordinal >= 0 && ordinal < loopCount &&
        readWord (loopBase ordinal + TierUp.CountdownWord) = -2L
    member _.TierCallEntryCount(index: int) =
        if hotEnabled && index >= 0 && index < functionCount then
            readWord (functionBase index + TierUp.EnterWord)
        else 0L
    member _.TierBackedgeEntryCount(ordinal: int) =
        if hotEnabled && ordinal >= 0 && ordinal < loopCount then
            readWord (loopBase ordinal + TierUp.EnterWord)
        else 0L

    /// Map one speculative product and publish its entry with a single aligned
    /// 64-bit store. The baseline body is never modified. `enter` is the
    /// witness record: the published pointer targets a prefix that counts the
    /// actual entry (and, with tracing on, prints the first one) and then
    /// jumps to the compiled body entry. Returns 0 when the aggregate
    /// retained bytes would pass `MaxEmittedBytes`.
    member private _.PublishTierEntry(word: int, bytes: byte[], offset: int, argumentWords: int, enter: TierEnter) : int64 =
        let prefix = tierEnterPrefix traceTier enter offset argumentWords
        let total = prefix.Length + bytes.Length
        let remaining = MaxEmittedBytes - baselineBytes - promotedBytes
        if bytes.Length <= 0 || offset < 0 || uint offset >= uint bytes.Length || total > remaining then
            0L
        else
            let combined = Array.zeroCreate<byte> total
            Buffer.BlockCopy(prefix, 0, combined, 0, prefix.Length)
            Buffer.BlockCopy(bytes, 0, combined, prefix.Length, bytes.Length)
            let mapped = new Js.Asm.Memory.DualMappedRegion(total)
            try
                let baseAddress = mapped.Write combined
                promoted.Add mapped
                promotedBytes <- promotedBytes + total
                // Publish the prefix, not the body: the prefix counts the
                // actual entry (and traces the first one) and then jumps to
                // the compiled entry at `prefix.Length + offset`.
                writeWord (word + TierUp.EntryWord) (int64 baseAddress)
                publicationCount <- publicationCount + 1
                int64 baseAddress
            with _ ->
                (mapped :> System.IDisposable).Dispose()
                0L

    member private this.TryPublishCall(index: int) : int64 =
        match hotOptions with
        | ValueSome options when hotEnabled && options.CallEnabled && index >= 0 && index < functionCount ->
            lock compileGate (fun () ->
                let record = functionBase index
                let existing = readWord (record + TierUp.EntryWord)
                if existing <> 0L then existing
                elif attemptedCalls.[index] then 0L
                else
                    // The first arrival here owns the one attempt, whatever a
                    // racing thread saw in the shared countdown. A decline
                    // marks the record attempted and never retries.
                    attemptedCalls.[index] <- true
                    writeWord (record + TierUp.CountdownWord) -2L
                    match validatedForTierUp with
                    | Some validated ->
                        let compiled =
                            try compileCallUnit validated index
                            with _ -> ValueNone
                        match compiled with
                        | ValueSome(struct (bytes, offset, argumentWords)) ->
                            let enter =
                                { RecordWord = record; Kind = 2; FunctionIndex = index; Ordinal = 0 }
                            let entry = this.PublishTierEntry(record, bytes, offset, argumentWords, enter)
                            if entry <> 0L then
                                if descriptors <> 0n then
                                    Marshal.WriteIntPtr(descriptors, index * 16, nativeint entry)
                                if traceTier then
                                    eprintfn "[wasm-tier] promote call FuncId=%d" index
                            entry
                        | _ -> 0L
                    | None -> 0L)
        | _ -> 0L

    member private this.TryPublishBackedge(ordinal: int) : int64 =
        match hotOptions with
        | ValueSome options when hotEnabled && options.BackedgeEnabled && ordinal >= 0 && ordinal < loopCount ->
            lock compileGate (fun () ->
                let record = loopBase ordinal
                let existing = readWord (record + TierUp.EntryWord)
                if existing <> 0L then existing
                elif attemptedBackedges.[ordinal] then 0L
                else
                    attemptedBackedges.[ordinal] <- true
                    writeWord (record + TierUp.CountdownWord) -2L
                    let site = sites.[ordinal]
                    match validatedForTierUp with
                    | Some validated when site.Reachable ->
                        let compiled =
                            try compileOsrUnit validated site ordinal argumentReserve
                            with _ -> ValueNone
                        match compiled with
                        | ValueSome(struct (bytes, offset, argumentWords)) ->
                            let enter =
                                { RecordWord = record; Kind = 3
                                  FunctionIndex = site.FunctionIndex; Ordinal = ordinal }
                            let entry = this.PublishTierEntry(record, bytes, offset, argumentWords, enter)
                            if entry <> 0L && traceTier then
                                eprintfn "[wasm-tier] promote backedge FuncId=%d site=%d" site.FunctionIndex site.SiteId
                            entry
                        | _ -> 0L
                    | _ -> 0L)
        | _ -> 0L

    /// The published-entry prefix calls this only for the first native entry
    /// it observes (the atomic count went 0 -> 1), so it prints at most once
    /// per record and only when tracing is on. No baseline route calls it.
    member private _.NoteEnter(kind: int, functionIndex: int, ordinal: int) =
        if traceTier then
            if kind = 2 && functionIndex >= 0 && functionIndex < functionCount then
                eprintfn "[wasm-tier] enter call FuncId=%d" functionIndex
            elif kind = 3 && ordinal >= 0 && ordinal < loopCount then
                let site = sites.[ordinal]
                eprintfn "[wasm-tier] enter backedge FuncId=%d site=%d" site.FunctionIndex site.SiteId

    member private this.HandleTierHook(_instance: nativeint, request: int64) : int64 =
        try
            let kind = int (request &&& 3L)
            let functionIndex = int ((request >>> 2) &&& 0x3FFFFFFFL)
            let ordinal = int (request >>> 32)
            match kind with
            | 0 -> this.TryPublishCall functionIndex
            | 1 -> this.TryPublishBackedge ordinal
            | 2 ->
                this.NoteEnter(2, functionIndex, ordinal)
                0L
            | 3 ->
                this.NoteEnter(3, functionIndex, ordinal)
                0L
            | _ -> 0L
        with ex ->
            // A decline is a normal 0; an escaped exception is a defect and
            // must not be silent when tracing is on.
            if traceTier then eprintfn "[wasm-tier] hook failure: %s" ex.Message
            0L

    /// Native thunk called by opted-in baseline code. It aligns the stack for
    /// the managed callback and preserves the caller's argument registers.
    member this.TierHookAddress =
        lock sync (fun () ->
            if not hotEnabled then 0L
            elif hookThunkAddress <> 0L then hookThunkAddress
            else
                let handler = TierHook(fun instance request -> this.HandleTierHook(instance, request))
                hookDelegate <- handler
                let target = Marshal.GetFunctionPointerForDelegate handler
                let bytes =
                    Array.concat [
                        X64.push Reg.RBX
                        X64.movRegReg Reg.RBX Reg.RSP
                        andImm32 Reg.RSP -16
                        if System.OperatingSystem.IsWindows() then X64.subImmBest Reg.RSP 32
                        X64.movImm64 Reg.RAX (uint64 (int64 target))
                        X64.callReg Reg.RAX
                        X64.movRegReg Reg.RSP Reg.RBX
                        X64.pop Reg.RBX
                        X64.ret () ]
                let thunk = new Js.Asm.Memory.DualMappedRegion(4096)
                hookThunk <- Some thunk
                hookThunkAddress <- int64 (thunk.Write(bytes))
                hookThunkAddress)

    member _.AddReference() =
        lock sync (fun () ->
            if references = 0 then invalidOp "Compiled WebAssembly code is disposed"
            references <- references + 1)

    member _.Release() =
        lock sync (fun () ->
            references <- references - 1
            if references = 0 then
                if tableHandle.IsAllocated then tableHandle.Free()
                Marshal.FreeHGlobal descriptors
                // Speculative products are never unmapped while frames or
                // retained wrappers can reach them; they die with the code.
                for mapped in promoted do (mapped :> System.IDisposable).Dispose()
                promoted.Clear()
                match hookThunk with Some thunk -> (thunk :> System.IDisposable).Dispose() | None -> ()
                hookDelegate <- null
                if tierTable <> 0n then Marshal.FreeHGlobal tierTable
                match region with Some r -> (r :> System.IDisposable).Dispose() | None -> ())

let private checkTrap reason =
    match reason with
    | 0L -> ()
    | TrapReason.OutOfBounds -> raise (WasmTrap Trap.OutOfBounds)
    | TrapReason.FuelExhausted -> raise (WasmTrap Trap.FuelExhausted)
    | TrapReason.Unreachable -> raise (WasmTrap Trap.Unreachable)
    | TrapReason.DivideByZero -> raise (WasmTrap Trap.DivideByZero)
    | TrapReason.IntegerOverflow -> raise (WasmTrap Trap.IntegerOverflow)
    | TrapReason.TableBounds -> raise (WasmTrap Trap.TableBounds)
    | TrapReason.NullElement -> raise (WasmTrap Trap.NullElement)
    | TrapReason.SignatureMismatch -> raise (WasmTrap Trap.SignatureMismatch)
    | TrapReason.InvalidConversion -> raise (WasmTrap Trap.InvalidConversion)
    | TrapReason.CallDepth -> raise (WasmTrap Trap.CallDepth)
    | _ -> invalidOp (sprintf "Unexpected native WebAssembly trap %d" reason)

let private noBacking () : struct (nativeint * int) voption = ValueNone

/// A borrowed backing is supplied only to initialization and to each native
/// invocation. It may move between them; this instance never owns its address.
type ValidatedInstance internal (code: CompiledCode, initialBacking: struct (nativeint * int) voption,
                                 callback: (int -> int64[] -> int64) option) =
    let borrowed = initialBacking.IsSome
    let contextSize = Js.IR.RuntimeContextLayout.ContextSize
    let heapSize = 4096
    let sync = obj()
    let mutable allocation = nativeint 0
    let mutable context = nativeint 0
    let mutable ownedMemory = nativeint 0
    let mutable globals = nativeint 0
    let mutable bridge: CompiledFunc = null
    let mutable currentBacking = noBacking
    let mutable callbackError: exn = null
    let mutable active = 0
    let mutable disposed = false
    let lengthSlot () = context + nativeint WasmEngine.ToIR.InstanceLayout.MemoryLengthOffset
    let currentBytes () = Marshal.ReadInt64(lengthSlot ())
    let checkBorrowedMemory (words: nativeint) length expected =
        if code.ExportedMemoryBytes.IsNone then invalidOp "Only exported memory can use borrowed storage"
        if int64 length <> expected then invalidArg (nameof length) "Incorrect Wasm memory backing length"
        if words = 0n && length <> 0 then nullArg (nameof words)
    let memorySlot () = context + nativeint InstanceLayout.MemoryOffset
    let bindBacking () =
        match currentBacking () with
        | ValueNone when not borrowed -> ()
        | ValueSome(struct (words, length)) when borrowed ->
            checkBorrowedMemory words length (currentBytes ())
            Marshal.WriteInt64(memorySlot (), int64 words)
        | _ -> invalidOp "Wasm instance backing does not match invocation"

    // The stack slots referenced by this context belong to the current entry.
    // No exception may cross the generated code, including a failed refresh.
    let invokeImport (host: int -> int64[] -> int64) (ctx: nativeint) =
        try
            let args = Marshal.ReadIntPtr(ctx, InstanceLayout.ArgsOffset)
            let index = int (Marshal.ReadInt64(args))
            let arity =
                if index = -1 && code.UsesExportedMemoryGrow then 1
                else
                    let struct (_, _, signature) = code.ImportAt(index)
                    signature.Arity
            let argv = if arity = 0 then Array.empty else Array.zeroCreate<int64> arity
            for i = 0 to arity - 1 do
                argv.[i] <- Marshal.ReadInt64(args, (i + 1) * 8)
            if borrowed then Marshal.WriteInt64(memorySlot (), 0L)
            let parent = ImportChain.Context
            ImportChain.Context <- ctx
            try
                let result = host index argv
                bindBacking ()
                result
            finally
                ImportChain.Context <- parent
        with error ->
            callbackError <- error
            Marshal.WriteInt32(Marshal.ReadIntPtr(ctx, InstanceLayout.TrapOffset), int TrapReason.ImportFailure)
            0L

    let release () =
        bridge <- null
        LinearMemory.release ownedMemory code.OwnedMemoryBytes
        if globals <> 0n then Marshal.FreeHGlobal globals
        Marshal.FreeHGlobal allocation
        code.Release()

    do
        if code.ImportCount > 0 then
            match callback with
            | Some host when not (isNull (box host)) -> bridge <- CompiledFunc(invokeImport host)
            | _ -> invalidArg (nameof callback) "WebAssembly function imports require a callback"
        elif code.UsesExportedMemoryGrow then
            match callback with
            | Some host when not (isNull (box host)) -> bridge <- CompiledFunc(invokeImport host)
            | _ -> bridge <- CompiledFunc(fun _ -> -1L)
        if not code.TableFits then raise (WasmTrap Trap.TableBounds)
        if not code.DataFits then raise (WasmTrap Trap.OutOfBounds)
        match initialBacking with
        | ValueSome(struct (words, length)) -> checkBorrowedMemory words length code.InitialMemoryBytes
        | ValueNone -> ()

    do
        try
            allocation <- Marshal.AllocHGlobal(WasmEngine.ToIR.InstanceLayout.PrefixSize + contextSize + heapSize)
            context <- allocation + nativeint WasmEngine.ToIR.InstanceLayout.PrefixSize
            if not borrowed && code.OwnedMemoryBytes <> 0L then
                // A zeroed reservation: growth only exposes a previously inaccessible suffix.
                ownedMemory <- LinearMemory.reserve code.OwnedMemoryBytes
            if code.InitialGlobals.Length <> 0 then
                globals <- Marshal.AllocHGlobal(code.InitialGlobals.Length * 8)
            NativeMemory.Clear(allocation.ToPointer(), unativeint (WasmEngine.ToIR.InstanceLayout.PrefixSize + contextSize + heapSize))
            for i = 0 to code.InitialGlobals.Length - 1 do
                Marshal.WriteInt64(globals + nativeint (i * 8), code.InitialGlobals.[i])
            if code.ExportedMemoryBytes.IsSome then
                let words = match initialBacking with ValueSome(struct (p, _)) -> p | ValueNone -> ownedMemory
                for offset, payload in code.InitialData do
                    let segment = words + nativeint offset * nativeint sizeof<int32>
                    for i = 0 to payload.Length - 1 do
                        Marshal.WriteInt32(segment, i * sizeof<int32>, (int payload.[i] <<< 3) ||| int Tag.Smi)
            else
                for offset, payload in code.InitialData do
                    if payload.Length <> 0 then
                        Marshal.Copy(payload, 0, ownedMemory + nativeint offset, payload.Length)
            let heap = context + nativeint contextSize
            Marshal.WriteInt64(context + nativeint Js.IR.JitConvention.Context.AllocPtr, int64 heap)
            Marshal.WriteInt64(context + nativeint Js.IR.JitConvention.Context.AllocEnd, int64 (heap + nativeint heapSize))
            Marshal.WriteInt64(context + nativeint Js.IR.JitConvention.Context.HeapBase, int64 heap)
            Marshal.WriteInt64(context + nativeint WasmEngine.ToIR.InstanceLayout.MemoryOffset, int64 ownedMemory)
            Marshal.WriteInt64(lengthSlot (), int64 code.InitialMemoryBytes)
            if not (isNull bridge) then
                Marshal.WriteIntPtr(context, InstanceLayout.ImportBridgeOffset, Marshal.GetFunctionPointerForDelegate(bridge))
            Marshal.WriteInt64(context + nativeint WasmEngine.ToIR.InstanceLayout.GlobalsOffset, int64 globals)
            Marshal.WriteInt64(context + nativeint WasmEngine.ToIR.InstanceLayout.TableOffset, int64 code.TablePointer)
            Marshal.WriteIntPtr(context, InstanceLayout.LinkTableOffset, code.Descriptors)
            // Zero for a module that never opted in (the allocation starts
            // cleared), so opted-out baseline code is byte-identical.
            if code.HotEnabled then
                Marshal.WriteInt64(context + nativeint TierUp.HotOffset, code.TierTablePointer)
                Marshal.WriteInt64(context + nativeint TierUp.HotHookOffset, code.TierHookAddress)
        with _ ->
            if globals <> nativeint 0 then Marshal.FreeHGlobal globals
            LinearMemory.release ownedMemory code.OwnedMemoryBytes
            if allocation <> nativeint 0 then Marshal.FreeHGlobal allocation
            reraise()

    member _.Exports = Array.copy code.Exports
    member _.CallableSignature(index: int) = code.CallableSignature index
    member _.TableLength = code.TableLength
    member _.TableFunction(index: int) = code.TableFunction index
    member _.TierUpMode = code.TierUpMode
    member _.TierPublicationCount = code.TierPublicationCount
    member _.TierCallEntryCount(functionIndex: int) = code.TierCallEntryCount functionIndex
    member _.TierBackedgeEntryCount(ordinal: int) = code.TierBackedgeEntryCount ordinal
    member _.TierCallPublished(functionIndex: int) = code.TierCallPublished functionIndex
    member _.TierBackedgePublished(ordinal: int) = code.TierBackedgePublished ordinal
    member _.TierCallAttempted(functionIndex: int) = code.TierCallAttempted functionIndex
    member _.TierBackedgeAttempted(ordinal: int) = code.TierBackedgeAttempted ordinal

    /// Preflight before allocating a JS replacement. Only the checked logical size
    /// is shared with native code; neither a JS object nor a payload address is retained.
    member _.BorrowedGrowTarget(deltaPages: int) =
        lock sync (fun () ->
            if disposed || not borrowed then -1
            else
                let pages = int (currentBytes () >>> 16)
                if deltaPages < 0 || int64 deltaPages > (code.MemoryCapacityBytes >>> 16) - int64 pages then -1
                else pages + deltaPages)

    /// Both pointers are freshly borrowed raw payloads, one int32 per byte.
    /// A fresh buffer's suffix already reads as zero. Even grow(0) copies to a
    /// different backing; do not replay active data segments over user writes.
    member _.ReplaceBorrowedMemory(oldWords: nativeint, oldLength: int, newWords: nativeint, newLength: int) =
        lock sync (fun () ->
            if disposed || not borrowed || int64 oldLength <> currentBytes () || newLength < oldLength
               || int64 newLength > code.MemoryCapacityBytes || (newLength &&& 65535) <> 0
               || oldWords = newWords || (oldLength <> 0 && oldWords = 0n) || (newLength <> 0 && newWords = 0n) then -1
            else
                if oldLength <> 0 then
                    NativeMemory.Copy(oldWords.ToPointer(), newWords.ToPointer(), unativeint (oldLength * sizeof<int32>))
                Marshal.WriteInt64(lengthSlot (), int64 newLength)
                oldLength >>> 16)

    /// Resolve the current backing on entry and again after every host call.
    /// No address from a suspended native activation is ever restored.
    /// Each slot holds the native bits of the corresponding Wasm parameter.
    member _.Invoke(index: int, values: int64[], refresh: unit -> struct (nativeint * int) voption) : int64 =
        lock sync (fun () ->
            if disposed then raise (System.ObjectDisposedException(nameof ValidatedInstance))
            if isNull values then nullArg (nameof values)
            let signature = code.CallableSignature index
            if values.Length <> signature.Arity then
                invalidArg (nameof values) "Incorrect WebAssembly function arity"
            // Both host dispatch and lowered imports use this invocation's
            // bounded scratch area. A nested entry cannot overwrite its caller.
            let trap = NativePtr.stackalloc<int64> (1 + code.ArgumentSlots) |> NativePtr.toNativeInt
            let args = trap + 8n
            Marshal.WriteInt64(args, int64 index)
            Marshal.Copy(values, 0, args + 8n, values.Length)
            Marshal.WriteInt64(trap, 0L)
            let parent = ImportChain.Context
            let previousArgs = Marshal.ReadIntPtr(context, InstanceLayout.ArgsOffset)
            let previousTrap = Marshal.ReadIntPtr(context, InstanceLayout.TrapOffset)
            let previousDepth = Marshal.ReadInt64(context, InstanceLayout.DepthOffset)
            let previousRefresh = currentBacking
            let previousError = callbackError
            let budget = if parent = 0n then DocumentBudget.Current else null
            if parent = 0n then
                // Never more nested calls than this thread's stack holds.
                let stackDepth = stackDepthAllowance trap code.PerCallStackBytes
                let struct (fuel, work, depth) =
                    if not (isNull budget) then
                        let struct (fuel, work) = budget.Borrow()
                        struct (fuel, work, min 32L stackDepth)
                    else
                        match code.Policy with
                        | EntryPolicy.Page -> struct (Int64.MaxValue, Int64.MaxValue, stackDepth)
                        | EntryPolicy.Bounded -> struct (100000L, 100000L, min 32L stackDepth)
                Marshal.WriteInt64(context, InstanceLayout.FuelOffset, fuel)
                Marshal.WriteInt64(context, InstanceLayout.WorkOffset, work)
                Marshal.WriteInt64(context, InstanceLayout.DepthOffset, depth)
            elif context <> parent then
                let inheritSlot offset = Marshal.WriteInt64(context, offset, Marshal.ReadInt64(parent, offset))
                inheritSlot InstanceLayout.FuelOffset
                inheritSlot InstanceLayout.WorkOffset
                inheritSlot InstanceLayout.DepthOffset
            Marshal.WriteIntPtr(context, InstanceLayout.ArgsOffset, args)
            Marshal.WriteIntPtr(context, InstanceLayout.TrapOffset, trap)
            callbackError <- null
            currentBacking <- refresh
            active <- active + 1
            try
                bindBacking ()
                let result = (code.Entry index).Invoke(context)
                System.GC.KeepAlive(bridge)
                if not (isNull callbackError) then
                    System.Runtime.ExceptionServices.ExceptionDispatchInfo.Throw(callbackError)
                checkTrap (Marshal.ReadInt64(trap))
                if signature.ReturnsI32 then int64 (int32 result)
                elif signature.ReturnsF32 then int64 (uint32 result)
                else result
            finally
                if parent <> 0n && context <> parent then
                    // Return only the unspent work/fuel, including on trap. The
                    // parent's depth allowance is lexical, not a consumable pool.
                    Marshal.WriteInt64(parent, InstanceLayout.FuelOffset, Marshal.ReadInt64(context, InstanceLayout.FuelOffset))
                    Marshal.WriteInt64(parent, InstanceLayout.WorkOffset, Marshal.ReadInt64(context, InstanceLayout.WorkOffset))
                elif not (isNull budget) then
                    budget.Return(Marshal.ReadInt64(context, InstanceLayout.FuelOffset), Marshal.ReadInt64(context, InstanceLayout.WorkOffset))
                Marshal.WriteInt64(context, InstanceLayout.DepthOffset, previousDepth)
                Marshal.WriteIntPtr(context, InstanceLayout.ArgsOffset, previousArgs)
                Marshal.WriteIntPtr(context, InstanceLayout.TrapOffset, previousTrap)
                if borrowed then Marshal.WriteInt64(memorySlot (), 0L)
                currentBacking <- previousRefresh
                callbackError <- previousError
                active <- active - 1
                if disposed && active = 0 then release ())

    member this.Invoke(index: int, values: int64[]) = this.Invoke(index, values, noBacking)

    /// words points to byteLength consecutive int32 slots, one per logical Wasm byte.
    member this.Invoke(index: int, values: int64[], words: nativeint, byteLength: int) =
        if code.ImportCount <> 0 then invalidOp "Imported calls require a refreshable Wasm memory backing"
        this.Invoke(index, values, fun () -> ValueSome(struct (words, byteLength)))

    interface System.IDisposable with
        member _.Dispose() =
            lock sync (fun () ->
                if not disposed then
                    disposed <- true
                    if active = 0 then release ())

/// Units read from a prepared artifact. `Tier` is the artifact's own tag, so a
/// foreign-tier cache can never be mistaken for a compilation product here.
type private PreparedUnits =
    { Tier: ArtifactTier
      SourceDigest: byte[]
      Chunks: struct (byte[] * int * int)[]
      Size: int }

let private createCompiledCode (validated: WasmIR.Module) (prepared: PreparedUnits option) (policy: EntryPolicy) =
        if isNull (box validated) then nullArg (nameof validated)
        let module' = WasmEngine.Validation.moduleAst validated
        let types = List.toArray module'.Types
        let initialMemoryBytes =
            match module'.Memories with
            | [] -> 0L
            | memory :: _ -> int64 memory.Min * 65536L
        let exports = WasmEngine.Validation.exports validated
        let imports =
            module'.Imports
            |> List.map (fun import ->
                match import.Desc with
                | Wasm.ImportFunc typeIndex ->
                    let signature = types.[typeIndex]
                    struct (import.Module, import.Name, WasmEngine.Validation.boundarySignature signature)
                | _ -> invalidOp "Validated WebAssembly import is not a function")
            |> List.toArray
        let memoryCapacityBytes =
            if validated.UsesMemoryGrow || Array.exists (function ExportDescriptor.Memory _ -> true | _ -> false) exports
            then int64 (memoryMaxPages validated) * 65536L
            else initialMemoryBytes
        let initialGlobals =
            module'.Globals
            |> List.map (fun global' ->
                match global'.Init with
                | [Wasm.I32Const value] -> int64 value
                | _ -> invalidOp "Validated WebAssembly global has an unsupported initializer")
            |> List.toArray
        let initialData =
            module'.Data
            |> List.map (fun segment ->
                match segment.Offset with
                | [Wasm.I32Const offset] -> uint64 (uint32 offset), segment.Init
                | _ -> invalidOp "Validated WebAssembly data has an unsupported offset")
            |> List.toArray
        let typeIds = unitTypeIds types module'
        // WASM_TIER overrides; otherwise a page starts on the baseline tier,
        // as engines do (a module compiles in a tenth of the time and runs
        // within about a fifth of the CPS code; see docs/WASM-ROADMAP.md), and
        // the bounded policy keeps the CPS default of the engine tests.
        let tier =
            match WasmEngine.Baseline.forcedTier (), policy with
            | ValueSome forced, _ -> ValueSome forced
            | ValueNone, EntryPolicy.Page when prepared.IsNone -> ValueSome WasmEngine.Baseline.Tier.Baseline
            | ValueNone, _ -> ValueNone
        let expectedTier = artifactTier tier
        let tierLabel = tierName tier
        match prepared with
        | Some units when units.Tier <> expectedTier ->
            invalidOp (sprintf "Prepared Wasm unit tier %s does not match compilation tier %s"
                          (tagName units.Tier) (tagName expectedTier))
        | _ -> ()
        if Environment.GetEnvironmentVariable "WASM_TIER_TRACE" = "1" then
            eprintfn "[wasm-tier] selected=%s functions=%d source=%s"
                tierLabel typeIds.Length (if prepared.IsSome then "prepared" else "compiled")
        // Tier-up is process-local and opt-in. It needs the baseline tier as
        // its base and a freshly compiled module: a prepared artifact is pure
        // baseline by construction and never promotes.
        let requestedHot = TierUp.readOptions()
        let hot =
            if not requestedHot.Enabled then ValueNone
            elif prepared.IsSome then ValueNone
            else
                match tier with
                | ValueSome WasmEngine.Baseline.Tier.Baseline -> ValueSome requestedHot
                | _ ->
                    invalidOp "WASM_HOT_CALL/WASM_HOT_BACKEDGE require WASM_TIER=baseline and a freshly compiled module"
        let sites =
            if hot.IsSome then WasmEngine.Validation.loopSites validated else Array.empty
        let argumentReserve =
            match hot with
            | ValueSome options when options.BackedgeEnabled ->
                let mutable reserve = 1
                for site in sites do
                    if site.Reachable then
                        let locals = WasmEngine.Validation.loopLocalTypes validated site
                        reserve <- max reserve (2 + locals.Length + site.StackHeight)
                reserve
            | _ -> 1
        // A prepared artifact does not record its frames: assume the limit.
        // Compiled on a thread with the stack of a JIT execution thread, from
        // whichever thread asked: both tiers recurse over structured control.
        let chunks, size, largestFrame =
          onCompileStack (fun () ->
            match tier with
            | ValueSome WasmEngine.Baseline.Tier.Baseline ->
                match prepared with
                | Some units when units.Chunks.Length = typeIds.Length -> units.Chunks, units.Size, MaxNativeFrameBytes
                | Some _ -> invalidOp "Cold Wasm unit count does not match module"
                | None ->
                    // Import units call the same hand-assembled trampoline as
                    // the checked tier, so materialize it only when this module
                    // has imports or exported memory.grow. The lazy keeps its region alive.
                    let importAddr =
                        if module'.Imports.IsEmpty && not (validated.UsesMemoryGrow && Array.exists (function ExportDescriptor.Memory _ -> true | _ -> false) exports) then 0L
                        else
                            let _, _, _, bridge = checkedBuiltins.Value
                            bridge
                    let units, _, largestFrame =
                        match hot with
                        | ValueSome options ->
                            WasmEngine.Baseline.compileUnitsWithHot validated MaxNativeFrameBytes MaxEmittedBytes options
                        | ValueNone ->
                            WasmEngine.Baseline.compileUnits validated MaxNativeFrameBytes MaxEmittedBytes
                    let chunks, size = WasmEngine.Baseline.relocateUnits importAddr units
                    chunks, size, largestFrame
            | _ ->
                let builtins, linkAddr, importAddr =
                    if typeIds.Length = 0 then BuiltinRegistry.empty, 0L, 0L
                    else
                        let _, registry, link, bridge = checkedBuiltins.Value
                        registry, link, bridge
                match prepared with
                | Some units when units.Chunks.Length = typeIds.Length -> units.Chunks, units.Size, MaxNativeFrameBytes
                | Some _ -> invalidOp "Cold Wasm unit count does not match module"
                | None ->
                    if profileCheckedCompilation then checkedUnits true None builtins linkAddr importAddr types typeIds validated
                    else checkedUnits false None builtins linkAddr importAddr types typeIds validated)
        // One nested call: the largest body frame (a tier-up product may use up
        // to TierUpFrameBytes), its outgoing arguments with target, instance and
        // depth, and the return address, saved registers and adapter words.
        let maxParameters = types |> Array.fold (fun n (t: Wasm.FuncType) -> max n t.Params.Length) 0
        let frameBytes = if hot.IsSome then max largestFrame TierUpFrameBytes else largestFrame
        let perCallStackBytes = int64 frameBytes + 8L * int64 (maxParameters + 3) + 128L
        let entries = Array.zeroCreate<CompiledFunc> typeIds.Length
        let region = if size = 0 then None else Some(new Js.Asm.Memory.DualMappedRegion(size))
        let mutable descriptors = 0n
        try
            match region with
            | None -> ()
            | Some mapping ->
                descriptors <- Marshal.AllocHGlobal(typeIds.Length * 16)
                for i = 0 to chunks.Length - 1 do
                    let struct (bytes, body, main) = chunks.[i]
                    let exposed = validated.CallableSignatures.[i].Arity >= 0
                    // A host entry is distinct from the internal body; a
                    // private baseline unit legitimately shares one offset.
                    if exposed && body = main then invalidOp "Cold Wasm host entry overlaps its body"
                    let baseAddr = mapping.Write bytes
                    Marshal.WriteIntPtr(descriptors, i * 16, baseAddr + nativeint body)
                    Marshal.WriteInt64(descriptors, i * 16 + 8, int64 typeIds.[i])
                    if exposed then
                        entries.[i] <- Marshal.GetDelegateForFunctionPointer<CompiledFunc>(baseAddr + nativeint main)
            CompiledCode(region, descriptors, entries, exports, validated.CallableSignatures, imports, validated.UsesMemoryGrow,
                         initialMemoryBytes, memoryCapacityBytes, initialGlobals, initialData,
                         WasmEngine.Validation.initialTable validated, tierLabel,
                         sites, hot, (if hot.IsSome then Some validated else None),
                         argumentReserve, size, policy, perCallStackBytes)
        with _ ->
            Marshal.FreeHGlobal descriptors
            match region with Some r -> (r :> System.IDisposable).Dispose() | None -> ()
            reraise()

/// Instances and module wrappers share a single native mapping.
type CompiledModule internal (code: CompiledCode) =
    let sync = obj()
    let mutable disposed = false

    new(validated: WasmIR.Module) = new CompiledModule(createCompiledCode validated None EntryPolicy.Bounded)
    new(validated: WasmIR.Module, policy: EntryPolicy) = new CompiledModule(createCompiledCode validated None policy)

    member _.ExportCount = code.Exports.Length
    member _.CompilationTier = code.CompilationTier
    member _.ExportAt(index: int) = code.Exports.[index]
    member _.ImportCount = code.ImportCount
    member _.ImportAt(index: int) = code.ImportAt(index)
    member _.ExportedMemoryBytes = code.ExportedMemoryBytes
    member _.UsesExportedMemoryGrow = code.UsesExportedMemoryGrow
    member _.OwnedMemoryBytes = code.OwnedMemoryBytes
    member _.TierUpMode = code.TierUpMode
    member _.TierPublicationCount = code.TierPublicationCount
    member _.TierCallEntryCount(functionIndex: int) = code.TierCallEntryCount functionIndex
    member _.TierBackedgeEntryCount(ordinal: int) = code.TierBackedgeEntryCount ordinal
    member _.TierCallPublished(functionIndex: int) = code.TierCallPublished functionIndex
    member _.TierBackedgePublished(ordinal: int) = code.TierBackedgePublished ordinal
    member _.TierCallAttempted(functionIndex: int) = code.TierCallAttempted functionIndex
    member _.TierBackedgeAttempted(ordinal: int) = code.TierBackedgeAttempted ordinal

    member private _.InstantiateCore(backing, callback) : ValidatedInstance =
        lock sync (fun () ->
            if disposed then raise (System.ObjectDisposedException(nameof CompiledModule))
            code.AddReference()
            try new ValidatedInstance(code, backing, callback)
            with _ ->
                code.Release()
                reraise())

    member this.Instantiate() = this.InstantiateCore(ValueNone, None)
    member this.Instantiate(callback: int -> int64[] -> int64) = this.InstantiateCore(ValueNone, Some callback)

    /// Initialize active segments in a fresh, zeroed JS backing store. byteLength
    /// is the number of int32 slots, not the physical size of the allocation.
    member this.Instantiate(words: nativeint, byteLength: int) =
        this.InstantiateCore(ValueSome(struct (words, byteLength)), None)
    member this.Instantiate(words: nativeint, byteLength: int, callback: int -> int64[] -> int64) =
        this.InstantiateCore(ValueSome(struct (words, byteLength)), Some callback)

    interface System.IDisposable with
        member _.Dispose() =
            lock sync (fun () ->
                if not disposed then
                    disposed <- true
                    code.Release())

// This reader is reached only from the supervisor's Open message. The
// expected digest comes from the host, never from the image or the page.
// Hash the *same stream* we parse; publish nothing until its EOF verifies.
// The header's tier byte must match the tier in force in *this* process: a
// cache produced for the other tier is refused before any code is mapped.
let private readColdUnits (path: string) (expectedDigest: string) =
    let tier = artifactTier (WasmEngine.Baseline.forcedTier ())
    let expectedStamp = artifactStamp tier
    use file = File.OpenRead(path)
    if file.Length > int64 MaxEmittedBytes + 64L * 1024L * 1024L then invalidOp "Oversized cold Wasm artifact"
    use hash = SHA256.Create()
    use stream = new CryptoStream(file, hash, CryptoStreamMode.Read)
    use r = new BinaryReader(stream)
    let header = r.ReadBytes(expectedStamp.Length)
    if header.Length <> expectedStamp.Length then raise (EndOfStreamException())
    if not (header.AsSpan(0, "WASMUNIT2".Length).SequenceEqual("WASMUNIT2"B)) then
        invalidOp "Incompatible cold Wasm compiler version"
    let foundTier =
        match header.["WASMUNIT2".Length] with
        | 1uy -> CpsArtifact
        | 2uy -> BaselineArtifact
        | _ -> invalidOp "Invalid cold Wasm artifact tier"
    if foundTier <> tier then
        invalidOp (sprintf "Cold Wasm artifact tier mismatch (expected %s, found %s)"
                      (tagName tier) (tagName foundTier))
    if not (header.AsSpan().SequenceEqual(expectedStamp)) then
        invalidOp "Incompatible cold Wasm compiler version"
    let sourceDigest = r.ReadBytes(32)
    let count = r.ReadInt32()
    if count < 0 || count > 2000000 then invalidOp "Invalid cold Wasm unit count"
    let chunks = Array.zeroCreate<struct (byte[] * int * int)> count
    let mutable size = 0
    let _, _, link, bridge = checkedBuiltins.Value
    for i = 0 to count - 1 do
        let length, body, main = r.ReadInt32(), r.ReadInt32(), r.ReadInt32()
        // The checked CPS writer always emits distinct internal and host
        // entries. A private baseline unit legitimately shares one offset;
        // createCompiledCode still requires a distinct host entry whenever the
        // signature is host-exposed.
        if length <= 0 || length > MaxEmittedBytes - size ||
           uint body >= uint length || uint main >= uint length ||
           (tier = CpsArtifact && body = main) then
            invalidOp "Invalid cold Wasm body"
        let bytes = r.ReadBytes(length)
        if bytes.Length <> length then raise (EndOfStreamException())
        let n = r.ReadInt32()
        if n < 0 || n > length / 12 then invalidOp "Invalid cold Wasm relocation count"
        let mutable next = 0
        for _ = 1 to n do
            let offset = r.ReadInt32()
            if offset < next || offset > length - 12 then invalidOp "Invalid cold Wasm relocation offset"
            next <- offset + 12
            let symbol = BitConverter.ToInt64(bytes, offset + 2)
            let target =
                if symbol = linkSymbol then link
                elif symbol = importSymbol then bridge
                else invalidOp "Unknown cold Wasm adapter"
            checkAdapterSlot bytes offset symbol
            Buffers.Binary.BinaryPrimitives.WriteInt64LittleEndian(bytes.AsSpan(offset + 2, 8), target)
        chunks.[i] <- struct (bytes, body, main)
        size <- size + length
    if stream.ReadByte() <> -1 || Convert.ToHexString(hash.Hash) <> expectedDigest then
        invalidOp "Cold Wasm artifact digest mismatch"
    { Tier = tier; SourceDigest = sourceDigest; Chunks = chunks; Size = size }

type private ColdUnits =
    | Unlinked of PreparedUnits
    | Linked of CompiledCode

let private coldGate = obj()
let mutable private coldModule : (byte[] * ArtifactTier * ColdUnits ref) option = None

/// The one-document process retains one reference while the host grant lives.
/// This is not an image loader for Wasm/JS: the path and digest are sent on the
/// private supervisor pipe before page execution, not derived from page data.
let installSupervisedColdModule path digest =
    lock coldGate (fun () ->
        if coldModule.IsSome then invalidOp "A supervised cold module is already installed"
        let units = readColdUnits path digest
        let cell = ref (Unlinked units)
        coldModule <- Some(units.SourceDigest, units.Tier, cell)
        { new IDisposable with
            member _.Dispose() =
                lock coldGate (fun () ->
                    match coldModule with
                    | Some (_, _, installed) when obj.ReferenceEquals(installed, cell) ->
                        coldModule <- None
                        match cell.Value with Linked code -> code.Release() | _ -> ()
                    | _ -> ()) })

let tryLoadSupervisedModule (source: byte[]) =
    if isNull DocumentBudget.Current then ValueNone
    else
        let tier = artifactTier (WasmEngine.Baseline.forcedTier ())
        lock coldGate (fun () ->
            match coldModule with
            // The tier is read again at use: switching WASM_TIER inside one
            // process must not let a cache written for another tier satisfy it.
            | Some (key, installedTier, cell) when installedTier = tier && SHA256.HashData(source) = key ->
                let code =
                    match cell.Value with
                    | Linked code -> code
                    | Unlinked units ->
                        let started = System.Diagnostics.Stopwatch.GetTimestamp()
                        let validated = validateCold source |> Result.defaultWith invalidOp
                        let code = createCompiledCode validated (Some units) EntryPolicy.Bounded
                        cell.Value <- Linked code
                        let elapsed = System.Diagnostics.Stopwatch.GetElapsedTime(started, System.Diagnostics.Stopwatch.GetTimestamp()).TotalMilliseconds
                        eprintfn "[engine-vm] consuming prepared Wasm artifact tier=%s units=%d provided_bytes=%d link_ms=%.1f"
                            (tagName units.Tier) units.Chunks.Length units.Size elapsed
                        code
                code.AddReference()
                ValueSome (new CompiledModule(code))
            | _ -> ValueNone)

/// Get exported function names and indices from parsed WASM bytes
let getExports (wasmBytes: byte[]) : (string * int) list =
    let wasmModule = parse wasmBytes
    wasmModule.Exports
    |> List.choose (fun e ->
        match e.Desc with
        | Wasm.ExportFunc i -> Some (e.Name, i)
        | _ -> None)

/// Get function type info: maps funcIdx → FuncType for all defined functions
let getFuncTypes (wasmBytes: byte[]) : Map<int, Wasm.FuncType> =
    let wasmModule = parse wasmBytes
    let numImported = wasmModule.Imports |> List.filter (fun i -> match i.Desc with | Wasm.ImportFunc _ -> true | _ -> false) |> List.length
    wasmModule.Functions
    |> List.mapi (fun i typeIdx ->
        let funcIdx = numImported + i
        let funcType = wasmModule.Types.[typeIdx]
        (funcIdx, funcType))
    |> Map.ofList

/// Get memory requirements from parsed WASM bytes (initial pages)
let getMemoryPages (wasmBytes: byte[]) : int =
    let wasmModule = parse wasmBytes
    match wasmModule.Memories with
    | [] -> 0
    | mem :: _ -> mem.Min

/// Compile WASM file to executable function
let compileWasmFile (jit: JitCompiler) (path: string) (memPtr: int64) : CompiledFunc =
    let bytes = System.IO.File.ReadAllBytes(path)
    compileWasm jit bytes memPtr

// ============================================================================
// Execution
// ============================================================================

/// Run a compiled WASM function with the given context pointer
/// The caller must provide the JS RuntimeContext pointer (e.g. from Js.Runtime.Context.contextPtr)
let run (func: CompiledFunc) (contextPtr: nativeint) : int64 =
    func.Invoke(contextPtr)

// ============================================================================
// Debugging Utilities
// ============================================================================

/// Dump parsed WASM module info
let dumpModule (m: Wasm.Module) =
    printfn "WASM Module:"
    printfn "  Types: %d" m.Types.Length
    printfn "  Imports: %d" m.Imports.Length
    printfn "  Functions: %d" m.Functions.Length
    printfn "  Tables: %d" m.Tables.Length
    printfn "  Memories: %d" m.Memories.Length
    printfn "  Globals: %d" m.Globals.Length
    printfn "  Exports: %d" m.Exports.Length
    printfn "  Code: %d functions" m.Code.Length
    printfn "  Data: %d segments" m.Data.Length
    printfn ""

    printfn "Types:"
    for i, t in List.indexed m.Types do
        let ps = t.Params |> List.map (sprintf "%A") |> String.concat ", "
        let rs = t.Results |> List.map (sprintf "%A") |> String.concat ", "
        printfn "  [%d] (%s) -> (%s)" i ps rs

    printfn ""
    printfn "Exports:"
    for e in m.Exports do
        match e.Desc with
        | Wasm.ExportFunc i -> printfn "  %s -> func[%d]" e.Name i
        | Wasm.ExportTable i -> printfn "  %s -> table[%d]" e.Name i
        | Wasm.ExportMem i -> printfn "  %s -> memory[%d]" e.Name i
        | Wasm.ExportGlobal i -> printfn "  %s -> global[%d]" e.Name i

    printfn ""
    printfn "Functions:"
    for i, code in List.indexed m.Code do
        let numLocals = code.Locals |> List.sumBy (fun l -> l.Count)
        printfn "  [%d] type[%d], %d locals, %d instructions"
            i code.TypeIdx numLocals code.Body.Length

/// Dump IR module
let dumpIR (prog: HL.Module) =
    printfn "IR Module:"
    printfn "Main:"
    printfn "  %s" (HL.prettyPrint prog.Main)
