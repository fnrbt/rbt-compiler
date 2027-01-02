/// WASM Compiler - Main compilation pipeline
/// WASM binary -> Parse -> IR -> LinearCPS -> LowIR -> machine code (Masm)
module WasmEngine.Compile

// Bounded per-invocation Wasm argument and trap slots live on the managed stack.
#nowarn "9"

open System
open System.IO
open System.Security.Cryptography
open System.Runtime.InteropServices
open Microsoft.FSharp.NativeInterop
open Js.Asm
open Js.Asm.BackendInterface
open Js.Asm.Jit
open WasmEngine.Parser
open WasmEngine.ToIR
open WasmEngine.Validation
open WasmEngine.WasmIR
open WasmEngine.TierUp
open Js.IR.Types
// After Js.IR.Types: W32/W64 in emitted code are machine widths.
open Js.Asm.Machine
module Wasm = WasmEngine.Ast
module HL = Js.IR.HighLang
module LowIR = Js.IR.LowIR
module LowCodeGen = Js.IR.LowCodeGen
module Pipeline = Js.IR.Pipeline
module CpsConvert = Js.IR.CpsConvert
module Linearity = Js.IR.Linearity
module LowerToLowIR = Js.IR.LowerToLowIR

[<RequireQualifiedAccess>]
type Trap = OutOfBounds | FuelExhausted | Unreachable | DivideByZero | IntegerOverflow | TableBounds | NullElement | SignatureMismatch | InvalidConversion | CallDepth | UnalignedAtomic | ExpectedSharedMemory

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
[<Literal>]
let private MaxTableSize = 10_000_000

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
    [<DllImport("kernel32", EntryPoint = "GetCurrentThreadStackLimits")>]
    extern void getCurrentThreadStackLimits(nativeint& low, nativeint& high)

/// The bounds of the current thread's stack, queried once per thread.
[<AbstractClass; Sealed>]
type private ThreadStack =
    [<ThreadStatic; DefaultValue>]
    static val mutable private low: nativeint
    static member private Query() =
        try
            if OperatingSystem.IsWindows() then
                let mutable low = 0n
                let mutable high = 0n
                StackNative.getCurrentThreadStackLimits(&low, &high)
                low
            else
                match Js.Asm.Memory.ThreadStack.bounds () with
                | 0L, _ -> -1n
                | low, _ -> nativeint low
        with _ -> -1n
    /// The lowest usable address of this thread's stack, or -1 when unknown.
    static member Low =
        if ThreadStack.low = 0n then ThreadStack.low <- ThreadStack.Query()
        ThreadStack.low

/// How many nested Wasm calls fit below `stackPointer` on this thread when each
/// costs `perCallBytes`, keeping HostStackReserveBytes (at most half the
/// stack) free. Unknown stack bounds allow 1 MiB, about the smallest default
/// thread stack of the platforms.
let private stackDepthAllowance (stackPointer: nativeint) (perCallBytes: int64) =
    let low = ThreadStack.Low
    let available =
        if low <= 0n || stackPointer <= low then 1024L * 1024L
        else int64 stackPointer - int64 low
    // Small stacks (macOS and Windows secondary threads: 0.5-1.5 MiB) keep
    // half for the host instead of a reserve larger than the whole stack.
    let usable = available - min HostStackReserveBytes (available / 2L)
    if usable <= 0L then 0L else min MaxCallDepth (usable / max 64L perCallBytes)

let inline private timed profile (ticks: int64[]) i ([<InlineIfLambda>] run: unit -> 'a) =
    if profile then
        let start = System.Diagnostics.Stopwatch.GetTimestamp()
        let result = run ()
        ticks.[i] <- ticks.[i] + System.Diagnostics.Stopwatch.GetTimestamp() - start
        result
    else run ()

/// The recorded site of an adapter call: StructuredAsm emits `CallAddr` as a
/// fixed Imm64 load (an absolute, position-independent `Imm64` site), so cold
/// artifacts store only the site's position. Only the backend interprets the
/// site; nothing here compares code bytes.
let private adapterSite (offset: int) : Site = { Kind = SiteKind.Imm64; Pos = offset }

/// Check that a recorded adapter site lies in the code and names `target`.
let private checkAdapterSite (bytes: byte[]) (offset: int) (target: int64) =
    if offset < 0 || offset >= bytes.Length ||
       Masm.readSite bytes 0 (adapterSite offset) 0L <> target then
        invalidOp "Invalid Wasm adapter call site"

/// The only external site checked CPS code may carry: an absolute Imm64 call
/// slot naming one of the two fixed adapters.
let private checkAdapterSites (what: string) (bytes: byte[]) linkAddr importAddr (sites: Masm.ExternalSite list) =
    for s in sites do
        if s.Site.Kind <> SiteKind.Imm64 || (s.Target <> linkAddr && s.Target <> importAddr) then
            invalidOp (sprintf "Unexpected external Wasm %srelocation" what)
        checkAdapterSite bytes s.Site.Pos s.Target

/// Point a recorded adapter site at `target` (before the bytes are mapped).
let private retargetAdapterSite (bytes: byte[]) (offset: int) (target: int64) =
    Masm.patchSite bytes 0 (adapterSite offset) 0L target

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
      Sites: Masm.ExternalSite list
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
    let bytes, sites, labels =
        timed profile ticks 4 (fun () -> LowCodeGen.compileProgramToBytesWithSitesAndFrameSizesForEntry backend builtins low false frameObserver (Some root))
    { Bytes = bytes; Sites = sites; Labels = labels; Root = root }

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
    let bytes, sites = compiled.Bytes, compiled.Sites
    if bytes.Length > MaxEmittedBytes - total then invalidOp "WebAssembly native code limit exceeded"
    // Intra-unit branches are already resolved. The only permissible
    // external site is an absolute (Imm64) call slot naming a fixed adapter,
    // filled at emission, so the bytes need no relocation when mapped.
    checkAdapterSites "" bytes linkAddr importAddr sites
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
        let positions = sites |> List.map (fun s -> s.Site.Pos) |> List.sort
        w.Write(positions.Length)
        for pos in positions do w.Write(pos)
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
    let stages = [| "translateValidatedUnit"; "Pipeline.compile"; "Linearity.linearizeProgram"; "LowerToLowIR.lowerProgramWithOptimizationContract"; "LowCodeGen.compileProgramToBytesWithSitesAndFrameSizes" |]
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
            let backend = Js.Asm.Backend.current ()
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

let inline private checkedUnits profile (output: BinaryWriter option) builtins linkAddr importAddr (types: Wasm.FuncType[]) canonical (typeIds: int[]) (validated: WasmIR.Module) =
    WasmEngine.WasmPack.install ()
    let count = validated.CallableSignatures.Length
    if count <> typeIds.Length then invalidOp "Inconsistent Wasm function descriptors"
    let chunks = if output.IsSome then Array.empty else Array.zeroCreate<struct (byte[] * int * int)> count
    let ticks = if profile then Array.zeroCreate 5 else Array.empty
    let started = System.Diagnostics.Stopwatch.GetTimestamp()
    let counters = if profile then processCounters () else struct (0.0, 0.0, 0L)
    let allocated0 = GC.GetTotalAllocatedBytes false
    let units = timed profile ticks 0 (fun () -> ValidatedUnits(validated, types, canonical))
    if units.Count <> count then invalidOp "Inconsistent Wasm function units"
    let workers = min compileWorkers (max 1 count)
    let total, maxFrameBytes =
        if workers = 1 then
            let backend = Js.Asm.Backend.current ()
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

let private unitTypeIds (canonical: int[]) (ast: Wasm.Module) =
    [| for import in ast.Imports do
           match import.Desc with
           | Wasm.ImportFunc t -> yield canonical.[t]
           | Wasm.ImportMem _ -> ()
           | _ -> invalidOp "Unexpected validated import"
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
        typeof<IMasm>.Module.ModuleVersionId.ToByteArray()
        // Native code is target-specific.
        Text.Encoding.ASCII.GetBytes((Abi.current ()).Name) ]

let private tierName (tier: WasmEngine.Baseline.Tier voption) =
    match tier with
    | ValueSome WasmEngine.Baseline.Tier.Baseline -> "baseline"
    | _ -> "cps"

/// Write one unit record in the format `readColdUnits` consumes. Patches name
/// only symbolic adapter targets present in `bytes`; each offset is the
/// recorded adapter call site.
let private writeColdUnit (w: BinaryWriter) (bytes: byte[]) (body: int) (main: int) (patches: struct (int * int64)[]) =
    if bytes.Length <= 0 || uint body >= uint bytes.Length || uint main >= uint bytes.Length then
        invalidOp "Invalid cold Wasm body"
    w.Write(bytes.Length)
    w.Write(body)
    w.Write(main)
    w.Write(bytes)
    w.Write(patches.Length)
    for struct (offset, symbol) in patches do
        if offset < 0 || offset >= bytes.Length then invalidOp "Invalid cold Wasm relocation offset"
        if symbol <> linkSymbol && symbol <> importSymbol then invalidOp "Unknown cold Wasm adapter"
        checkAdapterSite bytes offset symbol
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
    let canonical = canonicalTypeIds types
    let ids = unitTypeIds canonical ast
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
            let importCount = ids.Length - ast.Functions.Length
            WasmEngine.Baseline.compileUnitsTo validated MaxNativeFrameBytes MaxEmittedBytes (fun index unit ->
                let struct (bytes, body, main, patches) = unit
                if patches.Length <> 0 then
                    invalidOp "Baseline units carry no external relocations"
                writeColdUnit w bytes body main patches)
        | _ ->
            let builtins = BuiltinRegistry.fromMap (Map.ofList [InstanceLayout.LinkBuiltin, linkSymbol; InstanceLayout.ImportBuiltin, importSymbol])
            let _, total, _ = checkedUnits profileCheckedCompilation (Some w) builtins linkSymbol importSymbol types canonical ids validated
            total
    let elapsed = System.Diagnostics.Stopwatch.GetElapsedTime(started, System.Diagnostics.Stopwatch.GetTimestamp()).TotalMilliseconds
    eprintfn "[wasm-cold] tier=%s functions=%d emitted_bytes=%d elapsed_ms=%.1f"
        (tagName tag) ids.Length total elapsed

/// Compile HighLang Module to machine code
let compileProgramToMachineCode (backend: IBackend) (jit: JitCompiler) (prog: HL.Module) : nativeint =
    jit.WriteCode(compileProgramBytes BuiltinRegistry.empty backend prog)

/// Compile WASM bytes with test arguments, using a specific memory pointer baked into the IR
let compileWasmWithArgs (jit: JitCompiler) (wasmBytes: byte[]) (testArgs: int64 list) (memPtr: int64) : CompiledFunc =
    let backend = Js.Asm.Backend.current ()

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
    let backend = Js.Asm.Backend.current ()
    let wasmModule = parse wasmBytes
    let irProgram = translateModuleCallable wasmModule memPtr argsPtr
    let addr = compileProgramToMachineCode backend jit irProgram
    Marshal.GetDelegateForFunctionPointer<CompiledFunc>(addr)

/// Process-wide immutable, private builtins used by checked (CPS) code.
///   * import adapter: a JIT function under the checked internal convention
///     (its one call word, the instance, at caller slot 0). It calls the
///     instance's native host bridge, bridge(instance), as an ordinary native
///     call per `Abi` and returns the bridge's result in the JIT result register.
///   * link adapter: tail-jumps to the descriptor entry the caller passed as
///     call word 0, leaving the call words and return address untouched.
let private checkedBuiltins = lazy (
    let import =
        let shadow = Abi.shadowSpace ()
        Array.concat [
            Masm.enterFrame ()
            Masm.load W64 false (Abi.arg 0) (Mem.at Reg.FP (WasmEngine.WasmConvention.callerSlot 0))
            Masm.load W64 false Reg.R0 (Mem.at (Abi.arg 0) InstanceLayout.ImportBridgeOffset)
            Masm.alignSp ()
            (if shadow > 0 then Masm.adjustSp -shadow else [||])
            Masm.callReg Reg.R0
            (if Abi.ret () <> WasmEngine.WasmConvention.result
             then Masm.mov W64 WasmEngine.WasmConvention.result (Abi.ret ()) else [||])
            Masm.leaveFrame ()
            Masm.ret () ]
    let link =
        Array.append
            (Masm.load W64 false Reg.R0 (Mem.at Reg.SP (WasmEngine.WasmConvention.entrySpSlot 0)))
            (Masm.jumpReg Reg.R0)
    let region = new Js.Asm.Memory.DualMappedRegion(4096)
    try
        let importAddr = int64 (region.Write(import))
        let linkAddr = int64 (region.Write(link))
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
    let backend = Js.Asm.Backend.current ()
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
    // WASM_CORE_OPT is default ON for hot tier-up/OSR products (opt-out via WASM_CORE_OPT=0).
    // Calling optimizeBodyForce directly avoids mutating global env vars across worker threads.
    let low =
        if Environment.GetEnvironmentVariable "WASM_CORE_OPT" <> "0" then
            { low with
                Functions =
                    low.Functions
                    |> List.map (fun (f: LowIR.FunDef) ->
                        { f with Body = Js.IR.LowIrToCore.optimizeBodyForce f.Name f.Params f.Body }) }
        else
            low
    let bytes, sites, labels =
        LowCodeGen.compileProgramToBytesWithSitesAndFrameSizesForEntry backend builtins low false frameObserver (Some root)
    checkAdapterSites "tier-up " bytes linkAddr importAddr sites
    let offset =
        match Map.tryFind root labels with
        | Some offset when uint offset < uint bytes.Length -> offset
        | _ -> invalidOp "Missing native Wasm tier-up entry"
    struct (bytes, offset, argumentWords))

/// Both hooks bound translation before building IR. This is compiler work,
/// not the execution charge debited on function entry.
let private canPromote (units: ValidatedUnits) index =
    TierUp.canPromote (units.SizeEstimate index)

let private compileCallUnit (units: ValidatedUnits) (index: int) : struct (byte[] * int * int) voption =
    if not (canPromote units index) then ValueNone
    else ValueSome(compileCpsUnit (units.Translate index) ValueNone false)

/// One speculative OSR compilation keyed by the validated loop site. The
/// side-entry unit is selected by its own label because its `<main>` is a
/// dummy; the snapshot must fit the invocation packet the loader reserved.
let private compileOsrUnit (units: ValidatedUnits) (site: LoopSite) (ordinal: int) (packetWords: int) :
        struct (byte[] * int * int) voption =
    if not (canPromote units site.FunctionIndex) then ValueNone
    else
        match units.TranslateOsrEntry(site, ordinal) with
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
    let instanceSlot = WasmEngine.WasmConvention.instanceSlot
    let preserved = Js.IR.JitConvention.managedPreserved
    // Frame of a main entry: the caller's call words at WasmConvention.callerSlot,
    // the managed-preserved registers at Frame.managedSaveSlot, the caller's
    // EntryRBP in the word below them.
    let savedEntrySlot = Js.IR.JitConvention.Frame.managedSaveSlot preserved.Length
    let heapBase = Js.IR.JitConvention.heapBase
    let allocPtr = Js.IR.JitConvention.allocPtr
    let contextField (offset: int) = Mem.at heapBase (Js.IR.JitConvention.Context.disp offset)
    let fp (disp: int) = Mem.at Reg.FP disp
    let enterWord = Mem.at Reg.R0 (enter.RecordWord * 8 + TierUp.EnterWord * 8)
    chunk.Emit(Masm.enterFrame ())
    chunk.Emit(Masm.push preserved)
    chunk.Emit(Masm.adjustSp -(Abi.roundStack 8))
    chunk.Emit(Masm.load W64 false Reg.R0 (fp instanceSlot))
    chunk.Emit(Masm.load W64 false Reg.R0 (Mem.at Reg.R0 WasmEngine.ToIR.InstanceLayout.HotOffset))
    chunk.Branch(CTest(true, W64, Reg.R0, Rg Reg.R0), through)
    // Fast path once EnterWord > 0: a plain increment avoids a per-call
    // atomic; only the first entry needs the atomic 0 -> 1 decision.
    chunk.Emit(Masm.load W64 false Reg.R1 enterWord)
    chunk.Branch(CTest(true, W64, Reg.R1, Rg Reg.R1), firstEnter)
    chunk.Emit(Masm.alu Add W64 Reg.R1 Reg.R1 (Imm 1L))
    chunk.Emit(Masm.store W64 enterWord Reg.R1)
    chunk.Jump through
    chunk.Label firstEnter
    chunk.Emit(Masm.movImm W64 Reg.R1 1L)
    chunk.Emit(Masm.atomicRmw AAdd W64 Reg.R2 enterWord Reg.R1)
    chunk.Branch(CTest(false, W64, Reg.R2, Rg Reg.R2), through)
    if trace then
        chunk.Emit(Masm.load W64 false Reg.R0 (fp instanceSlot))
        chunk.Emit(Masm.load W64 false Reg.R0 (Mem.at Reg.R0 WasmEngine.ToIR.InstanceLayout.HotHookOffset))
        chunk.Branch(CTest(true, W64, Reg.R0, Rg Reg.R0), through)
        let request =
            (int64 (enter.Kind &&& 3))
            ||| (int64 (enter.FunctionIndex &&& 0x3FFFFFFF) <<< 2)
            ||| (int64 enter.Ordinal <<< 32)
        chunk.Emit(Masm.load W64 false (Abi.arg 0) (fp instanceSlot))
        chunk.Emit(Masm.movImm W64 (Abi.arg 1) request)
        // R13 is managed-preserved (saved above) and dead here.
        chunk.Emit(WasmEngine.WasmConvention.nativeCall Reg.R0 Reg.R13)
    chunk.Label through
    // Pinned registers from the instance, the CPS code's runtime context,
    // then EntryRBP as a main entry sets it.
    chunk.Emit(Masm.load W64 false Reg.R0 (fp instanceSlot))
    chunk.Emit(Masm.load W64 false heapBase (Mem.at Reg.R0 Js.IR.JitConvention.Context.HeapBase))
    chunk.Emit(Masm.load W64 false allocPtr (Mem.at Reg.R0 Js.IR.JitConvention.Context.AllocPtr))
    chunk.Emit(Masm.load W64 false Reg.R0 (contextField Js.IR.JitConvention.Context.EntryRBP))
    chunk.Emit(Masm.store W64 (fp savedEntrySlot) Reg.R0)
    chunk.Emit(Masm.select (CTest(true, W64, Reg.R0, Rg Reg.R0)) W64 Reg.R0 Reg.FP Reg.R0)
    chunk.Emit(Masm.store W64 (contextField Js.IR.JitConvention.Context.EntryRBP) Reg.R0)
    // The copied call words: the body is called with SP aligned as a main
    // entry calls it (any padding sits above the copied words).
    let words = argumentWords + WasmEngine.WasmConvention.headerWords
    let copyBytes = (8 * words + (Abi.current ()).StackAlign - 1) / (Abi.current ()).StackAlign * (Abi.current ()).StackAlign
    chunk.Emit(Masm.alignSp ())
    chunk.Emit(Masm.adjustSp -copyBytes)
    for index in 0 .. words - 1 do
        chunk.Emit(Masm.load W64 false Reg.R0 (fp (WasmEngine.WasmConvention.callerSlot index)))
        chunk.Emit(Masm.store W64 (Mem.at Reg.SP (8 * index)) Reg.R0)
    let callBytes, callSite = Masm.callRel ()
    let callAt = chunk.Position + callSite.Pos
    chunk.Emit callBytes
    // The result register holds the result from here on.
    chunk.Emit(Masm.store W64 (contextField Js.IR.JitConvention.Context.AllocPtr) allocPtr)
    chunk.Emit(Masm.load W64 false Reg.R1 (fp savedEntrySlot))
    chunk.Emit(Masm.store W64 (contextField Js.IR.JitConvention.Context.EntryRBP) Reg.R1)
    for bytes in Js.IR.JitConvention.Frame.restoreManagedPreservedFromBytes Reg.FP do
        chunk.Emit bytes
    chunk.Emit(Masm.leaveFrame ())
    chunk.Emit(Masm.ret ())
    let _, bytes = chunk.Finish()
    // The prefix is prepended to the whole unit image, so the entry lives at
    // `bytes.Length + bodyOffset`; the site is relative, so it does not depend
    // on the mapping base.
    let site = { callSite with Pos = callAt }
    Masm.patchSite bytes 0 site (int64 callAt) (int64 (bytes.Length + bodyOffset))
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
    module Unix = Js.Asm.Memory.Unix

    let private usesMmap = OperatingSystem.IsLinux() || OperatingSystem.IsMacOS()

    let reserve (bytes: int64) : nativeint =
        if bytes <= 0L then 0n
        elif usesMmap then
            let address =
                Unix.mmap(0n, unativeint bytes, Unix.PROT_READ ||| Unix.PROT_WRITE,
                          Unix.MAP_PRIVATE ||| Unix.MAP_ANON_FLAG ||| Unix.MAP_NORESERVE_FLAG, -1, 0L)
            if address = -1n then raise (OutOfMemoryException(sprintf "Cannot reserve %d bytes of WebAssembly memory" bytes))
            address
        else
            let address = NativeMemory.AllocZeroed(unativeint bytes)
            if NativePtr.isNullPtr (NativePtr.ofVoidPtr<byte> address) then
                raise (OutOfMemoryException(sprintf "Cannot allocate %d bytes of WebAssembly memory" bytes))
            NativePtr.toNativeInt (NativePtr.ofVoidPtr<byte> address)

    let release (address: nativeint) (bytes: int64) =
        if address <> 0n then
            if usesMmap then Unix.munmap(address, unativeint bytes) |> ignore
            else NativeMemory.Free(address.ToPointer())

/// One executable region shared by a module and all of its live instances.
/// The module owns the initial reference; each instance owns another.
let private perfMapGate = obj()
let private perfMapEnabled = Environment.GetEnvironmentVariable "WASM_PERF_MAP" = "1"
let private appendPerfMap (lines: string list) =
    if perfMapEnabled && not lines.IsEmpty then
        try
            let path = sprintf "/tmp/perf-%d.map" Environment.ProcessId
            lock perfMapGate (fun () ->
                System.IO.File.AppendAllLines(path, lines))
        with _ -> ()

type internal CompiledCode(region: Js.Asm.Memory.DualMappedRegion option,
                           descriptors: nativeint,
                           entries: CompiledFunc[],
                           exports: ExportDescriptor[],
                           signatures: CallableSignature[],
                           types: Wasm.FuncType[],
                           canonicalTypes: int[],
                           imports: struct (string * string * CallableSignature voption)[],
                           memoryImportIndex: int,
                           hostMemory: Wasm.MemType option,
                           isSharedMemory: bool,
                           usesHostMemoryGrow: bool,
                           initialMemoryBytes: int64,
                           ownedMemoryBytes: int64,
                           initialGlobals: int64[],
                           initialData: (uint64 * byte[])[],
                           passiveData: byte[] option[],
                           initialTable: int[] option,
                           hasTable: bool,
                           tableMax: int option,
                           tier: string,
                           sites: LoopSite[],
                           hot: HotOptions voption,
                           tierUnits: ValidatedUnits option,
                           argumentReserve: int,
                           baselineBytes: int,
                           policy: EntryPolicy,
                           perCallStackBytes: int64,
                           startFunction: int option) =
    let sync = obj()
    let mutable references = 1
    let mutable argumentSlots = 1
    let functionImportCount = imports.Length - (if memoryImportIndex < 0 then 0 else 1)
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
    let mutable spinStop = 0
    do
        if hotEnabled && Environment.GetEnvironmentVariable "WASM_SPIN_TRACE" = "1" then
            let initCall = if hot.Value.CallEnabled then int64 hot.Value.CallThreshold else -1L
            let initBack = if hot.Value.BackedgeEnabled then int64 hot.Value.BackedgeThreshold else -1L
            let prevFunc = Array.create functionCount initCall
            let prevLoop = Array.create loopCount initBack
            let prevFuncEnt = Array.zeroCreate<int64> functionCount
            let prevLoopEnt = Array.zeroCreate<int64> loopCount
            let t = Threading.Thread(Threading.ThreadStart(fun () ->
                let mutable tick = 0
                while Threading.Volatile.Read(&spinStop) = 0 do
                    Threading.Thread.Sleep 1000
                    if Threading.Volatile.Read(&spinStop) = 0 then
                        tick <- tick + 1
                        let fnDeltas = ResizeArray<struct (int * int64)>()
                        let lpDeltas = ResizeArray<struct (int * int * int64)>()
                        let entDeltas = ResizeArray<struct (string * int64)>()
                        for f in 0 .. functionCount - 1 do
                            let recPtr = tierTable + nativeint (TierUp.functionRecordWord f * 8)
                            let cur = Marshal.ReadInt64(recPtr, TierUp.CountdownWord * 8)
                            if cur >= 0L && prevFunc.[f] >= 0L && prevFunc.[f] > cur then
                                fnDeltas.Add(struct (f, prevFunc.[f] - cur))
                            prevFunc.[f] <- cur
                            let ent = Marshal.ReadInt64(recPtr, TierUp.EnterWord * 8)
                            if ent > prevFuncEnt.[f] then
                                entDeltas.Add(struct (sprintf "f%d" f, ent - prevFuncEnt.[f]))
                            prevFuncEnt.[f] <- ent
                        for o in 0 .. loopCount - 1 do
                            let recPtr = tierTable + nativeint (TierUp.loopRecordWord functionCount o * 8)
                            let cur = Marshal.ReadInt64(recPtr, TierUp.CountdownWord * 8)
                            if cur >= 0L && prevLoop.[o] >= 0L && prevLoop.[o] > cur then
                                let s = sites.[o]
                                lpDeltas.Add(struct (s.FunctionIndex, s.SiteId, prevLoop.[o] - cur))
                            prevLoop.[o] <- cur
                            let ent = Marshal.ReadInt64(recPtr, TierUp.EnterWord * 8)
                            if ent > prevLoopEnt.[o] then
                                let s = sites.[o]
                                entDeltas.Add(struct (sprintf "l%d:%d" s.FunctionIndex s.SiteId, ent - prevLoopEnt.[o]))
                            prevLoopEnt.[o] <- ent
                        if fnDeltas.Count > 0 || lpDeltas.Count > 0 || entDeltas.Count > 0 then
                            let topFn =
                                fnDeltas |> Seq.sortByDescending (fun (struct (_, d)) -> d) |> Seq.truncate 10
                                |> Seq.map (fun (struct (f, d)) -> sprintf "%d:%d" f d) |> String.concat " "
                            let topLp =
                                lpDeltas |> Seq.sortByDescending (fun (struct (_, _, d)) -> d) |> Seq.truncate 10
                                |> Seq.map (fun (struct (f, s, d)) -> sprintf "%d@%d:%d" f s d) |> String.concat " "
                            let topEnt =
                                entDeltas |> Seq.sortByDescending (fun (struct (_, d)) -> d) |> Seq.truncate 10
                                |> Seq.map (fun (struct (k, d)) -> sprintf "%s:%d" k d) |> String.concat " "
                            eprintfn "[wasm-spin pid=%d t=%d] calls=[%s] loops=[%s] cps=[%s]"
                                Environment.ProcessId tick topFn topLp topEnt))
            t.IsBackground <- true
            t.Name <- "wasm-spin-trace"
            t.Start()

    let mutable hookDelegate : TierHook = null
    let mutable hookAddress = 0L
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
            match signature with
            | ValueSome fn -> argumentSlots <- max argumentSlots (fn.Arity + 1)
            | ValueNone -> ()
        // OSR snapshots use the invocation packet, so it must hold the
        // largest locals-plus-header-prefix state of any admitted loop.
        argumentSlots <- max argumentSlots argumentReserve
        for descriptor in exports do
            match descriptor with
            | ExportDescriptor.Function _ -> ()
            | ExportDescriptor.Table _ -> ()
            | ExportDescriptor.Memory _ -> ()
        if usesHostMemoryGrow then argumentSlots <- max argumentSlots 2
    let hasPassiveData = Array.exists Option.isSome passiveData

    member _.Entry(index: int) = entries.[index]
    member _.CompilationTier = tier
    member _.Descriptors = descriptors
    member _.Exports = exports
    member _.ImportCount = imports.Length
    member _.ImportAt(index: int) = imports.[index]
    member _.InitialMemoryBytes = initialMemoryBytes
    // Import-section ordinals include the memory; native function indices do not.
    member _.FunctionImportCount = functionImportCount
    member _.ImportSignature(index: int) =
        let ordinal = if memoryImportIndex >= 0 && index >= memoryImportIndex then index + 1 else index
        let struct (_, _, signature) = imports.[ordinal]
        signature.Value
    member _.ImportedMemory = if memoryImportIndex >= 0 then hostMemory else None
    member _.DefinedExportMemory = if memoryImportIndex < 0 then hostMemory else None
    member _.OwnedMemoryBytes = ownedMemoryBytes
    member _.Policy = policy
    /// Native stack of one nested Wasm call at the module's largest frame.
    member _.PerCallStackBytes = perCallStackBytes
    member _.InitialGlobals = initialGlobals
    member _.InitialData = initialData
    member _.PassiveData = passiveData
    member _.HasPassiveData = hasPassiveData
    member _.TableFits = initialTable.IsSome
    member _.InitialTable = initialTable
    member _.HasTable = hasTable
    member _.TableMax = tableMax
    member _.FunctionCount = functionCount
    member _.FindCanonicalTypeId(paramTypes: Wasm.ValType[], resultType: Wasm.ValType voption) =
        let results = match resultType with ValueSome r -> [ r ] | ValueNone -> []
        let paramList = Array.toList paramTypes
        let mutable found = -1
        let mutable i = 0
        while found < 0 && i < types.Length do
            let t = types.[i]
            if t.Params = paramList && t.Results = results then
                found <- canonicalTypes.[i]
            i <- i + 1
        found
    member _.ArgumentSlots = argumentSlots
    member _.CallableSignature index =
        if uint index >= uint signatures.Length then invalidArg (nameof index) "Invalid function index"
        let signature = signatures.[index]
        if signature.Arity < 0 then invalidArg (nameof index) "Function is not exposed"
        signature
    member _.UsesHostMemoryGrow = usesHostMemoryGrow
    member _.IsSharedMemory = isSharedMemory
    member _.StartFunction = startFunction

    // ========================================================================
    // Tier-up: shared table, speculative publication and witnesses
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
                if perfMapEnabled then
                    let kindName = if enter.Kind = 2 then "call" else sprintf "osr_%d" enter.Ordinal
                    appendPerfMap [ sprintf "%x %x wasm_cps_%d_%s" (int64 baseAddress) total enter.FunctionIndex kindName ]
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
                    match tierUnits with
                    | Some units ->
                        let compiled =
                            try compileCallUnit units index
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
                    match tierUnits with
                    | Some units when site.Reachable ->
                        let compiled =
                            try compileOsrUnit units site ordinal argumentReserve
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

    /// Native function pointer of the managed tier hook, called by opted-in
    /// baseline code as an ordinary native call (it aligns the stack itself).
    member this.TierHookAddress =
        lock sync (fun () ->
            if not hotEnabled then 0L
            elif hookAddress <> 0L then hookAddress
            else
                let handler = TierHook(fun instance request -> this.HandleTierHook(instance, request))
                hookDelegate <- handler
                hookAddress <- int64 (Marshal.GetFunctionPointerForDelegate handler)
                hookAddress)

    member _.AddReference() =
        lock sync (fun () ->
            if references = 0 then invalidOp "Compiled WebAssembly code is disposed"
            references <- references + 1)

    member _.Release() =
        lock sync (fun () ->
            references <- references - 1
            if references = 0 then
                Threading.Volatile.Write(&spinStop, 1)
                Threading.Thread.Sleep 50
                Marshal.FreeHGlobal descriptors
                // Speculative products are never unmapped while frames or
                // retained wrappers can reach them; they die with the code.
                for mapped in promoted do (mapped :> System.IDisposable).Dispose()
                promoted.Clear()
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
    | TrapReason.UnalignedAtomic -> raise (WasmTrap Trap.UnalignedAtomic)
    | TrapReason.ExpectedSharedMemory -> raise (WasmTrap Trap.ExpectedSharedMemory)
    | _ -> invalidOp (sprintf "Unexpected native WebAssembly trap %d" reason)

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private AtomicBridgeDelegate = delegate of int * nativeint * int64 * int64 -> int64

let private waitWithTimeout (addr: nativeint) (expected32: int32) (timeoutNs: int64) (checkFull64: (unit -> bool) option) : int64 =
    let mutable result = -1L
    let mutable remaining = timeoutNs
    let startTicks = if timeoutNs > 0L then Diagnostics.Stopwatch.GetTimestamp() else 0L
    while result < 0L do
        let matched =
            match checkFull64 with
            | Some check -> check ()
            | None ->
                let r = &System.Runtime.CompilerServices.Unsafe.AsRef<int32>(addr.ToPointer())
                System.Threading.Volatile.Read(&r) = expected32
        if not matched then
            result <- 1L
        elif remaining = 0L then
            result <- 2L
        else
            let rc = Js.Asm.LinuxIpc.futexWait addr expected32 remaining
            match rc with
            | 0 -> result <- 0L
            | 1 ->
                let stillMatches =
                    match checkFull64 with
                    | Some check -> check ()
                    | None -> false
                if not stillMatches then result <- 1L
            | 2 -> result <- 2L
            | _ -> ()
            if result < 0L && timeoutNs > 0L then
                let elapsedNs = int64 (Diagnostics.Stopwatch.GetElapsedTime(startTicks).TotalNanoseconds)
                remaining <- max 0L (timeoutNs - elapsedNs)
    result

let private atomicBridgeImpl (op: int) (addr: nativeint) (arg1: int64) (arg2: int64) : int64 =
    match op with
    | 0 ->
        let countU32 = uint32 arg1
        if countU32 = 0u then 0L
        else
            let wakeCount = if countU32 > uint32 Int32.MaxValue then Int32.MaxValue else int32 countU32
            int64 (Js.Asm.LinuxIpc.futexWake addr wakeCount)
    | 1 ->
        waitWithTimeout addr (int32 arg1) arg2 None
    | 2 ->
        let check () =
            let r = &System.Runtime.CompilerServices.Unsafe.AsRef<int64>(addr.ToPointer())
            System.Threading.Volatile.Read(&r) = arg1
        waitWithTimeout addr (int32 arg1) arg2 (Some check)
    | _ -> 0L

let private atomicBridgeDelegate = AtomicBridgeDelegate(atomicBridgeImpl)
let private atomicBridgePtr = Marshal.GetFunctionPointerForDelegate(atomicBridgeDelegate)

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private BulkBridgeDelegate = delegate of nativeint * uint64 * uint64 * uint64 -> int64

let private bulkDataSegments = System.Collections.Concurrent.ConcurrentDictionary<nativeint, byte[] option[]>()

let private readLiveMemory (context: nativeint) : struct (nativeint * uint64) =
    let memBase = Marshal.ReadIntPtr(context, InstanceLayout.MemoryOffset)
    let sharedLenPtr = Marshal.ReadIntPtr(context, InstanceLayout.SharedLengthPtrOffset)
    let memLen =
        if sharedLenPtr <> 0n then
            let r = &System.Runtime.CompilerServices.Unsafe.AsRef<int64>(sharedLenPtr.ToPointer())
            uint64 (System.Threading.Volatile.Read(&r))
        else
            uint64 (Marshal.ReadInt64(context, InstanceLayout.MemoryLengthOffset))
    struct (memBase, memLen)

let private bulkBridgeImpl (context: nativeint) (opAndIdx: uint64) (dstAndSrc: uint64) (lenU64: uint64) : int64 =
    let op = int (opAndIdx &&& 0xFFFFFFFFUL)
    let dataIdx = int (opAndIdx >>> 32)
    let dst = uint64 (uint32 dstAndSrc)
    let srcOrVal = uint64 (uint32 (dstAndSrc >>> 32))
    let n = uint64 (uint32 lenU64)
    match op with
    | 0 ->
        let struct (memBase, memLen) = readLiveMemory context
        if dst + n > memLen || srcOrVal + n > memLen then TrapReason.OutOfBounds
        else
            if n > 0UL then
                Buffer.MemoryCopy((memBase + nativeint srcOrVal).ToPointer(), (memBase + nativeint dst).ToPointer(), n, n)
            0L
    | 1 ->
        let struct (memBase, memLen) = readLiveMemory context
        if dst + n > memLen then TrapReason.OutOfBounds
        else
            if n > 0UL then
                NativeMemory.Fill((memBase + nativeint dst).ToPointer(), unativeint n, byte (srcOrVal &&& 0xFFUL))
            0L
    | 2 ->
        let struct (memBase, memLen) = readLiveMemory context
        let segOpt =
            match bulkDataSegments.TryGetValue context with
            | true, arr when uint dataIdx < uint arr.Length -> arr.[dataIdx]
            | _ -> None
        let segBytes = match segOpt with Some b -> b | None -> Array.empty
        let segLen = uint64 segBytes.Length
        if dst + n > memLen || srcOrVal + n > segLen then TrapReason.OutOfBounds
        else
            if n > 0UL then
                Marshal.Copy(segBytes, int srcOrVal, memBase + nativeint dst, int n)
            0L
    | 3 ->
        match bulkDataSegments.TryGetValue context with
        | true, arr when uint dataIdx < uint arr.Length -> arr.[dataIdx] <- None
        | _ -> ()
        0L
    | _ -> TrapReason.OutOfBounds

let private bulkBridgeDelegate = BulkBridgeDelegate(bulkBridgeImpl)
let private bulkBridgePtr = Marshal.GetFunctionPointerForDelegate(bulkBridgeDelegate)

[<Literal>]
let SharedMemoryHeaderBytes = 4096L

/// Modular shared-memory backing (memfd + mmap header+data) so Wasm threads
/// and the JS facade can share a single zeroed mapping without moving on grow.
[<NoComparison; NoEquality>]
type SharedMemoryBacking =
    { Memfd: int
      TotalSize: int64
      HeaderPtr: nativeint
      LengthPtr: nativeint
      DataPtr: nativeint
      OwnsMapping: bool }

let internal allocateSharedBacking (initialPages: int) (maxPages: int) : SharedMemoryBacking =
    let totalSize = SharedMemoryHeaderBytes + (int64 maxPages <<< 16)
    let initialBytes = int64 initialPages <<< 16
    if OperatingSystem.IsLinux() || OperatingSystem.IsMacOS() then
        let fd = Js.Asm.LinuxIpc.createMemfd "wasm-shared" totalSize
        try
            let headerPtr = Js.Asm.LinuxIpc.mmapShared fd totalSize 0L
            let lengthPtr = headerPtr
            let dataPtr = headerPtr + nativeint SharedMemoryHeaderBytes
            Marshal.WriteInt64(lengthPtr, initialBytes)
            Marshal.WriteInt64(headerPtr + 8n, int64 maxPages <<< 16)
            { Memfd = fd
              TotalSize = totalSize
              HeaderPtr = headerPtr
              LengthPtr = lengthPtr
              DataPtr = dataPtr
              OwnsMapping = true }
        with _ ->
            Js.Asm.LinuxIpc.closeFd fd
            reraise()
    else
        let headerPtr = NativePtr.toNativeInt (NativePtr.ofVoidPtr<byte> (NativeMemory.AllocZeroed(unativeint totalSize)))
        let lengthPtr = headerPtr
        let dataPtr = headerPtr + nativeint SharedMemoryHeaderBytes
        Marshal.WriteInt64(lengthPtr, initialBytes)
        Marshal.WriteInt64(headerPtr + 8n, int64 maxPages <<< 16)
        { Memfd = -1
          TotalSize = totalSize
          HeaderPtr = headerPtr
          LengthPtr = lengthPtr
          DataPtr = dataPtr
          OwnsMapping = true }

let internal adoptSharedBacking (memfd: int) (headerPtr: nativeint) (maxPages: int) (ownsMapping: bool) : SharedMemoryBacking =
    let totalSize = SharedMemoryHeaderBytes + (int64 maxPages <<< 16)
    { Memfd = memfd
      TotalSize = totalSize
      HeaderPtr = headerPtr
      LengthPtr = headerPtr
      DataPtr = headerPtr + nativeint SharedMemoryHeaderBytes
      OwnsMapping = ownsMapping }

let internal adoptSharedDescriptorBacking (memfd: int) (headerPtr: nativeint) (lengthPtr: nativeint) (dataPtr: nativeint) (maxPages: int) (ownsMapping: bool) : SharedMemoryBacking =
    let totalSize = SharedMemoryHeaderBytes + (int64 maxPages <<< 16)
    { Memfd = memfd
      TotalSize = totalSize
      HeaderPtr = headerPtr
      LengthPtr = lengthPtr
      DataPtr = dataPtr
      OwnsMapping = ownsMapping }

let internal releaseSharedBacking (backing: SharedMemoryBacking) =
    if backing.OwnsMapping && backing.HeaderPtr <> 0n then
        if OperatingSystem.IsLinux() || OperatingSystem.IsMacOS() then
            Js.Asm.LinuxIpc.munmapShared backing.HeaderPtr backing.TotalSize
            Js.Asm.LinuxIpc.closeFd backing.Memfd
        else
            NativeMemory.Free(backing.HeaderPtr.ToPointer())

let private noBacking () : struct (nativeint * int) voption = ValueNone

/// A realm's logical memory identity. For non-shared memories, the JS holder owns
/// the actual bytes. For shared memories, SharedMemoryBacking owns the fixed
/// memfd+mmap header+data view and ByteLength is read/updated atomically.
[<Sealed>]
type BorrowedMemory(limits: Wasm.MemType, sharedBacking: SharedMemoryBacking option) =
    let maximum = defaultArg limits.Max MaxMemoryPages
    let mutable pages = limits.Min
    let mutable disposed = 0
    do
        if pages < 0 || pages > maximum || maximum > MaxMemoryPages then
            invalidArg (nameof limits) "Invalid Wasm memory limits"
        if limits.Shared && limits.Max.IsNone then
            invalidArg (nameof limits) "Shared Wasm memory requires a maximum"
    let shared =
        if not limits.Shared then None
        else
            match sharedBacking with
            | Some backing -> Some backing
            | None -> Some (allocateSharedBacking pages maximum)

    new(limits: Wasm.MemType) = new BorrowedMemory(limits, None)

    static member FromSharedDescriptor(limits: Wasm.MemType, memfd: int, headerPtr: nativeint, lengthPtr: nativeint, dataPtr: nativeint, ownsMapping: bool) =
        let maximum = defaultArg limits.Max MaxMemoryPages
        let backing = adoptSharedDescriptorBacking memfd headerPtr lengthPtr dataPtr maximum ownsMapping
        new BorrowedMemory(limits, Some backing)

    member _.Shared = limits.Shared
    member _.MaxPages = maximum
    member _.SharedMemfd = match shared with Some s -> s.Memfd | None -> -1
    member _.SharedHeaderPtr = match shared with Some s -> s.HeaderPtr | None -> 0n
    member _.SharedLengthPtr = match shared with Some s -> s.LengthPtr | None -> 0n
    member _.SharedDataPtr = match shared with Some s -> s.DataPtr | None -> 0n
    member internal _.SharedBacking = shared

    member _.ByteLength =
        match shared with
        | Some s ->
            let r = &System.Runtime.CompilerServices.Unsafe.AsRef<int64>(s.LengthPtr.ToPointer())
            System.Threading.Volatile.Read(&r)
        | None -> int64 pages <<< 16

    // Import compatibility uses the current size, not the initial minimum.
    // An absent maximum does not match even a declared maximum of 65536.
    member this.Matches(required: Wasm.MemType) =
        limits.Shared = required.Shared &&
        int (this.ByteLength >>> 16) >= required.Min &&
        match required.Max with
        | None -> true
        | Some bound -> limits.Max.IsSome && maximum <= bound

    member _.GrowTarget(deltaPages: int) =
        if limits.Shared then -1
        elif deltaPages < 0 || deltaPages > maximum - pages then -1
        else pages + deltaPages

    /// Atomic CAS grow on shared header->ByteLength; returns previous page count or -1.
    member _.GrowShared(deltaPages: int) : int =
        match shared with
        | None -> invalidOp "GrowShared called on non-shared Wasm memory"
        | Some s ->
            if deltaPages < 0 then -1
            else
                let r = &System.Runtime.CompilerServices.Unsafe.AsRef<int64>(s.LengthPtr.ToPointer())
                let maxBytes = int64 maximum <<< 16
                let deltaBytes = int64 deltaPages <<< 16
                let mutable doneLoop = false
                let mutable result = -1
                while not doneLoop do
                    let curBytes = System.Threading.Volatile.Read(&r)
                    let curPages = int (curBytes >>> 16)
                    if deltaPages > maximum - curPages then
                        result <- -1
                        doneLoop <- true
                    else
                        let nextBytes = curBytes + deltaBytes
                        if nextBytes > maxBytes then
                            result <- -1
                            doneLoop <- true
                        else
                            let prev = System.Threading.Interlocked.CompareExchange(&r, nextBytes, curBytes)
                            if prev = curBytes then
                                result <- curPages
                                doneLoop <- true
                result

    /// Even grow(0) replaces the buffer. Only the prefix needs copying; the
    /// suffix is already zero and active data must never be replayed on grow.
    member this.Replace(oldWords: nativeint, oldLength: int, newWords: nativeint, newLength: int) =
        if limits.Shared then -1
        elif int64 oldLength <> this.ByteLength || newLength < oldLength
           || (newLength &&& 65535) <> 0 || (newLength >>> 16) > maximum
           || oldWords = newWords || (oldLength <> 0 && oldWords = 0n) || (newLength <> 0 && newWords = 0n) then -1
        else
            if oldLength <> 0 then
                NativeMemory.Copy(oldWords.ToPointer(), newWords.ToPointer(), unativeint oldLength)
            pages <- newLength >>> 16
            oldLength >>> 16

    member private _.Cleanup() =
        if System.Threading.Interlocked.Exchange(&disposed, 1) = 0 then
            match shared with
            | Some s -> releaseSharedBacking s
            | None -> ()

    override this.Finalize() = this.Cleanup()

    interface System.IDisposable with
        member this.Dispose() =
            this.Cleanup()
            System.GC.SuppressFinalize(this)

/// A borrowed backing is supplied only to initialization and to each native
/// invocation. It may move between them; this instance never owns its address.
type ValidatedInstance internal (code: CompiledCode, initialBacking: struct (nativeint * int) voption,
                                 memory: BorrowedMemory option, callback: (int -> int64[] -> int64) option,
                                 externalCallback: (int -> int64[] -> int64) option) =
    let borrowed = memory.IsSome
    let contextSize = Js.IR.RuntimeContextLayout.ContextSize
    let heapSize = 4096
    let sync = obj()
    let mutable allocation = nativeint 0
    let mutable context = nativeint 0
    let mutable ownedMemory = nativeint 0
    let mutable ownedShared : SharedMemoryBacking option = None
    let mutable sharedLengthPtr = nativeint 0
    let mutable globals = nativeint 0
    let mutable tablePtr = nativeint 0
    let mutable tableLength = 0
    let mutable linkTablePtr = code.Descriptors
    let mutable linkTableCapacity = code.FunctionCount
    let mutable ownsLinkTable = false
    let oldLinkTables = ResizeArray<nativeint>()
    let mutable externalFuncCount = 0
    let mutable bridge: CompiledFunc = null
    let mutable extBridge: CompiledFunc = null
    let externalArities = System.Collections.Generic.Dictionary<int, int>()
    let extStubRegions = ResizeArray<Js.Asm.Memory.DualMappedRegion>()
    let mutable requiredArgumentSlots = code.ArgumentSlots
    let mutable currentActiveArgsSlots = 0
    let mutable extArgsPtr = nativeint 0
    let mutable extArgsSlots = 0
    let oldExtArgs = ResizeArray<nativeint>()
    let mutable currentBacking = noBacking
    let mutable callbackError: exn = null
    let mutable active = 0
    let mutable disposed = false
    let lengthSlot () = context + nativeint WasmEngine.ToIR.InstanceLayout.MemoryLengthOffset
    let checkBorrowedMemory (words: nativeint) length =
        let mem = memory.Value
        if mem.Shared then
            // Host refreshes carry the low 32 bits of a possibly stale size.
            // The fixed shared mapping's header is authoritative, even at 4 GiB.
            if words <> mem.SharedDataPtr || int64 (uint32 length) > mem.ByteLength then
                invalidArg (nameof length) "Incorrect shared Wasm memory backing"
        else
            if int64 length <> mem.ByteLength then invalidArg (nameof length) "Incorrect Wasm memory backing length"
            if words = 0n && length <> 0 then nullArg (nameof words)
    let memorySlot () = context + nativeint InstanceLayout.MemoryOffset
    let sharedLengthSlot () = context + nativeint InstanceLayout.SharedLengthPtrOffset
    let bindBacking () =
        match currentBacking () with
        | ValueNone when not borrowed -> ()
        | ValueNone when borrowed && memory.Value.Shared ->
            let mem = memory.Value
            Marshal.WriteInt64(lengthSlot (), mem.ByteLength)
            Marshal.WriteInt64(memorySlot (), int64 mem.SharedDataPtr)
            Marshal.WriteInt64(sharedLengthSlot (), int64 mem.SharedLengthPtr)
        | ValueSome(struct (words, length)) when borrowed ->
            checkBorrowedMemory words length
            let mem = memory.Value
            if mem.Shared then
                Marshal.WriteInt64(lengthSlot (), mem.ByteLength)
                Marshal.WriteInt64(memorySlot (), int64 mem.SharedDataPtr)
                Marshal.WriteInt64(sharedLengthSlot (), int64 mem.SharedLengthPtr)
            else
                // A sibling may have grown the memory since entry or during an import.
                Marshal.WriteInt64(lengthSlot (), int64 length)
                Marshal.WriteInt64(memorySlot (), int64 words)
        | _ -> invalidOp "Wasm instance backing does not match invocation"

    // The stack slots referenced by this context belong to the current entry.
    // No exception may cross the generated code, including a failed refresh.
    let invokeImport (host: int -> int64[] -> int64) (ctx: nativeint) =
        try
            let args = Marshal.ReadIntPtr(ctx, InstanceLayout.ArgsOffset)
            let index = int (Marshal.ReadInt64(args))
            let arity =
                if index = -1 && code.UsesHostMemoryGrow then 1
                else (code.ImportSignature index).Arity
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

    let invokeExternalTable (host: int -> int64[] -> int64) (ctx: nativeint) =
        try
            let args = Marshal.ReadIntPtr(ctx, InstanceLayout.ArgsOffset)
            let callbackIdx = int (Marshal.ReadInt64(args))
            let arity =
                match externalArities.TryGetValue callbackIdx with
                | true, n -> n
                | false, _ -> invalidOp "Invalid external table callback index"
            let argv = if arity = 0 then Array.empty else Array.zeroCreate<int64> arity
            for i = 0 to arity - 1 do
                argv.[i] <- Marshal.ReadInt64(args, (i + 1) * 8)
            if borrowed then Marshal.WriteInt64(memorySlot (), 0L)
            let parent = ImportChain.Context
            let previousDepth = Marshal.ReadInt64(ctx, InstanceLayout.DepthOffset)
            ImportChain.Context <- ctx
            try
                let result = host callbackIdx argv
                bindBacking ()
                result
            finally
                ImportChain.Context <- parent
                Marshal.WriteInt64(ctx, InstanceLayout.DepthOffset, previousDepth)
        with error ->
            callbackError <- error
            Marshal.WriteInt32(Marshal.ReadIntPtr(ctx, InstanceLayout.TrapOffset), int TrapReason.ImportFailure)
            0L

    let release () =
        bridge <- null
        extBridge <- null
        if context <> 0n then bulkDataSegments.TryRemove(context) |> ignore
        if tablePtr <> 0n then Marshal.FreeHGlobal tablePtr; tablePtr <- 0n
        if ownsLinkTable && linkTablePtr <> 0n then Marshal.FreeHGlobal linkTablePtr; linkTablePtr <- 0n
        for p in oldLinkTables do if p <> 0n then Marshal.FreeHGlobal p
        oldLinkTables.Clear()
        if extArgsPtr <> 0n then Marshal.FreeHGlobal extArgsPtr; extArgsPtr <- 0n
        for p in oldExtArgs do if p <> 0n then Marshal.FreeHGlobal p
        oldExtArgs.Clear()
        for r in extStubRegions do (r :> System.IDisposable).Dispose()
        extStubRegions.Clear()
        match ownedShared with
        | Some s -> releaseSharedBacking s
        | None -> LinearMemory.release ownedMemory code.OwnedMemoryBytes
        if globals <> 0n then Marshal.FreeHGlobal globals
        Marshal.FreeHGlobal allocation
        code.Release()

    do
        if code.FunctionImportCount > 0 then
            match callback with
            | Some host when not (isNull (box host)) -> bridge <- CompiledFunc(invokeImport host)
            | _ -> invalidArg (nameof callback) "WebAssembly function imports require a callback"
        elif code.UsesHostMemoryGrow then
            match callback with
            | Some host when not (isNull (box host)) -> bridge <- CompiledFunc(invokeImport host)
            | _ -> bridge <- CompiledFunc(fun _ -> -1L)
        match code.ImportedMemory, memory with
        | Some required, Some supplied when supplied.Matches required -> ()
        | Some _, _ -> invalidArg (nameof memory) "Missing or incompatible Wasm memory import"
        | None, Some _ when code.DefinedExportMemory.IsNone -> invalidArg (nameof memory) "Unexpected Wasm memory"
        | None, Some supplied when not (supplied.Matches code.DefinedExportMemory.Value) ->
            invalidArg (nameof memory) "Incompatible exported Wasm memory"
        | _ -> ()
        match initialBacking with
        | ValueSome(struct (words, length)) -> checkBorrowedMemory words length
        | ValueNone -> ()
        if not code.TableFits then raise (WasmTrap Trap.TableBounds)

    do
        try
            allocation <- Marshal.AllocHGlobal(WasmEngine.ToIR.InstanceLayout.PrefixSize + contextSize + heapSize)
            context <- allocation + nativeint WasmEngine.ToIR.InstanceLayout.PrefixSize
            if not borrowed && (code.OwnedMemoryBytes <> 0L || code.IsSharedMemory) then
                if code.IsSharedMemory then
                    let s = allocateSharedBacking (int (code.InitialMemoryBytes >>> 16)) (int (code.OwnedMemoryBytes >>> 16))
                    ownedShared <- Some s
                    ownedMemory <- s.DataPtr
                    sharedLengthPtr <- s.LengthPtr
                else
                    // A zeroed reservation: growth only exposes a previously inaccessible suffix.
                    ownedMemory <- LinearMemory.reserve code.OwnedMemoryBytes
            elif borrowed && memory.Value.Shared then
                sharedLengthPtr <- memory.Value.SharedLengthPtr
            if code.InitialGlobals.Length <> 0 then
                globals <- Marshal.AllocHGlobal(code.InitialGlobals.Length * 8)
            NativeMemory.Clear(allocation.ToPointer(), unativeint (WasmEngine.ToIR.InstanceLayout.PrefixSize + contextSize + heapSize))
            for i = 0 to code.InitialGlobals.Length - 1 do
                Marshal.WriteInt64(globals + nativeint (i * 8), code.InitialGlobals.[i])
            let struct (dest, length) =
                match memory, initialBacking with
                | Some mem, _ when mem.Shared -> struct (mem.SharedDataPtr, mem.ByteLength)
                | _, ValueSome(struct (p, n)) -> struct (p, int64 n)
                | _, ValueNone -> struct (ownedMemory, code.InitialMemoryBytes)
            // Each active segment checks its whole range before writing. On a
            // later trap earlier segments remain visible in an imported memory.
            for offset, payload in code.InitialData do
                if offset + uint64 payload.Length > uint64 length then raise (WasmTrap Trap.OutOfBounds)
                if payload.Length <> 0 then Marshal.Copy(payload, 0, dest + nativeint offset, payload.Length)
            let heap = context + nativeint contextSize
            Marshal.WriteInt64(context + nativeint Js.IR.JitConvention.Context.AllocPtr, int64 heap)
            Marshal.WriteInt64(context + nativeint Js.IR.JitConvention.Context.AllocEnd, int64 (heap + nativeint heapSize))
            Marshal.WriteInt64(context + nativeint Js.IR.JitConvention.Context.HeapBase, int64 heap)
            Marshal.WriteInt64(context + nativeint WasmEngine.ToIR.InstanceLayout.MemoryOffset, int64 ownedMemory)
            Marshal.WriteInt64(lengthSlot (), length)
            Marshal.WriteIntPtr(context, InstanceLayout.AtomicBridgeOffset, atomicBridgePtr)
            Marshal.WriteIntPtr(context, InstanceLayout.BulkBridgeOffset, bulkBridgePtr)
            Marshal.WriteInt64(sharedLengthSlot (), int64 sharedLengthPtr)
            if code.IsSharedMemory then
                let maxPages =
                    match memory with
                    | Some mem -> int64 mem.MaxPages
                    | None -> code.OwnedMemoryBytes >>> 16
                Marshal.WriteInt64(context, InstanceLayout.SharedMaxPagesOffset, maxPages)
            if code.HasPassiveData then
                bulkDataSegments.[context] <- Array.copy code.PassiveData
            if not (isNull bridge) then
                Marshal.WriteIntPtr(context, InstanceLayout.ImportBridgeOffset, Marshal.GetFunctionPointerForDelegate(bridge))
            match externalCallback with
            | Some host when not (isNull (box host)) ->
                extBridge <- CompiledFunc(invokeExternalTable host)
                Marshal.WriteIntPtr(context, InstanceLayout.ExternalTableBridgeOffset, Marshal.GetFunctionPointerForDelegate(extBridge))
            | _ -> ()
            match code.InitialTable with
            | Some slots ->
                tableLength <- slots.Length
                if slots.Length > 0 then
                    tablePtr <- Marshal.AllocHGlobal(slots.Length * 4)
                    Marshal.Copy(slots, 0, tablePtr, slots.Length)
            | None -> ()
            Marshal.WriteInt64(context + nativeint WasmEngine.ToIR.InstanceLayout.GlobalsOffset, int64 globals)
            Marshal.WriteInt64(context + nativeint WasmEngine.ToIR.InstanceLayout.TableOffset, int64 tablePtr)
            Marshal.WriteInt64(context + nativeint WasmEngine.ToIR.InstanceLayout.TableLengthOffset, int64 tableLength)
            Marshal.WriteIntPtr(context, InstanceLayout.LinkTableOffset, linkTablePtr)
            // Zero for a module that never opted in (the allocation starts
            // cleared), so opted-out baseline code is byte-identical.
            if code.HotEnabled then
                Marshal.WriteInt64(context + nativeint TierUp.HotOffset, code.TierTablePointer)
                Marshal.WriteInt64(context + nativeint TierUp.HotHookOffset, code.TierHookAddress)
        with _ ->
            if context <> 0n then bulkDataSegments.TryRemove(context) |> ignore
            if tablePtr <> nativeint 0 then Marshal.FreeHGlobal tablePtr
            if globals <> nativeint 0 then Marshal.FreeHGlobal globals
            match ownedShared with
            | Some s -> releaseSharedBacking s
            | None -> LinearMemory.release ownedMemory code.OwnedMemoryBytes
            if allocation <> nativeint 0 then Marshal.FreeHGlobal allocation
            reraise()

    member _.Exports = Array.copy code.Exports
    member _.CallableSignature(index: int) = code.CallableSignature index
    member _.TableLength =
        lock sync (fun () ->
            if disposed then raise (System.ObjectDisposedException(nameof ValidatedInstance))
            tableLength)
    member _.TableFunction(index: int) =
        lock sync (fun () ->
            if disposed then raise (System.ObjectDisposedException(nameof ValidatedInstance))
            if uint index >= uint tableLength then raise (WasmTrap Trap.TableBounds)
            let slot = Marshal.ReadInt32(tablePtr, index * 4)
            if slot < 0 || slot >= code.FunctionCount then -1 else slot)
    member _.TableGrow(delta: int) : int =
        lock sync (fun () ->
            if disposed then raise (System.ObjectDisposedException(nameof ValidatedInstance))
            if not code.HasTable then -1
            else
                let effectiveMax = min MaxTableSize (defaultArg code.TableMax MaxTableSize)
                if delta < 0 || uint64 tableLength + uint64 delta > uint64 effectiveMax then -1
                elif delta = 0 then tableLength
                else
                    let oldLen = tableLength
                    let newLen = oldLen + delta
                    let newPtr = Marshal.AllocHGlobal(newLen * 4)
                    if oldLen > 0 && tablePtr <> 0n then
                        Buffer.MemoryCopy(tablePtr.ToPointer(), newPtr.ToPointer(), uint64 newLen * 4UL, uint64 oldLen * 4UL)
                    for i = oldLen to newLen - 1 do
                        Marshal.WriteInt32(newPtr, i * 4, -1)
                    let oldPtr = tablePtr
                    tablePtr <- newPtr
                    tableLength <- newLen
                    Marshal.WriteInt64(context + nativeint WasmEngine.ToIR.InstanceLayout.TableOffset, int64 tablePtr)
                    Marshal.WriteInt64(context + nativeint WasmEngine.ToIR.InstanceLayout.TableLengthOffset, int64 tableLength)
                    if oldPtr <> 0n then Marshal.FreeHGlobal oldPtr
                    oldLen)
    member _.TableSetLocal(slot: int, funcIndex: int) : int =
        lock sync (fun () ->
            if disposed then raise (System.ObjectDisposedException(nameof ValidatedInstance))
            if uint slot >= uint tableLength then -7
            elif funcIndex <> -1 && uint funcIndex >= uint code.FunctionCount then -1
            else
                Marshal.WriteInt32(tablePtr, slot * 4, funcIndex)
                0)
    member _.AddExternalTableFunction(paramTypes: Wasm.ValType[], resultType: Wasm.ValType voption, callbackIndex: int) : int =
        lock sync (fun () ->
            if disposed then raise (System.ObjectDisposedException(nameof ValidatedInstance))
            if isNull extBridge then invalidOp "External table functions require an externalCallback on the instance"
            if isNull paramTypes then nullArg (nameof paramTypes)
            if callbackIndex < 0 then invalidArg (nameof callbackIndex) "callbackIndex must be non-negative"
            let canonicalTypeId = code.FindCanonicalTypeId(paramTypes, resultType)
            let neededSlots = paramTypes.Length + 1
            if neededSlots > requiredArgumentSlots then
                requiredArgumentSlots <- neededSlots
            if active > 0 && requiredArgumentSlots > currentActiveArgsSlots then
                let newArgsPtr = Marshal.AllocHGlobal(requiredArgumentSlots * 8)
                if extArgsPtr <> 0n then oldExtArgs.Add extArgsPtr
                extArgsPtr <- newArgsPtr
                extArgsSlots <- requiredArgumentSlots
                currentActiveArgsSlots <- requiredArgumentSlots
                Marshal.WriteIntPtr(context, InstanceLayout.ArgsOffset, extArgsPtr)
            let charge = 1 + paramTypes.Length
            let stubBytes = WasmEngine.Baseline.emitExternalTableStub charge callbackIndex paramTypes resultType
            let region =
                if extStubRegions.Count > 0 then
                    let last = extStubRegions.[extStubRegions.Count - 1]
                    let align = Js.Asm.Memory.codeAlignment ()
                    let start = (last.Position + align - 1) / align * align
                    if start + stubBytes.Length <= last.Size then last
                    else
                        let r = new Js.Asm.Memory.DualMappedRegion(max 4096 stubBytes.Length)
                        extStubRegions.Add r
                        r
                else
                    let r = new Js.Asm.Memory.DualMappedRegion(max 4096 stubBytes.Length)
                    extStubRegions.Add r
                    r
            let stubAddr = region.Write stubBytes
            let descIdx = code.FunctionCount + externalFuncCount
            if not ownsLinkTable || descIdx >= linkTableCapacity then
                let newCap = max (max 8 (linkTableCapacity * 2)) (descIdx + 1)
                let newLinkPtr = Marshal.AllocHGlobal(newCap * 16)
                if descIdx > 0 && linkTablePtr <> 0n then
                    Buffer.MemoryCopy(linkTablePtr.ToPointer(), newLinkPtr.ToPointer(), uint64 newCap * 16UL, uint64 descIdx * 16UL)
                if ownsLinkTable && linkTablePtr <> 0n then
                    oldLinkTables.Add linkTablePtr
                linkTablePtr <- newLinkPtr
                linkTableCapacity <- newCap
                ownsLinkTable <- true
                Marshal.WriteIntPtr(context, InstanceLayout.LinkTableOffset, linkTablePtr)
            Marshal.WriteIntPtr(linkTablePtr, descIdx * 16, stubAddr)
            Marshal.WriteInt64(linkTablePtr, descIdx * 16 + 8, int64 canonicalTypeId)
            externalArities.[callbackIndex] <- paramTypes.Length
            externalFuncCount <- externalFuncCount + 1
            descIdx)
    member _.TableSetExternal(slot: int, descIdx: int) : int =
        lock sync (fun () ->
            if disposed then raise (System.ObjectDisposedException(nameof ValidatedInstance))
            if uint slot >= uint tableLength then -7
            elif descIdx < code.FunctionCount || descIdx >= code.FunctionCount + externalFuncCount then -1
            else
                Marshal.WriteInt32(tablePtr, slot * 4, descIdx)
                0)
    member _.HasExternalTable = externalFuncCount > 0
    member _.TierUpMode = code.TierUpMode
    member _.TierPublicationCount = code.TierPublicationCount
    member _.TierCallEntryCount(functionIndex: int) = code.TierCallEntryCount functionIndex
    member _.TierBackedgeEntryCount(ordinal: int) = code.TierBackedgeEntryCount ordinal
    member _.TierCallPublished(functionIndex: int) = code.TierCallPublished functionIndex
    member _.TierBackedgePublished(ordinal: int) = code.TierBackedgePublished ordinal
    member _.TierCallAttempted(functionIndex: int) = code.TierCallAttempted functionIndex
    member _.TierBackedgeAttempted(ordinal: int) = code.TierBackedgeAttempted ordinal

    member _.BorrowedMemory = memory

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
            let slotCount = requiredArgumentSlots
            let trap = NativePtr.stackalloc<int64> (1 + slotCount) |> NativePtr.toNativeInt
            let args = trap + 8n
            Marshal.WriteInt64(args, int64 index)
            Marshal.Copy(values, 0, args + 8n, values.Length)
            Marshal.WriteInt64(trap, 0L)
            let parent = ImportChain.Context
            let previousArgs = Marshal.ReadIntPtr(context, InstanceLayout.ArgsOffset)
            let previousTrap = Marshal.ReadIntPtr(context, InstanceLayout.TrapOffset)
            let previousDepth = Marshal.ReadInt64(context, InstanceLayout.DepthOffset)
            let previousActiveArgsSlots = currentActiveArgsSlots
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
            currentActiveArgsSlots <- slotCount
            callbackError <- null
            currentBacking <- refresh
            active <- active + 1
            try
                bindBacking ()
                let result = (code.Entry index).Invoke(context)
                System.GC.KeepAlive(bridge)
                System.GC.KeepAlive(extBridge)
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
                currentActiveArgsSlots <- previousActiveArgsSlots
                if previousArgs <> 0n && extArgsPtr <> 0n && previousActiveArgsSlots < extArgsSlots then
                    Marshal.WriteIntPtr(context, InstanceLayout.ArgsOffset, extArgsPtr)
                    currentActiveArgsSlots <- extArgsSlots
                else
                    Marshal.WriteIntPtr(context, InstanceLayout.ArgsOffset, previousArgs)
                Marshal.WriteIntPtr(context, InstanceLayout.TrapOffset, previousTrap)
                if borrowed then Marshal.WriteInt64(memorySlot (), 0L)
                currentBacking <- previousRefresh
                callbackError <- previousError
                active <- active - 1
                if disposed && active = 0 then release ())

    member this.Invoke(index: int, values: int64[]) = this.Invoke(index, values, noBacking)

    /// words points to byteLength consecutive bytes.
    member this.Invoke(index: int, values: int64[], words: nativeint, byteLength: int) =
        if code.FunctionImportCount <> 0 || code.UsesHostMemoryGrow then
            invalidOp "Host calls require a refreshable Wasm memory backing"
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

// Every hot entry and OSR site can synchronously translate the containing
// function. Bound aggregate speculative work before emitting probes: even
// probes that never fire cost code and a countdown on every taken edge.
let private withinPageTierBudget (validated: WasmIR.Module) =
    let work = validated.CompilationWork
    let mutable remaining = int64 TierUp.MaxSpeculativeWork
    let mutable i = 0
    while i < work.Length && remaining >= 0L do
        let entries = 1L + int64 validated.LoopSitesByFunction.[i].Length
        remaining <- remaining - int64 work.[i] * entries
        i <- i + 1
    remaining >= 0L

let private createCompiledCode (validated: WasmIR.Module) (prepared: PreparedUnits option) (policy: EntryPolicy) =
        if isNull (box validated) then nullArg (nameof validated)
        let module' = WasmEngine.Validation.moduleAst validated
        let types = List.toArray module'.Types
        let initialMemoryBytes =
            match validated.Memory with
            | None -> 0L
            | Some memory -> int64 memory.Min * 65536L
        let hostMemory = if validated.HostMemory then validated.Memory else None
        let usesHostMemoryGrow = validated.HostMemory && validated.UsesMemoryGrow && not validated.IsSharedMemory
        let exports = WasmEngine.Validation.exports validated
        let imports =
            module'.Imports
            |> List.map (fun import ->
                match import.Desc with
                | Wasm.ImportFunc typeIndex ->
                    let signature = types.[typeIndex]
                    struct (import.Module, import.Name, ValueSome (WasmEngine.Validation.boundarySignature signature))
                | Wasm.ImportMem _ -> struct (import.Module, import.Name, ValueNone)
                | _ -> invalidOp "Unexpected validated import")
            |> List.toArray
        let ownedMemoryBytes =
            if validated.MemoryImportIndex >= 0 then 0L
            elif validated.IsSharedMemory then int64 (memoryMaxPages validated) * 65536L
            elif validated.UsesMemoryGrow && not validated.HostMemory then int64 (memoryMaxPages validated) * 65536L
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
            |> List.choose (fun segment ->
                match segment.Offset with
                | Some [Wasm.I32Const offset] -> Some (uint64 (uint32 offset), segment.Init)
                | Some _ -> invalidOp "Validated WebAssembly data has an unsupported offset"
                | None -> None)
            |> List.toArray
        let passiveData =
            module'.Data
            |> List.map (fun segment ->
                match segment.Offset with
                | None -> Some segment.Init
                | Some _ -> None)
            |> List.toArray
        let canonical = canonicalTypeIds types
        let typeIds = unitTypeIds canonical module'
        // WASM_TIER overrides; otherwise a page starts on the baseline tier,
        // as engines do (a module compiles in a tenth of the time and runs
        // within about a fifth of the CPS code; see docs/WASM-ROADMAP.md), and
        // the bounded policy keeps the CPS default of the engine tests.
        let forced = WasmEngine.Baseline.forcedTier ()
        let automatic = forced.IsNone && policy = EntryPolicy.Page && prepared.IsNone
        let tier = if automatic then ValueSome WasmEngine.Baseline.Tier.Baseline else forced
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
        // An explicit baseline is a diagnostic control. Prepared artifacts
        // contain no probes and must not be linked as if they did.
        let requestedHot = TierUp.readOptions (automatic && withinPageTierBudget validated)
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
                    if site.Reachable && TierUp.canPromote validated.CompilationWork.[site.FunctionIndex] then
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
                    // has function imports or host memory.grow.
                    let importAddr =
                        if imports.Length = (if validated.MemoryImportIndex >= 0 then 1 else 0) && not usesHostMemoryGrow then 0L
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
                    if profileCheckedCompilation then checkedUnits true None builtins linkAddr importAddr types canonical typeIds validated
                    else checkedUnits false None builtins linkAddr importAddr types canonical typeIds validated)
        // One nested call: the largest body frame (a tier-up product may use up
        // to TierUpFrameBytes), its outgoing arguments with target, instance and
        // depth, and the return address, saved registers and adapter words.
        let maxParameters = types |> Array.fold (fun n (t: Wasm.FuncType) -> max n t.Params.Length) 0
        let frameBytes = if hot.IsSome then max largestFrame TierUpFrameBytes else largestFrame
        let perCallStackBytes = int64 frameBytes + 8L * int64 (maxParameters + 3) + 128L
        let entries = Array.zeroCreate<CompiledFunc> typeIds.Length
        // Each unit starts at the target's code alignment (AArch64: 16).
        let padding = chunks.Length * (Js.Asm.Memory.codeAlignment () - 1)
        let region = if size = 0 then None else Some(new Js.Asm.Memory.DualMappedRegion(size + padding))
        let mutable descriptors = 0n
        try
            match region with
            | None -> ()
            | Some mapping ->
                descriptors <- Marshal.AllocHGlobal(typeIds.Length * 16)
                let perfLines = if perfMapEnabled then ResizeArray<string>(chunks.Length) else null
                for i = 0 to chunks.Length - 1 do
                    let struct (bytes, body, main) = chunks.[i]
                    let exposed = validated.CallableSignatures.[i].Arity >= 0
                    // A host entry is distinct from the internal body; a
                    // private baseline unit legitimately shares one offset.
                    if exposed && body = main then invalidOp "Cold Wasm host entry overlaps its body"
                    let baseAddr = mapping.Write bytes
                    if perfMapEnabled then
                        perfLines.Add(sprintf "%x %x wasm_%s_%d" (int64 baseAddr) bytes.Length tierLabel i)
                    Marshal.WriteIntPtr(descriptors, i * 16, baseAddr + nativeint body)
                    Marshal.WriteInt64(descriptors, i * 16 + 8, int64 typeIds.[i])
                    if exposed then
                        entries.[i] <- Marshal.GetDelegateForFunctionPointer<CompiledFunc>(baseAddr + nativeint main)
                if perfMapEnabled && perfLines.Count > 0 then
                    appendPerfMap (Seq.toList perfLines)
            let hasTable = not module'.Tables.IsEmpty
            let tableMax = match module'.Tables with t :: _ -> t.Limits.Max | [] -> None
            let tierUnits = if hot.IsSome then Some(ValidatedUnits(validated, types, canonical)) else None
            CompiledCode(region, descriptors, entries, exports, validated.CallableSignatures, types, canonical, imports,
                         validated.MemoryImportIndex, hostMemory, validated.IsSharedMemory, usesHostMemoryGrow,
                         initialMemoryBytes, ownedMemoryBytes, initialGlobals, initialData, passiveData,
                         WasmEngine.Validation.initialTable validated, hasTable, tableMax, tierLabel,
                         sites, hot, tierUnits,
                         argumentReserve, size, policy, perCallStackBytes, module'.Start)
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
    member _.FunctionImportCount = code.FunctionImportCount
    member _.DefinedExportMemory = code.DefinedExportMemory
    member _.ImportedMemory = code.ImportedMemory
    member _.IsSharedMemory = code.IsSharedMemory
    member _.UsesHostMemoryGrow = code.UsesHostMemoryGrow
    member _.StartFunction = code.StartFunction
    member _.OwnedMemoryBytes = code.OwnedMemoryBytes
    member _.HasTable = code.HasTable
    member _.TableMax = code.TableMax
    member _.TierUpMode = code.TierUpMode
    member _.TierPublicationCount = code.TierPublicationCount
    member _.TierCallEntryCount(functionIndex: int) = code.TierCallEntryCount functionIndex
    member _.TierBackedgeEntryCount(ordinal: int) = code.TierBackedgeEntryCount ordinal
    member _.TierCallPublished(functionIndex: int) = code.TierCallPublished functionIndex
    member _.TierBackedgePublished(ordinal: int) = code.TierBackedgePublished ordinal
    member _.TierCallAttempted(functionIndex: int) = code.TierCallAttempted functionIndex
    member _.TierBackedgeAttempted(ordinal: int) = code.TierBackedgeAttempted ordinal

    member private _.InstantiateCore(backing, memory, callback, externalCallback) : ValidatedInstance =
        lock sync (fun () ->
            if disposed then raise (System.ObjectDisposedException(nameof CompiledModule))
            code.AddReference()
            try new ValidatedInstance(code, backing, memory, callback, externalCallback)
            with _ ->
                code.Release()
                reraise())

    member this.Instantiate() = this.InstantiateCore(ValueNone, None, None, None)
    member this.Instantiate(callback: int -> int64[] -> int64) = this.InstantiateCore(ValueNone, None, Some callback, None)
    member this.Instantiate(callback: (int -> int64[] -> int64) option, externalCallback: (int -> int64[] -> int64) option) =
        this.InstantiateCore(ValueNone, None, callback, externalCallback)

    /// Instantiate with a shared BorrowedMemory (either for an imported shared
    /// memory or to adopt an exported shared memory).
    member this.Instantiate(sharedMemory: BorrowedMemory, ?callback: int -> int64[] -> int64, ?externalCallback: int -> int64[] -> int64) =
        if not sharedMemory.Shared then invalidArg (nameof sharedMemory) "Expected a shared Wasm memory"
        this.InstantiateCore(ValueNone, Some sharedMemory, callback, externalCallback)

    /// A fresh export gets a new identity. Importers must supply the existing
    /// identity with a freshly borrowed address, never a copy of its contents.
    member this.Instantiate(words: nativeint, byteLength: int, ?callback: int -> int64[] -> int64, ?importedMemory: BorrowedMemory, ?externalCallback: int -> int64[] -> int64) =
        let memory =
            match importedMemory, code.DefinedExportMemory with
            | None, Some limits -> Some (BorrowedMemory limits)
            | Some _, Some _ -> invalidArg (nameof importedMemory) "Cannot replace a defined memory"
            | _ -> importedMemory
        if memory.IsNone then invalidArg (nameof words) "No Wasm memory to bind"
        this.InstantiateCore(ValueSome(struct (words, byteLength)), memory, callback, externalCallback)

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
        if n < 0 || n > length / 4 then invalidOp "Invalid cold Wasm relocation count"
        let mutable next = 0
        for _ = 1 to n do
            let offset = r.ReadInt32()
            if offset < next || offset >= length then invalidOp "Invalid cold Wasm relocation offset"
            next <- offset + 1
            let symbol = Masm.readSite bytes 0 (adapterSite offset) 0L
            let target =
                if symbol = linkSymbol then link
                elif symbol = importSymbol then bridge
                else invalidOp "Unknown cold Wasm adapter"
            retargetAdapterSite bytes offset target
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
    | mem :: _ -> mem.Min
    | [] ->
        wasmModule.Imports
        |> List.tryPick (fun import -> match import.Desc with Wasm.ImportMem mem -> Some mem.Min | _ -> None)
        |> Option.defaultValue 0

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
