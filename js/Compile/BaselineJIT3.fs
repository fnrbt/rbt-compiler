module Js.Compile.BaselineJIT3

open Js.Asm.BackendInterface
open Js.Asm.Encoding
open Js.Asm.Jit
open Js.Asm.X64Codec
open Js.IR.Ident
open Js.IR.Types
open Js.IR.FrameState
open Js.Lang.Ast
open System
open System.Collections.Generic
open System.Runtime.InteropServices

exception BaselineV3NotYetImplemented of string

type EntryKind =
    | Script
    | Module
    | FunctionBody

type LocalSlot = int
type CaptureSlot = int

type BindingRef =
    | Local of LocalSlot
    | Capture of CaptureSlot
    | Global of string

type ThisBinding =
    | IncomingThisArg
    | ScriptGlobalThis
    | NoThisBinding

type CaptureCellKind =
    | ByValue
    | ByBox

type CaptureBinding = {
    Name: string
    Slot: CaptureSlot
    CellKind: CaptureCellKind
}

type FlatEnvLayout = {
    Captures: CaptureBinding list
}

type ICSlotKind =
    | NamedGet
    | NamedSet
    | ElemGet
    | ElemSet
    | Call
    | Construct

type ICSite = {
    Id: int
    Kind: ICSlotKind
    NameHint: string option
    ICAddr: int64 option
    PropHash: int64 option
}

type FunctionCompilePlan = {
    Parameters: string list
    LocalNames: string list
    MutableLocals: Set<string>
    NeedsBoxing: Set<string>
    EnvLayout: FlatEnvLayout
    ThisBinding: ThisBinding
}

type ScopeLayout = {
    Locals: Map<string, LocalSlot>
    Captures: Map<string, CaptureSlot>
    CaptureKinds: Map<string, CaptureCellKind>
    LocalRootDisps: int list
}

type JumpTarget = {
    Patches: ResizeArray<int>
    UnwindDepth: int
}

type LoopControl = {
    BreakTarget: JumpTarget
    ContinueTarget: JumpTarget
}

type LabelTarget = {
    BreakTarget: JumpTarget
    ContinueTarget: JumpTarget option
}

type ActiveUnwindRegion = {
    HasExceptionHandler: bool
    FinallyCleanup: Stmt list option
}

type CompilerState = {
    Jit: JitCompiler
    Builtins: BuiltinRegistry
    EntryKind: EntryKind
    IsAsyncFunction: bool
    CurrentFunctionName: string option
    CurrentFunctionIndex: int option
    CurrentParameters: string list
    Scope: ScopeLayout
    ScriptGlobals: Set<string>
    JsEvalStackCapacity: int
    JsEvalStackDepth: int
    HasTos: bool
    HasNext: bool
    CanonicalPhysicalEvalSlots: Set<int>
    ThisBindings: ThisBinding list
    MutableLocals: Set<string>
    NeedsBoxing: Set<string>
    LabelCounter: int
    ICSites: ResizeArray<ICSite>
    Labels: Map<string, LabelTarget>
    PendingLabel: string option
    BreakStack: JumpTarget list
    ThrowStack: ResizeArray<int> list
    ActiveExceptionHandlers: int
    ActiveFinallyCleanups: Stmt list list
    ActiveUnwindRegions: ActiveUnwindRegion list
    LoopStack: LoopControl list
    AddrPatches: ResizeArray<Js.Asm.StructuredAsm.AddrPatch>
}

type CompileResult = {
    Code: byte[]
    LabelOffsets: Map<string, int>
    AddrPatches: Js.Asm.StructuredAsm.AddrPatch list
}

type private CompiledFunctionInfo = {
    FuncIdxSmiBits: int64
    NameBits: int64
    Plan: FunctionCompilePlan
}

type private DeferredFunctionCompileInfo = {
    Parent: CompilerState
    Plan: FunctionCompilePlan
    NameOpt: string option
    Parameters: string list
    IsAsync: bool
    Body: Stmt list
}

let private baselineV3ActivationStubsEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LAZY_THRESHOLD") = "0"

let mutable private safepointRootCopyStubAddr = 0L
let mutable private safepointRootRestoreStubAddr = 0L
let mutable private threadedSelfTestHasRun = false
let mutable private threadedLoadNameToRsiWordAddr = 0L

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private ThreadedSelfTestDelegate = delegate of unit -> int64

type private ThreadedEmitter = {
    Buffer: CodeBuffer
    AddrPatches: ResizeArray<Js.Asm.StructuredAsm.AddrPatch>
}

let private createThreadedEmitter (capacity: int) =
    { Buffer = CodeBuffer(capacity)
      AddrPatches = ResizeArray() }

let private emitThreadedCallAddr (emitter: ThreadedEmitter) (target: int64) =
    let patchOffset = emitter.Buffer.Position + 1
    emitter.Buffer.Emit(X64.callRel32 0)
    emitter.AddrPatches.Add({ Offset = patchOffset; Target = target })

let private emitThreadedCallAddrWithPatches (patches: ResizeArray<Js.Asm.StructuredAsm.AddrPatch>) (buf: CodeBuffer) (target: int64) =
    let patchOffset = buf.Position + 1
    buf.Emit(X64.callRel32 0)
    patches.Add({ Offset = patchOffset; Target = target })

let private emitThreadedU8 (emitter: ThreadedEmitter) (value: byte) =
    emitter.Buffer.Emit([| value |])

let private emitThreadedU16 (emitter: ThreadedEmitter) (value: uint16) =
    emitter.Buffer.Emit(BitConverter.GetBytes(value))

let private emitThreadedI32 (emitter: ThreadedEmitter) (value: int32) =
    emitter.Buffer.Emit(BitConverter.GetBytes(value))

let private emitThreadedI64 (emitter: ThreadedEmitter) (value: int64) =
    emitter.Buffer.Emit(BitConverter.GetBytes(value))

let private emitThreadedCallIndirectAddr (buf: CodeBuffer) (target: int64) =
    buf.Emit(X64.movImm64 Reg.R11 (uint64 target))
    buf.Emit(X64.callReg Reg.R11)

let private compileThreadedAddI32ToRaxWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    // Subroutine-threaded word convention: pop native return address, read
    // inline operands, push advanced return address, then ret to next word.
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.R11 Reg.R10 0)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R11)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private runThreadedEmitterSelfTest (jit: JitCompiler) =
    if not threadedSelfTestHasRun && System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_THREADED_SELFTEST") = "1" then
        threadedSelfTestHasRun <- true
        let wordAddr = compileThreadedAddI32ToRaxWord jit
        let emitter = createThreadedEmitter 32
        emitter.Buffer.Emit(X64.movImm64 Reg.RAX 10UL)
        emitThreadedCallAddr emitter wordAddr
        emitThreadedI32 emitter 32
        emitter.Buffer.Emit(X64.ret())
        let addr = jit.WriteCodeWithPatches(emitter.Buffer.ToArray(), List.ofSeq emitter.AddrPatches)
        let del = Marshal.GetDelegateForFunctionPointer<ThreadedSelfTestDelegate>(addr)
        let result = del.Invoke()
        if result <> 42L then
            failwithf "B3 threaded emitter self-test failed: expected 42, got %d" result
        eprintfn "[blv3-threaded] self-test passed word=0x%X code=0x%X" wordAddr addr

let private compileActivationStub (jit: JitCompiler) (ftIdx: int) (actualAddr: int64) =
    let buf = CodeBuffer()
    let ftSlotAddr = int64 (Js.Runtime.FuncTable.baseAddress()) + int64 (ftIdx * 8)
    let activationCounterAddr = int64 (Js.Runtime.FuncTable.activationCountAddress())
    buf.Emit(X64.movImm64 Reg.R11 (uint64 ftSlotAddr))
    buf.Emit(X64.movImm64 Reg.RAX (uint64 actualAddr))
    buf.Emit(movMemReg Reg.R11 Reg.RAX)
    buf.Emit(X64.movImm64 Reg.R11 (uint64 activationCounterAddr))
    buf.Emit(movRegMem Reg.RAX Reg.R11)
    buf.Emit(X64.addImm32 Reg.RAX 1)
    buf.Emit(movMemReg Reg.R11 Reg.RAX)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 actualAddr))
    buf.Emit(jmpReg Reg.RAX)
    int64 (jit.WriteCode(buf.ToArray()))

let private compileSafepointRootLoopStub (jit: JitCompiler) (restore: bool) =
    let buf = CodeBuffer()
    // Args: RDI=root-displacement table, RSI=root count, RDX=root frame base.
    // RBP is the active JS frame pointer. The helper does not allocate or call out.
    buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
    buf.Emit(X64.movRegReg Reg.R10 Reg.RSI)
    let loopPos = buf.Position
    buf.Emit(X64.cmpImm32 Reg.R10 0)
    buf.Emit(X64.jeRel32 0)
    let donePatch = buf.Position - 4
    if restore then
        buf.Emit(movReg32MemSibDisp8 Reg.R8 Reg.RDX Reg.R9 2 16y)
        buf.Emit(movsxdRegMemSibDisp8 Reg.R11 Reg.RDI Reg.R9 1 0y)
        buf.Emit(movMemSibDisp8Reg32 Reg.RBP Reg.R11 1 0y Reg.R8)
    else
        buf.Emit(movsxdRegMemSibDisp8 Reg.R11 Reg.RDI Reg.R9 1 0y)
        buf.Emit(movReg32MemSibDisp8 Reg.R8 Reg.RBP Reg.R11 1 0y)
        buf.Emit(movMemSibDisp8Reg Reg.RDX Reg.R9 2 16y Reg.R8)
    buf.Emit(X64.addImm32 Reg.R9 4)
    buf.Emit(X64.subImm32 Reg.R10 1)
    buf.Emit(X64.jmpRel32 0)
    let loopPatch = buf.Position - 4
    let donePos = buf.Position
    buf.PatchInt32(donePatch, donePos - (donePatch + 4))
    buf.PatchInt32(loopPatch, loopPos - (loopPatch + 4))
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private getSafepointRootCopyStub (jit: JitCompiler) =
    if safepointRootCopyStubAddr = 0L then
        safepointRootCopyStubAddr <- compileSafepointRootLoopStub jit false
    safepointRootCopyStubAddr

let private getSafepointRootRestoreStub (jit: JitCompiler) =
    if safepointRootRestoreStubAddr = 0L then
        safepointRootRestoreStubAddr <- compileSafepointRootLoopStub jit true
    safepointRootRestoreStubAddr

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private BaselineV3DeferredCompileDelegate = delegate of int32 -> int64

let private deferredFunctionCompileInfos = Dictionary<int, DeferredFunctionCompileInfo>()
let mutable private deferredCompileDelegate: BaselineV3DeferredCompileDelegate = null

let private shouldDeferFunctionBody () =
    not (baselineV3ActivationStubsEnabled())
    && System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_DISABLE_DEFER") <> "1"

let private traceDeferredCompilation () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_DEFER") = "1"

let private useSafepointRootLoopStubs () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_INLINE_SAFEPOINT_ROOT_LOOPS") <> "1"
    && System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_OUTLINE_SAFEPOINT_ROOT_LOOPS") <> "0"

type private DeferredEmitTiming = {
    mutable FunctionObjects: int64
    mutable FunctionInfoTicks: int64
    mutable ClosurePlanTicks: int64
    mutable DeferredStubTicks: int64
}

let private deferredEmitTiming = {
    FunctionObjects = 0L
    FunctionInfoTicks = 0L
    ClosurePlanTicks = 0L
    DeferredStubTicks = 0L
}

let private resetDeferredEmitTiming () =
    deferredEmitTiming.FunctionObjects <- 0L
    deferredEmitTiming.FunctionInfoTicks <- 0L
    deferredEmitTiming.ClosurePlanTicks <- 0L
    deferredEmitTiming.DeferredStubTicks <- 0L

let private ticksToMs ticks =
    ticks * 1000L / System.Diagnostics.Stopwatch.Frequency

let mutable private currentDeferredEmitStartTicks = 0L

let private currentDeferredEmitElapsedMs () =
    if currentDeferredEmitStartTicks = 0L then 0L
    else ticksToMs (System.Diagnostics.Stopwatch.GetTimestamp() - currentDeferredEmitStartTicks)

let private exprShape = function
    | ECall(target, args) -> sprintf "ECall(%s,args=%d)" (match target with EFunction _ -> "EFunction" | EVar _ -> "EVar" | EProperty _ -> "EProperty" | EIndex _ -> "EIndex" | _ -> "other") args.Length
    | EAssign(lhs, rhs) -> sprintf "EAssign(%s,%s)" (match lhs with EVar _ -> "EVar" | EProperty _ -> "EProperty" | EIndex _ -> "EIndex" | _ -> "other") (match rhs with EFunction _ -> "EFunction" | EObject _ -> "EObject" | ECall _ -> "ECall" | _ -> "other")
    | EFunction(_, parameters, body) -> sprintf "EFunction(params=%d,stmts=%d)" parameters.Length body.Length
    | EArrowFunction(parameters, body) -> sprintf "EArrow(params=%d,stmts=%d)" parameters.Length body.Length
    | EAsyncFunction(_, parameters, body) -> sprintf "EAsyncFunction(params=%d,stmts=%d)" parameters.Length body.Length
    | EGeneratorFunction(_, parameters, body) -> sprintf "EGeneratorFunction(params=%d,stmts=%d)" parameters.Length body.Length
    | EObject props -> sprintf "EObject(props=%d)" props.Length
    | EArray items -> sprintf "EArray(items=%d)" items.Length
    | EComma items -> sprintf "EComma(items=%d)" items.Length
    | EVar _ -> "EVar"
    | EProperty _ -> "EProperty"
    | EIndex _ -> "EIndex"
    | _ -> "other"

let private stmtShape = function
    | SExpr expr -> sprintf "SExpr(%s)" (exprShape expr)
    | SVar(_, Some expr) -> sprintf "SVar(init=%s)" (exprShape expr)
    | SLet(_, Some expr) -> sprintf "SLet(init=%s)" (exprShape expr)
    | SConst(_, expr) -> sprintf "SConst(init=%s)" (exprShape expr)
    | SFunction(_, parameters, body) -> sprintf "SFunction(params=%d,stmts=%d)" parameters.Length body.Length
    | SAsyncFunction(_, parameters, body) -> sprintf "SAsyncFunction(params=%d,stmts=%d)" parameters.Length body.Length
    | SBlock body -> sprintf "SBlock(stmts=%d)" body.Length
    | SSeq body -> sprintf "SSeq(stmts=%d)" body.Length
    | SIf _ -> "SIf"
    | SFor _ -> "SFor"
    | SWhile _ -> "SWhile"
    | STry _ -> "STry"
    | _ -> "other"

let private traceDeferredStmt (state: CompilerState) (label: string) (i: int) (total: int) (stmt: Stmt) =
    if traceDeferredCompilation() && total >= 50 && (i = 0 || i = total - 1 || (i + 1) % 1000 = 0) then
        eprintfn
            "[blv3-defer] emit-%s function=%s %d/%d %s elapsed=%dms fnObjs=%d fnInfo=%dms closurePlan=%dms stubs=%dms"
            label
            (defaultArg state.CurrentFunctionName "<anon>")
            (i + 1)
            total
            (stmtShape stmt)
            (currentDeferredEmitElapsedMs())
            deferredEmitTiming.FunctionObjects
            (ticksToMs deferredEmitTiming.FunctionInfoTicks)
            (ticksToMs deferredEmitTiming.ClosurePlanTicks)
            (ticksToMs deferredEmitTiming.DeferredStubTicks)

let private traceDeferredSizes () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_DEFER_SIZES") = "1"

let private traceDeferredStmtSize (state: CompilerState) (label: string) (i: int) (total: int) (stmt: Stmt) (startPos: int) (endPos: int) =
    if traceDeferredSizes() && total >= 50 && (i = 0 || i = total - 1 || (i + 1) % 1000 = 0) then
        eprintfn
            "[blv3-defer-size] emit-%s function=%s %d/%d %s bytes=%d totalBytes=%d elapsed=%dms"
            label
            (defaultArg state.CurrentFunctionName "<anon>")
            (i + 1)
            total
            (stmtShape stmt)
            (endPos - startPos)
            endPos
            (currentDeferredEmitElapsedMs())

type TierUpFunctionKind =
    | OrdinaryFunction
    | ArrowFunction
    | AsyncFunction
    | GeneratorFunction

type TierUpFunctionInfo = {
    Name: string
    NameOpt: string option
    Parameters: string list
    Body: Stmt list
    FunctionKind: TierUpFunctionKind
    HasClosure: bool
}

let private makeStringLiteralBits (s: string) : int64 =
    int64 (Js.Runtime.Heap.get().AllocPermanentStringValue(s).Bits)

let private makePropertyNameOffset (s: string) : int64 =
    let ptr = Js.Runtime.Heap.get().AllocPermanentString(s)
    int64 ptr - int64 Js.Value.Tagged.heapBase

let private forDeclName = function
    | ForVar name
    | ForLet name
    | ForConst name
    | ForExisting name -> name

let private hiddenTempReceiverName = "__blv3_tmp_receiver"
let private hiddenTempValueName = "__blv3_tmp_value"
let private hiddenTempCallReceiverName = "__blv3_tmp_call_receiver"
let private hiddenTempCallValueName = "__blv3_tmp_call_value"
let private hiddenTempOuterCallReceiverName = "__blv3_tmp_outer_call_receiver"
let private hiddenTempOuterCallValueName = "__blv3_tmp_outer_call_value"
let private hiddenTempComputedKeyName = "__blv3_tmp_computed_key"
let private hiddenTempAssignReceiverName = "__blv3_tmp_assign_receiver"
let private hiddenTempAssignKeyName = "__blv3_tmp_assign_key"
let private hiddenTempObjectTargetName = "__blv3_tmp_object_target"
let private hiddenTempBinaryLeftName = "__blv3_tmp_binary_left"
let private hiddenTempOuterObjectTargetName = "__blv3_tmp_outer_object_target"

let private isRestParameter (name: string) =
    name.StartsWith("...", StringComparison.Ordinal)

let private cleanParameterName (name: string) =
    if isRestParameter name then name.Substring(3) else name

let private cleanParameterNames (parameters: string list) =
    parameters |> List.map cleanParameterName
let private tierUpFunctions = Dictionary<int, TierUpFunctionInfo>()
let private tieredUpFunctions = HashSet<int>()

type OsrPointKind =
    | AwaitPoint
    | YieldPoint
    | HotLoopPoint

type OsrFrameSlotKind =
    | OsrThisSlot
    | OsrArgSlot of int
    | OsrLocalSlot of int
    | OsrCaptureSlot of int
    | OsrEvalSlot of int
    | OsrControlSlot of int

type OsrFrameSlot = {
    Kind: OsrFrameSlotKind
    Name: string option
    Origin: FrameSlotOrigin
}

type OsrPointInfo = {
    Id: int
    FunctionName: string
    FunctionIndex: int option
    Kind: OsrPointKind
    Locals: string list
    Captures: string list
    Parameters: string list
    EvalStackDepth: int
    FrameSlots: OsrFrameSlot list
    CanonicalEvalStack: FrameSlotOrigin list
    CanonicalControlStack: FrameSlotOrigin list
    CanonicalPending: FrameSlotOrigin option
    CanonicalResume: FrameSlotOrigin option
    IsAsyncFunction: bool
}

let private osrPoints = Dictionary<int, OsrPointInfo>()
let mutable private nextOsrPointId = 1
let private jsirFrameSafepointsByFunction = Dictionary<string, Js.Compile.JsIRFrameState.Safepoint list>()
let private jsirFrameSafepointCursor = Dictionary<string, int>()

let private buildOsrFrameSlots (parameters: string list) (locals: string list) (captures: string list) (evalDepth: int) (canonicalEvalStack: FrameSlotOrigin list) (controlDepth: int) (canonicalControlStack: FrameSlotOrigin list) =
    [ yield { Kind = OsrThisSlot; Name = Some "this"; Origin = FrameThis }
      yield! parameters |> List.mapi (fun i name -> { Kind = OsrArgSlot i; Name = Some name; Origin = FrameArg i })
      yield! locals |> List.mapi (fun i name -> { Kind = OsrLocalSlot i; Name = Some name; Origin = FrameLocal name })
      yield! captures |> List.mapi (fun i name -> { Kind = OsrCaptureSlot i; Name = Some name; Origin = FrameCapture i })
      yield! [0 .. max 0 evalDepth - 1] |> List.map (fun i -> { Kind = OsrEvalSlot i; Name = None; Origin = canonicalEvalStack |> List.tryItem i |> Option.defaultValue (FrameEval i) })
      yield! [0 .. max 0 controlDepth - 1] |> List.map (fun i -> { Kind = OsrControlSlot i; Name = None; Origin = canonicalControlStack |> List.tryItem i |> Option.defaultValue (FrameControl i) }) ]

let private updateOsrPointEvalDepth (id: int) (evalDepth: int) =
    match osrPoints.TryGetValue id with
    | true, info ->
        let depth = max evalDepth info.CanonicalEvalStack.Length
        let controlDepth = max 2 info.CanonicalControlStack.Length
        let info' = { info with EvalStackDepth = depth; FrameSlots = buildOsrFrameSlots info.Parameters info.Locals info.Captures depth info.CanonicalEvalStack controlDepth info.CanonicalControlStack }
        osrPoints.[id] <- info'
    | _ -> ()

let private tryTakeCanonicalSafepoint (functionName: string) =
    match jsirFrameSafepointsByFunction.TryGetValue functionName with
    | true, points when points.Length > 0 ->
        let idx = match jsirFrameSafepointCursor.TryGetValue functionName with true, v -> v | _ -> 0
        jsirFrameSafepointCursor.[functionName] <- idx + 1
        if idx < points.Length then Some points.[idx] else None
    | _ -> None

let private seedJsIrFrameSafepoints (program: Program) =
    jsirFrameSafepointsByFunction.Clear()
    jsirFrameSafepointCursor.Clear()
    try
        let jsir = Js.Compile.JsAstToJsIR.compileProgram program
        let byFn = Js.Compile.JsIRFrameState.collectFunctionSafepoints jsir
        for KeyValue(name, points) in byFn do
            jsirFrameSafepointsByFunction.[name] <- points
        match System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_OSR") with
        | "1" ->
            for KeyValue(name, points) in byFn do
                for p in points do
                    eprintfn "[blv3-osr-jsir-frame] fn=%s %s" name (Js.Compile.JsIRFrameState.formatSafepoint p)
        | _ -> ()
    with ex ->
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_OSR") = "1" then
            eprintfn "[blv3-osr-jsir-frame] unavailable: %s" ex.Message

let private registerOsrPoint (state: CompilerState) (kind: OsrPointKind) =
    let id = nextOsrPointId
    nextOsrPointId <- nextOsrPointId + 1
    let localNames =
        state.Scope.Locals
        |> Map.toList
        |> List.filter (fun (name, disp) -> disp < 0 && not (name.StartsWith("__blv3_tmp_", StringComparison.Ordinal)))
        |> List.map fst
        |> List.sort
    let captureNames = state.Scope.Captures |> Map.toList |> List.map fst |> List.sort
    let canonical = tryTakeCanonicalSafepoint (defaultArg state.CurrentFunctionName "<script>")
    let canonicalEvalStack = canonical |> Option.map (fun p -> p.EvalStack) |> Option.defaultValue []
    let canonicalControlStack = canonical |> Option.map (fun p -> p.ControlStack) |> Option.defaultValue []
    let evalDepth = max state.JsEvalStackDepth canonicalEvalStack.Length
    let controlDepth = max 2 canonicalControlStack.Length
    let frameSlots = buildOsrFrameSlots state.CurrentParameters localNames captureNames evalDepth canonicalEvalStack controlDepth canonicalControlStack
    let info = {
        Id = id
        FunctionName = defaultArg state.CurrentFunctionName "<script>"
        FunctionIndex = state.CurrentFunctionIndex
        Kind = kind
        Locals = localNames
        Captures = captureNames
        Parameters = state.CurrentParameters
        EvalStackDepth = evalDepth
        FrameSlots = frameSlots
        CanonicalEvalStack = canonicalEvalStack
        CanonicalControlStack = canonicalControlStack
        CanonicalPending = canonical |> Option.map (fun p -> p.Pending)
        CanonicalResume = canonical |> Option.map (fun p -> p.ResumeValue)
        IsAsyncFunction = state.IsAsyncFunction
    }
    osrPoints.[id] <- info
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_OSR") = "1" then
        eprintfn "[blv3-osr] point=%d kind=%A fn=%s ft=%A locals=%d captures=%d stackDepth=%d async=%b localNames=[%s] captureNames=[%s] params=[%s]"
            id kind info.FunctionName info.FunctionIndex info.Locals.Length info.Captures.Length info.EvalStackDepth info.IsAsyncFunction
            (String.concat "," info.Locals) (String.concat "," info.Captures) (String.concat "," info.Parameters)
    id

let getOsrPointsSnapshot () : OsrPointInfo list =
    osrPoints.Values |> Seq.toList |> List.sortBy (fun p -> p.Id)

let tryGetOsrPointInfo (id: int) : OsrPointInfo option =
    match osrPoints.TryGetValue id with
    | true, info -> Some info
    | _ -> None

let clearOsrPoints () =
    osrPoints.Clear()
    nextOsrPointId <- 1

let private tryMakeImmediateNumberBits (n: float) : int64 option =
    let isNegativeZero = n = 0.0 && BitConverter.DoubleToInt64Bits(n) = BitConverter.DoubleToInt64Bits(-0.0)
    if not isNegativeZero && Math.Floor(n) = n && n >= -268435456.0 && n <= 268435455.0 then
        Some (int64 (Js.Value.Tagged.mkSmi (int n)))
    else
        None
let private stringLiteralBitsCache = Dictionary<string, int64>(StringComparer.Ordinal)
let private propertyNameOffsetCache = Dictionary<string, int64>(StringComparer.Ordinal)
let private builtinAddrCache = Dictionary<string, int64>(StringComparer.Ordinal)
let private rootDispTableCache = Dictionary<int64, ResizeArray<int list * nativeint>>()

let clearBuiltinAddrCache () =
    builtinAddrCache.Clear()

let clearHeapLiteralCaches () =
    stringLiteralBitsCache.Clear()
    propertyNameOffsetCache.Clear()

let private rootDispTableFor (rootDisps: int list) =
    let mutable hash = 1469598103934665603L
    for disp in rootDisps do
        hash <- (hash ^^^ int64 disp) * 1099511628211L
    match rootDispTableCache.TryGetValue hash with
    | true, bucket ->
        match bucket |> Seq.tryFind (fun (known, _) -> known = rootDisps) with
        | Some(_, ptr) -> ptr
        | None ->
            let ptr = Marshal.AllocHGlobal(rootDisps.Length * 4)
            rootDisps |> List.iteri (fun i disp -> Marshal.WriteInt32(ptr + nativeint (i * 4), disp))
            bucket.Add(rootDisps, ptr)
            ptr
    | _ ->
        let ptr = Marshal.AllocHGlobal(rootDisps.Length * 4)
        rootDisps |> List.iteri (fun i disp -> Marshal.WriteInt32(ptr + nativeint (i * 4), disp))
        let bucket = ResizeArray<int list * nativeint>()
        bucket.Add(rootDisps, ptr)
        rootDispTableCache.[hash] <- bucket
        ptr

let private getStringLiteralBits (value: string) =
    match stringLiteralBitsCache.TryGetValue value with
    | true, bits ->
        let norm = Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits
        if norm <> bits then
            stringLiteralBitsCache.[value] <- norm
        norm
    | _ ->
        let bits = makeStringLiteralBits value
        let norm = Js.Runtime.NetRuntime.normalizeForwardedHeapValue bits
        stringLiteralBitsCache.[value] <- norm
        norm

let private getPropertyNameOffset (value: string) =
    match propertyNameOffsetCache.TryGetValue value with
    | true, offset -> offset
    | _ ->
        let offset = makePropertyNameOffset value
        propertyNameOffsetCache.[value] <- offset
        offset

let private getBuiltinAddr (name: string) =
    match builtinAddrCache.TryGetValue name with
    | true, addr -> addr
    | _ ->
        let addr = Js.Runtime.BuiltinRegistry.getAddress name
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_BUILTINS") = "1"
           || (System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_OSR") = "1" && (name.StartsWith("blv3_osr_", StringComparison.Ordinal) || name.StartsWith("blv3_promise_", StringComparison.Ordinal))) then
            if name = "toBoolean" || name = "toNumber" || name = "typeof_to_str" || name = "typeofOp" || name.StartsWith("blv3_osr_", StringComparison.Ordinal) || name.StartsWith("blv3_promise_", StringComparison.Ordinal) then
                eprintfn "[blv3-builtin] %s @ 0x%X" name addr
        builtinAddrCache.[name] <- addr
        addr

let private registerTierUpFunctionInfo (ftIdx: int) (info: TierUpFunctionInfo) =
    tierUpFunctions.[ftIdx] <- info

let tryGetTierUpFunctionInfo (ftIdx: int) : TierUpFunctionInfo option =
    match tierUpFunctions.TryGetValue ftIdx with
    | true, info -> Some info
    | _ -> None

let isAlreadyTieredUp (ftIdx: int) : bool =
    tieredUpFunctions.Contains ftIdx

let markTieredUp (ftIdx: int) : unit =
    tieredUpFunctions.Add ftIdx |> ignore

let private emptyScope = {
    Locals = Map.empty
    Captures = Map.empty
    CaptureKinds = Map.empty
    LocalRootDisps = []
}

type private BaselineFrameLayout = {
    ControlStateSize: int
    SpreadStateSize: int
    LoopStateSize: int
    CollectionStateSize: int
    NativeScratchSize: int
    RootedJsStateSize: int
    FixedFramePrefixSize: int
    TosHomeDisp: int
    NextHomeDisp: int
    JsEvalStackCapacity: int
    JsEvalStackBaseDisp: int
    FirstLocalDisp: int
}

type private ControlStateLayout = {
    PendingThrow: int
    PendingThrowMode: int
    LogicalLeft: int
}

type private SpreadStateLayout = {
    Source: int
    Length: int
    Index: int
}

type private LoopStateLayout = {
    Iter: int
    Length: int
    Index: int
    Source: int
}

type private CollectionStateLayout = {
    ArrayLiteralTarget: int
    ArgsArrayTarget: int
}

type private CollectionTarget =
    | ArrayLiteralTarget
    | ArgsArrayTarget

type private RootedValueSlot =
    | RootedReceiver
    | RootedValue
    | RootedCallReceiver
    | RootedCallValue
    | RootedOuterCallReceiver
    | RootedOuterCallValue
    | RootedComputedKey
    | RootedAssignReceiver
    | RootedAssignKey
    | RootedObjectTarget
    | RootedBinaryLeft
    | RootedOuterObjectTarget

let private rootedValueSlotName = function
    | RootedReceiver -> hiddenTempReceiverName
    | RootedValue -> hiddenTempValueName
    | RootedCallReceiver -> hiddenTempCallReceiverName
    | RootedCallValue -> hiddenTempCallValueName
    | RootedOuterCallReceiver -> hiddenTempOuterCallReceiverName
    | RootedOuterCallValue -> hiddenTempOuterCallValueName
    | RootedComputedKey -> hiddenTempComputedKeyName
    | RootedAssignReceiver -> hiddenTempAssignReceiverName
    | RootedAssignKey -> hiddenTempAssignKeyName
    | RootedObjectTarget -> hiddenTempObjectTargetName
    | RootedBinaryLeft -> hiddenTempBinaryLeftName
    | RootedOuterObjectTarget -> hiddenTempOuterObjectTargetName

let private rootedValueSlotLabel = function
    | RootedReceiver -> "rooted receiver"
    | RootedValue -> "rooted value"
    | RootedCallReceiver -> "rooted call receiver"
    | RootedCallValue -> "rooted call value"
    | RootedOuterCallReceiver -> "rooted outer call receiver"
    | RootedOuterCallValue -> "rooted outer call value"
    | RootedComputedKey -> "rooted computed key"
    | RootedAssignReceiver -> "rooted assign receiver"
    | RootedAssignKey -> "rooted assign key"
    | RootedObjectTarget -> "rooted object target"
    | RootedBinaryLeft -> "rooted binary left"
    | RootedOuterObjectTarget -> "rooted outer object target"

type private SpreadStateSlot =
    | SpreadSource
    | SpreadLen
    | SpreadIdx

type private LoopStateSlot =
    | LoopSource
    | LoopIter
    | LoopLen
    | LoopIdx

type private ControlStateSlot =
    | PendingThrow
    | PendingThrowMode
    | LogicalLeft

let private baselineFrameLayout =
    let controlStateSize = 16
    let spreadStateSize = 24
    let loopStateSize = 32
    let collectionStateSize = 16
    let nativeScratchSize = 0
    // The explicit rooted/control/loop/collection disps below currently extend to -120.
    // Keep the frame prefix in sync with those assigned slots so operand homes and JS spill
    // do not overlap structural rooted state.
    let rootedJsStateSize = 120
    let fixedFramePrefixSize = rootedJsStateSize + nativeScratchSize
    let tosHomeDisp = -(fixedFramePrefixSize + 8)
    let nextHomeDisp = tosHomeDisp - 8
    let jsEvalStackCapacity = 64
    let jsEvalStackBaseDisp = nextHomeDisp - 8
    let firstLocalDisp = jsEvalStackBaseDisp - (jsEvalStackCapacity * 8)
    {
        ControlStateSize = controlStateSize
        SpreadStateSize = spreadStateSize
        LoopStateSize = loopStateSize
        CollectionStateSize = collectionStateSize
        NativeScratchSize = nativeScratchSize
        RootedJsStateSize = rootedJsStateSize
        FixedFramePrefixSize = fixedFramePrefixSize
        TosHomeDisp = tosHomeDisp
        NextHomeDisp = nextHomeDisp
        JsEvalStackCapacity = jsEvalStackCapacity
        JsEvalStackBaseDisp = jsEvalStackBaseDisp
        FirstLocalDisp = firstLocalDisp
    }

let private fixedFramePrefixSize = baselineFrameLayout.FixedFramePrefixSize
let private tosHomeDisp = baselineFrameLayout.TosHomeDisp
let private nextHomeDisp = baselineFrameLayout.NextHomeDisp
let private jsEvalStackCapacity = baselineFrameLayout.JsEvalStackCapacity
let private jsEvalStackBaseDisp = baselineFrameLayout.JsEvalStackBaseDisp
let private firstLocalDisp = baselineFrameLayout.FirstLocalDisp
let private callFrameThisDisp = 16
let private callFrameArgcDisp = 24
let private callFrameEnvDisp = 32
let private callFrameArgsBaseDisp = 40
let private controlStateLayout =
    {
        PendingThrow = -32
        PendingThrowMode = -40
        LogicalLeft = -112
    }

let private spreadStateLayout =
    {
        Source = -48
        Length = -56
        Index = -120
    }

let private loopStateLayout =
    {
        Iter = -64
        Length = -72
        Index = -80
        Source = -88
    }

let private collectionStateLayout =
    {
        ArrayLiteralTarget = -96
        ArgsArrayTarget = -104
    }
let private hiddenWithPrefix = "__with_v3_"

let private createState (jit: JitCompiler) (builtins: BuiltinRegistry) (entryKind: EntryKind) : CompilerState = {
    Jit = jit
    Builtins = builtins
    EntryKind = entryKind
    IsAsyncFunction = false
    CurrentFunctionName = None
    CurrentFunctionIndex = None
    CurrentParameters = []
    Scope = emptyScope
    ScriptGlobals = Set.empty
    JsEvalStackCapacity = jsEvalStackCapacity
    JsEvalStackDepth = 0
    HasTos = false
    HasNext = false
    CanonicalPhysicalEvalSlots = Set.empty
    ThisBindings =
        match entryKind with
        | Script -> [ScriptGlobalThis]
        | FunctionBody -> [IncomingThisArg]
        | Module -> [NoThisBinding]
    MutableLocals = Set.empty
    NeedsBoxing = Set.empty
    LabelCounter = 0
    ICSites = ResizeArray()
    Labels = Map.empty
    PendingLabel = None
    BreakStack = []
    ThrowStack = []
    ActiveExceptionHandlers = 0
    ActiveFinallyCleanups = []
    ActiveUnwindRegions = []
    LoopStack = []
    AddrPatches = ResizeArray()
}

let private currentThisBinding (state: CompilerState) =
    match state.ThisBindings with
    | binding :: _ -> binding
    | [] -> NoThisBinding

let private makeJumpTarget (state: CompilerState) =
    { Patches = ResizeArray<int>(); UnwindDepth = List.length state.ActiveUnwindRegions }

let private bindPendingLabel (state: CompilerState) (breakTarget: JumpTarget) (continueTarget: JumpTarget option) =
    match state.PendingLabel with
    | Some label ->
        { state with
            Labels = Map.add label { BreakTarget = breakTarget; ContinueTarget = continueTarget } state.Labels
            PendingLabel = None }
    | None ->
        { state with PendingLabel = None }

let private notYet what =
    raise (BaselineV3NotYetImplemented what)

let private isHiddenWithName (name: string) =
    name.StartsWith(hiddenWithPrefix, StringComparison.Ordinal)

let private collectHiddenWithNames (program: Program) =
    let rec walkStmt acc = function
        | SLet(name, _) when isHiddenWithName name ->
            Set.add name acc
        | SBlock body
        | SSeq body ->
            List.fold walkStmt acc body
        | SIf(_, thenStmt, elseStmt) ->
            let acc = walkStmt acc thenStmt
            match elseStmt with
            | Some stmt -> walkStmt acc stmt
            | None -> acc
        | SWhile(_, body)
        | SDoWhile(body, _) ->
            walkStmt acc body
        | SFor(init, _, _, body) ->
            let acc =
                match init with
                | Some stmt -> walkStmt acc stmt
                | None -> acc
            walkStmt acc body
        | SForIn(_, _, body)
        | SForOf(_, _, body) ->
            walkStmt acc body
        | STry(tryBody, _, catchBody, finallyBody) ->
            let acc = List.fold walkStmt acc tryBody
            let acc = List.fold walkStmt acc catchBody
            match finallyBody with
            | Some body -> List.fold walkStmt acc body
            | None -> acc
        | SLabel(_, inner) ->
            walkStmt acc inner
        | SSwitch(_, cases) ->
            (acc, cases)
            ||> List.fold (fun acc case -> List.fold walkStmt acc case.Body)
        | SWith(_, body) ->
            List.fold walkStmt acc body
        | SFunction(_, _, body)
        | SAsyncFunction(_, _, body)
        | SGeneratorFunction(_, _, body) ->
            List.fold walkStmt acc body
        | _ ->
            acc
    List.fold walkStmt Set.empty program |> Set.toList

let private collectDeclaredNamesInBody (body: Stmt list) =
    let rec walk acc = function
        | SVar(name, _)
        | SLet(name, _)
        | SConst(name, _)
        | SFunction(name, _, _)
        | SAsyncFunction(name, _, _)
        | SGeneratorFunction(name, _, _) ->
            Set.add name acc
        | SBlock stmts
        | SSeq stmts ->
            List.fold walk acc stmts
        | SIf(_, thenStmt, elseStmt) ->
            let acc = walk acc thenStmt
            match elseStmt with
            | Some stmt -> walk acc stmt
            | None -> acc
        | SWhile(_, body)
        | SDoWhile(body, _) ->
            walk acc body
        | SFor(init, _, _, body) ->
            let acc =
                match init with
                | Some stmt -> walk acc stmt
                | None -> acc
            walk acc body
        | SForIn(decl, _, body)
        | SForOf(decl, _, body) ->
            let acc =
                match decl with
                | ForVar name
                | ForLet name
                | ForConst name -> Set.add name acc
                | ForExisting _ -> acc
            walk acc body
        | STry(tryBody, exnVar, catchBody, finallyBody) ->
            let acc = List.fold walk acc tryBody
            let acc = Set.add exnVar acc
            let acc = List.fold walk acc catchBody
            match finallyBody with
            | Some stmts -> List.fold walk acc stmts
            | None -> acc
        | SLabel(_, inner) ->
            walk acc inner
        | SSwitch(_, cases) ->
            (acc, cases)
            ||> List.fold (fun acc case -> List.fold walk acc case.Body)
        | SWith(_, body) ->
            List.fold walk acc body
        | _ ->
            acc
    List.fold walk Set.empty body

let private collectVarScopedNamesInBody (body: Stmt list) =
    let rec walk acc = function
        | SVar(name, _)
        | SFunction(name, _, _)
        | SAsyncFunction(name, _, _)
        | SGeneratorFunction(name, _, _) ->
            Set.add name acc
        | SBlock stmts
        | SSeq stmts ->
            List.fold walk acc stmts
        | SIf(_, thenStmt, elseStmt) ->
            let acc = walk acc thenStmt
            match elseStmt with
            | Some stmt -> walk acc stmt
            | None -> acc
        | SWhile(_, body)
        | SDoWhile(body, _) ->
            walk acc body
        | SFor(init, _, _, body) ->
            let acc =
                match init with
                | Some stmt -> walk acc stmt
                | None -> acc
            walk acc body
        | SForIn(decl, _, body)
        | SForOf(decl, _, body) ->
            let acc =
                match decl with
                | ForVar name -> Set.add name acc
                | _ -> acc
            walk acc body
        | STry(tryBody, _, catchBody, finallyBody) ->
            let acc = List.fold walk acc tryBody
            let acc = List.fold walk acc catchBody
            match finallyBody with
            | Some stmts -> List.fold walk acc stmts
            | None -> acc
        | SLabel(_, inner) ->
            walk acc inner
        | SSwitch(_, cases) ->
            (acc, cases)
            ||> List.fold (fun acc case -> List.fold walk acc case.Body)
        | SWith(_, body) ->
            List.fold walk acc body
        | _ ->
            acc
    List.fold walk Set.empty body

let private collectScriptGlobalNamesInBody (body: Stmt list) =
    let rec walk acc = function
        | SVar(name, _)
        | SFunction(name, _, _)
        | SAsyncFunction(name, _, _)
        | SGeneratorFunction(name, _, _) ->
            Set.add name acc
        | SBlock stmts
        | SSeq stmts ->
            List.fold walk acc stmts
        | SIf(_, thenStmt, elseStmt) ->
            let acc = walk acc thenStmt
            match elseStmt with
            | Some stmt -> walk acc stmt
            | None -> acc
        | SWhile(_, body)
        | SDoWhile(body, _) ->
            walk acc body
        | SFor(init, _, _, body) ->
            let acc =
                match init with
                | Some stmt -> walk acc stmt
                | None -> acc
            walk acc body
        | SForIn(decl, _, body)
        | SForOf(decl, _, body) ->
            let acc =
                match decl with
                | ForVar name -> Set.add name acc
                | _ -> acc
            walk acc body
        | STry(tryBody, _, catchBody, finallyBody) ->
            let acc = List.fold walk acc tryBody
            let acc = List.fold walk acc catchBody
            match finallyBody with
            | Some stmts -> List.fold walk acc stmts
            | None -> acc
        | SLabel(_, inner) ->
            walk acc inner
        | SSwitch(_, cases) ->
            (acc, cases)
            ||> List.fold (fun acc case -> List.fold walk acc case.Body)
        | SWith(_, body) ->
            List.fold walk acc body
        | _ ->
            acc
    List.fold walk Set.empty body

let private collectTopLevelFunctionNames (body: Stmt list) =
    body
    |> List.choose (function
        | SFunction(name, _, _)
        | SAsyncFunction(name, _, _)
        | SGeneratorFunction(name, _, _) -> Some name
        | _ -> None)
    |> Set.ofList

let private normalizeWithProgram (program: Program) : Program =
    let counter = ref 0
    let freshWithName () =
        let name = hiddenWithPrefix + string !counter
        counter := !counter + 1
        name
    let freshBlockLocalName (name: string) =
        let fresh = sprintf "blv3_block_%s_%d" name !counter
        counter := !counter + 1
        fresh

    let collectParamNames (parameters: string list) =
        parameters
        |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        |> Set.ofList

    let rec normalizeExpr (enclosingScope: Set<string>) = function
        | EFunction(nameOpt, parameters, body) ->
            let fnScope =
                enclosingScope
                |> Set.union (collectParamNames parameters)
                |> Set.union (collectDeclaredNamesInBody body)
                |> fun s ->
                    match nameOpt with
                    | Some name -> Set.add name s
                    | None -> s
            EFunction(nameOpt, parameters, normalizeBody fnScope body)
        | EArrowFunction(parameters, body) ->
            let fnScope =
                enclosingScope
                |> Set.union (collectParamNames parameters)
                |> Set.union (collectDeclaredNamesInBody body)
            EArrowFunction(parameters, normalizeBody fnScope body)
        | EAsyncFunction(nameOpt, parameters, body) ->
            let fnScope =
                enclosingScope
                |> Set.union (collectParamNames parameters)
                |> Set.union (collectDeclaredNamesInBody body)
                |> fun s ->
                    match nameOpt with
                    | Some name -> Set.add name s
                    | None -> s
            EAsyncFunction(nameOpt, parameters, normalizeBody fnScope body)
        | EGeneratorFunction(nameOpt, parameters, body) ->
            let fnScope =
                enclosingScope
                |> Set.union (collectParamNames parameters)
                |> Set.union (collectDeclaredNamesInBody body)
                |> fun s ->
                    match nameOpt with
                    | Some name -> Set.add name s
                    | None -> s
            EGeneratorFunction(nameOpt, parameters, normalizeBody fnScope body)
        | ECall(fn, args) ->
            ECall(normalizeExpr enclosingScope fn, args |> List.map (normalizeExpr enclosingScope))
        | ENew(ctor, args) ->
            ENew(normalizeExpr enclosingScope ctor, args |> List.map (normalizeExpr enclosingScope))
        | EBinary(op, left, right) ->
            EBinary(op, normalizeExpr enclosingScope left, normalizeExpr enclosingScope right)
        | EUnary(op, expr) ->
            EUnary(op, normalizeExpr enclosingScope expr)
        | EProperty(obj, name) ->
            EProperty(normalizeExpr enclosingScope obj, name)
        | EIndex(obj, key) ->
            EIndex(normalizeExpr enclosingScope obj, normalizeExpr enclosingScope key)
        | EObject props ->
            EObject(
                props
                |> List.map (fun (key, valueExpr) ->
                    let key' =
                        match key with
                        | PropExpr expr -> PropExpr(normalizeExpr enclosingScope expr)
                        | _ -> key
                    key', normalizeExpr enclosingScope valueExpr))
        | EArray items ->
            EArray(items |> List.map (normalizeExpr enclosingScope))
        | EAssign(lhs, rhs) ->
            EAssign(normalizeExpr enclosingScope lhs, normalizeExpr enclosingScope rhs)
        | ECompoundAssign(op, lhs, rhs) ->
            ECompoundAssign(op, normalizeExpr enclosingScope lhs, normalizeExpr enclosingScope rhs)
        | ETernary(cond, thenExpr, elseExpr) ->
            ETernary(
                normalizeExpr enclosingScope cond,
                normalizeExpr enclosingScope thenExpr,
                normalizeExpr enclosingScope elseExpr)
        | EAwait expr ->
            EAwait(normalizeExpr enclosingScope expr)
        | EYield expr ->
            EYield(normalizeExpr enclosingScope expr)
        | EYieldStar expr ->
            EYieldStar(normalizeExpr enclosingScope expr)
        | ETemplateLiteral(parts, exprs) ->
            ETemplateLiteral(parts, exprs |> List.map (normalizeExpr enclosingScope))
        | ESpread expr ->
            ESpread(normalizeExpr enclosingScope expr)
        | EComma exprs ->
            EComma(exprs |> List.map (normalizeExpr enclosingScope))
        | EBuiltinCall(name, args) ->
            EBuiltinCall(name, args |> List.map (normalizeExpr enclosingScope))
        | expr ->
            expr

    and normalizeStmt (enclosingScope: Set<string>) = function
        | SExpr expr ->
            SExpr(normalizeExpr enclosingScope expr)
        | SVar(name, initOpt) ->
            SVar(name, initOpt |> Option.map (normalizeExpr enclosingScope))
        | SLet(name, initOpt) ->
            SLet(name, initOpt |> Option.map (normalizeExpr enclosingScope))
        | SConst(name, initExpr) ->
            SConst(name, normalizeExpr enclosingScope initExpr)
        | SBlock body ->
            SBlock(normalizeBody enclosingScope body)
        | SSeq body ->
            SSeq(normalizeBody enclosingScope body)
        | SIf(cond, thenStmt, elseStmt) ->
            SIf(
                normalizeExpr enclosingScope cond,
                normalizeStmt enclosingScope thenStmt,
                elseStmt |> Option.map (normalizeStmt enclosingScope))
        | SWhile(cond, body) ->
            SWhile(normalizeExpr enclosingScope cond, normalizeStmt enclosingScope body)
        | SDoWhile(body, cond) ->
            SDoWhile(normalizeStmt enclosingScope body, normalizeExpr enclosingScope cond)
        | SFor(init, cond, step, body) ->
            SFor(
                init |> Option.map (normalizeStmt enclosingScope),
                cond |> Option.map (normalizeExpr enclosingScope),
                step |> Option.map (normalizeExpr enclosingScope),
                normalizeStmt enclosingScope body)
        | SForIn(decl, obj, body) ->
            SForIn(decl, normalizeExpr enclosingScope obj, normalizeStmt enclosingScope body)
        | SForOf(decl, iter, body) ->
            SForOf(decl, normalizeExpr enclosingScope iter, normalizeStmt enclosingScope body)
        | SFunction(name, parameters, body) ->
            let fnScope =
                enclosingScope
                |> Set.add name
                |> Set.union (collectParamNames parameters)
                |> Set.union (collectDeclaredNamesInBody body)
            SFunction(name, parameters, normalizeBody fnScope body)
        | SAsyncFunction(name, parameters, body) ->
            let fnScope =
                enclosingScope
                |> Set.add name
                |> Set.union (collectParamNames parameters)
                |> Set.union (collectDeclaredNamesInBody body)
            SAsyncFunction(name, parameters, normalizeBody fnScope body)
        | SGeneratorFunction(name, parameters, body) ->
            let fnScope =
                enclosingScope
                |> Set.add name
                |> Set.union (collectParamNames parameters)
                |> Set.union (collectDeclaredNamesInBody body)
            SGeneratorFunction(name, parameters, normalizeBody fnScope body)
        | SReturn None ->
            SReturn None
        | SReturn(Some (ENew(EVar ctorName, [ (ECall(_, _) as arg) ]))) ->
            let argName = freshBlockLocalName "new_arg"
            SBlock [
                SVar(argName, Some (normalizeExpr enclosingScope arg))
                SReturn(Some (ENew(EVar ctorName, [ EVar argName ])))
            ]
        | SReturn(Some expr) ->
            SReturn(Some (normalizeExpr enclosingScope expr))
        | SThrow expr ->
            SThrow(normalizeExpr enclosingScope expr)
        | STry(tryBody, exnVar, catchBody, finallyBody) ->
            let exnVar' =
                if exnVar <> "" && List.isEmpty catchBody && Set.contains exnVar enclosingScope then freshBlockLocalName exnVar
                else exnVar
            match exnVar', catchBody, finallyBody, tryBody with
            | "", [], Some cleanup, [SReturn value] ->
                let returnName = freshBlockLocalName "try_return"
                let returnInit = defaultArg value EUndefined
                SBlock(
                    [ SLet(returnName, Some (normalizeExpr enclosingScope returnInit)) ]
                    @ normalizeBody enclosingScope cleanup
                    @ [ SReturn(Some (EVar returnName)) ])
            | _ ->
                let catchScope =
                    if exnVar' = "" then enclosingScope
                    else Set.add exnVar' enclosingScope
                STry(
                    normalizeBody enclosingScope tryBody,
                    exnVar',
                    normalizeBody catchScope catchBody,
                    finallyBody |> Option.map (normalizeBody enclosingScope))
        | SSwitch(expr, cases) ->
            SSwitch(
                normalizeExpr enclosingScope expr,
                cases
                |> List.map (fun case ->
                    { Test = case.Test |> Option.map (normalizeExpr enclosingScope)
                      Body = normalizeBody enclosingScope case.Body }))
        | SLabel(label, inner) ->
            SLabel(label, normalizeStmt enclosingScope inner)
        | SWith(expr, body) ->
            let withName = freshWithName ()
            let expr' = normalizeExpr enclosingScope expr
            let desugared = desugarWithBody withName enclosingScope body
            let body' = normalizeBody (Set.add withName enclosingScope) desugared
            SSeq [SLet(withName, Some expr'); SBlock body']
        | SExportDefault expr ->
            SExportDefault(normalizeExpr enclosingScope expr)
        | SImport _
        | SExport _
        | SBreak _
        | SContinue _
        | SEmpty
        | SPrivateSymbolDecl _ as stmt ->
            stmt

    and normalizeBody (enclosingScope: Set<string>) (body: Stmt list) =
        body |> List.map (normalizeStmt enclosingScope)

    let functionVarScope nameOpt parameters body =
        let scope =
            collectParamNames parameters
            |> Set.union (collectVarScopedNamesInBody body)
        match nameOpt with
        | Some name -> Set.add name scope
        | None -> scope

    let shouldFreshenBlockLocal (varScope: Set<string>) (env: Map<string, string>) name =
        Map.containsKey name env || Set.contains name varScope

    let rec renameExpr (varScope: Set<string>) (env: Map<string, string>) = function
        | EVar name ->
            EVar(defaultArg (Map.tryFind name env) name)
        | EFunction(nameOpt, parameters, body) ->
            let blocked =
                parameters
                |> cleanParameterNames
                |> List.fold (fun env name -> Map.remove name env) env
            let blocked =
                match nameOpt with
                | Some name -> Map.remove name blocked
                | None -> blocked
            EFunction(nameOpt, parameters, renameBody (functionVarScope nameOpt parameters body) blocked body |> fst)
        | EArrowFunction(parameters, body) ->
            let blocked =
                parameters
                |> cleanParameterNames
                |> List.fold (fun env name -> Map.remove name env) env
            EArrowFunction(parameters, renameBody (functionVarScope None parameters body) blocked body |> fst)
        | EAsyncFunction(nameOpt, parameters, body) ->
            let blocked =
                parameters
                |> cleanParameterNames
                |> List.fold (fun env name -> Map.remove name env) env
            let blocked =
                match nameOpt with
                | Some name -> Map.remove name blocked
                | None -> blocked
            EAsyncFunction(nameOpt, parameters, renameBody (functionVarScope nameOpt parameters body) blocked body |> fst)
        | EGeneratorFunction(nameOpt, parameters, body) ->
            let blocked =
                parameters
                |> cleanParameterNames
                |> List.fold (fun env name -> Map.remove name env) env
            let blocked =
                match nameOpt with
                | Some name -> Map.remove name blocked
                | None -> blocked
            EGeneratorFunction(nameOpt, parameters, renameBody (functionVarScope nameOpt parameters body) blocked body |> fst)
        | ECall(fn, args) ->
            ECall(renameExpr varScope env fn, args |> List.map (renameExpr varScope env))
        | ENew(ctor, args) ->
            ENew(renameExpr varScope env ctor, args |> List.map (renameExpr varScope env))
        | EBinary(op, left, right) ->
            EBinary(op, renameExpr varScope env left, renameExpr varScope env right)
        | EUnary(op, expr) ->
            EUnary(op, renameExpr varScope env expr)
        | EProperty(obj, name) ->
            EProperty(renameExpr varScope env obj, name)
        | EIndex(obj, key) ->
            EIndex(renameExpr varScope env obj, renameExpr varScope env key)
        | EObject props ->
            EObject(
                props
                |> List.map (fun (key, valueExpr) ->
                    let key' =
                        match key with
                        | PropExpr expr -> PropExpr(renameExpr varScope env expr)
                        | _ -> key
                    key', renameExpr varScope env valueExpr))
        | EArray items ->
            EArray(items |> List.map (renameExpr varScope env))
        | EAssign(lhs, rhs) ->
            EAssign(renameExpr varScope env lhs, renameExpr varScope env rhs)
        | ECompoundAssign(op, lhs, rhs) ->
            ECompoundAssign(op, renameExpr varScope env lhs, renameExpr varScope env rhs)
        | ETernary(cond, thenExpr, elseExpr) ->
            ETernary(renameExpr varScope env cond, renameExpr varScope env thenExpr, renameExpr varScope env elseExpr)
        | EAwait expr ->
            EAwait(renameExpr varScope env expr)
        | EYield expr ->
            EYield(renameExpr varScope env expr)
        | EYieldStar expr ->
            EYieldStar(renameExpr varScope env expr)
        | ETemplateLiteral(parts, exprs) ->
            ETemplateLiteral(parts, exprs |> List.map (renameExpr varScope env))
        | ESpread expr ->
            ESpread(renameExpr varScope env expr)
        | EComma exprs ->
            EComma(exprs |> List.map (renameExpr varScope env))
        | EBuiltinCall(name, args) ->
            EBuiltinCall(name, args |> List.map (renameExpr varScope env))
        | expr ->
            expr

    and renameStmt (varScope: Set<string>) (env: Map<string, string>) = function
        | SExpr expr ->
            SExpr(renameExpr varScope env expr), env
        | SVar(name, initOpt) ->
            SVar(name, initOpt |> Option.map (renameExpr varScope env)), env
        | SLet(name, initOpt) ->
            let actual =
                if shouldFreshenBlockLocal varScope env name then freshBlockLocalName name else name
            let initEnv = Map.remove name env
            let env' = Map.add name actual env
            SLet(actual, initOpt |> Option.map (renameExpr varScope initEnv)), env'
        | SConst(name, initExpr) ->
            let actual =
                if shouldFreshenBlockLocal varScope env name then freshBlockLocalName name else name
            let initEnv = Map.remove name env
            let env' = Map.add name actual env
            SConst(actual, renameExpr varScope initEnv initExpr), env'
        | SBlock body ->
            let body', _ = renameBody varScope env body
            SBlock body', env
        | SSeq body ->
            let body', _ = renameBody varScope env body
            SSeq body', env
        | SIf(cond, thenStmt, elseStmt) ->
            let thenStmt', _ = renameStmt varScope env thenStmt
            let elseStmt' = elseStmt |> Option.map (fun stmt -> renameStmt varScope env stmt |> fst)
            SIf(renameExpr varScope env cond, thenStmt', elseStmt'), env
        | SWhile(cond, body) ->
            let body', _ = renameStmt varScope env body
            SWhile(renameExpr varScope env cond, body'), env
        | SDoWhile(body, cond) ->
            let body', _ = renameStmt varScope env body
            SDoWhile(body', renameExpr varScope env cond), env
        | SFor(init, cond, step, body) ->
            let init', loopEnv =
                match init with
                | Some stmt ->
                    let stmt', env' = renameStmt varScope env stmt
                    Some stmt', env'
                | None -> None, env
            let body', _ = renameStmt varScope loopEnv body
            SFor(init', cond |> Option.map (renameExpr varScope loopEnv), step |> Option.map (renameExpr varScope loopEnv), body'), env
        | SForIn(decl, obj, body) ->
            let decl', loopEnv =
                match decl with
                | ForLet name ->
                    let actual = if shouldFreshenBlockLocal varScope env name then freshBlockLocalName name else name
                    ForLet actual, Map.add name actual env
                | ForConst name ->
                    let actual = if shouldFreshenBlockLocal varScope env name then freshBlockLocalName name else name
                    ForConst actual, Map.add name actual env
                | _ -> decl, env
            let body', _ = renameStmt varScope loopEnv body
            SForIn(decl', renameExpr varScope env obj, body'), env
        | SForOf(decl, iter, body) ->
            let decl', loopEnv =
                match decl with
                | ForLet name ->
                    let actual = if shouldFreshenBlockLocal varScope env name then freshBlockLocalName name else name
                    ForLet actual, Map.add name actual env
                | ForConst name ->
                    let actual = if shouldFreshenBlockLocal varScope env name then freshBlockLocalName name else name
                    ForConst actual, Map.add name actual env
                | _ -> decl, env
            let body', _ = renameStmt varScope loopEnv body
            SForOf(decl', renameExpr varScope env iter, body'), env
        | SFunction(name, parameters, body) ->
            let blocked =
                parameters
                |> cleanParameterNames
                |> List.fold (fun env name -> Map.remove name env) (Map.remove name env)
            SFunction(name, parameters, renameBody (functionVarScope (Some name) parameters body) blocked body |> fst), env
        | SAsyncFunction(name, parameters, body) ->
            let blocked =
                parameters
                |> cleanParameterNames
                |> List.fold (fun env name -> Map.remove name env) (Map.remove name env)
            SAsyncFunction(name, parameters, renameBody (functionVarScope (Some name) parameters body) blocked body |> fst), env
        | SGeneratorFunction(name, parameters, body) ->
            let blocked =
                parameters
                |> cleanParameterNames
                |> List.fold (fun env name -> Map.remove name env) (Map.remove name env)
            SGeneratorFunction(name, parameters, renameBody (functionVarScope (Some name) parameters body) blocked body |> fst), env
        | SReturn(Some expr) ->
            SReturn(Some (renameExpr varScope env expr)), env
        | SThrow expr ->
            SThrow(renameExpr varScope env expr), env
        | STry(tryBody, exnVar, catchBody, finallyBody) ->
            let tryBody', _ = renameBody varScope env tryBody
            let catchBody', _ = renameBody varScope (Map.remove exnVar env) catchBody
            let finallyBody' = finallyBody |> Option.map (fun body -> renameBody varScope env body |> fst)
            STry(tryBody', exnVar, catchBody', finallyBody'), env
        | SSwitch(expr, cases) ->
            let cases' =
                cases
                |> List.map (fun case ->
                    { Test = case.Test |> Option.map (renameExpr varScope env)
                      Body = renameBody varScope env case.Body |> fst })
            SSwitch(renameExpr varScope env expr, cases'), env
        | SLabel(label, inner) ->
            let inner', _ = renameStmt varScope env inner
            SLabel(label, inner'), env
        | SWith(expr, body) ->
            SWith(renameExpr varScope env expr, renameBody varScope env body |> fst), env
        | SExportDefault expr ->
            SExportDefault(renameExpr varScope env expr), env
        | SReturn None
        | SImport _
        | SExport _
        | SBreak _
        | SContinue _
        | SEmpty
        | SPrivateSymbolDecl _ as stmt ->
            stmt, env

    and renameBody (varScope: Set<string>) (env: Map<string, string>) (body: Stmt list) =
        let revBody, env =
            (([], env), body)
            ||> List.fold (fun (acc, env) stmt ->
                let stmt', env' = renameStmt varScope env stmt
                stmt' :: acc, env')
        List.rev revBody, env

    let topScope = collectDeclaredNamesInBody program
    let topVarScope = collectVarScopedNamesInBody program
    normalizeBody topScope program
    |> renameBody topVarScope Map.empty
    |> fst

let private resolveScript (program: Program) : CompilerState -> CompilerState =
    let hiddenLocalNames =
        collectHiddenWithNames program @ [
            hiddenTempReceiverName
            hiddenTempValueName
            hiddenTempCallReceiverName
            hiddenTempCallValueName
            hiddenTempOuterCallReceiverName
            hiddenTempOuterCallValueName
            hiddenTempComputedKeyName
            hiddenTempAssignReceiverName
            hiddenTempAssignKeyName
            hiddenTempObjectTargetName
            hiddenTempBinaryLeftName
            hiddenTempOuterObjectTargetName
        ]
    fun state ->
        let scriptGlobals =
            match state.EntryKind with
            | Script -> collectScriptGlobalNamesInBody program
            | Module
            | FunctionBody -> Set.empty
        let localDeclaredNames = collectDeclaredNamesInBody program
        let topLevelFunctionNames =
            match state.EntryKind with
            | Script -> collectTopLevelFunctionNames program
            | Module
            | FunctionBody -> Set.empty
        let topLevelLocalNames =
            localDeclaredNames
            |> Set.toList
            |> List.filter (fun name ->
                not (List.contains name hiddenLocalNames)
                && (not (Set.contains name scriptGlobals) || Set.contains name topLevelFunctionNames))
        let allLocalNames = hiddenLocalNames @ topLevelLocalNames
        let hiddenLocals =
            allLocalNames
            |> List.mapi (fun i name -> name, firstLocalDisp - (i * 8))
            |> Map.ofList
        let localRootDisps = hiddenLocals |> Map.toList |> List.map snd
        if scriptGlobals |> Seq.exists (fun name -> name.StartsWith("blv3_tmp_", StringComparison.Ordinal)) then
            eprintfn "[blv3-resolve] scriptGlobals=%A locals=%A"
                (scriptGlobals |> Seq.filter (fun name -> name.StartsWith("blv3_tmp_", StringComparison.Ordinal)) |> Seq.toList)
                (topLevelLocalNames |> List.filter (fun name -> name.StartsWith("blv3_tmp_", StringComparison.Ordinal)))
        { state with
            ScriptGlobals = scriptGlobals
            Scope = { state.Scope with Locals = hiddenLocals; LocalRootDisps = localRootDisps } }

let private tryResolveLocal (state: CompilerState) (name: string) =
    state.Scope.Locals |> Map.tryFind name

let private tryResolveCapture (state: CompilerState) (name: string) =
    state.Scope.Captures |> Map.tryFind name

let private tryResolveCaptureKind (state: CompilerState) (name: string) =
    state.Scope.CaptureKinds |> Map.tryFind name

let private isScriptGlobalName (state: CompilerState) (name: string) =
    Set.contains name state.ScriptGlobals

let private reserveICSite (state: CompilerState) (kind: ICSlotKind) (nameHint: string option) =
    let icAddr, propHash =
        match kind, nameHint with
        | (NamedGet | NamedSet), Some name ->
            let icAddr = int64 (Js.Compile.JsToHL.allocICSlot())
            let propHash = Js.Runtime.Builtins.hashPropertyName name
            let propNameVal = getPropertyNameOffset name
            Marshal.WriteInt32(nativeint icAddr + 72n, int32 propNameVal)
            Some icAddr, Some propHash
        | _ ->
            None, None
    let site = {
        Id = state.ICSites.Count
        Kind = kind
        NameHint = nameHint
        ICAddr = icAddr
        PropHash = propHash
    }
    state.ICSites.Add(site)
    site

let private loadLocalSlot (buf: CodeBuffer) (disp: int) =
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.RBP disp)
    buf.Emit(X64.truncate32 Reg.RAX)

let private loadLocalSlotToReg (buf: CodeBuffer) (disp: int) (reg: Reg) =
    buf.Emit(movRegMemDisp32 reg Reg.RBP disp)
    buf.Emit(X64.truncate32 reg)

let private storeLocalSlotFromRax (buf: CodeBuffer) (disp: int) =
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.RBP disp Reg.RAX)

let private rootedValueSlotDisp (state: CompilerState) (slot: RootedValueSlot) =
    let name = rootedValueSlotName slot
    match tryResolveLocal state name with
    | Some disp -> disp
    | None -> failwithf "BaselineJIT3: missing %s local" (rootedValueSlotLabel slot)

let private storeRootedValueSlotFromRax (state: CompilerState) (buf: CodeBuffer) (slot: RootedValueSlot) =
    storeLocalSlotFromRax buf (rootedValueSlotDisp state slot)

let private loadRootedValueSlotToRax (state: CompilerState) (buf: CodeBuffer) (slot: RootedValueSlot) =
    loadLocalSlot buf (rootedValueSlotDisp state slot)

let private loadRootedValueSlotToReg (state: CompilerState) (buf: CodeBuffer) (slot: RootedValueSlot) (reg: Reg) =
    loadLocalSlotToReg buf (rootedValueSlotDisp state slot) reg

let rec private collectFunctionLocalNames (stmts: Stmt list) : string list =
    let seen = HashSet<string>(StringComparer.Ordinal)
    let addName name acc =
        if String.IsNullOrEmpty name then acc
        elif seen.Add(name) then name :: acc
        else acc
    let rec walkStmt acc = function
        | SVar(name, _)
        | SLet(name, _)
        | SConst(name, _) ->
            addName name acc
        | SBlock body
        | SSeq body ->
            List.fold walkStmt acc body
        | SIf(_, thenStmt, elseStmt) ->
            let acc = walkStmt acc thenStmt
            match elseStmt with
            | Some stmt -> walkStmt acc stmt
            | None -> acc
        | SWhile(_, body)
        | SDoWhile(body, _) ->
            walkStmt acc body
        | SFor(init, _, _, body) ->
            let acc =
                match init with
                | Some stmt -> walkStmt acc stmt
                | None -> acc
            walkStmt acc body
        | SForIn(decl, _, body)
        | SForOf(decl, _, body) ->
            let acc =
                match decl with
                | ForVar name
                | ForLet name
                | ForConst name ->
                    addName name acc
                | ForExisting _ ->
                    acc
            walkStmt acc body
        | STry(tryBody, exnVar, catchBody, finallyBody) ->
            let acc = List.fold walkStmt acc tryBody
            let acc = addName exnVar acc
            let acc = List.fold walkStmt acc catchBody
            match finallyBody with
            | Some body -> List.fold walkStmt acc body
            | None -> acc
        | SLabel(_, inner) ->
            walkStmt acc inner
        | SSwitch(_, cases) ->
            (acc, cases)
            ||> List.fold (fun acc case -> List.fold walkStmt acc case.Body)
        | SWith(_, body) ->
            List.fold walkStmt acc body
        | SExport(ExportDecl stmt) ->
            walkStmt acc stmt
        | _ ->
            acc
    List.fold walkStmt [] stmts |> List.rev

let private bodyFreeVarsCache = Dictionary<obj, Set<string>>(ReferenceEqualityComparer.Instance)

let rec private exprFreeVarsCached (expr: Expr) : Set<string> =
    match expr with
    | ENumber _ | EString _ | EBool _ | ENull | EUndefined | EThis | ERegex _ | EPrivateSymbol _ -> Set.empty
    | EVar name -> Set.singleton name
    | EBinary(_, a, b)
    | EAssign(a, b)
    | ECompoundAssign(_, a, b) -> Set.union (exprFreeVarsCached a) (exprFreeVarsCached b)
    | EUnary(_, e)
    | EAwait e
    | EYield e
    | EYieldStar e
    | ESpread e -> exprFreeVarsCached e
    | EProperty(obj, _) -> exprFreeVarsCached obj
    | EIndex(obj, idx) -> Set.union (exprFreeVarsCached obj) (exprFreeVarsCached idx)
    | ECall(fn, args)
    | ENew(fn, args) ->
        args |> List.fold (fun acc arg -> Set.union acc (exprFreeVarsCached arg)) (exprFreeVarsCached fn)
    | EBuiltinCall(_, args) ->
        args |> List.fold (fun acc arg -> Set.union acc (exprFreeVarsCached arg)) Set.empty
    | EObject props ->
        props
        |> List.fold (fun acc (key, valueExpr) ->
            let keyVars =
                match key with
                | PropExpr keyExpr -> exprFreeVarsCached keyExpr
                | PropName _ | PropSpread | PropGetter _ | PropSetter _ -> Set.empty
            Set.unionMany [acc; keyVars; exprFreeVarsCached valueExpr]) Set.empty
    | EArray items
    | EComma items
    | ETemplateLiteral(_, items) ->
        items |> List.fold (fun acc item -> Set.union acc (exprFreeVarsCached item)) Set.empty
    | ETernary(cond, t, f) ->
        Set.unionMany [exprFreeVarsCached cond; exprFreeVarsCached t; exprFreeVarsCached f]
    | EFunction(_, parameters, body)
    | EAsyncFunction(_, parameters, body)
    | EGeneratorFunction(_, parameters, body) ->
        let cleanParams = parameters |> cleanParameterNames |> Set.ofList
        Set.difference (bodyFreeVarsCached body) (Set.add "arguments" cleanParams)
    | EArrowFunction(parameters, body) ->
        let cleanParams = parameters |> cleanParameterNames |> Set.ofList
        Set.difference (bodyFreeVarsCached body) cleanParams

and private stmtFreeVarsCached (stmt: Stmt) : Set<string> =
    match stmt with
    | SVar(name, Some expr)
    | SLet(name, Some expr) -> Set.remove name (exprFreeVarsCached expr)
    | SVar(_, None)
    | SLet(_, None)
    | SReturn None
    | SBreak _
    | SContinue _
    | SEmpty
    | SImport _
    | SExport(ExportNames _)
    | SExport(ExportFrom _)
    | SExport(ExportAllFrom _)
    | SPrivateSymbolDecl _ -> Set.empty
    | SConst(name, expr) -> Set.remove name (exprFreeVarsCached expr)
    | SExpr expr
    | SReturn(Some expr)
    | SThrow expr
    | SExportDefault expr -> exprFreeVarsCached expr
    | SBlock body
    | SSeq body
    | SWith(_, body) -> bodyFreeVarsCached body
    | SIf(cond, thenStmt, elseStmt) ->
        Set.unionMany [
            exprFreeVarsCached cond
            stmtFreeVarsCached thenStmt
            elseStmt |> Option.map stmtFreeVarsCached |> Option.defaultValue Set.empty
        ]
    | SWhile(cond, body) -> Set.union (exprFreeVarsCached cond) (stmtFreeVarsCached body)
    | SDoWhile(body, cond) -> Set.union (exprFreeVarsCached cond) (stmtFreeVarsCached body)
    | SFor(init, cond, step, body) ->
        Set.unionMany [
            init |> Option.map stmtFreeVarsCached |> Option.defaultValue Set.empty
            cond |> Option.map exprFreeVarsCached |> Option.defaultValue Set.empty
            step |> Option.map exprFreeVarsCached |> Option.defaultValue Set.empty
            stmtFreeVarsCached body
        ]
    | SForIn(varDecl, obj, body)
    | SForOf(varDecl, obj, body) ->
        let varName = forDeclName varDecl
        Set.union (exprFreeVarsCached obj) (Set.remove varName (stmtFreeVarsCached body))
    | SFunction(name, parameters, body)
    | SAsyncFunction(name, parameters, body)
    | SGeneratorFunction(name, parameters, body) ->
        let cleanParams = parameters |> cleanParameterNames |> Set.ofList
        Set.difference (bodyFreeVarsCached body) (Set.add "arguments" (Set.add name cleanParams))
    | SLabel(_, inner) -> stmtFreeVarsCached inner
    | STry(tryBody, exnVar, catchBody, finallyBody) ->
        let tryVars = bodyFreeVarsCached tryBody
        let catchVars = bodyFreeVarsCached catchBody |> Set.remove exnVar
        let finallyVars = finallyBody |> Option.map bodyFreeVarsCached |> Option.defaultValue Set.empty
        Set.unionMany [tryVars; catchVars; finallyVars]
    | SSwitch(expr, cases) ->
        cases
        |> List.fold (fun acc case ->
            let testVars = case.Test |> Option.map exprFreeVarsCached |> Option.defaultValue Set.empty
            Set.unionMany [acc; testVars; bodyFreeVarsCached case.Body]) (exprFreeVarsCached expr)
    | SExport(ExportDecl stmt) -> stmtFreeVarsCached stmt

and private bodyFreeVarsCached (body: Stmt list) : Set<string> =
    let key = body :> obj
    match bodyFreeVarsCache.TryGetValue key with
    | true, free -> free
    | _ ->
        let free = body |> List.fold (fun acc stmt -> Set.union acc (stmtFreeVarsCached stmt)) Set.empty
        bodyFreeVarsCache.[key] <- free
        free


let rec private collectNestedCapturedByFunctionsExpr (boundHere: Set<string>) (acc: Set<string>) = function
    | EFunction(_, parameters, body)
    | EAsyncFunction(_, parameters, body)
    | EGeneratorFunction(_, parameters, body) ->
        let free = bodyFreeVarsCached body
        let cleanParams = parameters |> cleanParameterNames |> Set.ofList
        let captured = Set.difference free cleanParams |> Set.intersect boundHere
        Set.union acc captured
    | ECall(target, args) ->
        let acc = collectNestedCapturedByFunctionsExpr boundHere acc target
        List.fold (collectNestedCapturedByFunctionsExpr boundHere) acc args
    | EProperty(obj, _) ->
        collectNestedCapturedByFunctionsExpr boundHere acc obj
    | EIndex(obj, key) ->
        let acc = collectNestedCapturedByFunctionsExpr boundHere acc obj
        collectNestedCapturedByFunctionsExpr boundHere acc key
    | EAssign(lhs, rhs)
    | ECompoundAssign(_, lhs, rhs)
    | EBinary(_, lhs, rhs) ->
        let acc = collectNestedCapturedByFunctionsExpr boundHere acc lhs
        collectNestedCapturedByFunctionsExpr boundHere acc rhs
    | EUnary(_, expr) ->
        collectNestedCapturedByFunctionsExpr boundHere acc expr
    | ETernary(cond, thenExpr, elseExpr) ->
        let acc = collectNestedCapturedByFunctionsExpr boundHere acc cond
        let acc = collectNestedCapturedByFunctionsExpr boundHere acc thenExpr
        collectNestedCapturedByFunctionsExpr boundHere acc elseExpr
    | EObject props ->
        (acc, props)
        ||> List.fold (fun acc (key, valueExpr) ->
            let acc =
                match key with
                | PropExpr keyExpr -> collectNestedCapturedByFunctionsExpr boundHere acc keyExpr
                | _ -> acc
            collectNestedCapturedByFunctionsExpr boundHere acc valueExpr)
    | EArray items
    | EComma items ->
        List.fold (collectNestedCapturedByFunctionsExpr boundHere) acc items
    | EAwait expr
    | EYield expr
    | EYieldStar expr
    | ESpread expr ->
        collectNestedCapturedByFunctionsExpr boundHere acc expr
    | ETemplateLiteral(_, exprs)
    | EBuiltinCall(_, exprs) ->
        List.fold (collectNestedCapturedByFunctionsExpr boundHere) acc exprs
    | _ ->
        acc

and private collectNestedCapturedByFunctionsStmt (boundHere: Set<string>) (acc: Set<string>) = function
    | SFunction(_, parameters, body)
    | SAsyncFunction(_, parameters, body)
    | SGeneratorFunction(_, parameters, body) ->
        let free = bodyFreeVarsCached body
        let cleanParams = parameters |> cleanParameterNames |> Set.ofList
        let captured = Set.difference free cleanParams |> Set.intersect boundHere
        Set.union acc captured
    | SExpr(EFunction(_, parameters, body))
    | SExpr(EAsyncFunction(_, parameters, body))
    | SExpr(EGeneratorFunction(_, parameters, body)) ->
        let free = bodyFreeVarsCached body
        let cleanParams = parameters |> cleanParameterNames |> Set.ofList
        let captured = Set.difference free cleanParams |> Set.intersect boundHere
        Set.union acc captured
    | SExpr expr
    | SReturn(Some expr)
    | SThrow expr
    | SExportDefault expr ->
        collectNestedCapturedByFunctionsExpr boundHere acc expr
    | SVar(_, initOpt)
    | SLet(_, initOpt) ->
        match initOpt with
        | Some expr -> collectNestedCapturedByFunctionsExpr boundHere acc expr
        | None -> acc
    | SConst(_, expr) ->
        collectNestedCapturedByFunctionsExpr boundHere acc expr
    | SBlock body
    | SSeq body ->
        List.fold (collectNestedCapturedByFunctionsStmt boundHere) acc body
    | SIf(_, thenStmt, elseStmt) ->
        let acc = collectNestedCapturedByFunctionsStmt boundHere acc thenStmt
        match elseStmt with
        | Some stmt -> collectNestedCapturedByFunctionsStmt boundHere acc stmt
        | None -> acc
    | SWhile(_, body)
    | SDoWhile(body, _) ->
        collectNestedCapturedByFunctionsStmt boundHere acc body
    | SFor(init, _, _, body) ->
        let acc =
            match init with
            | Some stmt -> collectNestedCapturedByFunctionsStmt boundHere acc stmt
            | None -> acc
        collectNestedCapturedByFunctionsStmt boundHere acc body
    | STry(tryBody, _, catchBody, finallyBody) ->
        let acc = List.fold (collectNestedCapturedByFunctionsStmt boundHere) acc tryBody
        let acc = List.fold (collectNestedCapturedByFunctionsStmt boundHere) acc catchBody
        match finallyBody with
        | Some body -> List.fold (collectNestedCapturedByFunctionsStmt boundHere) acc body
        | None -> acc
    | _ ->
        acc

let rec private collectAssignedNamesInExpr (acc: Set<string>) = function
    | EUnary((PreInc | PreDec | PostInc | PostDec), EVar name) ->
        Set.add name acc
    | EAssign(EVar name, rhs) ->
        collectAssignedNamesInExpr (Set.add name acc) rhs
    | ECompoundAssign(_, EVar name, rhs) ->
        collectAssignedNamesInExpr (Set.add name acc) rhs
    | EAssign(lhs, rhs)
    | ECompoundAssign(_, lhs, rhs)
    | EBinary(_, lhs, rhs) ->
        let acc = collectAssignedNamesInExpr acc lhs
        collectAssignedNamesInExpr acc rhs
    | ECall(target, args) ->
        let acc = collectAssignedNamesInExpr acc target
        List.fold collectAssignedNamesInExpr acc args
    | EProperty(obj, _)
    | EUnary(_, obj) ->
        collectAssignedNamesInExpr acc obj
    | EIndex(obj, key) ->
        let acc = collectAssignedNamesInExpr acc obj
        collectAssignedNamesInExpr acc key
    | ETernary(a, b, c) ->
        let acc = collectAssignedNamesInExpr acc a
        let acc = collectAssignedNamesInExpr acc b
        collectAssignedNamesInExpr acc c
    | EObject props ->
        (acc, props)
        ||> List.fold (fun acc (key, valueExpr) ->
            let acc =
                match key with
                | PropExpr keyExpr -> collectAssignedNamesInExpr acc keyExpr
                | _ -> acc
            collectAssignedNamesInExpr acc valueExpr)
    | EArray items
    | EComma items ->
        List.fold collectAssignedNamesInExpr acc items
    | _ ->
        acc

let rec private collectAssignedNamesInStmt (acc: Set<string>) = function
    | SExpr expr ->
        collectAssignedNamesInExpr acc expr
    | SReturn(Some expr)
    | SThrow expr ->
        collectAssignedNamesInExpr acc expr
    | SReturn None
    | SBreak _
    | SContinue _
    | SEmpty ->
        acc
    | SVar(_, initOpt)
    | SLet(_, initOpt) ->
        match initOpt with
        | Some expr -> collectAssignedNamesInExpr acc expr
        | None -> acc
    | SConst(_, expr) ->
        collectAssignedNamesInExpr acc expr
    | SExportDefault expr ->
        collectAssignedNamesInExpr acc expr
    | SPrivateSymbolDecl _ ->
        acc
    | SBlock body
    | SSeq body ->
        List.fold collectAssignedNamesInStmt acc body
    | SIf(cond, thenStmt, elseStmt) ->
        let acc = collectAssignedNamesInExpr acc cond
        let acc = collectAssignedNamesInStmt acc thenStmt
        match elseStmt with
        | Some stmt -> collectAssignedNamesInStmt acc stmt
        | None -> acc
    | SWhile(cond, body) ->
        let acc = collectAssignedNamesInExpr acc cond
        collectAssignedNamesInStmt acc body
    | SDoWhile(body, cond) ->
        let acc = collectAssignedNamesInStmt acc body
        collectAssignedNamesInExpr acc cond
    | SFor(init, cond, step, body) ->
        let acc =
            match init with
            | Some stmt -> collectAssignedNamesInStmt acc stmt
            | None -> acc
        let acc =
            match cond with
            | Some expr -> collectAssignedNamesInExpr acc expr
            | None -> acc
        let acc =
            match step with
            | Some expr ->
                let stepAssigned = collectAssignedNamesInExpr Set.empty expr
                let stepAssigned =
                    match init with
                    | Some(SLet(name, _))
                    | Some(SConst(name, _)) -> Set.remove name stepAssigned
                    | _ -> stepAssigned
                Set.union acc stepAssigned
            | None -> acc
        collectAssignedNamesInStmt acc body
    | SForIn(decl, obj, body)
    | SForOf(decl, obj, body) ->
        let acc = Set.add (forDeclName decl) acc
        let acc = collectAssignedNamesInExpr acc obj
        collectAssignedNamesInStmt acc body
    | STry(tryBody, _, catchBody, finallyBody) ->
        let acc = List.fold collectAssignedNamesInStmt acc tryBody
        let acc = List.fold collectAssignedNamesInStmt acc catchBody
        match finallyBody with
        | Some body -> List.fold collectAssignedNamesInStmt acc body
        | None -> acc
    | SLabel(_, inner) ->
        collectAssignedNamesInStmt acc inner
    | SSwitch(expr, cases) ->
        let acc = collectAssignedNamesInExpr acc expr
        (acc, cases)
        ||> List.fold (fun acc case ->
            let acc =
                match case.Test with
                | Some test -> collectAssignedNamesInExpr acc test
                | None -> acc
            List.fold collectAssignedNamesInStmt acc case.Body)
    | SWith(expr, body) ->
        let acc = collectAssignedNamesInExpr acc expr
        List.fold collectAssignedNamesInStmt acc body
    | SImport _
    | SExport _ ->
        acc
    | SFunction _
    | SAsyncFunction _
    | SGeneratorFunction _ ->
        acc

let rec private collectAssignedCapturedByNestedFunctionsExpr (boundHere: Set<string>) (acc: Set<string>) = function
    | EFunction(_, _, body)
    | EAsyncFunction(_, _, body)
    | EGeneratorFunction(_, _, body) ->
        let free = bodyFreeVarsCached body
        let assigned = List.fold collectAssignedNamesInStmt Set.empty body
        let capturedAssigned = Set.intersect assigned free |> Set.intersect boundHere
        let nested = List.fold (collectAssignedCapturedByNestedFunctionsStmt boundHere) acc body
        Set.union nested capturedAssigned
    | ECall(target, args) ->
        let acc = collectAssignedCapturedByNestedFunctionsExpr boundHere acc target
        List.fold (collectAssignedCapturedByNestedFunctionsExpr boundHere) acc args
    | EProperty(obj, _) ->
        collectAssignedCapturedByNestedFunctionsExpr boundHere acc obj
    | EIndex(obj, key) ->
        let acc = collectAssignedCapturedByNestedFunctionsExpr boundHere acc obj
        collectAssignedCapturedByNestedFunctionsExpr boundHere acc key
    | EAssign(lhs, rhs)
    | ECompoundAssign(_, lhs, rhs)
    | EBinary(_, lhs, rhs) ->
        let acc = collectAssignedCapturedByNestedFunctionsExpr boundHere acc lhs
        collectAssignedCapturedByNestedFunctionsExpr boundHere acc rhs
    | EUnary(_, expr) ->
        collectAssignedCapturedByNestedFunctionsExpr boundHere acc expr
    | ETernary(cond, thenExpr, elseExpr) ->
        let acc = collectAssignedCapturedByNestedFunctionsExpr boundHere acc cond
        let acc = collectAssignedCapturedByNestedFunctionsExpr boundHere acc thenExpr
        collectAssignedCapturedByNestedFunctionsExpr boundHere acc elseExpr
    | EObject props ->
        (acc, props)
        ||> List.fold (fun acc (key, valueExpr) ->
            let acc =
                match key with
                | PropExpr keyExpr -> collectAssignedCapturedByNestedFunctionsExpr boundHere acc keyExpr
                | _ -> acc
            collectAssignedCapturedByNestedFunctionsExpr boundHere acc valueExpr)
    | EArray items
    | EComma items ->
        List.fold (collectAssignedCapturedByNestedFunctionsExpr boundHere) acc items
    | EAwait expr
    | EYield expr
    | EYieldStar expr
    | ESpread expr ->
        collectAssignedCapturedByNestedFunctionsExpr boundHere acc expr
    | ETemplateLiteral(_, exprs)
    | EBuiltinCall(_, exprs) ->
        List.fold (collectAssignedCapturedByNestedFunctionsExpr boundHere) acc exprs
    | _ ->
        acc

and private collectAssignedCapturedByNestedFunctionsStmt (boundHere: Set<string>) (acc: Set<string>) = function
    | SFunction(_, _, body)
    | SAsyncFunction(_, _, body)
    | SGeneratorFunction(_, _, body) ->
        let free = bodyFreeVarsCached body
        let assigned = List.fold collectAssignedNamesInStmt Set.empty body
        let capturedAssigned = Set.intersect assigned free |> Set.intersect boundHere
        let nested = List.fold (collectAssignedCapturedByNestedFunctionsStmt boundHere) acc body
        Set.union nested capturedAssigned
    | SExpr(EFunction(_, _, body))
    | SExpr(EAsyncFunction(_, _, body))
    | SExpr(EGeneratorFunction(_, _, body)) ->
        let free = bodyFreeVarsCached body
        let assigned = List.fold collectAssignedNamesInStmt Set.empty body
        let capturedAssigned = Set.intersect assigned free |> Set.intersect boundHere
        let nested = List.fold (collectAssignedCapturedByNestedFunctionsStmt boundHere) acc body
        Set.union nested capturedAssigned
    | SExpr expr
    | SReturn(Some expr)
    | SThrow expr
    | SExportDefault expr ->
        collectAssignedCapturedByNestedFunctionsExpr boundHere acc expr
    | SVar(_, initOpt)
    | SLet(_, initOpt) ->
        match initOpt with
        | Some expr -> collectAssignedCapturedByNestedFunctionsExpr boundHere acc expr
        | None -> acc
    | SConst(_, expr) ->
        collectAssignedCapturedByNestedFunctionsExpr boundHere acc expr
    | SBlock body
    | SSeq body ->
        List.fold (collectAssignedCapturedByNestedFunctionsStmt boundHere) acc body
    | SIf(_, thenStmt, elseStmt) ->
        let acc = collectAssignedCapturedByNestedFunctionsStmt boundHere acc thenStmt
        match elseStmt with
        | Some stmt -> collectAssignedCapturedByNestedFunctionsStmt boundHere acc stmt
        | None -> acc
    | SWhile(_, body)
    | SDoWhile(body, _) ->
        collectAssignedCapturedByNestedFunctionsStmt boundHere acc body
    | SFor(init, _, _, body) ->
        let acc =
            match init with
            | Some stmt -> collectAssignedCapturedByNestedFunctionsStmt boundHere acc stmt
            | None -> acc
        collectAssignedCapturedByNestedFunctionsStmt boundHere acc body
    | STry(tryBody, _, catchBody, finallyBody) ->
        let acc = List.fold (collectAssignedCapturedByNestedFunctionsStmt boundHere) acc tryBody
        let acc = List.fold (collectAssignedCapturedByNestedFunctionsStmt boundHere) acc catchBody
        match finallyBody with
        | Some body -> List.fold (collectAssignedCapturedByNestedFunctionsStmt boundHere) acc body
        | None -> acc
    | _ ->
        acc

let private collectMutableLocals (parameters: string list) (body: Stmt list) =
    let assigned = List.fold collectAssignedNamesInStmt Set.empty body
    let localNames = collectFunctionLocalNames body |> Set.ofList
    let parameterNames = parameters |> cleanParameterNames |> Set.ofList
    assigned |> Set.filter (fun name -> Set.contains name localNames || Set.contains name parameterNames)

let rec private collectSelfCapturedInitializersStmt (boundHere: Set<string>) (acc: Set<string>) = function
    | SVar(name, Some initExpr)
    | SLet(name, Some initExpr) ->
        let captured = collectNestedCapturedByFunctionsExpr boundHere Set.empty initExpr
        if Set.contains name captured then Set.add name acc else acc
    | SConst(name, initExpr) ->
        let captured = collectNestedCapturedByFunctionsExpr boundHere Set.empty initExpr
        if Set.contains name captured then Set.add name acc else acc
    | SBlock body
    | SSeq body ->
        List.fold (collectSelfCapturedInitializersStmt boundHere) acc body
    | SIf(_, thenStmt, elseStmt) ->
        let acc = collectSelfCapturedInitializersStmt boundHere acc thenStmt
        match elseStmt with
        | Some stmt -> collectSelfCapturedInitializersStmt boundHere acc stmt
        | None -> acc
    | SWhile(_, body)
    | SDoWhile(body, _) ->
        collectSelfCapturedInitializersStmt boundHere acc body
    | SFor(init, _, _, body) ->
        let acc =
            match init with
            | Some stmt -> collectSelfCapturedInitializersStmt boundHere acc stmt
            | None -> acc
        collectSelfCapturedInitializersStmt boundHere acc body
    | SForIn(_, _, body)
    | SForOf(_, _, body) ->
        collectSelfCapturedInitializersStmt boundHere acc body
    | STry(tryBody, _, catchBody, finallyBody) ->
        let acc = List.fold (collectSelfCapturedInitializersStmt boundHere) acc tryBody
        let acc = List.fold (collectSelfCapturedInitializersStmt boundHere) acc catchBody
        match finallyBody with
        | Some body -> List.fold (collectSelfCapturedInitializersStmt boundHere) acc body
        | None -> acc
    | SLabel(_, inner) ->
        collectSelfCapturedInitializersStmt boundHere acc inner
    | SSwitch(_, cases) ->
        (acc, cases) ||> List.fold (fun acc case -> List.fold (collectSelfCapturedInitializersStmt boundHere) acc case.Body)
    | SWith(_, body) ->
        List.fold (collectSelfCapturedInitializersStmt boundHere) acc body
    | _ ->
        acc

let private collectNeedsBoxing (parameters: string list) (body: Stmt list) =
    let localNames = collectFunctionLocalNames body |> Set.ofList
    let boundHere = Set.union localNames (parameters |> cleanParameterNames |> Set.ofList)
    // Any local captured by a nested function needs a cell. This already covers
    // nested assignments and self-capturing initializers, so avoid extra full
    // tree walks on large bundled scripts.
    List.fold (collectNestedCapturedByFunctionsStmt boundHere) Set.empty body

let rec private collectDirectExprRefs (acc: Set<string>) = function
    | EVar name -> Set.add name acc
    | EFunction _
    | EAsyncFunction _
    | EGeneratorFunction _ ->
        acc
    | ECall(target, args) ->
        let acc = collectDirectExprRefs acc target
        List.fold collectDirectExprRefs acc args
    | EProperty(obj, _) ->
        collectDirectExprRefs acc obj
    | EIndex(obj, key) ->
        let acc = collectDirectExprRefs acc obj
        collectDirectExprRefs acc key
    | EAssign(lhs, rhs)
    | EBinary(_, lhs, rhs) ->
        let acc = collectDirectExprRefs acc lhs
        collectDirectExprRefs acc rhs
    | EUnary(_, expr) ->
        collectDirectExprRefs acc expr
    | ETernary(a, b, c) ->
        let acc = collectDirectExprRefs acc a
        let acc = collectDirectExprRefs acc b
        collectDirectExprRefs acc c
    | EObject props ->
        (acc, props)
        ||> List.fold (fun acc (key, valueExpr) ->
            let acc =
                match key with
                | PropExpr keyExpr -> collectDirectExprRefs acc keyExpr
                | _ -> acc
            collectDirectExprRefs acc valueExpr)
    | EArray items
    | EComma items ->
        List.fold collectDirectExprRefs acc items
    | _ ->
        acc

let rec private collectDirectStmtRefs (acc: Set<string>) = function
    | SExpr expr ->
        collectDirectExprRefs acc expr
    | SReturn(Some expr)
    | SThrow expr ->
        collectDirectExprRefs acc expr
    | SReturn None
    | SBreak _
    | SContinue _ ->
        acc
    | SVar(_, initOpt)
    | SLet(_, initOpt) ->
        match initOpt with
        | Some expr -> collectDirectExprRefs acc expr
        | None -> acc
    | SConst(_, expr) ->
        collectDirectExprRefs acc expr
    | SExportDefault expr ->
        collectDirectExprRefs acc expr
    | SPrivateSymbolDecl _ ->
        acc
    | SBlock body
    | SSeq body ->
        List.fold collectDirectStmtRefs acc body
    | SIf(cond, thenStmt, elseStmt) ->
        let acc = collectDirectExprRefs acc cond
        let acc = collectDirectStmtRefs acc thenStmt
        match elseStmt with
        | Some stmt -> collectDirectStmtRefs acc stmt
        | None -> acc
    | SWhile(cond, body) ->
        let acc = collectDirectExprRefs acc cond
        collectDirectStmtRefs acc body
    | SDoWhile(body, cond) ->
        let acc = collectDirectStmtRefs acc body
        collectDirectExprRefs acc cond
    | SFor(init, cond, step, body) ->
        let acc =
            match init with
            | Some stmt -> collectDirectStmtRefs acc stmt
            | None -> acc
        let acc =
            match cond with
            | Some expr -> collectDirectExprRefs acc expr
            | None -> acc
        let acc =
            match step with
            | Some expr -> collectDirectExprRefs acc expr
            | None -> acc
        collectDirectStmtRefs acc body
    | SForIn(varDecl, obj, body)
    | SForOf(varDecl, obj, body) ->
        let acc =
            match varDecl with
            | ForExisting name -> Set.add name acc
            | _ -> acc
        let acc =
            match varDecl with
            | ForVar name
            | ForLet name
            | ForConst name -> Set.remove name acc
            | ForExisting _ -> acc
        let acc = collectDirectExprRefs acc obj
        collectDirectStmtRefs acc body
    | STry(tryBody, exnVar, catchBody, finallyBody) ->
        let acc = List.fold collectDirectStmtRefs acc tryBody
        let acc = Set.remove exnVar acc
        let acc = List.fold collectDirectStmtRefs acc catchBody
        match finallyBody with
        | Some body -> List.fold collectDirectStmtRefs acc body
        | None -> acc
    | SLabel(_, inner) ->
        collectDirectStmtRefs acc inner
    | SSwitch(expr, cases) ->
        let acc = collectDirectExprRefs acc expr
        (acc, cases)
        ||> List.fold (fun acc case ->
            let acc =
                match case.Test with
                | Some test -> collectDirectExprRefs acc test
                | None -> acc
            List.fold collectDirectStmtRefs acc case.Body)
    | SWith(expr, body) ->
        let acc = collectDirectExprRefs acc expr
        List.fold collectDirectStmtRefs acc body
    | SImport _
    | SExport _ ->
        acc
    | SFunction _
    | SAsyncFunction _
    | SGeneratorFunction _
    | SEmpty ->
        acc

let private collectDirectlyReferencedFunctionDeclarationNames (stmts: Stmt list) : string list =
    let rec collectPropertyBaseRefs acc = function
        | EProperty(EVar name, _)
        | EIndex(EVar name, _) ->
            Set.add name acc
        | ECall(target, args) ->
            let acc = collectPropertyBaseRefs acc target
            List.fold collectPropertyBaseRefs acc args
        | ENew(target, args) ->
            let acc = collectPropertyBaseRefs acc target
            List.fold collectPropertyBaseRefs acc args
        | EProperty(obj, _)
        | EIndex(obj, _) ->
            collectPropertyBaseRefs acc obj
        | EAssign(lhs, rhs)
        | ECompoundAssign(_, lhs, rhs)
        | EBinary(_, lhs, rhs) ->
            let acc = collectPropertyBaseRefs acc lhs
            collectPropertyBaseRefs acc rhs
        | EUnary(_, inner)
        | EAwait inner
        | EYield inner
        | EYieldStar inner
        | ESpread inner ->
            collectPropertyBaseRefs acc inner
        | ETernary(test, thenExpr, elseExpr) ->
            let acc = collectPropertyBaseRefs acc test
            let acc = collectPropertyBaseRefs acc thenExpr
            collectPropertyBaseRefs acc elseExpr
        | EArray elements
        | EComma elements ->
            List.fold collectPropertyBaseRefs acc elements
        | EObject props ->
            (acc, props)
            ||> List.fold (fun acc (key, valueExpr) ->
                let acc =
                    match key with
                    | PropExpr keyExpr -> collectPropertyBaseRefs acc keyExpr
                    | _ -> acc
                collectPropertyBaseRefs acc valueExpr)
        | ETemplateLiteral(_, exprs) ->
            List.fold collectPropertyBaseRefs acc exprs
        | EFunction _
        | EArrowFunction _
        | EAsyncFunction _
        | EGeneratorFunction _
        | EVar _
        | EThis
        | EBuiltinCall _
        | _ ->
            acc
    and collectPropertyBaseRefsStmt acc = function
        | SExpr expr
        | SReturn(Some expr)
        | SThrow expr
        | SExportDefault expr -> collectPropertyBaseRefs acc expr
        | SVar(_, Some expr)
        | SLet(_, Some expr) -> collectPropertyBaseRefs acc expr
        | SConst(_, expr) -> collectPropertyBaseRefs acc expr
        | SBlock body
        | SSeq body -> List.fold collectPropertyBaseRefsStmt acc body
        | SIf(test, thenStmt, elseStmt) ->
            let acc = collectPropertyBaseRefs acc test
            let acc = collectPropertyBaseRefsStmt acc thenStmt
            match elseStmt with
            | Some stmt -> collectPropertyBaseRefsStmt acc stmt
            | None -> acc
        | SWhile(test, body) ->
            collectPropertyBaseRefsStmt (collectPropertyBaseRefs acc test) body
        | SDoWhile(body, test) ->
            collectPropertyBaseRefs (collectPropertyBaseRefsStmt acc body) test
        | SFor(init, test, update, body) ->
            let acc = match init with Some stmt -> collectPropertyBaseRefsStmt acc stmt | None -> acc
            let acc = match test with Some expr -> collectPropertyBaseRefs acc expr | None -> acc
            let acc = match update with Some expr -> collectPropertyBaseRefs acc expr | None -> acc
            collectPropertyBaseRefsStmt acc body
        | SForIn(_, expr, body)
        | SForOf(_, expr, body) ->
            collectPropertyBaseRefsStmt (collectPropertyBaseRefs acc expr) body
        | STry(tryBody, _, catchBody, finallyBody) ->
            let acc = List.fold collectPropertyBaseRefsStmt acc tryBody
            let acc = List.fold collectPropertyBaseRefsStmt acc catchBody
            match finallyBody with
            | Some body -> List.fold collectPropertyBaseRefsStmt acc body
            | None -> acc
        | SLabel(_, inner) -> collectPropertyBaseRefsStmt acc inner
        | SSwitch(expr, cases) ->
            let acc = collectPropertyBaseRefs acc expr
            (acc, cases) ||> List.fold (fun acc case -> List.fold collectPropertyBaseRefsStmt acc case.Body)
        | SWith(expr, body) ->
            List.fold collectPropertyBaseRefsStmt (collectPropertyBaseRefs acc expr) body
        | SExport(ExportDecl stmt) -> collectPropertyBaseRefsStmt acc stmt
        | SImport _
        | SExport _
        | SPrivateSymbolDecl _
        | SFunction _
        | SAsyncFunction _
        | SGeneratorFunction _
        | SVar(_, None)
        | SLet(_, None)
        | SReturn None
        | SBreak _
        | SContinue _
        | SEmpty -> acc
    let refs = List.fold collectPropertyBaseRefsStmt Set.empty stmts
    let walkStmt acc = function
        | SFunction(name, _, _)
        | SAsyncFunction(name, _, _)
        | SGeneratorFunction(name, _, _) when Set.contains name refs ->
            if List.contains name acc then acc else acc @ [name]
        | _ ->
            acc
    List.fold walkStmt [] stmts

let private collectDirectFreeVars
    (parent: CompilerState)
    (parameters: string list)
    (body: Stmt list)
    =
    let locals =
        collectFunctionLocalNames body @ collectDirectlyReferencedFunctionDeclarationNames body
        |> Set.ofList
    let bound =
        cleanParameterNames parameters
        |> Set.ofList
        |> Set.union locals
    let refs = bodyFreeVarsCached body
    refs
    |> Set.filter (fun name -> not (Set.contains name bound))
    |> Set.filter (fun name ->
        match tryResolveLocal parent name, tryResolveCapture parent name with
        | Some _, _
        | _, Some _ -> true
        | _ -> false)
    |> Set.toList

let private planFunctionLayout
    (parent: CompilerState)
    (thisBinding: ThisBinding)
    (parameters: string list)
    (body: Stmt list)
    : FunctionCompilePlan
    =
    let directCaptures =
        collectDirectFreeVars parent parameters body
        |> List.mapi (fun i name -> {
            Name = name
            Slot = i
            CellKind =
                if Set.contains name parent.MutableLocals || Set.contains name parent.NeedsBoxing then ByBox else ByValue
        })
    let cleanParams = cleanParameterNames parameters
    let mutableLocals = collectMutableLocals cleanParams body
    let needsBoxing = collectNeedsBoxing cleanParams body
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_CAPTURES") = "1" then
        eprintfn "[blv3-captures] params=%A locals=%A parentMutable=%A parentBoxed=%A captures=%A needsBoxing=%A"
            parameters
            (collectFunctionLocalNames body)
            (parent.MutableLocals |> Set.toList)
            (parent.NeedsBoxing |> Set.toList)
            (directCaptures |> List.map (fun cap -> cap.Name, cap.CellKind))
            (needsBoxing |> Set.toList)
    if directCaptures |> List.exists (fun cap -> cap.Name.StartsWith("blv3_tmp_", StringComparison.Ordinal)) then
        eprintfn "[blv3-captures] mutableParent=%A captures=%A"
            (parent.MutableLocals |> Seq.filter (fun name -> name.StartsWith("blv3_tmp_", StringComparison.Ordinal)) |> Seq.toList)
            (directCaptures
             |> List.filter (fun cap -> cap.Name.StartsWith("blv3_tmp_", StringComparison.Ordinal))
             |> List.map (fun cap -> cap.Name, cap.CellKind))
    let cleanParamSet = cleanParams |> Set.ofList
    let fixedParamNames =
        parameters
        |> List.choose (fun p -> if isRestParameter p then None else Some (cleanParameterName p))
    let restParamNames =
        parameters
        |> List.choose (fun p -> if isRestParameter p then Some (cleanParameterName p) else None)
    {
        Parameters = parameters
        LocalNames =
            let bodyLocals =
                collectFunctionLocalNames body
                |> List.filter (fun name -> not (Set.contains name cleanParamSet))
            let seen = HashSet<string>(StringComparer.Ordinal)
            fixedParamNames @ bodyLocals @ restParamNames @ [
                    hiddenTempReceiverName
                    hiddenTempValueName
                    hiddenTempCallReceiverName
                    hiddenTempCallValueName
                    hiddenTempOuterCallReceiverName
                    hiddenTempOuterCallValueName
                    hiddenTempComputedKeyName
                    hiddenTempAssignReceiverName
                    hiddenTempAssignKeyName
                    hiddenTempObjectTargetName
                    hiddenTempBinaryLeftName
                    hiddenTempOuterObjectTargetName
                ]
            |> List.filter (fun name -> seen.Add name)
        MutableLocals = mutableLocals
        NeedsBoxing = needsBoxing
        EnvLayout = { Captures = directCaptures }
        ThisBinding = thisBinding
    }

let private planDeferredFunctionClosure
    (parent: CompilerState)
    (thisBinding: ThisBinding)
    (parameters: string list)
    (body: Stmt list)
    : FunctionCompilePlan
    =
    let directCaptures =
        collectDirectFreeVars parent parameters body
        |> List.mapi (fun i name -> {
            Name = name
            Slot = i
            CellKind =
                if Set.contains name parent.MutableLocals || Set.contains name parent.NeedsBoxing then ByBox else ByValue
        })
    {
        Parameters = parameters
        LocalNames = []
        MutableLocals = Set.empty
        NeedsBoxing = Set.empty
        EnvLayout = { Captures = directCaptures }
        ThisBinding = thisBinding
    }

let private createFunctionState
    (parent: CompilerState)
    (plan: FunctionCompilePlan)
    (nameOpt: string option)
    (isAsync: bool)
    (functionIndex: int option)
    (body: Stmt list)
    =
    let localBindings =
        plan.LocalNames
        |> List.mapi (fun i name -> name, firstLocalDisp - (i * 8))
    let locals =
        localBindings
        |> Map.ofList
    let localRootDisps = localBindings |> List.map snd
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_LOCALS") = "1" then
        eprintfn "[blv3-locals] params=%A locals=%A" plan.Parameters localBindings
    let captures =
        plan.EnvLayout.Captures
        |> List.map (fun cap -> cap.Name, cap.Slot)
        |> Map.ofList
    let captureKinds =
        plan.EnvLayout.Captures
        |> List.map (fun cap -> cap.Name, cap.CellKind)
        |> Map.ofList
    { parent with
        EntryKind = FunctionBody
        IsAsyncFunction = isAsync
        CurrentFunctionName = nameOpt
        CurrentFunctionIndex = functionIndex
        CurrentParameters = plan.Parameters |> cleanParameterNames |> List.filter (fun p -> not (String.IsNullOrWhiteSpace p))
        Scope = { Locals = locals; Captures = captures; CaptureKinds = captureKinds; LocalRootDisps = localRootDisps }
        ScriptGlobals = parent.ScriptGlobals
        JsEvalStackCapacity = jsEvalStackCapacity
        JsEvalStackDepth = 0
        HasTos = false
        HasNext = false
        CanonicalPhysicalEvalSlots = Set.empty
        ThisBindings = [plan.ThisBinding]
        MutableLocals = plan.MutableLocals
        NeedsBoxing = plan.NeedsBoxing
        Labels = Map.empty
        PendingLabel = None
        BreakStack = []
        ThrowStack = []
        ActiveExceptionHandlers = 0
        ActiveFinallyCleanups = []
        ActiveUnwindRegions = []
        LoopStack = []
    }

let private functionFrameSize (state: CompilerState) =
    let localCount =
        state.Scope.Locals
        |> Map.toSeq
        |> Seq.filter (fun (_, disp) -> disp < 0)
        |> Seq.length
    let rawSize = fixedFramePrefixSize + 16 + (state.JsEvalStackCapacity * 8) + (localCount * 8)
    (rawSize + 15) &&& ~~~15


let rec private isNoOpExpr = function
    | EUndefined
    | ENull
    | EBool _
    | ENumber _
    | EString _
    | ERegex _ -> true
    | EComma items -> items |> List.forall isNoOpExpr
    | _ -> false

let rec private isNoOpStmt = function
    | SEmpty -> true
    | SExpr expr -> isNoOpExpr expr
    | SBlock body
    | SSeq body -> body |> List.forall isNoOpStmt
    | _ -> false

let private emitReturnUndefined () =
    let buf = CodeBuffer()
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.ret ())
    { Code = buf.ToArray(); LabelOffsets = Map.empty; AddrPatches = [] }

let private contextSize = Js.Runtime.Context.ContextSize
let private globalThisDisp = int (Js.Runtime.Context.ContextOffsets.GlobalThis - int64 contextSize)
let private allocPtrDisp = int (Js.Runtime.Context.ContextOffsets.AllocPtr - int64 contextSize)
let private allocEndDisp = int (Js.Runtime.Context.ContextOffsets.AllocEnd - int64 contextSize)
let private entryRBPDisp = int (Js.Runtime.Context.ContextOffsets.EntryRBP - int64 contextSize)
let private exceptionValueDisp = int (Js.Runtime.Context.ContextOffsets.ExceptionValue - int64 contextSize)
let private exceptionHandlerChainDisp = int (Js.Runtime.Context.ContextOffsets.ExceptionHandlerChain - int64 contextSize)
let private typeErrorNullDisp = int (Js.Runtime.Context.ContextOffsets.TypeErrorNullValue - int64 contextSize)
let private typeErrorUndefinedDisp = int (Js.Runtime.Context.ContextOffsets.TypeErrorUndefinedValue - int64 contextSize)
let private gcRootSpillBaseDisp = int (Js.Runtime.Context.ContextOffsets.GcRootSpillBase - int64 contextSize)
let private gcRootSpillCountDisp = int (Js.Runtime.Context.ContextOffsets.GcRootSpillCount - int64 contextSize)
let private accessorGetterFnDisp = int (Js.Runtime.Context.ContextOffsets.AccessorGetterFn - int64 contextSize)
let private accessorThisObjDisp = int (Js.Runtime.Context.ContextOffsets.AccessorThisObj - int64 contextSize)
let private accessorSetterValueDisp = int (Js.Runtime.Context.ContextOffsets.AccessorSetterValue - int64 contextSize)
let private proxyTargetDisp = int (Js.Runtime.Context.ContextOffsets.ProxyTarget - int64 contextSize)
let private proxyPropKeyDisp = int (Js.Runtime.Context.ContextOffsets.ProxyPropKey - int64 contextSize)
let private proxyReceiverDisp = int (Js.Runtime.Context.ContextOffsets.ProxyReceiver - int64 contextSize)

let mutable private currentEmitterState : CompilerState option = None

let private updateCurrentEmitterState (f: CompilerState -> CompilerState) =
    match currentEmitterState with
    | Some state -> currentEmitterState <- Some (f state)
    | None -> ()

let private emitLeaRipRel32Placeholder (buf: CodeBuffer) (dst: Reg) =
    let rex = 0x48uy ||| (if int dst >= 8 then 0x04uy else 0uy)
    let modrm = byte (0x05 ||| (((int dst) &&& 7) <<< 3))
    buf.Emit([| rex; 0x8Duy; modrm; 0uy; 0uy; 0uy; 0uy |])
    buf.Position - 4

let private setOperandHomeState (depth: int) (hasTos: bool) (hasNext: bool) =
    updateCurrentEmitterState (fun state ->
        { state with
            JsEvalStackDepth = depth
            HasTos = hasTos
            HasNext = hasNext })

let private clearOperandHomeState () =
    setOperandHomeState 0 false false

let private emitRawCall (buf: CodeBuffer) (addr: int64) =
    buf.Emit(X64.movImm64 Reg.R11 (uint64 addr))
    buf.Emit(X64.callReg Reg.R11)

let private compileThreadedLoadNameToRsiWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RSI Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private getThreadedLoadNameToRsiWordAddr (jit: JitCompiler) =
    if threadedLoadNameToRsiWordAddr = 0L then
        threadedLoadNameToRsiWordAddr <- compileThreadedLoadNameToRsiWord jit
    threadedLoadNameToRsiWordAddr

let private emitRefreshAllocPtr (buf: CodeBuffer) =
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)

let private emitSyncAllocPtrToContext (buf: CodeBuffer) =
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)

let private emitStoreContextJsValueFromReg (buf: CodeBuffer) (disp: int) (reg: Reg) =
    buf.Emit(X64.truncate32 reg)
    buf.Emit(movMemDisp32Reg Reg.R14 disp reg)

let private emitStoreUndefinedToDisp (buf: CodeBuffer) (disp: int) =
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    storeLocalSlotFromRax buf disp

let private jsControlRootDisps =
    [ controlStateLayout.PendingThrow; controlStateLayout.LogicalLeft ]

let private jsSpreadRootDisps =
    [ spreadStateLayout.Source; spreadStateLayout.Length; spreadStateLayout.Index ]

let private jsLoopRootDisps =
    [ loopStateLayout.Iter; loopStateLayout.Length; loopStateLayout.Index; loopStateLayout.Source ]

let private jsCollectionRootDisps =
    [ int collectionStateLayout.ArrayLiteralTarget; int collectionStateLayout.ArgsArrayTarget ]

let private jsScratchRootDisps =
    [
        yield! jsControlRootDisps
        yield! jsSpreadRootDisps
        yield! jsLoopRootDisps
        yield! jsCollectionRootDisps
    ]

let private emitInitializeJsRootRegion (state: CompilerState) (buf: CodeBuffer) =
    for disp in jsScratchRootDisps do
        emitStoreUndefinedToDisp buf disp
    emitStoreUndefinedToDisp buf tosHomeDisp
    emitStoreUndefinedToDisp buf nextHomeDisp
    for i = 0 to state.JsEvalStackCapacity - 1 do
        emitStoreUndefinedToDisp buf (jsEvalStackBaseDisp - (i * 8))
    for KeyValue(_, disp) in state.Scope.Locals do
        if disp < 0 && disp <> tosHomeDisp && disp <> nextHomeDisp then
            emitStoreUndefinedToDisp buf disp

let private loadCurrentExprResultToRax (buf: CodeBuffer) =
    match currentEmitterState with
    | Some state when state.HasTos ->
        buf.Emit(movRegMemDisp32 Reg.RAX Reg.RBP tosHomeDisp)
    | _ ->
        ()

let private storeLocalSlotFromCurrentExpr (buf: CodeBuffer) (disp: int) =
    loadCurrentExprResultToRax buf
    storeLocalSlotFromRax buf disp

let private storeRootedValueSlotFromCurrentExpr (state: CompilerState) (buf: CodeBuffer) (slot: RootedValueSlot) =
    loadCurrentExprResultToRax buf
    storeRootedValueSlotFromRax state buf slot

let private jsEvalSpillDisp (index: int) =
    jsEvalStackBaseDisp - (index * 8)

let private storeJsEvalSpillFromRax (buf: CodeBuffer) (index: int) =
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.RBP (jsEvalSpillDisp index) Reg.RAX)

let private loadJsEvalSpillToReg (buf: CodeBuffer) (reg: Reg) (index: int) =
    buf.Emit(movRegMemDisp32 reg Reg.RBP (jsEvalSpillDisp index))
    buf.Emit(X64.truncate32 reg)

let private stageJsEvalStackState (state: CompilerState) =
    { state with
        // Staged expression lowering uses jsEval spill slot 0 as an explicit
        // temporary across calls; make that slot visible to the safepoint root
        // enumerator even though TOS/NEXT are being managed manually.
        JsEvalStackDepth = max state.JsEvalStackDepth 3
        HasTos = false
        HasNext = false }

let private emitPushCurrentExprResultOntoJsEvalStack (buf: CodeBuffer) =
    loadCurrentExprResultToRax buf
    buf.Emit(X64.truncate32 Reg.RAX)
    match currentEmitterState with
    | None ->
        buf.Emit(movMemDisp32Reg Reg.RBP tosHomeDisp Reg.RAX)
    | Some state ->
        match state.JsEvalStackDepth with
        | 0 ->
            buf.Emit(movMemDisp32Reg Reg.RBP tosHomeDisp Reg.RAX)
            currentEmitterState <-
                Some { state with JsEvalStackDepth = 1; HasTos = true; HasNext = false }
        | 1 ->
            buf.Emit(movRegMemDisp32 Reg.RCX Reg.RBP tosHomeDisp)
            buf.Emit(movMemDisp32Reg Reg.RBP nextHomeDisp Reg.RCX)
            buf.Emit(movMemDisp32Reg Reg.RBP tosHomeDisp Reg.RAX)
            currentEmitterState <-
                Some { state with JsEvalStackDepth = 2; HasTos = true; HasNext = true }
        | depth ->
            buf.Emit(movRegMemDisp32 Reg.RCX Reg.RBP nextHomeDisp)
            buf.Emit(movMemDisp32Reg Reg.RBP (jsEvalSpillDisp (depth - 2)) Reg.RCX)
            buf.Emit(movRegMemDisp32 Reg.RCX Reg.RBP tosHomeDisp)
            buf.Emit(movMemDisp32Reg Reg.RBP nextHomeDisp Reg.RCX)
            buf.Emit(movMemDisp32Reg Reg.RBP tosHomeDisp Reg.RAX)
            currentEmitterState <-
                Some
                    { state with
                        JsEvalStackDepth = depth + 1
                        HasTos = true
                        HasNext = true }

let private emitPopJsEvalValueToReg (buf: CodeBuffer) (reg: Reg) =
    let tmp = if reg = Reg.RCX then Reg.RDX else Reg.RCX
    match currentEmitterState with
    | None -> notYet "BaselineJIT3.emitPopJsEvalValueToReg missing emitter state"
    | Some state ->
        match state.JsEvalStackDepth with
        | depth when depth <= 0 ->
            notYet "BaselineJIT3.emitPopJsEvalValueToReg empty JS eval stack"
        | 1 ->
            buf.Emit(movRegMemDisp32 reg Reg.RBP tosHomeDisp)
            emitStoreUndefinedToDisp buf tosHomeDisp
            currentEmitterState <-
                Some { state with JsEvalStackDepth = 0; HasTos = false; HasNext = false }
        | 2 ->
            buf.Emit(movRegMemDisp32 reg Reg.RBP tosHomeDisp)
            buf.Emit(movRegMemDisp32 tmp Reg.RBP nextHomeDisp)
            buf.Emit(movMemDisp32Reg Reg.RBP tosHomeDisp tmp)
            emitStoreUndefinedToDisp buf nextHomeDisp
            currentEmitterState <-
                Some { state with JsEvalStackDepth = 1; HasTos = true; HasNext = false }
        | depth ->
            buf.Emit(movRegMemDisp32 reg Reg.RBP tosHomeDisp)
            buf.Emit(movRegMemDisp32 tmp Reg.RBP nextHomeDisp)
            buf.Emit(movMemDisp32Reg Reg.RBP tosHomeDisp tmp)
            loadJsEvalSpillToReg buf tmp (depth - 3)
            buf.Emit(movMemDisp32Reg Reg.RBP nextHomeDisp tmp)
            emitStoreUndefinedToDisp buf (jsEvalSpillDisp (depth - 3))
            currentEmitterState <-
                Some
                    { state with
                        JsEvalStackDepth = depth - 1
                        HasTos = true
                        HasNext = true }

let private emitLoadStagedJsEvalStackItemToReg (buf: CodeBuffer) (depth: int) (reg: Reg) (index: int) =
    if index < 0 || index >= depth then
        notYet (sprintf "BaselineJIT3.emitLoadStagedJsEvalStackItemToReg depth=%d index=%d" depth index)
    elif depth = 1 then
        buf.Emit(movRegMemDisp32 reg Reg.RBP tosHomeDisp)
    elif index < depth - 2 then
        loadJsEvalSpillToReg buf reg index
    elif index = depth - 2 then
        buf.Emit(movRegMemDisp32 reg Reg.RBP nextHomeDisp)
    else
        buf.Emit(movRegMemDisp32 reg Reg.RBP tosHomeDisp)

let private emitStageCurrentExprResultInJsEvalSpill (buf: CodeBuffer) (index: int) =
    loadCurrentExprResultToRax buf
    storeJsEvalSpillFromRax buf index
    updateCurrentEmitterState (fun state ->
        { state with
            JsEvalStackDepth = max state.JsEvalStackDepth (index + 3)
            HasTos = state.HasTos
            HasNext = state.HasNext })

let private currentJsEvalSpillCount () =
    match currentEmitterState with
    | Some state -> max 0 (state.JsEvalStackDepth - 2)
    | None -> 0

let private storeTosFromRax (buf: CodeBuffer) =
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.RBP tosHomeDisp Reg.RAX)
    updateCurrentEmitterState (fun state ->
        if state.HasNext then
            { state with JsEvalStackDepth = max 2 state.JsEvalStackDepth; HasTos = true; HasNext = true }
        else
            { state with JsEvalStackDepth = max 1 state.JsEvalStackDepth; HasTos = true; HasNext = false })

let private loadTosToReg (buf: CodeBuffer) (reg: Reg) =
    buf.Emit(movRegMemDisp32 reg Reg.RBP tosHomeDisp)
    buf.Emit(X64.truncate32 reg)

let private storeNextFromRax (buf: CodeBuffer) =
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.RBP nextHomeDisp Reg.RAX)
    updateCurrentEmitterState (fun state ->
        if state.HasTos then
            { state with JsEvalStackDepth = max 2 state.JsEvalStackDepth; HasTos = true; HasNext = true }
        else
            { state with JsEvalStackDepth = max 1 state.JsEvalStackDepth; HasTos = false; HasNext = true })

let private loadNextToReg (buf: CodeBuffer) (reg: Reg) =
    buf.Emit(movRegMemDisp32 reg Reg.RBP nextHomeDisp)
    buf.Emit(X64.truncate32 reg)

let private pushJsFromRax (buf: CodeBuffer) =
    emitPushCurrentExprResultOntoJsEvalStack buf

let private popJsToReg (buf: CodeBuffer) (reg: Reg) =
    emitPopJsEvalValueToReg buf reg

let private peekJsTopToReg (buf: CodeBuffer) (reg: Reg) =
    loadTosToReg buf reg

let private peekJsBelowTopToReg (buf: CodeBuffer) (reg: Reg) =
    loadNextToReg buf reg

let private setSingleJsResultFromRax (buf: CodeBuffer) =
    storeTosFromRax buf
    updateCurrentEmitterState (fun state ->
        { state with
            // Nested expression emission can protect outer operands in JS eval spills.
            // Replacing the current expression result must not make those spills
            // invisible to later nested codegen, or the next binary/call argument can
            // reuse spill 0 and overwrite the protected outer value.
            JsEvalStackDepth = max 1 state.JsEvalStackDepth
            HasTos = true
            HasNext = false })

let private normalizeJoinResultToTos (buf: CodeBuffer) =
    setSingleJsResultFromRax buf

let private normalizeJoinNoResult () =
    clearOperandHomeState ()

let private controlStateDisp = function
    | PendingThrow -> controlStateLayout.PendingThrow
    | PendingThrowMode -> controlStateLayout.PendingThrowMode
    | LogicalLeft -> controlStateLayout.LogicalLeft

let private storeControlStateFromRax (buf: CodeBuffer) (slot: ControlStateSlot) =
    buf.Emit(movMemDisp32Reg Reg.RBP (controlStateDisp slot) Reg.RAX)

let private loadControlStateToReg (buf: CodeBuffer) (slot: ControlStateSlot) (reg: Reg) =
    buf.Emit(movRegMemDisp32 reg Reg.RBP (controlStateDisp slot))
    buf.Emit(X64.truncate32 reg)

let private storeArrayTargetFromRax (buf: CodeBuffer) =
    loadCurrentExprResultToRax buf
    buf.Emit(movMemDisp32Reg Reg.RBP collectionStateLayout.ArrayLiteralTarget Reg.RAX)

let private storeArrayTargetWithRawRax (buf: CodeBuffer) =
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.RBP collectionStateLayout.ArrayLiteralTarget Reg.RAX)

let private loadArrayTargetToRax (buf: CodeBuffer) =
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.RBP collectionStateLayout.ArrayLiteralTarget)
    buf.Emit(X64.truncate32 Reg.RAX)

let private storeArgsArrayTargetFromRax (buf: CodeBuffer) =
    loadCurrentExprResultToRax buf
    buf.Emit(movMemDisp32Reg Reg.RBP collectionStateLayout.ArgsArrayTarget Reg.RAX)

let private storeArgsArrayTargetWithRawRax (buf: CodeBuffer) =
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.RBP collectionStateLayout.ArgsArrayTarget Reg.RAX)

let private loadArgsArrayTargetToRax (buf: CodeBuffer) =
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.RBP collectionStateLayout.ArgsArrayTarget)
    buf.Emit(X64.truncate32 Reg.RAX)

let private loadArgsArrayTargetToReg (buf: CodeBuffer) (reg: Reg) =
    buf.Emit(movRegMemDisp32 reg Reg.RBP collectionStateLayout.ArgsArrayTarget)
    buf.Emit(X64.truncate32 reg)

let private loadCollectionTargetToReg (buf: CodeBuffer) (target: CollectionTarget) (reg: Reg) =
    match target with
    | ArrayLiteralTarget ->
        buf.Emit(movRegMemDisp32 reg Reg.RBP collectionStateLayout.ArrayLiteralTarget)
        buf.Emit(X64.truncate32 reg)
    | ArgsArrayTarget ->
        buf.Emit(movRegMemDisp32 reg Reg.RBP collectionStateLayout.ArgsArrayTarget)
        buf.Emit(X64.truncate32 reg)

let private storeCollectionTargetWithRawRax (buf: CodeBuffer) (target: CollectionTarget) =
    match target with
    | ArrayLiteralTarget -> storeArrayTargetWithRawRax buf
    | ArgsArrayTarget -> storeArgsArrayTargetWithRawRax buf

let private spreadStateDisp = function
    | SpreadSource -> spreadStateLayout.Source
    | SpreadLen -> spreadStateLayout.Length
    | SpreadIdx -> spreadStateLayout.Index

let private storeSpreadStateFromRax (buf: CodeBuffer) (slot: SpreadStateSlot) =
    loadCurrentExprResultToRax buf
    buf.Emit(movMemDisp32Reg Reg.RBP (spreadStateDisp slot) Reg.RAX)

let private storeSpreadStateWithRawRax (buf: CodeBuffer) (slot: SpreadStateSlot) =
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(movMemDisp32Reg Reg.RBP (spreadStateDisp slot) Reg.RAX)

let private loadSpreadStateToReg (buf: CodeBuffer) (slot: SpreadStateSlot) (reg: Reg) =
    buf.Emit(movRegMemDisp32 reg Reg.RBP (spreadStateDisp slot))
    buf.Emit(X64.truncate32 reg)

let private loopStateDisp = function
    | LoopSource -> loopStateLayout.Source
    | LoopIter -> loopStateLayout.Iter
    | LoopLen -> loopStateLayout.Length
    | LoopIdx -> loopStateLayout.Index

let private storeLoopStateFromRax (buf: CodeBuffer) (slot: LoopStateSlot) =
    loadCurrentExprResultToRax buf
    buf.Emit(movMemDisp32Reg Reg.RBP (loopStateDisp slot) Reg.RAX)

let private storeLoopStateWithRawRax (buf: CodeBuffer) (slot: LoopStateSlot) =
    buf.Emit(movMemDisp32Reg Reg.RBP (loopStateDisp slot) Reg.RAX)

let private loadLoopStateToReg (buf: CodeBuffer) (slot: LoopStateSlot) (reg: Reg) =
    buf.Emit(movRegMemDisp32 reg Reg.RBP (loopStateDisp slot))
    buf.Emit(X64.truncate32 reg)

let private storeLoopStateFromReg (buf: CodeBuffer) (slot: LoopStateSlot) (reg: Reg) =
    buf.Emit(movMemDisp32Reg Reg.RBP (loopStateDisp slot) reg)

let private getJsRootDisps (state: CompilerState) =
    [
        if state.EntryKind = FunctionBody then
            yield callFrameEnvDisp
        yield! jsScratchRootDisps
        yield tosHomeDisp
        yield nextHomeDisp
        let spillDepth = max 0 (state.JsEvalStackDepth - 2)
        for i = 0 to spillDepth - 1 do
            yield jsEvalStackBaseDisp - (i * 8)
        yield! state.Scope.LocalRootDisps
    ]

let private emitNormalizeOperandHomesForSafepoint (buf: CodeBuffer) (state: CompilerState) =
    if not state.HasTos then
        emitStoreUndefinedToDisp buf tosHomeDisp
    if not state.HasNext then
        emitStoreUndefinedToDisp buf nextHomeDisp

let private emitSafepointRootCopyLoop (jit: JitCompiler) (buf: CodeBuffer) (rootFrameBase: Reg) (rootDisps: int list) =
    let rootCount = rootDisps.Length
    if rootCount > 0 then
        let tablePtr = rootDispTableFor rootDisps
        if useSafepointRootLoopStubs() then
            let savedRegs = [ Reg.RAX; Reg.RDI; Reg.RSI; Reg.RDX; Reg.RCX; Reg.R8; Reg.R9; Reg.R10; Reg.R11 ]
            for reg in savedRegs do
                buf.Emit(X64.push reg)
            buf.Emit(X64.movImm64 Reg.RDI (uint64 tablePtr))
            buf.Emit(X64.movImm64 Reg.RSI (uint64 rootCount))
            if rootFrameBase = Reg.RSP then
                buf.Emit(X64.movRegReg Reg.RDX Reg.RSP)
                buf.Emit(X64.addImm32 Reg.RDX (savedRegs.Length * 8))
            else
                buf.Emit(X64.movRegReg Reg.RDX rootFrameBase)
            emitRawCall buf (getSafepointRootCopyStub jit)
            for reg in List.rev savedRegs do
                buf.Emit(X64.pop reg)
        else
            buf.Emit(X64.movImm64 Reg.R8 (uint64 tablePtr))
            buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
            buf.Emit(X64.movImm64 Reg.R10 (uint64 rootCount))
            let loopPos = buf.Position
            buf.Emit(X64.cmpImm32 Reg.R10 0)
            buf.Emit(X64.jeRel32 0)
            let donePatch = buf.Position - 4
            buf.Emit(movsxdRegMemSibDisp8 Reg.R11 Reg.R8 Reg.R9 1 0y)
            buf.Emit(movReg32MemSibDisp8 Reg.R11 Reg.RBP Reg.R11 1 0y)
            buf.Emit(movMemSibDisp8Reg Reg.RSP Reg.R9 2 16y Reg.R11)
            buf.Emit(X64.addImm32 Reg.R9 4)
            buf.Emit(X64.subImm32 Reg.R10 1)
            buf.Emit(X64.jmpRel32 0)
            let loopPatch = buf.Position - 4
            let donePos = buf.Position
            buf.PatchInt32(donePatch, donePos - (donePatch + 4))
            buf.PatchInt32(loopPatch, loopPos - (loopPatch + 4))

let private emitSafepointRootRestoreLoop (jit: JitCompiler) (buf: CodeBuffer) (rootFrameBase: Reg) (rootDisps: int list) =
    let rootCount = rootDisps.Length
    if rootCount > 0 then
        let tablePtr = rootDispTableFor rootDisps
        if useSafepointRootLoopStubs() then
            let savedRegs = [ Reg.RAX; Reg.RDI; Reg.RSI; Reg.RDX; Reg.RCX; Reg.R8; Reg.R9; Reg.R10; Reg.R11 ]
            for reg in savedRegs do
                buf.Emit(X64.push reg)
            buf.Emit(X64.movImm64 Reg.RDI (uint64 tablePtr))
            buf.Emit(X64.movImm64 Reg.RSI (uint64 rootCount))
            if rootFrameBase = Reg.RSP then
                buf.Emit(X64.movRegReg Reg.RDX Reg.RSP)
                buf.Emit(X64.addImm32 Reg.RDX (savedRegs.Length * 8))
            else
                buf.Emit(X64.movRegReg Reg.RDX rootFrameBase)
            emitRawCall buf (getSafepointRootRestoreStub jit)
            for reg in List.rev savedRegs do
                buf.Emit(X64.pop reg)
        else
            buf.Emit(X64.movImm64 Reg.R8 (uint64 tablePtr))
            buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
            buf.Emit(X64.movImm64 Reg.R10 (uint64 rootCount))
            let loopPos = buf.Position
            buf.Emit(X64.cmpImm32 Reg.R10 0)
            buf.Emit(X64.jeRel32 0)
            let donePatch = buf.Position - 4
            buf.Emit(movReg32MemSibDisp8 Reg.R11 rootFrameBase Reg.R9 2 16y)
            buf.Emit(movsxdRegMemSibDisp8 Reg.RDX Reg.R8 Reg.R9 1 0y)
            buf.Emit(movMemSibDisp8Reg32 Reg.RBP Reg.RDX 1 0y Reg.R11)
            buf.Emit(X64.addImm32 Reg.R9 4)
            buf.Emit(X64.subImm32 Reg.R10 1)
            buf.Emit(X64.jmpRel32 0)
            let loopPatch = buf.Position - 4
            let donePos = buf.Position
            buf.PatchInt32(donePatch, donePos - (donePatch + 4))
            buf.PatchInt32(loopPatch, loopPos - (loopPatch + 4))

let private emitGcSafeRawCallWithAllocPtrPost
    (emitAllocPtrPostCall: CodeBuffer -> unit)
    (buf: CodeBuffer)
    (addr: int64)
    (argQwordCount: int)
    (emitArgs: unit -> unit)
    =
    match currentEmitterState with
    | None ->
        emitArgs()
        emitRawCall buf addr
        buf.Emit(X64.truncate32 Reg.RAX)
        if argQwordCount > 0 then
            buf.Emit(X64.addImm32 Reg.RSP (argQwordCount * 8))
        emitAllocPtrPostCall buf
    | Some state ->
        emitNormalizeOperandHomesForSafepoint buf state
        let rootDisps = getJsRootDisps state
        let rootCount = rootDisps.Length
        let rootFrameBytes = 16 + rootCount * 8
        let totalQwords = (rootFrameBytes / 8) + argQwordCount
        let alignPad = if totalQwords % 2 = 1 then 8 else 0

        buf.Emit(X64.subImm32 Reg.RSP rootFrameBytes)
        buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 gcRootSpillBaseDisp)
        buf.Emit(movMemReg Reg.RSP Reg.RDX)
        buf.Emit(X64.movImm64 Reg.RDX (uint64 rootCount))
        buf.Emit(movMemDisp8Reg Reg.RSP 8y Reg.RDX)

        emitSafepointRootCopyLoop state.Jit buf Reg.RSP rootDisps

        buf.Emit(X64.movRegReg Reg.RDX Reg.RSP)
        buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillBaseDisp Reg.RDX)
        buf.Emit(X64.movImm64 Reg.RDX (uint64 rootCount))
        buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillCountDisp Reg.RDX)

        if alignPad > 0 then
            buf.Emit(X64.subImm32 Reg.RSP alignPad)
        emitArgs()
        emitRawCall buf addr
        buf.Emit(X64.truncate32 Reg.RAX)
        if argQwordCount * 8 + alignPad > 0 then
            buf.Emit(X64.addImm32 Reg.RSP (argQwordCount * 8 + alignPad))

        emitSafepointRootRestoreLoop state.Jit buf Reg.RSP rootDisps

        buf.Emit(movRegMem Reg.RDX Reg.RSP)
        buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillBaseDisp Reg.RDX)
        buf.Emit(X64.xorRegReg Reg.RDX Reg.RDX)
        buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillCountDisp Reg.RDX)
        buf.Emit(X64.addImm32 Reg.RSP rootFrameBytes)
        emitAllocPtrPostCall buf

let private emitGcSafeRawCall (buf: CodeBuffer) (addr: int64) (argQwordCount: int) (emitArgs: unit -> unit) =
    emitGcSafeRawCallWithAllocPtrPost emitSyncAllocPtrToContext buf addr argQwordCount emitArgs

let private emitGcSafeRawCallRefreshAllocPtr (buf: CodeBuffer) (addr: int64) (argQwordCount: int) (emitArgs: unit -> unit) =
    emitGcSafeRawCallWithAllocPtrPost emitRefreshAllocPtr buf addr argQwordCount emitArgs

let private emitGcSafeRawCallSyncAndRefreshAllocPtr (buf: CodeBuffer) (addr: int64) (argQwordCount: int) (emitArgs: unit -> unit) =
    emitSyncAllocPtrToContext buf
    emitGcSafeRawCallWithAllocPtrPost emitRefreshAllocPtr buf addr argQwordCount emitArgs

let private emitBuiltinCall0 (buf: CodeBuffer) (addr: int64) =
    let emitCall =
        if addr = getBuiltinAddr "method_arr_push_ctx" then
            emitGcSafeRawCallSyncAndRefreshAllocPtr
        else
            emitGcSafeRawCall
    emitCall buf addr 0 (fun () -> ())

let private emitBuiltinCall1FromRax (buf: CodeBuffer) (addr: int64) =
    loadCurrentExprResultToRax buf
    emitGcSafeRawCall buf addr 1 (fun () ->
        buf.Emit(X64.push Reg.RAX)
    )

let private emitBuiltinCall1WithRawRax (buf: CodeBuffer) (addr: int64) =
    buf.Emit(X64.movRegReg Reg.RCX Reg.RAX)
    let emitCall =
        if addr = getBuiltinAddr "blv3_osr_enter_snapshot" then
            emitGcSafeRawCallSyncAndRefreshAllocPtr
        else
            emitGcSafeRawCall
    emitCall buf addr 1 (fun () ->
        buf.Emit(X64.push Reg.RCX)
    )

let private emitNonGcBuiltinCall1WithRawRax (buf: CodeBuffer) (addr: int64) =
    let savedState = currentEmitterState
    currentEmitterState <- None
    emitBuiltinCall1WithRawRax buf addr
    currentEmitterState <- savedState

let private emitBuiltinCall2RdiRsi (buf: CodeBuffer) (addr: int64) =
    let emitCall =
        if
            addr = getBuiltinAddr "method_arr_push"
            || addr = getBuiltinAddr "method_arr_unshift"
            || addr = getBuiltinAddr "arr_push"
            || addr = getBuiltinAddr "strictEqual"
            || addr = getBuiltinAddr "obj_get_by_name"
            || addr = getBuiltinAddr "obj_get_by_val"
            || addr = getBuiltinAddr "obj_keys_enum"
            || addr = getBuiltinAddr "obj_values"
            || addr = getBuiltinAddr "obj_entries"
            || addr = getBuiltinAddr "obj_symbol_keys"
            || addr = getBuiltinAddr "js_object_get_own_property_symbols"
            || addr = getBuiltinAddr "blv3_osr_snapshot2"
            || addr = getBuiltinAddr "blv3_osr_enter_snapshot"
        then
            emitGcSafeRawCallSyncAndRefreshAllocPtr
        else
            emitGcSafeRawCall
    emitCall buf addr 2 (fun () ->
        buf.Emit(X64.push Reg.RSI)
        buf.Emit(X64.push Reg.RDI)
    )

let private emitBuiltinCall3RdiRsiRdx (buf: CodeBuffer) (addr: int64) =
    buf.Emit(X64.movRegReg Reg.RCX Reg.RDX)
    let emitCall =
        if
            addr = getBuiltinAddr "obj_set_by_val"
            || addr = getBuiltinAddr "obj_set_by_val"
            || addr = getBuiltinAddr "obj_set_prop"
            || addr = getBuiltinAddr "obj_set_prop_flags"
            || addr = getBuiltinAddr "js_object_define_properties"
            || addr = getBuiltinAddr "fn_apply"
            || addr = getBuiltinAddr "fn_apply"
            || addr = getBuiltinAddr "closure_create_nocaptures"
        then
            emitGcSafeRawCallSyncAndRefreshAllocPtr
        else
            emitGcSafeRawCall
    emitCall buf addr 3 (fun () ->
        buf.Emit(X64.push Reg.RCX)
        buf.Emit(X64.push Reg.RSI)
        buf.Emit(X64.push Reg.RDI)
    )

let private emitBuiltinCall3RdiRsiRdxRefreshAllocPtr (buf: CodeBuffer) (addr: int64) =
    buf.Emit(X64.movRegReg Reg.RCX Reg.RDX)
    emitGcSafeRawCallRefreshAllocPtr buf addr 3 (fun () ->
        buf.Emit(X64.push Reg.RCX)
        buf.Emit(X64.push Reg.RSI)
        buf.Emit(X64.push Reg.RDI)
    )

let private emitBuiltinCall4RdiRsiRdxRcx (buf: CodeBuffer) (addr: int64) =
    buf.Emit(X64.movRegReg Reg.R8 Reg.RDX)
    buf.Emit(X64.movRegReg Reg.R9 Reg.RCX)
    let emitCall =
        if
            addr = getBuiltinAddr "closure_create1_val"
            || addr = getBuiltinAddr "closure_create_empty_env"
            || addr = getBuiltinAddr "closure_create_env"
            || addr = getBuiltinAddr "js_array_from"
            || addr = getBuiltinAddr "js_object_define_property"
        then
            emitGcSafeRawCallSyncAndRefreshAllocPtr
        else
            emitGcSafeRawCall
    emitCall buf addr 4 (fun () ->
        buf.Emit(X64.push Reg.R9)
        buf.Emit(X64.push Reg.R8)
        buf.Emit(X64.push Reg.RSI)
        buf.Emit(X64.push Reg.RDI)
    )

let private emitBuiltinCall5RdiRsiRdxRcxR8 (buf: CodeBuffer) (addr: int64) =
    buf.Emit(X64.movRegReg Reg.R9 Reg.R8)
    buf.Emit(X64.movRegReg Reg.R10 Reg.RDX)
    let emitCall =
        if addr = getBuiltinAddr "proxy_create"
           || addr = getBuiltinAddr "blv3_osr_snapshot5" then
            emitGcSafeRawCallSyncAndRefreshAllocPtr
        else
            emitGcSafeRawCall
    emitCall buf addr 5 (fun () ->
        buf.Emit(X64.push Reg.R9)
        buf.Emit(X64.push Reg.RCX)
        buf.Emit(X64.push Reg.R10)
        buf.Emit(X64.push Reg.RSI)
        buf.Emit(X64.push Reg.RDI)
    )

let private emitBuiltinCall6RdiRsiRdxRcxR8R9 (buf: CodeBuffer) (addr: int64) =
    buf.Emit(X64.movRegReg Reg.R10 Reg.RDX)
    let emitCall =
        if addr = getBuiltinAddr "closure_create3"
           || addr = getBuiltinAddr "blv3_osr_snapshot6" then
            emitGcSafeRawCallSyncAndRefreshAllocPtr
        else
            emitGcSafeRawCall
    emitCall buf addr 6 (fun () ->
        buf.Emit(X64.push Reg.R9)
        buf.Emit(X64.push Reg.R8)
        buf.Emit(X64.push Reg.RCX)
        buf.Emit(X64.push Reg.R10)
        buf.Emit(X64.push Reg.RSI)
        buf.Emit(X64.push Reg.RDI)
    )

let private emitBuiltinCall7RdiRsiRdxRcxR8R9R10 (buf: CodeBuffer) (addr: int64) =
    buf.Emit(X64.movRegReg Reg.R11 Reg.RDX)
    let emitCall =
        if addr = getBuiltinAddr "blv3_osr_snapshot7" then
            emitGcSafeRawCallSyncAndRefreshAllocPtr
        else
            emitGcSafeRawCall
    emitCall buf addr 7 (fun () ->
        buf.Emit(X64.push Reg.R10)
        buf.Emit(X64.push Reg.R9)
        buf.Emit(X64.push Reg.R8)
        buf.Emit(X64.push Reg.RCX)
        buf.Emit(X64.push Reg.R11)
        buf.Emit(X64.push Reg.RSI)
        buf.Emit(X64.push Reg.RDI)
    )

let private emitBuiltinCallNFromJsEvalStack (buf: CodeBuffer) (addr: int64) (argc: int) =
    emitGcSafeRawCall buf addr argc (fun () ->
        for i = argc - 1 downto 0 do
            emitLoadStagedJsEvalStackItemToReg buf argc Reg.RAX i
            buf.Emit(X64.push Reg.RAX)
    )

let private patchRel32 (buf: CodeBuffer) (patchOffset: int) (targetPos: int) =
    buf.PatchInt32(patchOffset, targetPos - (patchOffset + 4))

let private traceLoopPatches =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_LOOPS") = "1"

let private emitToBooleanIntoRax (buf: CodeBuffer) =
    loadCurrentExprResultToRax buf
    emitNonGcBuiltinCall1WithRawRax buf (getBuiltinAddr "js_not")
    emitNonGcBuiltinCall1WithRawRax buf (getBuiltinAddr "js_not")

let private emitRawToNumberIntoRax (buf: CodeBuffer) =
    buf.Emit(X64.movRegReg Reg.RCX Reg.RAX)
    buf.Emit(X64.movImm64 Reg.RDX 7UL)
    buf.Emit(andRegReg Reg.RCX Reg.RDX)
    buf.Emit(X64.cmpImm32 Reg.RCX (int Js.Value.Tagged.Tag.Smi))
    buf.Emit(X64.jeRel32 0)
    let jeDonePatch = buf.Position - 4

    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsNull))
    buf.Emit(X64.jeRel32 0)
    let jeZeroPatch = buf.Position - 4

    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsFalse))
    buf.Emit(X64.jeRel32 0)
    let jeZero2Patch = buf.Position - 4

    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
    buf.Emit(X64.jeRel32 0)
    let jeOnePatch = buf.Position - 4

    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.jeRel32 0)
    let jeNaNPatch = buf.Position - 4

    let fallbackPos = buf.Position
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "toNumber")
    buf.Emit(X64.jmpRel32 0)
    let jmpDoneFromFallbackPatch = buf.Position - 4

    let zeroPos = buf.Position
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 0)))
    buf.Emit(X64.jmpRel32 0)
    let jmpDoneFromZeroPatch = buf.Position - 4

    let onePos = buf.Position
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 1)))
    buf.Emit(X64.jmpRel32 0)
    let jmpDoneFromOnePatch = buf.Position - 4

    let nanPos = buf.Position
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (BitConverter.DoubleToInt64Bits Double.NaN)))
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "allocNumber")
    let donePos = buf.Position

    patchRel32 buf jeDonePatch donePos
    patchRel32 buf jeZeroPatch zeroPos
    patchRel32 buf jeZero2Patch zeroPos
    patchRel32 buf jeOnePatch onePos
    patchRel32 buf jeNaNPatch nanPos
    patchRel32 buf jmpDoneFromFallbackPatch donePos
    patchRel32 buf jmpDoneFromZeroPatch donePos
    patchRel32 buf jmpDoneFromOnePatch donePos

let private emitToNumberIntoRax (buf: CodeBuffer) =
    loadCurrentExprResultToRax buf
    emitRawToNumberIntoRax buf

let private emitLoadCurrentThis (state: CompilerState) (buf: CodeBuffer) =
    match currentThisBinding state with
    | IncomingThisArg ->
        buf.Emit(movRegMemDisp32 Reg.RAX Reg.RBP callFrameThisDisp)
    | ScriptGlobalThis ->
        buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R14 globalThisDisp)
        emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")
    | NoThisBinding ->
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))

let private emitLoadGlobalThis (buf: CodeBuffer) =
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R14 globalThisDisp)
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")

let private emitLoadGlobalNamed (buf: CodeBuffer) (name: string) =
    if System.Environment.GetEnvironmentVariable("JS_BLV3_TRACE_IT_FLOW") = "1" && name = "Symbol" then
        eprintfn "[blv3-emit-load-global] %s" name
    emitLoadGlobalThis buf
    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (getPropertyNameOffset name)))
    buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    emitBuiltinCall2RdiRsi buf (getBuiltinAddr "obj_get_by_name")

let private tryConstantComputedPropertyName = function
    | EString s -> Some s
    | EProperty(EVar "Symbol", "iterator") -> Some "@@1"
    | EProperty(EVar "Symbol", "toPrimitive") -> Some "@@2"
    | EProperty(EVar "Symbol", "toStringTag") -> Some "@@3"
    | EProperty(EVar "Symbol", "hasInstance") -> Some "@@4"
    | _ -> None

let private traceItFlow =
    System.Environment.GetEnvironmentVariable("JS_BLV3_TRACE_IT_FLOW") = "1"

let private traceArgsBuild =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_ARGS") = "1"

let private emitOsrAwaitSnapshot (state: CompilerState) (buf: CodeBuffer) (osrPointId: int) =
    // Phase-2 OSR scaffolding: create a GC-safe heap snapshot carrying the
    // point id, awaited value, this, argc, and a locals value array. Later this
    // grows to captures/eval-stack/control state and is passed to osr_enter;
    // for now it exercises snapshot allocation at the exact await safepoint
    // while preserving existing fallback behavior.
    let awaitedDisp = rootedValueSlotDisp state RootedValue
    let localsArrDisp = rootedValueSlotDisp state RootedObjectTarget
    let argsArrDisp = rootedValueSlotDisp state RootedOuterObjectTarget
    let controlArrDisp = rootedValueSlotDisp state RootedCallReceiver
    let evalArrDisp = rootedValueSlotDisp state RootedCallValue
    let captureArrDisp = rootedValueSlotDisp state RootedComputedKey
    let outerPromiseDisp = rootedValueSlotDisp state RootedOuterCallReceiver
    let ftIdx = defaultArg state.CurrentFunctionIndex -1
    let physicalEvalDepth =
        match currentEmitterState with
        | Some s -> s.JsEvalStackDepth
        | None -> state.JsEvalStackDepth
    let canonicalEvalStack, canonicalControlStack =
        match osrPoints.TryGetValue osrPointId with
        | true, info -> info.CanonicalEvalStack, info.CanonicalControlStack
        | _ -> [], []
    let canonicalPhysicalEvalSlots =
        match currentEmitterState with
        | Some s -> s.CanonicalPhysicalEvalSlots
        | None -> state.CanonicalPhysicalEvalSlots
    let evalDepth = max physicalEvalDepth canonicalEvalStack.Length
    updateOsrPointEvalDepth osrPointId evalDepth
    let emitLoadCaptureSlotToRdx slot =
        buf.Emit(movRegMemDisp32 Reg.RAX Reg.RBP callFrameEnvDisp)
        buf.Emit(X64.movImm64 Reg.RDX (uint64 -8L))
        buf.Emit(andRegReg Reg.RAX Reg.RDX)
        buf.Emit(X64.addRegReg Reg.RAX Reg.R14)
        let captOff = 16 + slot * 4
        buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.RAX captOff)
        emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")
        buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    let rec emitLoadCanonicalOriginToRdx origin =
        match origin with
        | FrameConst bits -> buf.Emit(X64.movImm64 Reg.RDX (uint64 bits))
        | FrameCompletionKind kind -> buf.Emit(X64.movImm64 Reg.RDX (uint64 (Js.Value.Tagged.mkSmi (Js.IR.FrameState.completionKindCode kind))))
        | FrameCompletionValue valueOrigin -> emitLoadCanonicalOriginToRdx valueOrigin
        | FrameThis -> emitLoadCurrentThis state buf; buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        | FrameGlobalThis -> emitLoadGlobalThis buf; buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        | FrameArg idx ->
            match state.CurrentParameters |> List.tryItem idx |> Option.bind (tryResolveLocal state) with
            | Some disp -> loadLocalSlotToReg buf disp Reg.RDX
            | None -> buf.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
        | FrameLocal name ->
            if isScriptGlobalName state name then
                emitLoadGlobalNamed buf name
                buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            else
                match tryResolveLocal state name with
                | Some disp -> loadLocalSlotToReg buf disp Reg.RDX
                | None ->
                    match tryResolveCapture state name with
                    | Some slot -> emitLoadCaptureSlotToRdx slot
                    | None -> emitLoadGlobalNamed buf name; buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        | FrameCapture slot -> emitLoadCaptureSlotToRdx slot
        | FrameEval idx when idx < physicalEvalDepth -> emitLoadStagedJsEvalStackItemToReg buf physicalEvalDepth Reg.RDX idx
        | FrameControl 0 -> loadControlStateToReg buf PendingThrow Reg.RDX
        | FrameControl 1 -> loadControlStateToReg buf PendingThrowMode Reg.RDX
        | FrameEnvSlot 0 ->
            buf.Emit(movRegMemDisp32 Reg.RAX Reg.RBP callFrameEnvDisp)
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")
            buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        | FrameProperty(baseOrigin, name) ->
            emitLoadCanonicalOriginToRdx baseOrigin
            buf.Emit(X64.movRegReg Reg.RDI Reg.RDX)
            buf.Emit(X64.movImm64 Reg.RSI (uint64 (getPropertyNameOffset name)))
            emitBuiltinCall2RdiRsi buf (getBuiltinAddr "obj_get_by_name")
            buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        | _ -> buf.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
    let localSlots =
        state.Scope.Locals
        |> Map.toList
        |> List.filter (fun (name, disp) -> disp < 0 && not (name.StartsWith("__blv3_tmp_", StringComparison.Ordinal)))
        |> List.sortBy fst
    loadRootedValueSlotToRax state buf RootedValue
    storeRootedValueSlotFromRax state buf RootedValue

    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi localSlots.Length)))
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "arr_alloc")
    storeLocalSlotFromRax buf localsArrDisp
    for i, (_, disp) in List.indexed localSlots do
        loadLocalSlotToReg buf localsArrDisp Reg.RDI
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi i)))
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        loadLocalSlotToReg buf disp Reg.RDX
        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "arr_set")

    let parameterSlots =
        state.CurrentParameters
        |> List.choose (fun name ->
            match tryResolveLocal state name with
            | Some disp when disp < 0 -> Some(name, disp)
            | _ -> None)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi parameterSlots.Length)))
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "arr_alloc")
    storeLocalSlotFromRax buf argsArrDisp
    for i, (_, disp) in List.indexed parameterSlots do
        loadLocalSlotToReg buf argsArrDisp Reg.RDI
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi i)))
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        loadLocalSlotToReg buf disp Reg.RDX
        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "arr_set")

    let controlDepth = max 2 canonicalControlStack.Length
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi controlDepth)))
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "arr_alloc")
    storeLocalSlotFromRax buf controlArrDisp
    for i = 0 to controlDepth - 1 do
        loadLocalSlotToReg buf controlArrDisp Reg.RDI
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi i)))
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        match canonicalControlStack |> List.tryItem i with
        | Some origin -> emitLoadCanonicalOriginToRdx origin
        | None ->
            match i with
            | 0 -> loadControlStateToReg buf PendingThrow Reg.RDX
            | 1 -> loadControlStateToReg buf PendingThrowMode Reg.RDX
            | _ -> buf.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "arr_set")

    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi evalDepth)))
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "arr_alloc")
    storeLocalSlotFromRax buf evalArrDisp
    for i = 0 to evalDepth - 1 do
        loadLocalSlotToReg buf evalArrDisp Reg.RDI
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi i)))
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        match canonicalEvalStack |> List.tryItem i with
        | Some _ when Set.contains i canonicalPhysicalEvalSlots && i < physicalEvalDepth -> emitLoadStagedJsEvalStackItemToReg buf physicalEvalDepth Reg.RDX i
        | Some (FrameEval _) when i < physicalEvalDepth -> emitLoadStagedJsEvalStackItemToReg buf physicalEvalDepth Reg.RDX i
        | Some origin -> emitLoadCanonicalOriginToRdx origin
        | None -> emitLoadStagedJsEvalStackItemToReg buf physicalEvalDepth Reg.RDX i
        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "arr_set")

    let captureSlots = state.Scope.Captures |> Map.toList |> List.sortBy fst
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi captureSlots.Length)))
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "arr_alloc")
    storeLocalSlotFromRax buf captureArrDisp
    for i, (_, slot) in List.indexed captureSlots do
        loadLocalSlotToReg buf captureArrDisp Reg.RDI
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi i)))
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        buf.Emit(movRegMemDisp32 Reg.RAX Reg.RBP callFrameEnvDisp)
        buf.Emit(X64.movImm64 Reg.RDX (uint64 -8L))
        buf.Emit(andRegReg Reg.RAX Reg.RDX)
        buf.Emit(X64.addRegReg Reg.RAX Reg.R14)
        let captOff = 16 + slot * 4
        buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.RAX captOff)
        emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")
        buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "arr_set")

    if System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_OSR_PROMISE_RESUME_SCAFFOLD") = "1" then
        buf.Emit(X64.movImm64 Reg.RAX 0UL)
        emitBuiltinCall1WithRawRax buf (getBuiltinAddr "blv3_promise_create_managed")
        storeLocalSlotFromRax buf outerPromiseDisp
    else
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        storeLocalSlotFromRax buf outerPromiseDisp

    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi osrPointId)))
    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    loadLocalSlotToReg buf awaitedDisp Reg.RSI
    emitLoadCurrentThis state buf
    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.RBP callFrameArgcDisp)
    buf.Emit(X64.shlImm Reg.RCX 3)
    buf.Emit(X64.orImm32 Reg.RCX 1)
    loadLocalSlotToReg buf localsArrDisp Reg.R8
    buf.Emit(X64.movImm64 Reg.R9 (uint64 (Js.Value.Tagged.mkSmi ftIdx)))
    loadLocalSlotToReg buf argsArrDisp Reg.R10
    emitBuiltinCall7RdiRsiRdxRcxR8R9R10 buf (getBuiltinAddr "blv3_osr_snapshot7")
    storeRootedValueSlotFromRax state buf RootedValue
    loadRootedValueSlotToRax state buf RootedValue
    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 7)))
    buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    loadLocalSlotToReg buf controlArrDisp Reg.RDX
    emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "arr_set")
    loadRootedValueSlotToRax state buf RootedValue
    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 8)))
    buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    loadLocalSlotToReg buf evalArrDisp Reg.RDX
    emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "arr_set")
    loadRootedValueSlotToRax state buf RootedValue
    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 9)))
    buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    loadLocalSlotToReg buf captureArrDisp Reg.RDX
    emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "arr_set")
    loadRootedValueSlotToRax state buf RootedValue
    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 10)))
    buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    loadLocalSlotToReg buf outerPromiseDisp Reg.RDX
    emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "arr_set")
    loadRootedValueSlotToRax state buf RootedValue
    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 11)))
    buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.RDX Reg.RBP callFrameEnvDisp)
    emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "arr_set")

let private emitOsrEnterSnapshot (state: CompilerState) (buf: CodeBuffer) =
    loadRootedValueSlotToRax state buf RootedValue
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "blv3_osr_enter_snapshot")
    storeRootedValueSlotFromRax state buf RootedValue

let private emitAwaitPendingAbort (buf: CodeBuffer) =
    // Defensive fallback only. Normal b-v3 entry rejects async/await before
    // codegen and routes it to the HL/CPS path, because correct await semantics
    // require resumable activations/state-machine continuation support. If an
    // EAwait reaches this emitter anyway, keep the runtime path native-only:
    // report through the ordinary JS throw machinery rather than calling a
    // managed trampoline/delegate.
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.R14 typeErrorUndefinedDisp)
    storeControlStateFromRax buf PendingThrow

let private emitReturnFromFunction (buf: CodeBuffer) =
    match currentEmitterState with
    | Some state ->
        let frameSize = functionFrameSize state
        buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
        buf.Emit(X64.addImm32 Reg.RSP frameSize)
        buf.Emit(X64.pop Reg.R15)
        buf.Emit(X64.pop Reg.R14)
        buf.Emit(X64.pop Reg.R13)
        buf.Emit(X64.pop Reg.R12)
        buf.Emit(X64.pop Reg.RBP)
        buf.Emit(X64.ret ())
    | None ->
        buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
        buf.Emit(X64.pop Reg.RBP)
        buf.Emit(X64.ret ())

let private useThreadedNamedAccess () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_THREADED_NAMED_ACCESS") = "1"

let private emitNamedGetGeneric (state: CompilerState) (buf: CodeBuffer) (name: string) =
    if useThreadedNamedAccess () then
        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
        emitThreadedCallAddrWithPatches state.AddrPatches buf (getThreadedLoadNameToRsiWordAddr state.Jit)
        buf.Emit(BitConverter.GetBytes(int32 (getPropertyNameOffset name)))
        buf.Emit(X64.movRegReg Reg.RAX Reg.RSI)
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "blv3_named_get")
    else
        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (getPropertyNameOffset name)))
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "blv3_named_get")
    if traceItFlow && name = "iterator" then
        eprintfn "[blv3-iterator-value]"

let private actualGetByValBuiltinName = "obj_get_by_val"

let private emitNamedSetGeneric (state: CompilerState) (buf: CodeBuffer) (receiverDisp: int) (valueDisp: int) (name: string) =
    loadLocalSlotToReg buf valueDisp Reg.RDX
    loadLocalSlotToReg buf receiverDisp Reg.RDI
    if useThreadedNamedAccess () then
        emitThreadedCallAddrWithPatches state.AddrPatches buf (getThreadedLoadNameToRsiWordAddr state.Jit)
        buf.Emit(BitConverter.GetBytes(int32 (getPropertyNameOffset name)))
        buf.Emit(X64.movRegReg Reg.RAX Reg.RSI)
        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "blv3_named_set")
    else
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (getPropertyNameOffset name)))
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "blv3_named_set")

let private emitNamedSetGenericOld (buf: CodeBuffer) (receiverDisp: int) (valueDisp: int) (name: string) =
    loadLocalSlotToReg buf valueDisp Reg.RDX
    buf.Emit(X64.movImm64 Reg.RSI (uint64 (getStringLiteralBits name)))
    loadLocalSlotToReg buf receiverDisp Reg.RDI
    emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "proxy_prepare_set_call")
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.cmpImm32 Reg.RAX 3)
    buf.Emit(X64.jeRel32 0)
    let jeNotProxySetPatch = buf.Position - 4
    buf.Emit(X64.movRegReg Reg.R11 Reg.RAX)
    buf.Emit(X64.addRegReg Reg.R11 Reg.R14)
    buf.Emit(mov32RegMemDisp32 Reg.RBX Reg.R11 8)
    buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R11 12)
    buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R11 16)
    buf.Emit(X64.movRegReg Reg.RDI Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RSI Reg.RCX)
    emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "fn_apply")
    loadLocalSlot buf valueDisp
    buf.Emit(X64.jmpRel32 0)
    let jmpSetDonePatch = buf.Position - 4
    let normalSetPos = buf.Position
    patchRel32 buf jeNotProxySetPatch normalSetPos
    loadLocalSlotToReg buf valueDisp Reg.RDX
    buf.Emit(X64.movImm64 Reg.RSI (uint64 (getPropertyNameOffset name)))
    loadLocalSlotToReg buf receiverDisp Reg.RDI
    emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_prop")
    let afterSetPos = buf.Position
    patchRel32 buf jmpSetDonePatch afterSetPos
    buf.Emit(X64.cmpImm32 Reg.RAX 7)
    buf.Emit(X64.jneRel32 0)
    let jneNoAccessorPatch = buf.Position - 4
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "invoke_accessor_setter")
    loadLocalSlot buf valueDisp
    let noAccessorPos = buf.Position
    patchRel32 buf jneNoAccessorPatch noAccessorPos

let private emitGlobalNamedSetGeneric (buf: CodeBuffer) (receiverDisp: int) (valueDisp: int) (name: string) =
    loadLocalSlotToReg buf valueDisp Reg.RDX
    buf.Emit(X64.movImm64 Reg.RSI (uint64 (getPropertyNameOffset name)))
    loadLocalSlotToReg buf receiverDisp Reg.RDI
    emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_prop")

let private emitNamedGetViaIC (state: CompilerState) (buf: CodeBuffer) (site: ICSite) =
    match site.NameHint with
    | Some name ->
        emitNamedGetGeneric state buf name
    | _ ->
        notYet (sprintf "BaselineJIT3.emitNamedGetViaIC site=%d" site.Id)

let private emitNamedSetViaIC (state: CompilerState) (buf: CodeBuffer) (site: ICSite) (receiverDisp: int) (valueDisp: int) =
    match site.NameHint with
    | Some name ->
        emitNamedSetGeneric state buf receiverDisp valueDisp name
    | _ ->
        notYet (sprintf "BaselineJIT3.emitNamedSetViaIC site=%d" site.Id)

let private emitCreateProxyFromRootSlots
    (state: CompilerState)
    (buf: CodeBuffer)
    (targetSlot: RootedValueSlot)
    (handlerSlot: RootedValueSlot)
    (getTrapSlot: RootedValueSlot)
    (setTrapSlot: RootedValueSlot)
    (hasTrapSlot: RootedValueSlot)
    =
    let proxyHeader = 2L ||| (0x42L <<< 8) ||| (6L <<< 16)
    let proxyShapeId = int64 Js.Object.Shape.registry.ProxyShape.Id
    buf.Emit(X64.movRegReg Reg.RAX Reg.R12)
    buf.Emit(X64.movImm32 Reg.RDX (uint32 proxyHeader))
    buf.Emit(movMemReg32 Reg.RAX Reg.RDX)
    buf.Emit(X64.movImm32 Reg.RDX (uint32 proxyShapeId))
    buf.Emit(movMemDisp8Reg32 Reg.RAX 4y Reg.RDX)
    buf.Emit(X64.movImm32 Reg.RDX 2u)
    buf.Emit(movMemDisp8Reg32 Reg.RAX 8y Reg.RDX)
    loadRootedValueSlotToReg state buf targetSlot Reg.RDX
    buf.Emit(movMemDisp8Reg32 Reg.RAX 12y Reg.RDX)
    loadRootedValueSlotToReg state buf handlerSlot Reg.RDX
    buf.Emit(movMemDisp8Reg32 Reg.RAX 16y Reg.RDX)
    loadRootedValueSlotToReg state buf getTrapSlot Reg.RDX
    buf.Emit(movMemDisp8Reg32 Reg.RAX 20y Reg.RDX)
    loadRootedValueSlotToReg state buf setTrapSlot Reg.RDX
    buf.Emit(movMemDisp8Reg32 Reg.RAX 24y Reg.RDX)
    loadRootedValueSlotToReg state buf hasTrapSlot Reg.RDX
    buf.Emit(movMemDisp8Reg32 Reg.RAX 28y Reg.RDX)
    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    buf.Emit(subRegReg Reg.RDX Reg.R14)
    buf.Emit(X64.addImm32 Reg.R12 32)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)

let private emitLoadCaptureValue (state: CompilerState) (buf: CodeBuffer) (slot: int) =
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.RBP callFrameEnvDisp)
    buf.Emit(X64.movImm64 Reg.RDX (uint64 -8L))
    buf.Emit(andRegReg Reg.RCX Reg.RDX)
    buf.Emit(X64.addRegReg Reg.RCX Reg.R14)
    let captOff = 16 + slot * 4
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.RCX captOff)
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")

let private emitCreateBoxFromLoadedRax (buf: CodeBuffer) =
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "box_create")

let private emitBuiltinCall1WithRawRaxSyncAndRefreshAllocPtr (buf: CodeBuffer) (addr: int64) =
    buf.Emit(X64.movRegReg Reg.RCX Reg.RAX)
    emitSyncAllocPtrToContext buf
    emitGcSafeRawCallWithAllocPtrPost emitRefreshAllocPtr buf addr 1 (fun () ->
        buf.Emit(X64.push Reg.RCX)
    )

let private emitInlineCreateBoxFromLoadedRax (buf: CodeBuffer) =
    let boxHeader = 2L ||| (0x42L <<< 8) ||| (2L <<< 16)
    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    buf.Emit(X64.movRegReg Reg.RAX Reg.R12)
    buf.Emit(X64.movImm32 Reg.RCX (uint32 boxHeader))
    buf.Emit(movMemReg32 Reg.RAX Reg.RCX)
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    buf.Emit(movMemDisp8Reg32 Reg.RAX 4y Reg.RCX)
    buf.Emit(movMemDisp8Reg32 Reg.RAX 8y Reg.RDX)
    buf.Emit(movMemDisp8Reg32 Reg.RAX 12y Reg.RCX)
    buf.Emit(X64.addImm32 Reg.R12 16)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.subRegReg Reg.RAX Reg.R14)

let private emitEnsureInlineBoxCapacity (buf: CodeBuffer) (boxCount: int) =
    if boxCount > 0 then
        let bytes = boxCount * 16
        buf.Emit(X64.movRegReg Reg.RAX Reg.R12)
        buf.Emit(X64.addImm32 Reg.RAX bytes)
        buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 allocEndDisp)
        buf.Emit(X64.cmpRegReg Reg.RAX Reg.RCX)
        buf.Emit(X64.jleRel32 0)
        let enoughPatch = buf.Position - 4
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        emitBuiltinCall1WithRawRaxSyncAndRefreshAllocPtr buf (getBuiltinAddr "box_create")
        let enoughPos = buf.Position
        patchRel32 buf enoughPatch enoughPos

let private emitCreateBoxFromRax (buf: CodeBuffer) =
    loadCurrentExprResultToRax buf
    emitCreateBoxFromLoadedRax buf

let private emitDerefBoxInRax (buf: CodeBuffer) =
    buf.Emit(X64.movImm64 Reg.RCX (uint64 -8L))
    buf.Emit(andRegReg Reg.RAX Reg.RCX)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R14)
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.RAX 8)

let private emitStoreCaptureBoxValueFromRax (buf: CodeBuffer) (slot: int) =
    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.RBP callFrameEnvDisp)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 -8L))
    buf.Emit(andRegReg Reg.RCX Reg.RAX)
    buf.Emit(X64.addRegReg Reg.RCX Reg.R14)
    let captOff = 16 + slot * 4
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.RCX captOff)
    buf.Emit(X64.movImm64 Reg.RCX (uint64 -8L))
    buf.Emit(andRegReg Reg.RAX Reg.RCX)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R14)
    buf.Emit(movMemDisp32Reg Reg.RAX 8 Reg.RDX)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)

let private emitStoreCaptureBoxValue (buf: CodeBuffer) (slot: int) =
    loadCurrentExprResultToRax buf
    emitStoreCaptureBoxValueFromRax buf slot

let private emitStoreCaptureValueFromRax (buf: CodeBuffer) (slot: int) =
    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.RBP callFrameEnvDisp)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 -8L))
    buf.Emit(andRegReg Reg.RCX Reg.RAX)
    buf.Emit(X64.addRegReg Reg.RCX Reg.R14)
    let captOff = 16 + slot * 4
    buf.Emit(movMemDisp32Reg Reg.RCX captOff Reg.RDX)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)

let private emitStoreCaptureValue (buf: CodeBuffer) (slot: int) =
    loadCurrentExprResultToRax buf
    emitStoreCaptureValueFromRax buf slot

let private emitStoreLocalBoxValueFromRax (buf: CodeBuffer) (disp: int) =
    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    emitStoreContextJsValueFromReg buf accessorSetterValueDisp Reg.RDX
    loadLocalSlot buf disp
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")
    storeLocalSlotFromRax buf disp
    buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 accessorSetterValueDisp)
    buf.Emit(X64.movImm64 Reg.RCX (uint64 -8L))
    buf.Emit(andRegReg Reg.RAX Reg.RCX)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R14)
    buf.Emit(movMemDisp32Reg Reg.RAX 8 Reg.RDX)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)

let private emitStoreLocalBoxValue (buf: CodeBuffer) (disp: int) =
    loadCurrentExprResultToRax buf
    emitStoreLocalBoxValueFromRax buf disp

let private emitLoadLocalBoxValue (buf: CodeBuffer) (disp: int) =
    loadLocalSlot buf disp
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")
    storeLocalSlotFromRax buf disp
    emitDerefBoxInRax buf

let private emitBoxSlotIfNeeded (state: CompilerState) (buf: CodeBuffer) (name: string) (disp: int) =
    if Set.contains name state.NeedsBoxing then
        loadLocalSlot buf disp
        emitInlineCreateBoxFromLoadedRax buf
        storeLocalSlotFromRax buf disp

let private tryEmitLoadResolvedBinding (state: CompilerState) (buf: CodeBuffer) (name: string) =
    match tryResolveLocal state name with
    | Some disp ->
        loadLocalSlot buf disp
        if Set.contains name state.NeedsBoxing then
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")
            storeLocalSlotFromRax buf disp
            emitDerefBoxInRax buf
        true
    | None ->
        if isScriptGlobalName state name then
            emitLoadGlobalNamed buf name
            true
        else
        match state.CurrentFunctionName with
        | Some selfName when selfName = name ->
            buf.Emit(movRegMemDisp32 Reg.RAX Reg.RBP callFrameEnvDisp)
            true
        | _ ->
        match tryResolveCapture state name, tryResolveCaptureKind state name with
        | Some captSlot, Some ByValue ->
            emitLoadCaptureValue state buf captSlot
            true
        | Some captSlot, Some ByBox ->
            emitLoadCaptureValue state buf captSlot
            emitDerefBoxInRax buf
            true
        | Some _, None ->
            failwithf "BaselineJIT3: missing capture kind for %s" name
        | None, _ ->
            false

let private tryEmitStoreResolvedBinding (state: CompilerState) (buf: CodeBuffer) (name: string) =
    match tryResolveLocal state name with
    | Some disp ->
        if Set.contains name state.NeedsBoxing then
            emitStoreLocalBoxValue buf disp
        else
            storeLocalSlotFromRax buf disp
        true
    | None ->
        match tryResolveCapture state name, tryResolveCaptureKind state name with
        | Some captSlot, Some ByBox ->
            emitStoreCaptureBoxValue buf captSlot
            true
        | Some captSlot, Some ByValue ->
            emitStoreCaptureValue buf captSlot
            true
        | Some _, None ->
            failwithf "BaselineJIT3: missing capture kind for %s" name
        | None, _ ->
            false

let private tryEmitStoreResolvedBindingFromRax (state: CompilerState) (buf: CodeBuffer) (name: string) =
    match tryResolveLocal state name with
    | Some disp ->
        if Set.contains name state.NeedsBoxing then
            emitStoreLocalBoxValueFromRax buf disp
        else
            storeLocalSlotFromRax buf disp
        true
    | None ->
        match tryResolveCapture state name, tryResolveCaptureKind state name with
        | Some captSlot, Some ByBox ->
            emitStoreCaptureBoxValueFromRax buf captSlot
            true
        | Some captSlot, Some ByValue ->
            emitStoreCaptureValueFromRax buf captSlot
            true
        | Some _, None ->
            failwithf "BaselineJIT3: missing capture kind for %s" name
        | None, _ ->
            false

let private emitLoadBindingForClosureCapture (state: CompilerState) (buf: CodeBuffer) (name: string) =
    if not (tryEmitLoadResolvedBinding state buf name) then
        notYet (sprintf "BaselineJIT3.emitLoadBindingForClosureCapture missing source %s" name)

let private emitLoadBindingForClosureEnv (state: CompilerState) (buf: CodeBuffer) (name: string) (cellKind: CaptureCellKind) =
    match cellKind with
    | ByValue ->
        emitLoadBindingForClosureCapture state buf name
    | ByBox ->
        match tryResolveLocal state name with
        | Some disp ->
            loadLocalSlot buf disp
        | None ->
            match tryResolveCapture state name, tryResolveCaptureKind state name with
            | Some captSlot, Some ByBox ->
                emitLoadCaptureValue state buf captSlot
            | Some captSlot, Some ByValue ->
                emitLoadCaptureValue state buf captSlot
                emitCreateBoxFromLoadedRax buf
            | Some _, None ->
                failwithf "BaselineJIT3: missing capture kind for %s" name
            | None, _ ->
                notYet (sprintf "BaselineJIT3.emitLoadBindingForClosureEnv missing source %s" name)

let private emitStoreVarFromRax (state: CompilerState) (buf: CodeBuffer) (name: string) =
    if not (tryEmitStoreResolvedBindingFromRax state buf name) then
        let receiverDisp = rootedValueSlotDisp state RootedReceiver
        let valueDisp = rootedValueSlotDisp state RootedValue
        let site = reserveICSite state NamedSet (Some name)
        storeRootedValueSlotFromRax state buf RootedValue
        emitLoadGlobalThis buf
        storeRootedValueSlotFromRax state buf RootedReceiver
        emitGlobalNamedSetGeneric buf receiverDisp valueDisp name
        loadLocalSlot buf valueDisp

let private emitStoreGlobalNamedFromRax (state: CompilerState) (buf: CodeBuffer) (name: string) =
    if traceItFlow && name = "it" then
        eprintfn "[blv3-store-it-global]"
    let receiverDisp = rootedValueSlotDisp state RootedReceiver
    let valueDisp = rootedValueSlotDisp state RootedValue
    storeRootedValueSlotFromRax state buf RootedValue
    emitLoadGlobalThis buf
    storeRootedValueSlotFromRax state buf RootedReceiver
    emitGlobalNamedSetGeneric buf receiverDisp valueDisp name
    loadLocalSlot buf valueDisp

let private emitStoreGlobalNamedFromCurrentExpr (state: CompilerState) (buf: CodeBuffer) (name: string) =
    loadCurrentExprResultToRax buf
    emitStoreGlobalNamedFromRax state buf name

let private emitLoadStringLiteral (buf: CodeBuffer) (value: string) =
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (getStringLiteralBits value)))

let private emitLoadPropertyNameOffset (buf: CodeBuffer) (value: string) =
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (getPropertyNameOffset value)))

let private emitLoadNumberLiteral (buf: CodeBuffer) (value: float) =
    match tryMakeImmediateNumberBits value with
    | Some bits ->
        buf.Emit(X64.movImm64 Reg.RAX (uint64 bits))
    | None ->
        let bits = BitConverter.DoubleToInt64Bits value
        buf.Emit(X64.movImm64 Reg.RAX (uint64 bits))
        emitBuiltinCall1WithRawRax buf (getBuiltinAddr "allocNumber")

let private emitFlipJsBool (buf: CodeBuffer) =
    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsFalse))
    buf.Emit(X64.jeRel32 0)
    let jePatch = buf.Position - 4
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsTrue))
    let donePos = buf.Position
    patchRel32 buf jePatch donePos

let private emitCreateEmptyArray (buf: CodeBuffer) =
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 8)))
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "arr_alloc_empty_capacity")

let private emitCreateSizedArray (buf: CodeBuffer) (length: int) =
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi length)))
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "arr_alloc")

let private emitCreateSizedArrayFromRawRax (buf: CodeBuffer) =
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "arr_alloc")

let private emitInitializeLocalSlotsToUndefined
    (state: CompilerState)
    (buf: CodeBuffer)
    =
    for KeyValue(_, disp) in state.Scope.Locals do
        if disp < 0 then
            buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
            storeLocalSlotFromRax buf disp

let private emitInitializeFixedParameters
    (state: CompilerState)
    (parameters: string list)
    (buf: CodeBuffer)
    =
    for rawIndex, parameter in List.indexed parameters do
        if not (isRestParameter parameter) then
            let name = cleanParameterName parameter
            match tryResolveLocal state name with
            | None -> ()
            | Some disp ->
                buf.Emit(movRegMemDisp32 Reg.RAX Reg.RBP callFrameArgcDisp)
                buf.Emit(X64.cmpImm32 Reg.RAX (rawIndex + 1))
                buf.Emit(X64.jleRel32 0)
                let jleMissingPatch = buf.Position - 4
                buf.Emit(movRegMemDisp32 Reg.RAX Reg.RBP (callFrameArgsBaseDisp + (rawIndex * 8)))
                buf.Emit(X64.jmpRel32 0)
                let jmpStorePatch = buf.Position - 4
                let missingPos = buf.Position
                patchRel32 buf jleMissingPatch missingPos
                buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
                let storePos = buf.Position
                patchRel32 buf jmpStorePatch storePos
                storeLocalSlotFromRax buf disp

let private emitArrayPushValue (buf: CodeBuffer) (target: CollectionTarget) =
    loadCurrentExprResultToRax buf
    loadCollectionTargetToReg buf target Reg.RDI
    emitStoreContextJsValueFromReg buf accessorGetterFnDisp Reg.RDI
    emitStoreContextJsValueFromReg buf accessorSetterValueDisp Reg.RAX
    emitBuiltinCall0 buf (getBuiltinAddr "method_arr_push_ctx")
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.R14 accessorGetterFnDisp)
    storeCollectionTargetWithRawRax buf target

let private emitArrayPushRawRaxValue (buf: CodeBuffer) (target: CollectionTarget) =
    loadCollectionTargetToReg buf target Reg.RDI
    emitStoreContextJsValueFromReg buf accessorGetterFnDisp Reg.RDI
    emitStoreContextJsValueFromReg buf accessorSetterValueDisp Reg.RAX
    emitBuiltinCall0 buf (getBuiltinAddr "method_arr_push_ctx")
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.R14 accessorGetterFnDisp)
    storeCollectionTargetWithRawRax buf target

let private emitAppendCurrentExprValueByIndex (buf: CodeBuffer) (target: CollectionTarget) =
    loadCurrentExprResultToRax buf
    storeJsEvalSpillFromRax buf 0
    loadCollectionTargetToReg buf target Reg.RAX
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "arr_len_smi")
    buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    loadCollectionTargetToReg buf target Reg.RDI
    loadJsEvalSpillToReg buf Reg.RDX 0
    emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_by_val")

let private emitInitializeRestParameters
    (state: CompilerState)
    (parameters: string list)
    (buf: CodeBuffer)
    =
    for rawIndex, parameter in List.indexed parameters do
        if isRestParameter parameter then
            let name = cleanParameterName parameter
            match tryResolveLocal state name with
            | None -> failwithf "BaselineJIT3: missing rest parameter local for %s" name
            | Some disp ->
                emitCreateEmptyArray buf
                storeLocalSlotFromRax buf disp
                buf.Emit(movRegMemDisp32 Reg.RAX Reg.RBP callFrameArgcDisp)
                buf.Emit(X64.subImm32 Reg.RAX 1)
                buf.Emit(X64.shlImm Reg.RAX 3)
                buf.Emit(X64.addImm32 Reg.RAX 1)
                storeLoopStateWithRawRax buf LoopLen
                buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi rawIndex)))
                storeLoopStateWithRawRax buf LoopIdx
                loadLoopStateToReg buf LoopLen Reg.RAX
                loadLoopStateToReg buf LoopIdx Reg.RCX
                buf.Emit(X64.cmpRegReg Reg.RAX Reg.RCX)
                buf.Emit(X64.jleRel32 0)
                let jleDonePatch = buf.Position - 4
                let loopPos = buf.Position
                loadLoopStateToReg buf LoopIdx Reg.R9
                buf.Emit(andImm32 Reg.R9 -8)
                buf.Emit(X64.addRegReg Reg.R9 Reg.RBP)
                buf.Emit(X64.addImm32 Reg.R9 callFrameArgsBaseDisp)
                buf.Emit(movRegMem Reg.RAX Reg.R9)
                buf.Emit(X64.truncate32 Reg.RAX)
                buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
                loadLocalSlot buf disp
                buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
                emitBuiltinCall2RdiRsi buf (getBuiltinAddr "method_arr_push")
                loadLoopStateToReg buf LoopIdx Reg.RAX
                buf.Emit(X64.addImm32 Reg.RAX 8)
                storeLoopStateWithRawRax buf LoopIdx
                loadLoopStateToReg buf LoopIdx Reg.RAX
                loadLoopStateToReg buf LoopLen Reg.RCX
                buf.Emit(X64.cmpRegReg Reg.RAX Reg.RCX)
                buf.Emit(X64.jneRel32 0)
                let jneLoopPatch = buf.Position - 4
                let donePos = buf.Position
                patchRel32 buf jleDonePatch donePos
                patchRel32 buf jneLoopPatch loopPos

let private emitBuildNonSpreadCollectionFromValueLoaderList
    (state: CompilerState)
    (buf: CodeBuffer)
    (target: CollectionTarget)
    (loaders: (CodeBuffer -> unit) list)
    =
    let savedState = currentEmitterState
    currentEmitterState <- savedState |> Option.map stageJsEvalStackState
    for loadValue in loaders do
        loadValue buf
        emitArrayPushRawRaxValue buf target
    currentEmitterState <- savedState

let private emitWrapCurrentResultInPromiseStaticMethod
    (state: CompilerState)
    (buf: CodeBuffer)
    (methodName: string)
    =
    let promiseDisp = rootedValueSlotDisp state RootedReceiver
    let calleeDisp = rootedValueSlotDisp state RootedValue
    emitStageCurrentExprResultInJsEvalSpill buf 0
    emitLoadGlobalNamed buf "Promise"
    storeRootedValueSlotFromRax state buf RootedReceiver
    loadLocalSlot buf promiseDisp
    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    emitLoadPropertyNameOffset buf methodName
    buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    emitBuiltinCall2RdiRsi buf (getBuiltinAddr "obj_get_by_name")
    storeRootedValueSlotFromRax state buf RootedValue
    emitCreateEmptyArray buf
    storeArgsArrayTargetWithRawRax buf
    emitBuildNonSpreadCollectionFromValueLoaderList
        state
        buf
        ArgsArrayTarget
        [
            (fun buf -> loadJsEvalSpillToReg buf Reg.RAX 0)
        ]
    loadLocalSlot buf calleeDisp
    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    loadLocalSlot buf promiseDisp
    buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    loadArgsArrayTargetToReg buf Reg.RDX
    emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "fn_apply")
    setSingleJsResultFromRax buf

let private emitApplyCompoundOpFromStagedLeft (buf: CodeBuffer) (op: CompoundOp) =
    buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    loadJsEvalSpillToReg buf Reg.RDI 0
    match op with
    | AddAssign ->
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "js_add_slow")
    | SubAssign ->
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "js_sub_slow")
    | MulAssign ->
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "js_mul_slow")
    | DivAssign ->
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "js_div_slow")
    | ModAssign ->
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "js_mod_slow")
    | ExpAssign ->
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "math_pow")
    | BitAndAssign ->
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "js_bitand")
    | BitOrAssign ->
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "js_bitor")
    | BitXorAssign ->
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "js_bitxor")
    | ShlAssign ->
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "js_shl")
    | ShrAssign ->
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "js_shr")
    | UShrAssign ->
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "js_ushr")
    | AndAssign
    | OrAssign
    | NullCoalesceAssign ->
        invalidOp (sprintf "BaselineJIT3.emitApplyCompoundOpFromStagedLeft: short-circuit op handled by caller (%A)" op)

let private lowerSimpleCompoundAssignOp = function
    | AddAssign -> Add
    | SubAssign -> Sub
    | MulAssign -> Mul
    | DivAssign -> Div
    | ModAssign -> Mod
    | ExpAssign -> Exp
    | BitAndAssign -> BitAnd
    | BitOrAssign -> BitOr
    | BitXorAssign -> BitXor
    | ShlAssign -> Shl
    | ShrAssign -> Shr
    | UShrAssign -> UShr
    | AndAssign
    | OrAssign
    | NullCoalesceAssign as op ->
        invalidOp (sprintf "BaselineJIT3.lowerSimpleCompoundAssignOp: short-circuit op handled by caller (%A)" op)

let private emitAppendSpreadFromRax (buf: CodeBuffer) (target: CollectionTarget) =
    loadCurrentExprResultToRax buf
    storeSpreadStateWithRawRax buf SpreadSource
    loadSpreadStateToReg buf SpreadSource Reg.RAX
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "arr_len_smi")
    storeSpreadStateWithRawRax buf SpreadLen
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 0)))
    storeSpreadStateWithRawRax buf SpreadIdx
    let loopPos = buf.Position
    loadSpreadStateToReg buf SpreadIdx Reg.R8
    loadSpreadStateToReg buf SpreadLen Reg.RAX
    buf.Emit(X64.cmpRegReg Reg.RAX Reg.R8)
    buf.Emit(X64.jleRel32 0)
    let jleDonePatch = buf.Position - 4
    loadSpreadStateToReg buf SpreadSource Reg.RDI
    buf.Emit(X64.movRegReg Reg.RSI Reg.R8)
    emitBuiltinCall2RdiRsi buf (getBuiltinAddr "arr_get")
    storeJsEvalSpillFromRax buf 0
    loadCollectionTargetToReg buf target Reg.RAX
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "arr_len_smi")
    buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    loadCollectionTargetToReg buf target Reg.RDI
    loadJsEvalSpillToReg buf Reg.RDX 0
    emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_by_val")
    loadSpreadStateToReg buf SpreadIdx Reg.RAX
    buf.Emit(X64.addImm32 Reg.RAX 8)
    storeSpreadStateWithRawRax buf SpreadIdx
    buf.Emit(X64.jmpRel32 0)
    let jmpLoopPatch = buf.Position - 4
    patchRel32 buf jmpLoopPatch loopPos
    let donePos = buf.Position
    patchRel32 buf jleDonePatch donePos

let private emitBuildSingleSpreadCollectionFromCurrentExpr (buf: CodeBuffer) (target: CollectionTarget) =
    loadCurrentExprResultToRax buf
    storeSpreadStateWithRawRax buf SpreadSource
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "arr_len_smi")
    storeSpreadStateWithRawRax buf SpreadLen
    emitCreateSizedArrayFromRawRax buf
    storeCollectionTargetWithRawRax buf target
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 0)))
    storeSpreadStateWithRawRax buf SpreadIdx
    let loopPos = buf.Position
    loadSpreadStateToReg buf SpreadIdx Reg.R8
    loadSpreadStateToReg buf SpreadLen Reg.RAX
    buf.Emit(X64.cmpRegReg Reg.RAX Reg.R8)
    buf.Emit(X64.jleRel32 0)
    let jleDonePatch = buf.Position - 4
    loadSpreadStateToReg buf SpreadSource Reg.RDI
    buf.Emit(X64.movRegReg Reg.RSI Reg.R8)
    emitBuiltinCall2RdiRsi buf (getBuiltinAddr "arr_get")
    storeJsEvalSpillFromRax buf 0
    loadCollectionTargetToReg buf target Reg.RDI
    loadSpreadStateToReg buf SpreadIdx Reg.RSI
    loadJsEvalSpillToReg buf Reg.RDX 0
    emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_by_val")
    loadSpreadStateToReg buf SpreadIdx Reg.RAX
    buf.Emit(X64.addImm32 Reg.RAX 8)
    storeSpreadStateWithRawRax buf SpreadIdx
    buf.Emit(X64.jmpRel32 0)
    let jmpLoopPatch = buf.Position - 4
    patchRel32 buf jmpLoopPatch loopPos
    let donePos = buf.Position
    patchRel32 buf jleDonePatch donePos

let private emitStorePendingThrow (buf: CodeBuffer) =
    loadCurrentExprResultToRax buf
    storeControlStateFromRax buf PendingThrow

let private emitPushTemporaryRootFromRax (buf: CodeBuffer) =
    // Layout: [prevRootFrame:8][rootCount:8][root0:8][pad:8].
    // The pad keeps RSP alignment unchanged while nested evaluation may call out.
    buf.Emit(X64.subImm32 Reg.RSP 32)
    buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 gcRootSpillBaseDisp)
    buf.Emit(movMemReg Reg.RSP Reg.RDX)
    buf.Emit(X64.movImm64 Reg.RDX 1UL)
    buf.Emit(movMemDisp8Reg Reg.RSP 8y Reg.RDX)
    buf.Emit(movMemDisp8Reg Reg.RSP 16y Reg.RAX)
    buf.Emit(X64.movRegReg Reg.RDX Reg.RSP)
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillBaseDisp Reg.RDX)
    buf.Emit(X64.movImm64 Reg.RDX 1UL)
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillCountDisp Reg.RDX)

let private emitPopTemporaryRootToRax (buf: CodeBuffer) =
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RSP 16y)
    buf.Emit(movRegMem Reg.RCX Reg.RSP)
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillBaseDisp Reg.RCX)
    buf.Emit(X64.testRegReg Reg.RCX Reg.RCX)
    let jeNoPrevPatch = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RCX 8y)
    let jmpDonePatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let noPrevPos = buf.Position
    buf.PatchInt32(jeNoPrevPatch + 2, noPrevPos - (jeNoPrevPatch + 6))
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    let donePos = buf.Position
    patchRel32 buf (jmpDonePatch + 1) donePos
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillCountDisp Reg.RCX)
    buf.Emit(X64.addImm32 Reg.RSP 32)

let private emitPushTemporaryRootsFromRaxRdx (buf: CodeBuffer) =
    // Layout: [prevRootFrame:8][rootCount:8][root0:8][root1:8].
    buf.Emit(X64.subImm32 Reg.RSP 32)
    buf.Emit(movRegMemDisp32 Reg.RCX Reg.R14 gcRootSpillBaseDisp)
    buf.Emit(movMemReg Reg.RSP Reg.RCX)
    buf.Emit(X64.movImm64 Reg.RCX 2UL)
    buf.Emit(movMemDisp8Reg Reg.RSP 8y Reg.RCX)
    buf.Emit(movMemDisp8Reg Reg.RSP 16y Reg.RAX)
    buf.Emit(movMemDisp8Reg Reg.RSP 24y Reg.RDX)
    buf.Emit(X64.movRegReg Reg.RCX Reg.RSP)
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillBaseDisp Reg.RCX)
    buf.Emit(X64.movImm64 Reg.RCX 2UL)
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillCountDisp Reg.RCX)

let private emitPopTemporaryRootsToRaxRdx (buf: CodeBuffer) =
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.RSP 16y)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RSP 24y)
    buf.Emit(movRegMem Reg.RCX Reg.RSP)
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillBaseDisp Reg.RCX)
    buf.Emit(X64.testRegReg Reg.RCX Reg.RCX)
    let jeNoPrevPatch = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RCX 8y)
    let jmpDonePatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let noPrevPos = buf.Position
    buf.PatchInt32(jeNoPrevPatch + 2, noPrevPos - (jeNoPrevPatch + 6))
    buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
    let donePos = buf.Position
    patchRel32 buf (jmpDonePatch + 1) donePos
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillCountDisp Reg.RCX)
    buf.Emit(X64.addImm32 Reg.RSP 32)

let private emitFramePrologue (buf: CodeBuffer) (frameSize: int) =
    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.subImm32 Reg.RSP frameSize)

let private emitScriptContextInit (buf: CodeBuffer) =
    let argReg = Reg.RDI
    buf.Emit(movRegMemDisp8 Reg.R14 argReg 48y)
    buf.Emit(movRegMemDisp8 Reg.R12 argReg 0y)
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.R14 entryRBPDisp)
    buf.Emit(X64.cmpImm32 Reg.RAX 0)
    buf.Emit(X64.cmove Reg.RAX Reg.RBP)
    buf.Emit(movMemDisp32Reg Reg.R14 entryRBPDisp Reg.RAX)

let private emitFrameEpilogue (buf: CodeBuffer) (frameSize: int) =
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.addImm32 Reg.RSP frameSize)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

let private emitUncaughtThrowAbortWithRax (buf: CodeBuffer) =
    buf.Emit(movMemDisp32Reg Reg.R14 exceptionValueDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.RDI Reg.R14 entryRBPDisp)
    buf.Emit(X64.testRegReg Reg.RDI Reg.RDI)
    buf.Emit(X64.jeRel32 0)
    let jeFallbackPatch = buf.Position - 4
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(movRegMemDisp8 Reg.R15 Reg.RDI -32y)
    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI -24y)
    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RDI -16y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI -8y)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RDI)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())
    let fallbackPos = buf.Position
    patchRel32 buf jeFallbackPatch fallbackPos
    emitReturnFromFunction buf

let private emitUncaughtThrowAbort (buf: CodeBuffer) =
    loadControlStateToReg buf PendingThrow Reg.RAX
    emitUncaughtThrowAbortWithRax buf

let private emitThrowValueInRax (state: CompilerState) (buf: CodeBuffer) =
    if state.IsAsyncFunction then
        emitWrapCurrentResultInPromiseStaticMethod state buf "reject"
        emitReturnFromFunction buf
    else
        buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
        buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 exceptionHandlerChainDisp)
        buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
        buf.Emit(X64.jeRel32 0)
        let jeUncaughtPatch = buf.Position - 4
        buf.Emit(movRegMemDisp8 Reg.R8 Reg.RDX 8y)     // handler target
        buf.Emit(movRegMem Reg.R9 Reg.RDX)             // previous handler
        buf.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.R9)
        buf.Emit(movRegMemDisp8 Reg.R9 Reg.RDX 24y)    // saved GC root frame
        buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillBaseDisp Reg.R9)
        buf.Emit(X64.testRegReg Reg.R9 Reg.R9)
        let jeNoRootFramePatch = buf.Position
        buf.Emit(X64.jeRel32 0)
        buf.Emit(movRegMemDisp8 Reg.R9 Reg.R9 8y)      // saved root count
        let jmpRootCountDonePatch = buf.Position
        buf.Emit(X64.jmpRel32 0)
        let noRootFramePos = buf.Position
        buf.PatchInt32(jeNoRootFramePatch + 2, noRootFramePos - (jeNoRootFramePatch + 6))
        buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
        let rootCountDonePos = buf.Position
        patchRel32 buf (jmpRootCountDonePatch + 1) rootCountDonePos
        buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillCountDisp Reg.R9)
        buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
        buf.Emit(movRegMemDisp8 Reg.RBP Reg.RDX 16y)
        buf.Emit(movRegMemDisp8 Reg.R13 Reg.RDX 32y)
        buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDX 40y)
        buf.Emit(movRegMemDisp8 Reg.R15 Reg.RDX 48y)
        buf.Emit(X64.movRegReg Reg.RSP Reg.RDX)
        buf.Emit(jmpReg Reg.R8)
        let uncaughtPos = buf.Position
        patchRel32 buf jeUncaughtPatch uncaughtPos
        emitUncaughtThrowAbortWithRax buf

let private emitPopActiveExceptionHandlers (state: CompilerState) (buf: CodeBuffer) =
    for _ = 1 to state.ActiveExceptionHandlers do
        buf.Emit(movRegMem Reg.RDX Reg.RSP)
        buf.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.RDX)
        buf.Emit(X64.addImm32 Reg.RSP 56)

let private activeUnwindDepth (state: CompilerState) =
    List.length state.ActiveUnwindRegions

let private emitPopOneExceptionHandler (buf: CodeBuffer) =
    buf.Emit(movRegMem Reg.RDX Reg.RSP)
    buf.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.RDX)
    buf.Emit(X64.addImm32 Reg.RSP 56)

let private emitPropagateThrow (state: CompilerState) (buf: CodeBuffer) =
    loadControlStateToReg buf PendingThrow Reg.RAX
    emitThrowValueInRax state buf

let private emitLoadGlobalBindingNamed (state: CompilerState) (buf: CodeBuffer) (name: string) =
    emitLoadGlobalNamed buf name
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.jneRel32 0)
    let jneValueFoundPatch = buf.Position - 4
    buf.Emit(X64.movImm64 Reg.RDX (uint64 (getStringLiteralBits name)))
    emitLoadGlobalThis buf
    buf.Emit(X64.movRegReg Reg.RDI Reg.RDX)
    buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    emitBuiltinCall2RdiRsi buf (getBuiltinAddr "js_in")
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsFalse))
    buf.Emit(X64.jneRel32 0)
    let jneFoundPatch = buf.Position - 4
    emitLoadGlobalNamed buf "referenceErrorObj"
    emitThrowValueInRax state buf
    let foundPos = buf.Position
    patchRel32 buf jneFoundPatch foundPos
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    patchRel32 buf jneValueFoundPatch buf.Position

let private emitLoadBindingForTypeOf (state: CompilerState) (buf: CodeBuffer) (name: string) =
    if not (tryEmitLoadResolvedBinding state buf name) then
        emitLoadGlobalNamed buf name

let private emitNullishPropertyReceiverGuard (state: CompilerState) (buf: CodeBuffer) =
    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.jeRel32 0)
    let jeUndefinedPatch = buf.Position - 4
    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsNull))
    buf.Emit(X64.jeRel32 0)
    let jeNullPatch = buf.Position - 4
    buf.Emit(X64.jmpRel32 0)
    let jmpOkPatch = buf.Position - 4

    let undefinedThrowPos = buf.Position
    patchRel32 buf jeUndefinedPatch undefinedThrowPos
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.R14 typeErrorUndefinedDisp)
    emitThrowValueInRax state buf

    let nullThrowPos = buf.Position
    patchRel32 buf jeNullPatch nullThrowPos
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.R14 typeErrorNullDisp)
    emitThrowValueInRax state buf

    let okPos = buf.Position
    patchRel32 buf jmpOkPatch okPos

let private emitCallableConstructorGuard (state: CompilerState) (buf: CodeBuffer) =
    // `new` must reject non-callables before looking up `.prototype` or invoking fn_apply.
    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    buf.Emit(andImm32 Reg.RDX 7)
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    buf.Emit(X64.jneRel32 0)
    let jneThrowPatch = buf.Position - 4
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    buf.Emit(X64.jeRel32 0)
    let jeThrowPatch = buf.Position - 4
    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
    buf.Emit(X64.addRegReg Reg.RDX Reg.R14)
    buf.Emit([| 0x80uy; 0x3Auy; 0x03uy |])
    buf.Emit(X64.jneRel32 0)
    let jneHeapTagThrowPatch = buf.Position - 4
    buf.Emit(X64.jmpRel32 0)
    let jmpOkPatch = buf.Position - 4

    let throwPos = buf.Position
    patchRel32 buf jneThrowPatch throwPos
    patchRel32 buf jeThrowPatch throwPos
    patchRel32 buf jneHeapTagThrowPatch throwPos
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.R14 typeErrorUndefinedDisp)
    emitThrowValueInRax state buf

    let okPos = buf.Position
    patchRel32 buf jmpOkPatch okPos

let private emitIncDecCurrentToNewValue (state: CompilerState) (buf: CodeBuffer) (isInc: bool) =
    let valueDisp = rootedValueSlotDisp state RootedValue
    emitRawToNumberIntoRax buf
    storeLocalSlotFromRax buf valueDisp
    buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 1)))
    buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    loadLocalSlot buf valueDisp
    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    emitBuiltinCall2RdiRsi buf (getBuiltinAddr (if isInc then "js_add_slow" else "js_sub_slow"))
    setSingleJsResultFromRax buf

let private emitDeleteHelperCall (state: CompilerState) (buf: CodeBuffer) (helperName: string) =
    let receiverDisp = rootedValueSlotDisp state RootedReceiver
    let calleeDisp = rootedValueSlotDisp state RootedValue
    emitLoadGlobalThis buf
    storeRootedValueSlotFromRax state buf RootedReceiver
    emitLoadPropertyNameOffset buf helperName
    buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    loadLocalSlot buf receiverDisp
    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    emitBuiltinCall2RdiRsi buf (getBuiltinAddr "obj_get_by_name")
    storeRootedValueSlotFromRax state buf RootedValue
    emitCreateEmptyArray buf
    storeArgsArrayTargetWithRawRax buf

let private emitObjectSpreadFromRax (state: CompilerState) (buf: CodeBuffer) (targetDisp: int) =
    storeRootedValueSlotFromRax state buf RootedValue
    loadLocalSlot buf targetDisp
    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    loadLocalSlot buf (rootedValueSlotDisp state RootedValue)
    buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
    emitBuiltinCall2RdiRsi buf (getBuiltinAddr "obj_assign")
    loadLocalSlot buf targetDisp

let private emitLiteral (buf: CodeBuffer) = function
    | EUndefined ->
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    | ENull ->
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsNull))
    | EBool true ->
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsTrue))
    | EBool false ->
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsFalse))
    | ENumber n when Math.Floor(n) = n && n >= -268435456.0 && n <= 268435455.0 ->
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi (int n))))
    | ENumber n ->
        emitLoadNumberLiteral buf n
    | EString s ->
        emitLoadStringLiteral buf s
    | _ ->
        invalidOp "BaselineJIT3.emitLiteral: non-literal expression"

let rec private replaceExprVar (name: string) (replacement: Expr) = function
    | EVar varName when varName = name ->
        replacement
    | EFunction(nameOpt, parameters, body) as expr ->
        if List.contains name parameters || nameOpt = Some name then expr
        else EFunction(nameOpt, parameters, body |> List.map (replaceStmtVar name replacement))
    | EArrowFunction(parameters, body) as expr ->
        if List.contains name parameters then expr
        else EArrowFunction(parameters, body |> List.map (replaceStmtVar name replacement))
    | EAsyncFunction(nameOpt, parameters, body) as expr ->
        if List.contains name parameters || nameOpt = Some name then expr
        else EAsyncFunction(nameOpt, parameters, body |> List.map (replaceStmtVar name replacement))
    | EGeneratorFunction(nameOpt, parameters, body) as expr ->
        if List.contains name parameters || nameOpt = Some name then expr
        else EGeneratorFunction(nameOpt, parameters, body |> List.map (replaceStmtVar name replacement))
    | ECall(fn, args) ->
        ECall(replaceExprVar name replacement fn, args |> List.map (replaceExprVar name replacement))
    | ENew(ctor, args) ->
        ENew(replaceExprVar name replacement ctor, args |> List.map (replaceExprVar name replacement))
    | EBinary(op, left, right) ->
        EBinary(op, replaceExprVar name replacement left, replaceExprVar name replacement right)
    | EUnary(op, expr) ->
        EUnary(op, replaceExprVar name replacement expr)
    | EProperty(obj, prop) ->
        EProperty(replaceExprVar name replacement obj, prop)
    | EIndex(obj, key) ->
        EIndex(replaceExprVar name replacement obj, replaceExprVar name replacement key)
    | EObject props ->
        EObject(
            props
            |> List.map (fun (key, valueExpr) ->
                let key' =
                    match key with
                    | PropExpr keyExpr -> PropExpr(replaceExprVar name replacement keyExpr)
                    | _ -> key
                key', replaceExprVar name replacement valueExpr))
    | EArray items ->
        EArray(items |> List.map (replaceExprVar name replacement))
    | EAssign(lhs, rhs) ->
        EAssign(replaceExprVar name replacement lhs, replaceExprVar name replacement rhs)
    | ECompoundAssign(op, lhs, rhs) ->
        ECompoundAssign(op, replaceExprVar name replacement lhs, replaceExprVar name replacement rhs)
    | ETernary(cond, thenExpr, elseExpr) ->
        ETernary(
            replaceExprVar name replacement cond,
            replaceExprVar name replacement thenExpr,
            replaceExprVar name replacement elseExpr)
    | EAwait expr ->
        EAwait(replaceExprVar name replacement expr)
    | EYield expr ->
        EYield(replaceExprVar name replacement expr)
    | EYieldStar expr ->
        EYieldStar(replaceExprVar name replacement expr)
    | ETemplateLiteral(parts, exprs) ->
        ETemplateLiteral(parts, exprs |> List.map (replaceExprVar name replacement))
    | ESpread expr ->
        ESpread(replaceExprVar name replacement expr)
    | EComma exprs ->
        EComma(exprs |> List.map (replaceExprVar name replacement))
    | EBuiltinCall(builtinName, args) ->
        EBuiltinCall(builtinName, args |> List.map (replaceExprVar name replacement))
    | expr ->
        expr

and private replaceStmtVar (name: string) (replacement: Expr) = function
    | SExpr expr -> SExpr(replaceExprVar name replacement expr)
    | SReturn(Some expr) -> SReturn(Some(replaceExprVar name replacement expr))
    | SThrow expr -> SThrow(replaceExprVar name replacement expr)
    | SVar(varName, initOpt) when varName <> name ->
        SVar(varName, initOpt |> Option.map (replaceExprVar name replacement))
    | SLet(varName, initOpt) when varName <> name ->
        SLet(varName, initOpt |> Option.map (replaceExprVar name replacement))
    | SConst(varName, expr) when varName <> name ->
        SConst(varName, replaceExprVar name replacement expr)
    | stmt -> stmt

let rec private exprContainsAwait = function
    | EAwait _ -> true
    | EBinary(_, a, b)
    | EAssign(a, b)
    | ECompoundAssign(_, a, b)
    | EIndex(a, b) -> exprContainsAwait a || exprContainsAwait b
    | EUnary(_, e)
    | EProperty(e, _)
    | ESpread e
    | EYield e
    | EYieldStar e -> exprContainsAwait e
    | ETernary(c, t, e) -> exprContainsAwait c || exprContainsAwait t || exprContainsAwait e
    | ECall(target, args)
    | ENew(target, args) -> exprContainsAwait target || List.exists exprContainsAwait args
    | EObject props ->
        props |> List.exists (fun (key, valueExpr) ->
            let keyHasAwait = match key with | PropExpr keyExpr -> exprContainsAwait keyExpr | _ -> false
            keyHasAwait || exprContainsAwait valueExpr)
    | EArray items
    | EComma items
    | EBuiltinCall(_, items)
    | ETemplateLiteral(_, items) -> List.exists exprContainsAwait items
    | EFunction _
    | EArrowFunction _
    | EAsyncFunction _
    | EGeneratorFunction _ -> false
    | _ -> false

let private argContainsAwait = function
    | ESpread e -> exprContainsAwait e
    | e -> exprContainsAwait e

let private argsContainAwait args = args |> List.exists argContainsAwait

let rec private emitExpr (state: CompilerState) (buf: CodeBuffer) expr =
    match expr with
    | EUndefined
    | ENull
    | EBool _
    | ENumber _
    | EString _ as literal ->
        emitLiteral buf literal
        setSingleJsResultFromRax buf
    | EThis ->
        emitLoadCurrentThis state buf
        setSingleJsResultFromRax buf
    | EVar name ->
        let traceGlobalVars =
            System.Environment.GetEnvironmentVariable("JS_TRACE_BLV3_GLOBAL_VARS") = "1"
            && (name = "Object" || name = "globalThis" || name = "window")
        if traceGlobalVars then
            eprintfn "[blv3-evar-global] name=%s local=%b capture=%b scriptGlobal=%b"
                name
                (tryResolveLocal state name |> Option.isSome)
                (tryResolveCapture state name |> Option.isSome)
                (isScriptGlobalName state name)
        if traceItFlow && name = "Symbol" then
            eprintfn "[blv3-load-symbol] local=%b capture=%b scriptGlobal=%b"
                (tryResolveLocal state name |> Option.isSome)
                (tryResolveCapture state name |> Option.isSome)
                (isScriptGlobalName state name)
        if name.StartsWith("blv3_tmp_", StringComparison.Ordinal) then
            eprintfn "[blv3-evar] %s local=%b capture=%b scriptGlobal=%b boxed=%b"
                name
                (tryResolveLocal state name |> Option.isSome)
                (tryResolveCapture state name |> Option.isSome)
                (isScriptGlobalName state name)
                (Set.contains name state.NeedsBoxing)
        if traceItFlow && name = "it" then
            eprintfn "[blv3-load-it] local=%b capture=%b scriptGlobal=%b"
                (tryResolveLocal state name |> Option.isSome)
                (tryResolveCapture state name |> Option.isSome)
                (isScriptGlobalName state name)
        if not (tryEmitLoadResolvedBinding state buf name) then
            match name with
            | "globalThis"
            | "window" ->
                if traceGlobalVars then
                    eprintfn "[blv3-evar-global] %s -> emitLoadGlobalThis" name
                emitLoadGlobalThis buf
                setSingleJsResultFromRax buf
            | _ ->
                if traceGlobalVars then
                    eprintfn "[blv3-evar-global] %s -> emitLoadGlobalBindingNamed" name
                emitLoadGlobalBindingNamed state buf name
                setSingleJsResultFromRax buf
        if traceItFlow && name = "Symbol" then
            eprintfn "[blv3-symbol-load]"
        if traceItFlow && name = "it" then
            eprintfn "[blv3-it-load]"
        if name <> "globalThis" && name <> "window" then
            setSingleJsResultFromRax buf
    | EFunction(nameOpt, parameters, body) ->
        emitCreateFunctionObject state buf IncomingThisArg nameOpt parameters false false true false body
        setSingleJsResultFromRax buf
    | EArrowFunction(parameters, body) ->
        emitCreateFunctionObject state buf (currentThisBinding state) None parameters false false true false body
        setSingleJsResultFromRax buf
    | EAsyncFunction(nameOpt, parameters, body) ->
        emitCreateFunctionObject state buf IncomingThisArg nameOpt parameters true false true false body
        setSingleJsResultFromRax buf
    | EGeneratorFunction(nameOpt, parameters, body) ->
        emitCreateFunctionObject state buf IncomingThisArg nameOpt parameters false true true false body
        setSingleJsResultFromRax buf
    | EBuiltinCall(name, args) ->
        let addr = getBuiltinAddr name
        emitBuiltinCallFromExprListViaJsStack state buf args addr
    | ECall(EFunction(None, [paramName], [SReturn(Some bodyExpr)]), [argExpr])
        when paramName.StartsWith("optChainTmp", StringComparison.Ordinal) ->
        emitExpr state buf argExpr
        storeRootedValueSlotFromCurrentExpr state buf RootedAssignKey
        let inlinedBody = replaceExprVar paramName (EVar hiddenTempAssignKeyName) bodyExpr
        emitExpr state buf inlinedBody
    | ECall(EVar "proxyCreateNative", [ targetExpr; handlerExpr; getTrapExpr; setTrapExpr; hasTrapExpr ]) ->
        emitExpr state buf targetExpr
        storeRootedValueSlotFromCurrentExpr state buf RootedReceiver
        emitExpr state buf handlerExpr
        storeRootedValueSlotFromCurrentExpr state buf RootedValue
        emitExpr state buf getTrapExpr
        storeRootedValueSlotFromCurrentExpr state buf RootedComputedKey
        emitExpr state buf setTrapExpr
        storeRootedValueSlotFromCurrentExpr state buf RootedAssignKey
        emitExpr state buf hasTrapExpr
        storeRootedValueSlotFromCurrentExpr state buf RootedOuterCallValue
        loadRootedValueSlotToReg state buf RootedReceiver Reg.RDI
        loadRootedValueSlotToReg state buf RootedValue Reg.RSI
        loadRootedValueSlotToReg state buf RootedComputedKey Reg.RDX
        loadRootedValueSlotToReg state buf RootedAssignKey Reg.RCX
        loadRootedValueSlotToReg state buf RootedOuterCallValue Reg.R8
        emitCreateProxyFromRootSlots state buf RootedReceiver RootedValue RootedComputedKey RootedAssignKey RootedOuterCallValue
        setSingleJsResultFromRax buf
    | ECall(target, args) ->
        let receiverDisp = rootedValueSlotDisp state RootedCallReceiver
        let calleeDisp = rootedValueSlotDisp state RootedCallValue
        match target with
        | EFunction(nameOpt, parameters, body) ->
            emitCreateFunctionObject state buf IncomingThisArg nameOpt parameters false false false true body
            storeRootedValueSlotFromRax state buf RootedOuterCallValue
            emitLoadGlobalThis buf
            storeRootedValueSlotFromRax state buf RootedOuterCallReceiver
            if argsContainAwait args then
                emitBuildArgsArray state buf args
            else
                loadRootedValueSlotToRax state buf RootedOuterCallValue
                loadRootedValueSlotToReg state buf RootedOuterCallReceiver Reg.RDX
                emitPushTemporaryRootsFromRaxRdx buf
                emitBuildArgsArray state buf args
                emitPopTemporaryRootsToRaxRdx buf
                storeRootedValueSlotFromRax state buf RootedOuterCallValue
                buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)
                storeRootedValueSlotFromRax state buf RootedOuterCallReceiver
            loadRootedValueSlotToReg state buf RootedOuterCallValue Reg.RDI
            loadRootedValueSlotToReg state buf RootedOuterCallReceiver Reg.RSI
            loadArgsArrayTargetToReg buf Reg.RDX
            emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "fn_apply")
            setSingleJsResultFromRax buf
        | EArrowFunction(parameters, body) ->
            emitCreateFunctionObject state buf (currentThisBinding state) None parameters false false false true body
            storeRootedValueSlotFromRax state buf RootedOuterCallValue
            buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
            storeRootedValueSlotFromRax state buf RootedOuterCallReceiver
            if argsContainAwait args then
                emitBuildArgsArray state buf args
            else
                loadRootedValueSlotToRax state buf RootedOuterCallValue
                loadRootedValueSlotToReg state buf RootedOuterCallReceiver Reg.RDX
                emitPushTemporaryRootsFromRaxRdx buf
                emitBuildArgsArray state buf args
                emitPopTemporaryRootsToRaxRdx buf
                storeRootedValueSlotFromRax state buf RootedOuterCallValue
                buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)
                storeRootedValueSlotFromRax state buf RootedOuterCallReceiver
            loadRootedValueSlotToReg state buf RootedOuterCallValue Reg.RDI
            loadRootedValueSlotToReg state buf RootedOuterCallReceiver Reg.RSI
            loadArgsArrayTargetToReg buf Reg.RDX
            emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "fn_apply")
            setSingleJsResultFromRax buf
        | EProperty(obj, "push") when false && args.Length = 1 ->
            let receiverDisp = rootedValueSlotDisp state RootedAssignReceiver
            let valueDisp = rootedValueSlotDisp state RootedValue
            emitExpr state buf obj
            storeRootedValueSlotFromCurrentExpr state buf RootedAssignReceiver
            loadRootedValueSlotToRax state buf RootedAssignReceiver
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")
            storeRootedValueSlotFromRax state buf RootedAssignReceiver
            emitNullishPropertyReceiverGuard state buf
            emitExpr state buf args.Head
            storeRootedValueSlotFromCurrentExpr state buf RootedValue
            loadLocalSlot buf receiverDisp
            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
            loadLocalSlot buf valueDisp
            buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
            emitBuiltinCall2RdiRsi buf (getBuiltinAddr "method_arr_push")
            buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
            setSingleJsResultFromRax buf
        | EProperty(obj, "fill") when args.Length = 1 ->
            emitExpr state buf obj
            loadCurrentExprResultToRax buf
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")
            emitNullishPropertyReceiverGuard state buf
            if exprContainsAwait args.Head then
                storeRootedValueSlotFromRax state buf RootedOuterCallReceiver
                emitExpr state buf args.Head
                storeRootedValueSlotFromRax state buf RootedValue
                loadRootedValueSlotToReg state buf RootedOuterCallReceiver Reg.RAX
            else
                emitPushTemporaryRootFromRax buf
                emitExpr state buf args.Head
                storeRootedValueSlotFromRax state buf RootedValue
                emitPopTemporaryRootToRax buf
            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
            loadRootedValueSlotToReg state buf RootedValue Reg.RSI
            emitBuiltinCall2RdiRsi buf (getBuiltinAddr "method_arr_fill")
            setSingleJsResultFromRax buf
        | EProperty(obj, "includes") when false && args.Length = 1 ->
            emitExpr state buf obj
            loadCurrentExprResultToRax buf
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")
            emitNullishPropertyReceiverGuard state buf
            storeRootedValueSlotFromRax state buf RootedOuterCallReceiver
            emitExpr state buf args.Head
            storeRootedValueSlotFromCurrentExpr state buf RootedValue
            loadRootedValueSlotToReg state buf RootedOuterCallReceiver Reg.RDI
            loadRootedValueSlotToReg state buf RootedValue Reg.RSI
            emitBuiltinCall2RdiRsi buf (getBuiltinAddr "method_arr_includes")
            setSingleJsResultFromRax buf
        | EProperty(obj, "indexOf") when args.Length = 1 ->
            emitExpr state buf obj
            loadCurrentExprResultToRax buf
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")
            emitNullishPropertyReceiverGuard state buf
            storeRootedValueSlotFromRax state buf RootedOuterCallReceiver
            emitExpr state buf args.Head
            storeRootedValueSlotFromCurrentExpr state buf RootedValue
            loadRootedValueSlotToReg state buf RootedOuterCallReceiver Reg.RDI
            loadRootedValueSlotToReg state buf RootedValue Reg.RSI
            emitBuiltinCall2RdiRsi buf (getBuiltinAddr "method_indexOf_one")
            setSingleJsResultFromRax buf
        | EProperty(obj, "lastIndexOf") when false && args.Length = 1 ->
            notYet "BaselineJIT3: lastIndexOf needs a native implementation"
        | EProperty(obj, "splice") when args.Length = 2 ->
            emitExpr state buf obj
            loadCurrentExprResultToRax buf
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")
            emitNullishPropertyReceiverGuard state buf
            storeRootedValueSlotFromRax state buf RootedOuterCallReceiver
            emitExpr state buf args[0]
            storeRootedValueSlotFromCurrentExpr state buf RootedValue
            emitExpr state buf args[1]
            storeRootedValueSlotFromCurrentExpr state buf RootedAssignKey
            loadRootedValueSlotToReg state buf RootedOuterCallReceiver Reg.RDI
            loadRootedValueSlotToReg state buf RootedValue Reg.RSI
            loadRootedValueSlotToReg state buf RootedAssignKey Reg.RDX
            emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "method_arr_splice")
            setSingleJsResultFromRax buf
        | EProperty(obj, "splice") when false && args.Length > 2 ->
            notYet "BaselineJIT3: splice varargs needs a native implementation"
        | EProperty(obj, "substring") when false && args.Length >= 1 ->
            notYet "BaselineJIT3: substring varargs needs native lowering"
        | EProperty(obj, "substr") when false && args.Length >= 1 ->
            notYet "BaselineJIT3: substr varargs needs native lowering"
        | EProperty(obj, "trimStart") when args.IsEmpty ->
            emitExpr state buf obj
            loadCurrentExprResultToRax buf
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "method_str_trimStart")
            setSingleJsResultFromRax buf
        | EProperty(obj, "trimEnd") when args.IsEmpty ->
            emitExpr state buf obj
            loadCurrentExprResultToRax buf
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "method_str_trimEnd")
            setSingleJsResultFromRax buf
        | EProperty(obj, "split") when false && args.Length = 1 ->
            emitExpr state buf obj
            storeRootedValueSlotFromCurrentExpr state buf RootedOuterCallReceiver
            emitExpr state buf args.Head
            storeRootedValueSlotFromCurrentExpr state buf RootedValue
            loadRootedValueSlotToReg state buf RootedOuterCallReceiver Reg.RDI
            loadRootedValueSlotToReg state buf RootedValue Reg.RSI
            emitBuiltinCall2RdiRsi buf (getBuiltinAddr "method_str_split")
            setSingleJsResultFromRax buf
        | EProperty(obj, "replace") when false && args.Length = 2 && (match args[0], args[1] with | ERegex _, _ | _, EFunction _ | _, EArrowFunction _ -> true | _ -> false) ->
            notYet "BaselineJIT3: replace direct path needs native lowering"
        | EProperty(obj, "hasOwnProperty") when false && args.Length = 1 ->
            emitExpr state buf (ECall(EVar "forInKeysIter", [ obj ]))
            storeSpreadStateFromRax buf SpreadSource
            emitExpr state buf args.Head
            loadCurrentExprResultToRax buf
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "to_primitive_string")
            storeRootedValueSlotFromRax state buf RootedValue
            loadSpreadStateToReg buf SpreadSource Reg.RAX
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "arr_len_smi")
            storeSpreadStateWithRawRax buf SpreadLen
            buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 0)))
            storeSpreadStateWithRawRax buf SpreadIdx
            let loopPos = buf.Position
            loadSpreadStateToReg buf SpreadIdx Reg.RAX
            loadSpreadStateToReg buf SpreadLen Reg.RCX
            buf.Emit(X64.cmpRegReg Reg.RCX Reg.RAX)
            buf.Emit(X64.jleRel32 0)
            let jleFalsePatch = buf.Position - 4
            loadSpreadStateToReg buf SpreadSource Reg.RDI
            loadSpreadStateToReg buf SpreadIdx Reg.RSI
            emitBuiltinCall2RdiRsi buf (getBuiltinAddr "arr_get")
            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
            loadRootedValueSlotToReg state buf RootedValue Reg.RSI
            emitBuiltinCall2RdiRsi buf (getBuiltinAddr "loose_eq")
            buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
            buf.Emit(X64.jeRel32 0)
            let jeTruePatch = buf.Position - 4
            loadSpreadStateToReg buf SpreadIdx Reg.RAX
            buf.Emit(X64.addImm32 Reg.RAX 8)
            storeSpreadStateWithRawRax buf SpreadIdx
            buf.Emit(X64.jmpRel32 0)
            let jmpLoopPatch = buf.Position - 4
            patchRel32 buf jmpLoopPatch loopPos
            let falsePos = buf.Position
            patchRel32 buf jleFalsePatch falsePos
            buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsFalse))
            buf.Emit(X64.jmpRel32 0)
            let jmpDonePatch = buf.Position - 4
            let truePos = buf.Position
            patchRel32 buf jeTruePatch truePos
            buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsTrue))
            let donePos = buf.Position
            patchRel32 buf jmpDonePatch donePos
            setSingleJsResultFromRax buf
        | EProperty(EVar "Object", "keys") when args.Length = 1 ->
            emitExpr state buf args[0]
            loadCurrentExprResultToRax buf
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "obj_keys_enum")
            setSingleJsResultFromRax buf
        | EProperty(EVar "Object", "values") when args.Length = 1 ->
            emitExpr state buf args[0]
            loadCurrentExprResultToRax buf
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "obj_values")
            setSingleJsResultFromRax buf
        | EProperty(EVar "Object", "entries") when args.Length = 1 ->
            emitExpr state buf args[0]
            loadCurrentExprResultToRax buf
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "obj_entries")
            setSingleJsResultFromRax buf
        | EProperty(EVar "Object", "create") when args.Length = 1 ->
            emitExpr state buf args[0]
            loadCurrentExprResultToRax buf
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "obj_create")
            setSingleJsResultFromRax buf
        | EProperty(EVar "Object", "create") when args.Length = 2 ->
            emitExpr state buf args[0]
            loadCurrentExprResultToRax buf
            emitPushTemporaryRootFromRax buf
            let tryBoolProp name descProps =
                descProps
                |> List.tryPick (function
                    | PropName n, EBool b when n = name -> Some b
                    | _ -> None)
            let tryStaticDescriptor = function
                | PropName name, EObject descProps ->
                    let hasAccessor =
                        descProps
                        |> List.exists (function
                            | PropName "get", _
                            | PropName "set", _ -> true
                            | _ -> false)
                    let valueExpr =
                        descProps
                        |> List.tryPick (function
                            | PropName "value", valueExpr -> Some valueExpr
                            | _ -> None)
                    if hasAccessor then
                        None
                    else
                        match valueExpr with
                        | Some valueExpr ->
                            let writable = defaultArg (tryBoolProp "writable" descProps) false
                            let enumerable = defaultArg (tryBoolProp "enumerable" descProps) false
                            let configurable = defaultArg (tryBoolProp "configurable" descProps) false
                            let flags =
                                (if writable then 1 else 0) |||
                                (if enumerable then 2 else 0) |||
                                (if configurable then 4 else 0)
                            Some(name, valueExpr, flags)
                        | None -> None
                | _ -> None
            match args[1] with
            | EObject props when props |> List.forall (fun p -> tryStaticDescriptor p |> Option.isSome) ->
                emitPopTemporaryRootToRax buf
                emitBuiltinCall1WithRawRax buf (getBuiltinAddr "obj_create")
                storeRootedValueSlotFromRax state buf RootedObjectTarget
                for prop in props do
                    match tryStaticDescriptor prop with
                    | Some(name, valueExpr, flags) ->
                        loadRootedValueSlotToRax state buf RootedObjectTarget
                        emitPushTemporaryRootFromRax buf
                        emitExpr state buf valueExpr
                        storeRootedValueSlotFromCurrentExpr state buf RootedValue
                        emitPopTemporaryRootToRax buf
                        storeRootedValueSlotFromRax state buf RootedObjectTarget
                        loadRootedValueSlotToReg state buf RootedValue Reg.RDX
                        emitLoadPropertyNameOffset buf name
                        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
                        loadRootedValueSlotToReg state buf RootedObjectTarget Reg.RDI
                        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_prop")
                        buf.Emit(X64.movImm64 Reg.RDX (uint64 (Js.Value.Tagged.mkSmi flags)))
                        emitLoadPropertyNameOffset buf name
                        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
                        loadRootedValueSlotToReg state buf RootedObjectTarget Reg.RDI
                        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_prop_flags")
                    | None -> ()
                loadRootedValueSlotToRax state buf RootedObjectTarget
            | _ ->
                emitExpr state buf args[1]
                storeRootedValueSlotFromCurrentExpr state buf RootedComputedKey
                emitPopTemporaryRootToRax buf
                emitBuiltinCall1WithRawRax buf (getBuiltinAddr "obj_create")
                storeRootedValueSlotFromRax state buf RootedObjectTarget
                loadRootedValueSlotToReg state buf RootedComputedKey Reg.RDX
                loadRootedValueSlotToReg state buf RootedObjectTarget Reg.RSI
                buf.Emit(X64.movImm64 Reg.RDI (uint64 Js.Value.Tagged.jsUndefined))
                emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "js_object_define_properties")
            setSingleJsResultFromRax buf
        | EProperty(EVar "Object", "assign") when args.Length >= 1 ->
            let targetExpr = args.Head
            let sourceExprs = args.Tail
            emitExpr state buf targetExpr
            storeRootedValueSlotFromCurrentExpr state buf RootedAssignReceiver
            for sourceExpr in sourceExprs do
                emitExpr state buf sourceExpr
                storeRootedValueSlotFromCurrentExpr state buf RootedValue
                loadRootedValueSlotToRax state buf RootedAssignReceiver
                buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
                loadRootedValueSlotToRax state buf RootedValue
                buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
                emitBuiltinCall2RdiRsi buf (getBuiltinAddr "obj_assign")
                storeRootedValueSlotFromRax state buf RootedAssignReceiver
            loadRootedValueSlotToRax state buf RootedAssignReceiver
            setSingleJsResultFromRax buf
        | EProperty(EVar "Object", "is") when args.Length = 2 ->
            emitExpr state buf args[0]
            storeRootedValueSlotFromCurrentExpr state buf RootedValue
            emitExpr state buf args[1]
            storeRootedValueSlotFromCurrentExpr state buf RootedComputedKey
            loadRootedValueSlotToReg state buf RootedValue Reg.RDI
            loadRootedValueSlotToReg state buf RootedComputedKey Reg.RSI
            emitBuiltinCall2RdiRsi buf (getBuiltinAddr "strictEqual")
            setSingleJsResultFromRax buf
        | EProperty(EVar "Object", "getOwnPropertyDescriptor") when args.Length = 2 ->
            let descriptorShapeId = int Js.Object.Shape.registry.DataDescriptorShape.Id
            emitExpr state buf args[0]
            storeRootedValueSlotFromCurrentExpr state buf RootedValue
            emitExpr state buf args[1]
            storeRootedValueSlotFromCurrentExpr state buf RootedComputedKey
            loadRootedValueSlotToReg state buf RootedValue Reg.RSI
            buf.Emit(X64.movRegReg Reg.RDI Reg.RSI)
            loadRootedValueSlotToReg state buf RootedComputedKey Reg.RSI
            emitBuiltinCall2RdiRsi buf (getBuiltinAddr "obj_get_by_name")
            buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsUndefined))
            buf.Emit(X64.jeRel32 0)
            let missingPatch = buf.Position - 4
            storeRootedValueSlotFromRax state buf RootedOuterCallValue

            loadRootedValueSlotToReg state buf RootedValue Reg.RDI
            loadRootedValueSlotToReg state buf RootedComputedKey Reg.RSI
            emitBuiltinCall2RdiRsi buf (getBuiltinAddr "obj_get_prop_flags")
            storeRootedValueSlotFromRax state buf RootedAssignReceiver

            buf.Emit(X64.movImm64 Reg.RAX 0UL)
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "obj_create_default")
            storeRootedValueSlotFromRax state buf RootedAssignKey

            loadRootedValueSlotToReg state buf RootedAssignKey Reg.R11
            buf.Emit(X64.addRegReg Reg.R11 Reg.R14)
            buf.Emit(X64.movImm64 Reg.RCX (uint64 descriptorShapeId))
            buf.Emit(movMemDisp8Reg32 Reg.R11 4y Reg.RCX)
            let emitDescriptorFlagSlot bit disp =
                loadRootedValueSlotToReg state buf RootedAssignReceiver Reg.RCX
                buf.Emit(X64.sarImm Reg.RCX 3)
                buf.Emit(andImm32 Reg.RCX bit)
                buf.Emit(X64.cmpImm32 Reg.RCX 0)
                buf.Emit(X64.movImm64 Reg.RCX (uint64 Js.Value.Tagged.jsFalse))
                buf.Emit(X64.jeRel32 0)
                let falsePatch = buf.Position - 4
                buf.Emit(X64.movImm64 Reg.RCX (uint64 Js.Value.Tagged.jsTrue))
                let storePos = buf.Position
                patchRel32 buf falsePatch storePos
                buf.Emit(movMemDisp8Reg32 Reg.R11 disp Reg.RCX)
            emitDescriptorFlagSlot 2 12y
            emitDescriptorFlagSlot 4 16y
            loadRootedValueSlotToReg state buf RootedOuterCallValue Reg.RCX
            buf.Emit(movMemDisp8Reg32 Reg.R11 20y Reg.RCX)
            emitDescriptorFlagSlot 1 24y

            loadRootedValueSlotToRax state buf RootedAssignKey
            buf.Emit(X64.jmpRel32 0)
            let donePatch = buf.Position - 4
            let missingPos = buf.Position
            patchRel32 buf missingPatch missingPos
            buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
            let donePos = buf.Position
            patchRel32 buf donePatch donePos
            setSingleJsResultFromRax buf
        | EProperty(EVar "Object", "freeze") when args.Length = 1 ->
            emitExpr state buf args.Head
            loadCurrentExprResultToRax buf
            ()
            setSingleJsResultFromRax buf
        | EProperty(EVar "Array", "from") when false && args.Length = 1 ->
            emitExpr state buf args.Head
            storeRootedValueSlotFromCurrentExpr state buf RootedValue
            buf.Emit(X64.movImm64 Reg.RDI (uint64 Js.Value.Tagged.jsUndefined))
            loadRootedValueSlotToReg state buf RootedValue Reg.RSI
            buf.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsUndefined))
            buf.Emit(X64.movImm64 Reg.RCX (uint64 Js.Value.Tagged.jsUndefined))
            emitBuiltinCall4RdiRsiRdxRcx buf (getBuiltinAddr "js_array_from")
            setSingleJsResultFromRax buf
        | EProperty(EVar "String", "raw") when false && args.Length >= 1 ->
            notYet "BaselineJIT3: String.raw needs native implementation"
        | EProperty(obj, "test") when false && args.Length = 1 ->
            notYet "BaselineJIT3: RegExp.test needs native lowering"
        | EProperty(obj, "exec") when false && args.Length = 1 ->
            notYet "BaselineJIT3: RegExp.exec needs native lowering"
        | EProperty(obj, name) ->
            emitExpr state buf obj
            loadCurrentExprResultToRax buf
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")
            setSingleJsResultFromRax buf
            storeRootedValueSlotFromCurrentExpr state buf RootedOuterCallReceiver
            loadRootedValueSlotToRax state buf RootedOuterCallReceiver
            emitNullishPropertyReceiverGuard state buf
            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
            emitLoadPropertyNameOffset buf name
            buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
            emitBuiltinCall2RdiRsi buf (getBuiltinAddr "obj_get_by_name")
            storeRootedValueSlotFromRax state buf RootedOuterCallValue
            if argsContainAwait args then
                loadRootedValueSlotToRax state buf RootedOuterCallValue
                storeJsEvalSpillFromRax buf 0
                loadRootedValueSlotToRax state buf RootedOuterCallReceiver
                storeJsEvalSpillFromRax buf 1
                updateCurrentEmitterState (fun s -> { s with JsEvalStackDepth = max s.JsEvalStackDepth (args.Length + 2); HasTos = false; HasNext = false; CanonicalPhysicalEvalSlots = s.CanonicalPhysicalEvalSlots |> Set.add 0 |> Set.add 1 })
                emitBuildArgsArray state buf args
            else
                loadRootedValueSlotToRax state buf RootedOuterCallValue
                loadRootedValueSlotToReg state buf RootedOuterCallReceiver Reg.RDX
                emitPushTemporaryRootsFromRaxRdx buf
                emitBuildArgsArray state buf args
                emitPopTemporaryRootsToRaxRdx buf
                storeRootedValueSlotFromRax state buf RootedOuterCallValue
                buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)
                storeRootedValueSlotFromRax state buf RootedOuterCallReceiver
            loadRootedValueSlotToReg state buf RootedOuterCallValue Reg.RDI
            loadRootedValueSlotToReg state buf RootedOuterCallReceiver Reg.RSI
            loadArgsArrayTargetToReg buf Reg.RDX
            emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "fn_apply")
            setSingleJsResultFromRax buf
        | EIndex(obj, key) ->
            match tryConstantComputedPropertyName key with
            | Some name ->
                emitExpr state buf (ECall(EProperty(obj, name), args))
            | None ->
                emitExpr state buf obj
                loadCurrentExprResultToRax buf
                emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")
                setSingleJsResultFromRax buf
                storeRootedValueSlotFromCurrentExpr state buf RootedOuterCallReceiver
                emitExpr state buf key
                loadCurrentExprResultToRax buf
                buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
                loadRootedValueSlotToRax state buf RootedOuterCallReceiver
                emitNullishPropertyReceiverGuard state buf
                buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
                emitBuiltinCall2RdiRsi buf (getBuiltinAddr actualGetByValBuiltinName)
                storeRootedValueSlotFromRax state buf RootedOuterCallValue
                if argsContainAwait args then
                    loadRootedValueSlotToRax state buf RootedOuterCallValue
                    storeJsEvalSpillFromRax buf 0
                    loadRootedValueSlotToRax state buf RootedOuterCallReceiver
                    storeJsEvalSpillFromRax buf 1
                    updateCurrentEmitterState (fun s -> { s with JsEvalStackDepth = max s.JsEvalStackDepth (args.Length + 2); HasTos = false; HasNext = false; CanonicalPhysicalEvalSlots = s.CanonicalPhysicalEvalSlots |> Set.add 0 |> Set.add 1 })
                    emitBuildArgsArray state buf args
                else
                    loadRootedValueSlotToRax state buf RootedOuterCallValue
                    loadRootedValueSlotToReg state buf RootedOuterCallReceiver Reg.RDX
                    emitPushTemporaryRootsFromRaxRdx buf
                    emitBuildArgsArray state buf args
                    emitPopTemporaryRootsToRaxRdx buf
                    storeRootedValueSlotFromRax state buf RootedOuterCallValue
                    buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)
                    storeRootedValueSlotFromRax state buf RootedOuterCallReceiver
                loadRootedValueSlotToReg state buf RootedOuterCallValue Reg.RDI
                loadRootedValueSlotToReg state buf RootedOuterCallReceiver Reg.RSI
                loadArgsArrayTargetToReg buf Reg.RDX
                emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "fn_apply")
                setSingleJsResultFromRax buf
        | _ ->
            emitExpr state buf target
            storeRootedValueSlotFromCurrentExpr state buf RootedOuterCallValue
            buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
            storeRootedValueSlotFromRax state buf RootedOuterCallReceiver
            if argsContainAwait args then
                loadRootedValueSlotToRax state buf RootedOuterCallValue
                storeJsEvalSpillFromRax buf 0
                updateCurrentEmitterState (fun s -> { s with JsEvalStackDepth = max s.JsEvalStackDepth 3; HasTos = false; HasNext = false; CanonicalPhysicalEvalSlots = Set.add 0 s.CanonicalPhysicalEvalSlots })
                emitBuildArgsArray state buf args
            else
                loadRootedValueSlotToRax state buf RootedOuterCallValue
                loadRootedValueSlotToReg state buf RootedOuterCallReceiver Reg.RDX
                emitPushTemporaryRootsFromRaxRdx buf
                emitBuildArgsArray state buf args
                emitPopTemporaryRootsToRaxRdx buf
                storeRootedValueSlotFromRax state buf RootedOuterCallValue
                buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)
                storeRootedValueSlotFromRax state buf RootedOuterCallReceiver
            loadRootedValueSlotToReg state buf RootedOuterCallValue Reg.RDI
            loadRootedValueSlotToReg state buf RootedOuterCallReceiver Reg.RSI
            loadArgsArrayTargetToReg buf Reg.RDX
            emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "fn_apply")
            setSingleJsResultFromRax buf
    | ERegex(pattern, flags) ->
        emitExpr state buf (ENew(EVar "RegExp", [EString pattern; EString flags]))
        setSingleJsResultFromRax buf
    | EPrivateSymbol id ->
        emitLiteral buf (ENumber(float id))
        setSingleJsResultFromRax buf
    | ENew(EVar "Proxy", [ targetExpr; handlerExpr ]) ->
        emitExpr state buf targetExpr
        storeRootedValueSlotFromCurrentExpr state buf RootedAssignReceiver
        emitExpr state buf handlerExpr
        storeRootedValueSlotFromCurrentExpr state buf RootedValue
        loadRootedValueSlotToRax state buf RootedValue
        emitNamedGetGeneric state buf "get"
        storeRootedValueSlotFromRax state buf RootedComputedKey
        loadRootedValueSlotToRax state buf RootedValue
        emitNamedGetGeneric state buf "set"
        storeRootedValueSlotFromRax state buf RootedAssignKey
        loadRootedValueSlotToRax state buf RootedValue
        emitNamedGetGeneric state buf "has"
        storeRootedValueSlotFromRax state buf RootedOuterCallValue
        loadRootedValueSlotToReg state buf RootedAssignReceiver Reg.RAX
        emitStoreContextJsValueFromReg buf accessorGetterFnDisp Reg.RAX
        loadRootedValueSlotToReg state buf RootedValue Reg.RAX
        emitStoreContextJsValueFromReg buf accessorThisObjDisp Reg.RAX
        loadRootedValueSlotToReg state buf RootedComputedKey Reg.RAX
        buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        loadRootedValueSlotToReg state buf RootedAssignKey Reg.RAX
        buf.Emit(X64.movRegReg Reg.RCX Reg.RAX)
        loadRootedValueSlotToReg state buf RootedOuterCallValue Reg.RAX
        buf.Emit(X64.movRegReg Reg.R8 Reg.RAX)
        loadRootedValueSlotToReg state buf RootedAssignReceiver Reg.RDI
        loadRootedValueSlotToReg state buf RootedValue Reg.RSI
        emitCreateProxyFromRootSlots state buf RootedAssignReceiver RootedValue RootedComputedKey RootedAssignKey RootedOuterCallValue
        setSingleJsResultFromRax buf
    | ENew(target, args) ->
        let ctorDisp = rootedValueSlotDisp state RootedReceiver
        let thisObjDisp = rootedValueSlotDisp state RootedValue
        let ctorResultDisp =
            ctorDisp
        emitExpr state buf target
        loadCurrentExprResultToRax buf
        emitCallableConstructorGuard state buf
        storeLocalSlotFromRax buf ctorDisp
        emitLoadPropertyNameOffset buf "prototype"
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        loadLocalSlot buf ctorDisp
        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "obj_get_by_name")
        emitBuiltinCall1WithRawRax buf (getBuiltinAddr "obj_create")
        storeLocalSlotFromRax buf thisObjDisp
        if argsContainAwait args then
            loadLocalSlotToReg buf ctorDisp Reg.RAX
            storeJsEvalSpillFromRax buf 0
            updateCurrentEmitterState (fun s -> { s with JsEvalStackDepth = max s.JsEvalStackDepth 3; HasTos = false; HasNext = false; CanonicalPhysicalEvalSlots = Set.add 0 s.CanonicalPhysicalEvalSlots })
            emitBuildArgsArray state buf args
        else
            loadLocalSlotToReg buf ctorDisp Reg.RAX
            loadLocalSlotToReg buf thisObjDisp Reg.RDX
            emitPushTemporaryRootsFromRaxRdx buf
            emitBuildArgsArray state buf args
            emitPopTemporaryRootsToRaxRdx buf
            storeLocalSlotFromRax buf ctorDisp
            buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)
            storeLocalSlotFromRax buf thisObjDisp
        loadLocalSlotToReg buf ctorDisp Reg.RDI
        loadLocalSlotToReg buf thisObjDisp Reg.RSI
        loadArgsArrayTargetToReg buf Reg.RDX
        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "fn_apply")
        storeLocalSlotFromRax buf ctorResultDisp
        emitBuiltinCall1WithRawRax buf (getBuiltinAddr "is_ctor_result")
        buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
        buf.Emit(X64.jeRel32 0)
        let jeCtorResultPatch = buf.Position - 4
        loadLocalSlot buf thisObjDisp
        buf.Emit(X64.jmpRel32 0)
        let jmpDonePatch = buf.Position - 4
        let ctorResultPos = buf.Position
        patchRel32 buf jeCtorResultPatch ctorResultPos
        loadLocalSlot buf ctorResultDisp
        let donePos = buf.Position
        patchRel32 buf jmpDonePatch donePos
        normalizeJoinResultToTos buf
    | ETemplateLiteral(parts, exprs) ->
        let leftDisp = rootedValueSlotDisp state RootedReceiver
        let firstPart =
            match parts with
            | head :: _ -> head
            | [] -> ""
        emitLoadStringLiteral buf firstPart
        let suffixes =
            match parts with
            | _ :: tail -> tail
            | [] -> []
        for (expr, suffix) in List.zip exprs suffixes do
            if exprContainsAwait expr then
                storeLocalSlotFromRax buf leftDisp
                emitExpr state buf expr
                storeJsEvalSpillFromRax buf 0
                loadLocalSlot buf leftDisp
            else
                buf.Emit(X64.push Reg.RAX)
                emitExpr state buf expr
                storeJsEvalSpillFromRax buf 0
                buf.Emit(X64.pop Reg.RAX)
            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
            loadJsEvalSpillToReg buf Reg.RSI 0
            emitBuiltinCall2RdiRsi buf (getBuiltinAddr "js_add_slow")
            storeLocalSlotFromRax buf leftDisp
            emitLoadStringLiteral buf suffix
            buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
            loadLocalSlot buf leftDisp
            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
            emitBuiltinCall2RdiRsi buf (getBuiltinAddr "js_add_slow")
        setSingleJsResultFromRax buf
    | ETernary(cond, thenExpr, elseExpr) ->
        emitExpr state buf cond
        emitToBooleanIntoRax buf
        buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
        buf.Emit(X64.jneRel32 0)
        let jneElsePatch = buf.Position - 4
        emitExpr state buf thenExpr
        buf.Emit(X64.jmpRel32 0)
        let jmpDonePatch = buf.Position - 4
        let elsePos = buf.Position
        patchRel32 buf jneElsePatch elsePos
        emitExpr state buf elseExpr
        let donePos = buf.Position
        patchRel32 buf jmpDonePatch donePos
        normalizeJoinResultToTos buf
    | EBinary(Add, left, right) ->
        emitJsAddViaSpill state buf left right
    | EBinary(Sub, left, right) ->
        emitBinaryBuiltinViaSpill state buf left right "js_sub_slow"
    | EBinary(Mul, left, right) ->
        emitBinaryBuiltinViaSpill state buf left right "js_mul_slow"
    | EBinary(Div, left, right) ->
        emitBinaryBuiltinViaSpill state buf left right "js_div_slow"
    | EBinary(Mod, left, right) ->
        emitBinaryBuiltinViaSpill state buf left right "js_mod_slow"
    | EBinary(Exp, left, right) ->
        emitBinaryBuiltinViaSpill state buf left right "math_pow"
    | EBinary(And, left, right) ->
        emitExpr state buf left
        loadCurrentExprResultToRax buf
        storeControlStateFromRax buf LogicalLeft
        emitToBooleanIntoRax buf
        buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
        buf.Emit(X64.jneRel32 0)
        let jneKeepLeftPatch = buf.Position - 4
        emitExpr state buf right
        buf.Emit(X64.jmpRel32 0)
        let jmpDonePatch = buf.Position - 4
        let keepLeftPos = buf.Position
        patchRel32 buf jneKeepLeftPatch keepLeftPos
        loadControlStateToReg buf LogicalLeft Reg.RAX
        let donePos = buf.Position
        patchRel32 buf jmpDonePatch donePos
        normalizeJoinResultToTos buf
    | EBinary(Or, left, right) ->
        emitExpr state buf left
        loadCurrentExprResultToRax buf
        storeControlStateFromRax buf LogicalLeft
        emitToBooleanIntoRax buf
        buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
        buf.Emit(X64.jeRel32 0)
        let jeDonePatch = buf.Position - 4
        emitExpr state buf right
        buf.Emit(X64.jmpRel32 0)
        let jmpDonePatch = buf.Position - 4
        let keepLeftPos = buf.Position
        patchRel32 buf jeDonePatch keepLeftPos
        loadControlStateToReg buf LogicalLeft Reg.RAX
        let donePos = buf.Position
        patchRel32 buf jmpDonePatch donePos
        normalizeJoinResultToTos buf
    | EBinary(NullCoalesce, left, right) ->
        emitExpr state buf left
        loadCurrentExprResultToRax buf
        storeControlStateFromRax buf LogicalLeft
        buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsUndefined))
        buf.Emit(X64.jeRel32 0)
        let jeRightPatch = buf.Position - 4
        buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsNull))
        buf.Emit(X64.jeRel32 0)
        let jeRight2Patch = buf.Position - 4
        loadControlStateToReg buf LogicalLeft Reg.RAX
        buf.Emit(X64.jmpRel32 0)
        let jmpDonePatch = buf.Position - 4
        let rightPos = buf.Position
        patchRel32 buf jeRightPatch rightPos
        patchRel32 buf jeRight2Patch rightPos
        emitExpr state buf right
        let donePos = buf.Position
        patchRel32 buf jmpDonePatch donePos
        normalizeJoinResultToTos buf
    | EBinary(StrictEq, left, right) ->
        emitBinaryBuiltinViaSpill state buf left right "strictEqual"
    | EBinary(StrictNe, left, right) ->
        emitBinaryBuiltinViaSpill state buf left right "strictEqual"
        emitFlipJsBool buf
        setSingleJsResultFromRax buf
    | EBinary(Eq, left, right) ->
        emitBinaryBuiltinViaSpill state buf left right "loose_eq"
    | EBinary(Ne, left, right) ->
        emitBinaryBuiltinViaSpill state buf left right "loose_eq"
        emitFlipJsBool buf
        setSingleJsResultFromRax buf
    | EBinary(Lt, left, right) ->
        emitBinaryBuiltinViaSpill state buf left right "jsLessThan"
    | EBinary(Gt, left, right) ->
        emitBinaryBuiltinViaSpill state buf right left "jsLessThan"
    | EBinary(Le, left, right) ->
        emitBinaryBuiltinViaSpill state buf right left "jsLessThan"
        emitFlipJsBool buf
        setSingleJsResultFromRax buf
    | EBinary(Ge, left, right) ->
        emitBinaryBuiltinViaSpill state buf left right "jsLessThan"
        emitFlipJsBool buf
        setSingleJsResultFromRax buf
    | EBinary(In, left, right) ->
        let savedState = currentEmitterState
        currentEmitterState <- savedState |> Option.map stageJsEvalStackState
        emitExpr state buf left
        loadCurrentExprResultToRax buf
        if exprContainsAwait right then
            storeRootedValueSlotFromRax state buf RootedComputedKey
            emitExpr state buf right
            loadCurrentExprResultToRax buf
            storeRootedValueSlotFromRax state buf RootedValue
            loadRootedValueSlotToReg state buf RootedComputedKey Reg.RAX
        else
            emitPushTemporaryRootFromRax buf
            emitExpr state buf right
            loadCurrentExprResultToRax buf
            storeRootedValueSlotFromRax state buf RootedValue
            emitPopTemporaryRootToRax buf
            storeRootedValueSlotFromRax state buf RootedComputedKey
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        loadRootedValueSlotToReg state buf RootedValue Reg.RDI
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "proxy_prepare_has_call")
        buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
        buf.Emit(X64.cmpImm32 Reg.RAX 3)
        buf.Emit(X64.jeRel32 0)
        let jeNotProxyPatch = buf.Position - 4
        buf.Emit(X64.movRegReg Reg.R11 Reg.RAX)
        buf.Emit(X64.addRegReg Reg.R11 Reg.R14)
        buf.Emit(mov32RegMemDisp32 Reg.RBX Reg.R11 8)
        buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R11 12)
        buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R11 16)
        buf.Emit(X64.movRegReg Reg.RDI Reg.RBX)
        buf.Emit(X64.movRegReg Reg.RSI Reg.RCX)
        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "fn_apply")
        buf.Emit(X64.jmpRel32 0)
        let jmpDoneProxyPatch = buf.Position - 4
        let notProxyPos = buf.Position
        patchRel32 buf jeNotProxyPatch notProxyPos
        loadRootedValueSlotToReg state buf RootedValue Reg.RSI
        loadRootedValueSlotToReg state buf RootedComputedKey Reg.RDI
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "js_in")
        let inDonePos = buf.Position
        patchRel32 buf jmpDoneProxyPatch inDonePos
        currentEmitterState <- savedState
        setSingleJsResultFromRax buf
    | EBinary(InstanceOf, left, right) ->
        emitExpr state buf (ECall(EVar "jsInstanceOfOp", [ left; right ]))
    | EBinary(BitAnd, left, right) ->
        emitBinaryBuiltinViaSpill state buf left right "js_bitand"
    | EBinary(BitOr, left, right) ->
        emitBinaryBuiltinViaSpill state buf left right "js_bitor"
    | EBinary(BitXor, left, right) ->
        emitBinaryBuiltinViaSpill state buf left right "js_bitxor"
    | EBinary(Shl, left, right) ->
        emitBinaryBuiltinViaSpill state buf left right "js_shl"
    | EBinary(Shr, left, right) ->
        emitBinaryBuiltinViaSpill state buf left right "js_shr"
    | EBinary(UShr, left, right) ->
        emitBinaryBuiltinViaSpill state buf left right "js_ushr"
    | EAssign(EVar name, rhs) ->
        emitExpr state buf rhs
        if not (tryEmitStoreResolvedBinding state buf name) then
            emitStoreGlobalNamedFromCurrentExpr state buf name
        setSingleJsResultFromRax buf
    | EProperty(obj, name) ->
        let site = reserveICSite state NamedGet (Some name)
        emitExpr state buf obj
        loadCurrentExprResultToRax buf
        emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")
        emitNullishPropertyReceiverGuard state buf
        storeRootedValueSlotFromRax state buf RootedReceiver
        loadRootedValueSlotToReg state buf RootedReceiver Reg.RDI
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (getStringLiteralBits name)))
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "proxy_prepare_get_call")
        buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
        buf.Emit(X64.cmpImm32 Reg.RAX 3)
        buf.Emit(X64.jeRel32 0)
        let jeNotProxyPatch = buf.Position - 4
        buf.Emit(X64.movRegReg Reg.R11 Reg.RAX)
        buf.Emit(X64.addRegReg Reg.R11 Reg.R14)
        buf.Emit(mov32RegMemDisp32 Reg.RBX Reg.R11 8)
        buf.Emit(mov32RegMemDisp32 Reg.RCX Reg.R11 12)
        buf.Emit(mov32RegMemDisp32 Reg.RDX Reg.R11 16)
        buf.Emit(X64.movImm64 Reg.RAX 0UL)
        buf.Emit(movMemDisp32Reg Reg.R14 accessorGetterFnDisp Reg.RAX)
        buf.Emit(movMemDisp32Reg Reg.R14 accessorThisObjDisp Reg.RAX)
        buf.Emit(movMemDisp32Reg Reg.R14 proxyTargetDisp Reg.RAX)
        buf.Emit(movMemDisp32Reg Reg.R14 proxyPropKeyDisp Reg.RAX)
        buf.Emit(movMemDisp32Reg Reg.R14 proxyReceiverDisp Reg.RAX)
        buf.Emit(X64.movRegReg Reg.RDI Reg.RBX)
        buf.Emit(X64.movRegReg Reg.RSI Reg.RCX)
        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "fn_apply")
        buf.Emit(X64.jmpRel32 0)
        let jmpDonePatch = buf.Position - 4
        let normalGetPos = buf.Position
        patchRel32 buf jeNotProxyPatch normalGetPos
        loadRootedValueSlotToReg state buf RootedReceiver Reg.RDI
        emitLoadPropertyNameOffset buf name
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "obj_get_by_name")
        let donePos = buf.Position
        patchRel32 buf jmpDonePatch donePos
        buf.Emit(X64.cmpImm32 Reg.RAX 7)
        buf.Emit(X64.jneRel32 0)
        let jneNoAccessorPatch = buf.Position - 4
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 0)))
        emitBuiltinCall1WithRawRax buf (getBuiltinAddr "arr_alloc")
        buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        buf.Emit(movRegMemDisp32 Reg.RDI Reg.R14 accessorGetterFnDisp)
        buf.Emit(movRegMemDisp32 Reg.RSI Reg.R14 accessorThisObjDisp)
        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "fn_apply")
        buf.Emit(X64.cmpImm32 Reg.RAX 7)
        buf.Emit(X64.jneRel32 0)
        let jneAccessorHandledPatch = buf.Position - 4
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        let noAccessorPos = buf.Position
        patchRel32 buf jneNoAccessorPatch noAccessorPos
        patchRel32 buf jneAccessorHandledPatch noAccessorPos
        setSingleJsResultFromRax buf
    | EIndex(obj, key) ->
        match tryConstantComputedPropertyName key with
        | Some name ->
            let site = reserveICSite state NamedGet (Some name)
            emitExpr state buf obj
            loadCurrentExprResultToRax buf
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")
            emitNullishPropertyReceiverGuard state buf
            emitNamedGetViaIC state buf site
            setSingleJsResultFromRax buf
        | None ->
            let receiverDisp = rootedValueSlotDisp state RootedReceiver
            let keyDisp = rootedValueSlotDisp state RootedValue
            emitExpr state buf obj
            storeRootedValueSlotFromCurrentExpr state buf RootedReceiver
            loadRootedValueSlotToRax state buf RootedReceiver
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "normalize_heap_value")
            storeRootedValueSlotFromRax state buf RootedReceiver
            if exprContainsAwait key then
                emitExpr state buf key
                storeRootedValueSlotFromCurrentExpr state buf RootedValue
            else
                buf.Emit(X64.push Reg.RAX)
                emitExpr state buf key
                storeRootedValueSlotFromCurrentExpr state buf RootedValue
                buf.Emit(X64.pop Reg.RAX)
                storeRootedValueSlotFromRax state buf RootedReceiver
            loadRootedValueSlotToRax state buf RootedReceiver
            emitNullishPropertyReceiverGuard state buf
            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
            loadRootedValueSlotToRax state buf RootedValue
            buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
            emitBuiltinCall2RdiRsi buf (getBuiltinAddr actualGetByValBuiltinName)
            setSingleJsResultFromRax buf
    | EAwait awaited ->
        let osrPointId = registerOsrPoint state AwaitPoint
        emitExpr state buf awaited
        storeRootedValueSlotFromRax state buf RootedValue
        loadRootedValueSlotToRax state buf RootedValue
        let promiseStateBuiltin =
            if System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_AWAIT_OSR_SCAFFOLD") = "1" then
                "blv3_promise_get_state_managed"
            else
                "promise_get_state"
        emitBuiltinCall1WithRawRax buf (getBuiltinAddr promiseStateBuiltin)
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_OSR") = "1" then
            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
            loadRootedValueSlotToRax state buf RootedValue
            buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
            emitBuiltinCall2RdiRsi buf (getBuiltinAddr "blv3_trace_await_state")
        buf.Emit(X64.cmpImm32 Reg.RAX Js.Runtime.Promise.StateResolved)
        buf.Emit(X64.jeRel32 0)
        let jeResolvedPatch = buf.Position - 4
        buf.Emit(X64.cmpImm32 Reg.RAX Js.Runtime.Promise.StatePending)
        buf.Emit(X64.jeRel32 0)
        let jePendingPatch = buf.Position - 4

        loadRootedValueSlotToRax state buf RootedValue
        emitBuiltinCall1FromRax buf (getBuiltinAddr "promise_get_value")
        loadCurrentExprResultToRax buf
        emitThrowValueInRax state buf

        let resolvedPos = buf.Position
        patchRel32 buf jeResolvedPatch resolvedPos
        loadRootedValueSlotToRax state buf RootedValue
        emitBuiltinCall1FromRax buf (getBuiltinAddr "promise_get_value")
        buf.Emit(X64.jmpRel32 0)
        let jmpDonePatch = buf.Position - 4

        let pendingPos = buf.Position
        patchRel32 buf jePendingPatch pendingPos
        emitOsrAwaitSnapshot state buf osrPointId
        emitOsrEnterSnapshot state buf
        let pendingInvokeDonePatch =
            if System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_OSR_PROMISE_RESUME_SCAFFOLD") = "1" then
                // Real suspension scaffold: osr_enter has installed a resume
                // continuation on the awaited promise and snapshot slot 10 holds
                // the async function's outer promise. Return that promise from
                // the current B3 activation immediately; do not continue executing
                // the post-await body in B3.
                // osr_enter returns the async function's outer promise for a
                // pending suspension. Do not reload RootedOuterCallReceiver here:
                // that scratch root is reused by normal expression lowering and
                // may have been clobbered when await appears inside a larger
                // expression/loop.
                emitFrameEpilogue buf (functionFrameSize state)
                None
            elif System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_OSR_INVOKE_SCAFFOLD") = "1" then
                buf.Emit(X64.jmpRel32 0)
                Some (buf.Position - 4)
            else
                emitAwaitPendingAbort buf
                emitPropagateThrow state buf
                None

        let donePos = buf.Position
        patchRel32 buf jmpDonePatch donePos
        match pendingInvokeDonePatch with
        | Some patch -> patchRel32 buf patch donePos
        | None -> ()
        setSingleJsResultFromRax buf
    | EAssign(EProperty(obj, name), rhs) ->
        if name.StartsWith("blv3_tmp_", StringComparison.Ordinal) then
            eprintfn "[blv3-assign-prop] %s" name
        let site = reserveICSite state NamedSet (Some name)
        let receiverDisp = rootedValueSlotDisp state RootedAssignReceiver
        let valueDisp = rootedValueSlotDisp state RootedValue
        emitExpr state buf obj
        storeRootedValueSlotFromCurrentExpr state buf RootedAssignReceiver
        loadRootedValueSlotToRax state buf RootedAssignReceiver
        if exprContainsAwait rhs then
            emitExpr state buf rhs
            storeRootedValueSlotFromCurrentExpr state buf RootedValue
        else
            emitPushTemporaryRootFromRax buf
            emitExpr state buf rhs
            storeRootedValueSlotFromCurrentExpr state buf RootedValue
            emitPopTemporaryRootToRax buf
            storeRootedValueSlotFromRax state buf RootedAssignReceiver
        loadRootedValueSlotToRax state buf RootedAssignReceiver
        loadRootedValueSlotToReg state buf RootedValue Reg.RDX
        emitPushTemporaryRootsFromRaxRdx buf
        emitNamedSetViaIC state buf site receiverDisp valueDisp
        emitPopTemporaryRootsToRaxRdx buf
        storeRootedValueSlotFromRax state buf RootedAssignReceiver
        buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)
        storeRootedValueSlotFromRax state buf RootedValue
        loadRootedValueSlotToRax state buf RootedValue
        setSingleJsResultFromRax buf
    | EAssign(EIndex(obj, key), rhs) ->
        let receiverDisp = rootedValueSlotDisp state RootedAssignReceiver
        let keyDisp = rootedValueSlotDisp state RootedAssignKey
        emitExpr state buf obj
        storeRootedValueSlotFromCurrentExpr state buf RootedAssignReceiver
        emitExpr state buf key
        storeRootedValueSlotFromCurrentExpr state buf RootedAssignKey
        emitExpr state buf rhs
        loadCurrentExprResultToRax buf
        buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
        loadLocalSlot buf keyDisp
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        loadLocalSlot buf receiverDisp
        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_by_val")
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_COMPUTED_SET_VALUES") = "1" then
            storeRootedValueSlotFromRax state buf RootedValue
            eprintfn "[blv3-computed-set]"
            loadRootedValueSlotToRax state buf RootedValue
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_COMPUTED_SET") = "1" then
            eprintfn "[blv3-computed-set] receiver %A" obj
        setSingleJsResultFromRax buf
    | ECompoundAssign(op, EVar name, rhs) ->
        emitExpr state buf (EVar name)
        match op with
        | AndAssign ->
            let savedState = currentEmitterState
            currentEmitterState <- savedState |> Option.map stageJsEvalStackState
            emitStageCurrentExprResultInJsEvalSpill buf 0
            emitToBooleanIntoRax buf
            buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
            buf.Emit(X64.jneRel32 0)
            let jneKeepPatch = buf.Position - 4
            emitExpr state buf rhs
            emitStoreVarFromRax state buf name
            buf.Emit(X64.jmpRel32 0)
            let jmpDonePatch = buf.Position - 4
            let keepPos = buf.Position
            patchRel32 buf jneKeepPatch keepPos
            loadJsEvalSpillToReg buf Reg.RAX 0
            let donePos = buf.Position
            patchRel32 buf jmpDonePatch donePos
            currentEmitterState <- savedState
            normalizeJoinResultToTos buf
        | OrAssign ->
            let savedState = currentEmitterState
            currentEmitterState <- savedState |> Option.map stageJsEvalStackState
            emitStageCurrentExprResultInJsEvalSpill buf 0
            emitToBooleanIntoRax buf
            buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
            buf.Emit(X64.jeRel32 0)
            let jeKeepPatch = buf.Position - 4
            emitExpr state buf rhs
            emitStoreVarFromRax state buf name
            buf.Emit(X64.jmpRel32 0)
            let jmpDonePatch = buf.Position - 4
            let keepPos = buf.Position
            patchRel32 buf jeKeepPatch keepPos
            loadJsEvalSpillToReg buf Reg.RAX 0
            let donePos = buf.Position
            patchRel32 buf jmpDonePatch donePos
            currentEmitterState <- savedState
            normalizeJoinResultToTos buf
        | NullCoalesceAssign ->
            let savedState = currentEmitterState
            currentEmitterState <- savedState |> Option.map stageJsEvalStackState
            emitStageCurrentExprResultInJsEvalSpill buf 0
            buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsUndefined))
            buf.Emit(X64.jeRel32 0)
            let jeAssignPatch = buf.Position - 4
            buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsNull))
            buf.Emit(X64.jeRel32 0)
            let jeAssign2Patch = buf.Position - 4
            loadJsEvalSpillToReg buf Reg.RAX 0
            buf.Emit(X64.jmpRel32 0)
            let jmpDonePatch = buf.Position - 4
            let assignPos = buf.Position
            patchRel32 buf jeAssignPatch assignPos
            patchRel32 buf jeAssign2Patch assignPos
            emitExpr state buf rhs
            emitStoreVarFromRax state buf name
            let donePos = buf.Position
            patchRel32 buf jmpDonePatch donePos
            currentEmitterState <- savedState
            normalizeJoinResultToTos buf
        | _ ->
            emitExpr state buf (EAssign(EVar name, EBinary(lowerSimpleCompoundAssignOp op, EVar name, rhs)))
    | ECompoundAssign(op, EProperty(obj, name), rhs) ->
        let receiverDisp = rootedValueSlotDisp state RootedReceiver
        let savedState = currentEmitterState
        currentEmitterState <- savedState |> Option.map stageJsEvalStackState
        emitExpr state buf obj
        storeRootedValueSlotFromRax state buf RootedReceiver
        let site = reserveICSite state NamedGet (Some name)
        loadLocalSlot buf receiverDisp
        emitNamedGetViaIC state buf site
        emitStageCurrentExprResultInJsEvalSpill buf 0
        match op with
        | AndAssign ->
            emitToBooleanIntoRax buf
            buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
            buf.Emit(X64.jneRel32 0)
            let jneKeepPatch = buf.Position - 4
            emitExpr state buf rhs
            buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            emitLoadPropertyNameOffset buf name
            buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
            loadLocalSlot buf receiverDisp
            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
            emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_prop")
            buf.Emit(X64.jmpRel32 0)
            let jmpDonePatch = buf.Position - 4
            let keepPos = buf.Position
            patchRel32 buf jneKeepPatch keepPos
            loadJsEvalSpillToReg buf Reg.RAX 0
            let donePos = buf.Position
            patchRel32 buf jmpDonePatch donePos
        | OrAssign ->
            emitToBooleanIntoRax buf
            buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
            buf.Emit(X64.jeRel32 0)
            let jeKeepPatch = buf.Position - 4
            emitExpr state buf rhs
            buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            emitLoadPropertyNameOffset buf name
            buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
            loadLocalSlot buf receiverDisp
            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
            emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_prop")
            buf.Emit(X64.jmpRel32 0)
            let jmpDonePatch = buf.Position - 4
            let keepPos = buf.Position
            patchRel32 buf jeKeepPatch keepPos
            loadJsEvalSpillToReg buf Reg.RAX 0
            let donePos = buf.Position
            patchRel32 buf jmpDonePatch donePos
        | NullCoalesceAssign ->
            buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsUndefined))
            buf.Emit(X64.jeRel32 0)
            let jeAssignPatch = buf.Position - 4
            buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsNull))
            buf.Emit(X64.jeRel32 0)
            let jeAssign2Patch = buf.Position - 4
            loadJsEvalSpillToReg buf Reg.RAX 0
            buf.Emit(X64.jmpRel32 0)
            let jmpDonePatch = buf.Position - 4
            let assignPos = buf.Position
            patchRel32 buf jeAssignPatch assignPos
            patchRel32 buf jeAssign2Patch assignPos
            emitExpr state buf rhs
            buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            emitLoadPropertyNameOffset buf name
            buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
            loadLocalSlot buf receiverDisp
            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
            emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_prop")
            let donePos = buf.Position
            patchRel32 buf jmpDonePatch donePos
        | _ ->
            emitExpr state buf rhs
            emitApplyCompoundOpFromStagedLeft buf op
            buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            emitLoadPropertyNameOffset buf name
            buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
            loadLocalSlot buf receiverDisp
            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
            emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_prop")
        currentEmitterState <- savedState
        normalizeJoinResultToTos buf
    | ECompoundAssign(op, EIndex(obj, key), rhs) ->
        let receiverDisp = rootedValueSlotDisp state RootedReceiver
        let keyDisp = rootedValueSlotDisp state RootedValue
        let savedState = currentEmitterState
        currentEmitterState <- savedState |> Option.map stageJsEvalStackState
        emitExpr state buf obj
        storeRootedValueSlotFromRax state buf RootedReceiver
        emitExpr state buf key
        storeRootedValueSlotFromRax state buf RootedValue
        loadLocalSlot buf receiverDisp
        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
        loadLocalSlot buf keyDisp
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr actualGetByValBuiltinName)
        emitStageCurrentExprResultInJsEvalSpill buf 0
        match op with
        | AndAssign ->
            emitToBooleanIntoRax buf
            buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
            buf.Emit(X64.jneRel32 0)
            let jneKeepPatch = buf.Position - 4
            emitExpr state buf rhs
            buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            loadLocalSlot buf keyDisp
            buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
            loadLocalSlot buf receiverDisp
            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
            emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_by_val")
            buf.Emit(X64.jmpRel32 0)
            let jmpDonePatch = buf.Position - 4
            let keepPos = buf.Position
            patchRel32 buf jneKeepPatch keepPos
            loadJsEvalSpillToReg buf Reg.RAX 0
            let donePos = buf.Position
            patchRel32 buf jmpDonePatch donePos
        | OrAssign ->
            emitToBooleanIntoRax buf
            buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
            buf.Emit(X64.jeRel32 0)
            let jeKeepPatch = buf.Position - 4
            emitExpr state buf rhs
            buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            loadLocalSlot buf keyDisp
            buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
            loadLocalSlot buf receiverDisp
            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
            emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_by_val")
            buf.Emit(X64.jmpRel32 0)
            let jmpDonePatch = buf.Position - 4
            let keepPos = buf.Position
            patchRel32 buf jeKeepPatch keepPos
            loadJsEvalSpillToReg buf Reg.RAX 0
            let donePos = buf.Position
            patchRel32 buf jmpDonePatch donePos
        | NullCoalesceAssign ->
            buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsUndefined))
            buf.Emit(X64.jeRel32 0)
            let jeAssignPatch = buf.Position - 4
            buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsNull))
            buf.Emit(X64.jeRel32 0)
            let jeAssign2Patch = buf.Position - 4
            loadJsEvalSpillToReg buf Reg.RAX 0
            buf.Emit(X64.jmpRel32 0)
            let jmpDonePatch = buf.Position - 4
            let assignPos = buf.Position
            patchRel32 buf jeAssignPatch assignPos
            patchRel32 buf jeAssign2Patch assignPos
            emitExpr state buf rhs
            buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            loadLocalSlot buf keyDisp
            buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
            loadLocalSlot buf receiverDisp
            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
            emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_by_val")
            let donePos = buf.Position
            patchRel32 buf jmpDonePatch donePos
        | _ ->
            emitExpr state buf rhs
            emitApplyCompoundOpFromStagedLeft buf op
            buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            loadLocalSlot buf keyDisp
            buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
            loadLocalSlot buf receiverDisp
            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
            emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_by_val")
        currentEmitterState <- savedState
        normalizeJoinResultToTos buf
    | EObject props ->
        let objectDisp = rootedValueSlotDisp state RootedObjectTarget
        let outerObjectDisp = rootedValueSlotDisp state RootedOuterObjectTarget
        let valueDisp = rootedValueSlotDisp state RootedValue
        let tempDisp = rootedValueSlotDisp state RootedComputedKey
        buf.Emit(X64.movImm64 Reg.RAX 0UL)
        emitBuiltinCall1WithRawRax buf (getBuiltinAddr "obj_create_default")
        storeRootedValueSlotFromRax state buf RootedObjectTarget
        loadRootedValueSlotToReg state buf RootedObjectTarget Reg.R12
        buf.Emit(X64.addRegReg Reg.R12 Reg.R14)
        buf.Emit(X64.addImm32 Reg.R12 512)
        emitSyncAllocPtrToContext buf
        let rec emitObjectProps remaining =
            match remaining with
            | [] -> ()
            | (key, valueExpr) :: tail ->
                match key with
                | PropName name ->
                    loadLocalSlot buf objectDisp
                    if exprContainsAwait valueExpr then
                        storeJsEvalSpillFromRax buf 0
                        updateCurrentEmitterState (fun s -> { s with JsEvalStackDepth = max s.JsEvalStackDepth 2; HasTos = false; HasNext = false; CanonicalPhysicalEvalSlots = Set.add 0 s.CanonicalPhysicalEvalSlots })
                        emitExpr state buf valueExpr
                        storeRootedValueSlotFromCurrentExpr state buf RootedValue
                    else
                        emitPushTemporaryRootFromRax buf
                        emitExpr state buf valueExpr
                        storeRootedValueSlotFromCurrentExpr state buf RootedValue
                        emitPopTemporaryRootToRax buf
                        storeRootedValueSlotFromRax state buf RootedObjectTarget
                    loadLocalSlot buf valueDisp
                    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
                    emitLoadPropertyNameOffset buf name
                    buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
                    loadLocalSlot buf objectDisp
                    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
                    emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_prop")
                    loadLocalSlot buf objectDisp
                    emitObjectProps tail
                | PropExpr keyExpr ->
                    loadLocalSlot buf objectDisp
                    if exprContainsAwait keyExpr then
                        storeJsEvalSpillFromRax buf 0
                        updateCurrentEmitterState (fun s -> { s with JsEvalStackDepth = max s.JsEvalStackDepth 2; HasTos = false; HasNext = false; CanonicalPhysicalEvalSlots = Set.add 0 s.CanonicalPhysicalEvalSlots })
                        emitExpr state buf keyExpr
                        storeRootedValueSlotFromCurrentExpr state buf RootedComputedKey
                    else
                        emitPushTemporaryRootFromRax buf
                        emitExpr state buf keyExpr
                        storeRootedValueSlotFromCurrentExpr state buf RootedComputedKey
                        emitPopTemporaryRootToRax buf
                        storeRootedValueSlotFromRax state buf RootedObjectTarget
                    loadLocalSlot buf objectDisp
                    loadLocalSlot buf tempDisp
                    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
                    loadLocalSlot buf objectDisp
                    emitPushTemporaryRootsFromRaxRdx buf
                    emitExpr state buf valueExpr
                    storeRootedValueSlotFromCurrentExpr state buf RootedValue
                    emitPopTemporaryRootsToRaxRdx buf
                    storeRootedValueSlotFromRax state buf RootedObjectTarget
                    buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)
                    storeRootedValueSlotFromRax state buf RootedComputedKey
                    loadLocalSlot buf valueDisp
                    buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
                    loadLocalSlot buf tempDisp
                    buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
                    loadLocalSlot buf objectDisp
                    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
                    emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_by_val")
                    loadLocalSlot buf objectDisp
                    emitObjectProps tail
                | PropGetter name
                | PropSetter name ->
                    let getterExprOpt, setterExprOpt, rest =
                        match key, tail with
                        | PropGetter _, (PropSetter nextName, setterExpr) :: rest when nextName = name ->
                            Some valueExpr, Some setterExpr, rest
                        | PropSetter _, (PropGetter nextName, getterExpr) :: rest when nextName = name ->
                            Some getterExpr, Some valueExpr, rest
                        | PropGetter _, _ ->
                            Some valueExpr, None, tail
                        | PropSetter _, _ ->
                            None, Some valueExpr, tail
                        | _ ->
                            None, None, tail
                    match getterExprOpt, setterExprOpt with
                    | Some getterExpr, None ->
                        loadLocalSlot buf objectDisp
                        if exprContainsAwait getterExpr then
                            emitExpr state buf getterExpr
                            storeRootedValueSlotFromCurrentExpr state buf RootedValue
                        else
                            emitPushTemporaryRootFromRax buf
                            emitExpr state buf getterExpr
                            storeRootedValueSlotFromCurrentExpr state buf RootedValue
                            emitPopTemporaryRootToRax buf
                            storeRootedValueSlotFromRax state buf RootedObjectTarget
                        loadLocalSlot buf valueDisp
                        buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
                        emitLoadPropertyNameOffset buf name
                        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
                        loadLocalSlot buf objectDisp
                        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
                        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_prop")
                        buf.Emit(X64.movImm64 Reg.RDX (uint64 (Js.Value.Tagged.mkSmi 14)))
                        emitLoadPropertyNameOffset buf name
                        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
                        loadLocalSlot buf objectDisp
                        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
                        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_prop_flags")
                        loadLocalSlot buf objectDisp
                        emitObjectProps rest
                    | _ ->
                        // Setter pairs still use defineProperty until native setter
                        // metadata lowering is complete.
                        buf.Emit(X64.movImm64 Reg.RAX 0UL)
                        emitBuiltinCall1WithRawRax buf (getBuiltinAddr "obj_create_default")
                        storeRootedValueSlotFromRax state buf RootedComputedKey
                        buf.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsTrue))
                        emitLoadPropertyNameOffset buf "enumerable"
                        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
                        loadLocalSlot buf tempDisp
                        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
                        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_prop")
                        buf.Emit(X64.movImm64 Reg.RDX (uint64 Js.Value.Tagged.jsTrue))
                        emitLoadPropertyNameOffset buf "configurable"
                        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
                        loadLocalSlot buf tempDisp
                        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
                        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_prop")
                        match getterExprOpt with
                        | Some getterExpr ->
                            emitExpr state buf getterExpr
                            storeRootedValueSlotFromCurrentExpr state buf RootedValue
                            loadLocalSlot buf valueDisp
                            buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
                            emitLoadPropertyNameOffset buf "get"
                            buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
                            loadLocalSlot buf tempDisp
                            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
                            emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_prop")
                        | None -> ()
                        match setterExprOpt with
                        | Some setterExpr ->
                            emitExpr state buf setterExpr
                            storeRootedValueSlotFromCurrentExpr state buf RootedValue
                            loadLocalSlot buf valueDisp
                            buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
                            emitLoadPropertyNameOffset buf "set"
                            buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
                            loadLocalSlot buf tempDisp
                            buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
                            emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_prop")
                        | None -> ()
                        loadLocalSlot buf tempDisp
                        buf.Emit(X64.movRegReg Reg.RCX Reg.RAX)
                        emitLoadStringLiteral buf name
                        buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
                        loadLocalSlot buf objectDisp
                        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
                        buf.Emit(X64.movImm64 Reg.RDI (uint64 Js.Value.Tagged.jsUndefined))
                        emitBuiltinCall4RdiRsiRdxRcx buf (getBuiltinAddr "js_object_define_property")
                        loadLocalSlot buf objectDisp
                        emitObjectProps rest
                | PropSpread ->
                    emitExpr state buf valueExpr
                    emitObjectSpreadFromRax state buf objectDisp
                    emitObjectProps tail
        emitObjectProps props
        setSingleJsResultFromRax buf
    | EArray items ->
        let hasSpread =
            items |> List.exists (function | ESpread _ -> true | _ -> false)
        if hasSpread then
            emitCreateEmptyArray buf
            storeArrayTargetWithRawRax buf
            match items with
            | [ ESpread inner ] ->
                emitExpr state buf inner
                emitBuildSingleSpreadCollectionFromCurrentExpr buf ArrayLiteralTarget
            | _ ->
                for item in items do
                    match item with
                    | ESpread inner ->
                        emitExpr state buf inner
                        emitAppendSpreadFromRax buf ArrayLiteralTarget
                    | _ ->
                        loadCollectionTargetToReg buf ArrayLiteralTarget Reg.RAX
                        if exprContainsAwait item then
                            emitExpr state buf item
                            loadCurrentExprResultToRax buf
                            storeJsEvalSpillFromRax buf 0
                        else
                            buf.Emit(X64.push Reg.RAX)
                            emitExpr state buf item
                            loadCurrentExprResultToRax buf
                            storeJsEvalSpillFromRax buf 0
                            buf.Emit(X64.pop Reg.RAX)
                            storeCollectionTargetWithRawRax buf ArrayLiteralTarget
                        loadJsEvalSpillToReg buf Reg.RAX 0
                        setSingleJsResultFromRax buf
                        emitAppendCurrentExprValueByIndex buf ArrayLiteralTarget
        else
            emitCreateSizedArray buf items.Length
            storeArrayTargetWithRawRax buf
            emitBuildNonSpreadCollectionFromExprList state buf ArrayLiteralTarget items
        loadArrayTargetToRax buf
        setSingleJsResultFromRax buf
    | EComma exprs ->
        match exprs with
        | [] ->
            buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        | _ ->
            for item in exprs do
                emitExpr state buf item
        setSingleJsResultFromRax buf
    | ESpread expr ->
        emitExpr state buf expr
        setSingleJsResultFromRax buf
    | EUnary(Not, expr) ->
        emitExpr state buf expr
        loadCurrentExprResultToRax buf
        emitNonGcBuiltinCall1WithRawRax buf (getBuiltinAddr "js_not")
        setSingleJsResultFromRax buf
    | EUnary(PreInc, target) ->
        emitPrePostIncDec state buf target true true
    | EUnary(PreDec, target) ->
        emitPrePostIncDec state buf target true false
    | EUnary(PostInc, target) ->
        emitPrePostIncDec state buf target false true
    | EUnary(PostDec, target) ->
        emitPrePostIncDec state buf target false false
    | EUnary(Pos, expr) ->
        emitExpr state buf expr
        emitToNumberIntoRax buf
        setSingleJsResultFromRax buf
    | EUnary(Neg, expr) ->
        match expr with
        | ENumber n when n = 0.0 ->
            emitLoadNumberLiteral buf -0.0
            setSingleJsResultFromRax buf
        | _ ->
            emitBinaryBuiltinViaSpill state buf (ENumber 0.0) expr "js_sub_slow"
    | EUnary(BitNot, expr) ->
        emitExpr state buf expr
        emitBuiltinCall1WithRawRax buf (getBuiltinAddr "js_bitnot")
        setSingleJsResultFromRax buf
    | EUnary(Void, expr) ->
        emitExpr state buf expr
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        setSingleJsResultFromRax buf
    | EUnary(TypeOf, EVar name) ->
        emitLoadBindingForTypeOf state buf name
        emitBuiltinCall1WithRawRax buf (getBuiltinAddr "typeofOp")
        setSingleJsResultFromRax buf
    | EUnary(TypeOf, expr) ->
        emitExpr state buf expr
        emitBuiltinCall1WithRawRax buf (getBuiltinAddr "typeofOp")
        setSingleJsResultFromRax buf
    | EUnary(Delete, EProperty(objExpr, name)) ->
        let deleteArg0Disp = rootedValueSlotDisp state RootedReceiver
        emitExpr state buf objExpr
        storeRootedValueSlotFromRax state buf RootedReceiver
        buf.Emit(X64.movImm64 Reg.RDX 7UL)
        emitLoadPropertyNameOffset buf name
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        loadLocalSlot buf deleteArg0Disp
        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_prop")
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsTrue))
        setSingleJsResultFromRax buf
    | EUnary(Delete, EIndex(objExpr, keyExpr)) ->
        let deleteArg0Disp = rootedValueSlotDisp state RootedReceiver
        let deleteArg1Disp = rootedValueSlotDisp state RootedValue
        emitExpr state buf objExpr
        storeRootedValueSlotFromRax state buf RootedReceiver
        emitExpr state buf keyExpr
        storeRootedValueSlotFromRax state buf RootedValue
        buf.Emit(X64.movImm64 Reg.RDX 7UL)
        loadLocalSlot buf deleteArg1Disp
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        loadLocalSlot buf deleteArg0Disp
        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_by_val")
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsTrue))
        setSingleJsResultFromRax buf
    | EUnary(Delete, EVar name) ->
        buf.Emit(X64.movImm64 Reg.RDX 7UL)
        emitLoadPropertyNameOffset buf name
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        emitLoadGlobalThis buf
        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_prop")
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsTrue))
        setSingleJsResultFromRax buf
    | _ ->
        notYet (sprintf "BaselineJIT3.emitExpr %A" expr)

and private emitBuildArgsArray (state: CompilerState) (buf: CodeBuffer) (args: Expr list) =
    let hasSpread =
        args |> List.exists (function | ESpread _ -> true | _ -> false)
    if hasSpread then
        match args with
        | [ ESpread inner ] ->
            emitExpr state buf inner
            emitBuildSingleSpreadCollectionFromCurrentExpr buf ArgsArrayTarget
        | _ ->
            emitCreateEmptyArray buf
            storeArgsArrayTargetWithRawRax buf
            for arg in args do
                match arg with
                | ESpread inner ->
                    loadArgsArrayTargetToReg buf Reg.RAX
                    if exprContainsAwait inner then
                        emitExpr state buf inner
                        storeRootedValueSlotFromRax state buf RootedValue
                    else
                        emitPushTemporaryRootFromRax buf
                        emitExpr state buf inner
                        storeRootedValueSlotFromRax state buf RootedValue
                        emitPopTemporaryRootToRax buf
                        storeArgsArrayTargetWithRawRax buf
                    loadRootedValueSlotToRax state buf RootedValue
                    setSingleJsResultFromRax buf
                    emitAppendSpreadFromRax buf ArgsArrayTarget
                | _ ->
                    loadArgsArrayTargetToReg buf Reg.RAX
                    if exprContainsAwait arg then
                        emitExpr state buf arg
                        storeRootedValueSlotFromRax state buf RootedValue
                    else
                        emitPushTemporaryRootFromRax buf
                        emitExpr state buf arg
                        storeRootedValueSlotFromRax state buf RootedValue
                        emitPopTemporaryRootToRax buf
                        storeArgsArrayTargetWithRawRax buf
                    loadRootedValueSlotToRax state buf RootedValue
                    setSingleJsResultFromRax buf
                    emitAppendCurrentExprValueByIndex buf ArgsArrayTarget
    else
        emitCreateSizedArray buf args.Length
        storeArgsArrayTargetWithRawRax buf
        for i, arg in List.indexed args do
            loadArgsArrayTargetToReg buf Reg.RAX
            if exprContainsAwait arg then
                emitExpr state buf arg
                storeRootedValueSlotFromRax state buf RootedValue
            else
                emitPushTemporaryRootFromRax buf
                emitExpr state buf arg
                storeRootedValueSlotFromRax state buf RootedValue
                emitPopTemporaryRootToRax buf
                storeArgsArrayTargetWithRawRax buf
            loadRootedValueSlotToRax state buf RootedValue
            if traceArgsBuild then
                loadRootedValueSlotToRax state buf RootedValue
            buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            loadArgsArrayTargetToReg buf Reg.RDI
            buf.Emit(X64.movImm64 Reg.RSI (uint64 (Js.Value.Tagged.mkSmi i)))
            emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_by_val")
            if traceArgsBuild then
                loadArgsArrayTargetToReg buf Reg.RAX
                emitBuiltinCall1WithRawRax buf (getBuiltinAddr "arr_len_smi")
                ()
    loadArgsArrayTargetToRax buf

and private emitBuildNonSpreadCollectionFromExprList
    (state: CompilerState)
    (buf: CodeBuffer)
    (target: CollectionTarget)
    (items: Expr list)
    =
        for i, item in List.indexed items do
            loadCollectionTargetToReg buf target Reg.RAX
            if exprContainsAwait item then
                storeJsEvalSpillFromRax buf 0
                updateCurrentEmitterState (fun s -> { s with JsEvalStackDepth = max s.JsEvalStackDepth 2; HasTos = false; HasNext = false; CanonicalPhysicalEvalSlots = Set.add 0 s.CanonicalPhysicalEvalSlots })
                emitExpr state buf item
                loadCurrentExprResultToRax buf
                storeJsEvalSpillFromRax buf 1
            else
                buf.Emit(X64.push Reg.RAX)
                emitExpr state buf item
                loadCurrentExprResultToRax buf
                storeJsEvalSpillFromRax buf 0
                buf.Emit(X64.pop Reg.RAX)
                storeCollectionTargetWithRawRax buf target
            loadJsEvalSpillToReg buf Reg.RAX (if exprContainsAwait item then 1 else 0)
            buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            loadCollectionTargetToReg buf target Reg.RDI
            buf.Emit(X64.movImm64 Reg.RSI (uint64 (Js.Value.Tagged.mkSmi i)))
            emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_by_val")

and private emitBinaryBuiltinViaSpill
    (state: CompilerState)
    (buf: CodeBuffer)
    (left: Expr)
    (right: Expr)
    (builtinName: string)
    =
    let savedState = currentEmitterState
    currentEmitterState <- savedState |> Option.map stageJsEvalStackState
    emitExpr state buf left
    loadCurrentExprResultToRax buf
    if exprContainsAwait right then
        storeRootedValueSlotFromRax state buf RootedBinaryLeft
        emitExpr state buf right
        loadCurrentExprResultToRax buf
        storeRootedValueSlotFromRax state buf RootedValue
        loadRootedValueSlotToReg state buf RootedBinaryLeft Reg.RAX
    else
        emitPushTemporaryRootFromRax buf
        emitExpr state buf right
        loadCurrentExprResultToRax buf
        storeRootedValueSlotFromRax state buf RootedValue
        emitPopTemporaryRootToRax buf
    buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    loadRootedValueSlotToReg state buf RootedValue Reg.RSI
    let builtinAddr =
        if builtinName = "obj_get_by_val" then getBuiltinAddr actualGetByValBuiltinName
        else getBuiltinAddr builtinName
    emitBuiltinCall2RdiRsi buf builtinAddr
    if builtinName = "obj_get_by_val" then
        buf.Emit(X64.cmpImm32 Reg.RAX 7)
        buf.Emit(X64.jneRel32 0)
        let jneNoAccessorPatch = buf.Position - 4
        emitBuiltinCall1WithRawRax buf (getBuiltinAddr "invoke_accessor_getter")
        buf.Emit(X64.cmpImm32 Reg.RAX 7)
        buf.Emit(X64.jneRel32 0)
        let jneAccessorHandledPatch = buf.Position - 4
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        let noAccessorPos = buf.Position
        patchRel32 buf jneNoAccessorPatch noAccessorPos
        patchRel32 buf jneAccessorHandledPatch noAccessorPos
    currentEmitterState <- savedState
    setSingleJsResultFromRax buf

and private emitToPrimitiveStringForRootedSlot
    (state: CompilerState)
    (buf: CodeBuffer)
    (slot: RootedValueSlot)
    =
    loadRootedValueSlotToRax state buf slot
    emitBuiltinCall1WithRawRax buf (getBuiltinAddr "to_primitive_string")
    buf.Emit(X64.cmpImm32 Reg.RAX 0)
    buf.Emit(X64.jeRel32 0)
    let jeDonePatch = buf.Position - 4
    storeRootedValueSlotFromRax state buf RootedAssignKey
    emitCreateEmptyArray buf
    storeArgsArrayTargetWithRawRax buf
    loadRootedValueSlotToReg state buf RootedAssignKey Reg.RDI
    loadRootedValueSlotToReg state buf slot Reg.RSI
    loadArgsArrayTargetToReg buf Reg.RDX
    emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "fn_apply")
    storeRootedValueSlotFromRax state buf slot
    let donePos = buf.Position
    patchRel32 buf jeDonePatch donePos

and private emitJsAddViaSpill
    (state: CompilerState)
    (buf: CodeBuffer)
    (left: Expr)
    (right: Expr)
    =
    let savedState = currentEmitterState
    currentEmitterState <- savedState |> Option.map stageJsEvalStackState
    emitExpr state buf left
    loadCurrentExprResultToRax buf
    if exprContainsAwait right then
        storeRootedValueSlotFromRax state buf RootedBinaryLeft
        emitExpr state buf right
        loadCurrentExprResultToRax buf
        storeRootedValueSlotFromRax state buf RootedValue
        loadRootedValueSlotToReg state buf RootedBinaryLeft Reg.RAX
    else
        emitPushTemporaryRootFromRax buf
        emitExpr state buf right
        loadCurrentExprResultToRax buf
        storeRootedValueSlotFromRax state buf RootedValue
        emitPopTemporaryRootToRax buf
    storeRootedValueSlotFromRax state buf RootedReceiver
    emitToPrimitiveStringForRootedSlot state buf RootedReceiver
    emitToPrimitiveStringForRootedSlot state buf RootedValue
    loadRootedValueSlotToReg state buf RootedReceiver Reg.RDI
    loadRootedValueSlotToReg state buf RootedValue Reg.RSI
    emitBuiltinCall2RdiRsi buf (getBuiltinAddr "js_add_slow")
    currentEmitterState <- savedState
    setSingleJsResultFromRax buf

and private emitBuiltinCall3FromExprsViaJsStack
    (state: CompilerState)
    (buf: CodeBuffer)
    (arg0: Expr)
    (arg1: Expr)
    (arg2: Expr)
    (addr: int64)
    =
    let savedState = currentEmitterState
    currentEmitterState <- savedState |> Option.map stageJsEvalStackState
    emitExpr state buf arg0
    pushJsFromRax buf
    emitExpr state buf arg1
    pushJsFromRax buf
    emitExpr state buf arg2
    pushJsFromRax buf
    peekJsTopToReg buf Reg.RDX
    peekJsBelowTopToReg buf Reg.RSI
    emitLoadStagedJsEvalStackItemToReg buf 3 Reg.RDI 0
    emitBuiltinCall3RdiRsiRdx buf addr
    currentEmitterState <- savedState
    setSingleJsResultFromRax buf

and private emitBuiltinCallFromExprListViaJsStack
    (state: CompilerState)
    (buf: CodeBuffer)
    (args: Expr list)
    (addr: int64)
    =
    let savedState = currentEmitterState
    currentEmitterState <- savedState |> Option.map stageJsEvalStackState
    for arg in args do
        emitExpr state buf arg
        pushJsFromRax buf
    emitBuiltinCallNFromJsEvalStack buf addr args.Length
    currentEmitterState <- savedState
    setSingleJsResultFromRax buf

and private emitPrePostIncDec
    (state: CompilerState)
    (buf: CodeBuffer)
    (target: Expr)
    (isPre: bool)
    (isInc: bool)
    =
    match target with
    | EVar name ->
        let oldDisp = rootedValueSlotDisp state RootedValue
        emitExpr state buf (EVar name)
        storeRootedValueSlotFromCurrentExpr state buf RootedValue
        loadLocalSlot buf oldDisp
        emitIncDecCurrentToNewValue state buf isInc
        emitStoreVarFromRax state buf name
        if isPre then
            setSingleJsResultFromRax buf
        else
            loadLocalSlot buf oldDisp
            setSingleJsResultFromRax buf
    | EProperty(objExpr, name) ->
        let op = if isInc then Add else Sub
        let assignExpr = EAssign(EProperty(objExpr, name), EBinary(op, EProperty(objExpr, name), ENumber 1.0))
        if isPre then
            emitExpr state buf assignExpr
        else
            let savedState = currentEmitterState
            currentEmitterState <- savedState |> Option.map stageJsEvalStackState
            emitExpr state buf (EProperty(objExpr, name))
            emitStageCurrentExprResultInJsEvalSpill buf 0
            emitExpr state buf assignExpr
            loadJsEvalSpillToReg buf Reg.RAX 0
            currentEmitterState <- savedState
            setSingleJsResultFromRax buf
    | EIndex(objExpr, keyExpr) ->
        let receiverDisp = rootedValueSlotDisp state RootedReceiver
        let keyDisp = rootedValueSlotDisp state RootedValue
        let valueDisp = rootedValueSlotDisp state RootedComputedKey
        let savedState = currentEmitterState
        currentEmitterState <- savedState |> Option.map stageJsEvalStackState
        emitExpr state buf objExpr
        storeRootedValueSlotFromCurrentExpr state buf RootedReceiver
        emitExpr state buf keyExpr
        storeRootedValueSlotFromCurrentExpr state buf RootedValue
        loadLocalSlot buf receiverDisp
        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
        loadLocalSlot buf keyDisp
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr actualGetByValBuiltinName)
        emitStageCurrentExprResultInJsEvalSpill buf 0
        loadJsEvalSpillToReg buf Reg.RAX 0
        emitIncDecCurrentToNewValue state buf isInc
        storeLocalSlotFromRax buf valueDisp
        loadLocalSlotToReg buf valueDisp Reg.RDX
        loadLocalSlot buf keyDisp
        buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
        loadLocalSlot buf receiverDisp
        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "obj_set_by_val")
        if isPre then
            peekJsTopToReg buf Reg.RAX
            setSingleJsResultFromRax buf
        else
            loadJsEvalSpillToReg buf Reg.RAX 0
            clearOperandHomeState ()
    | _ ->
        notYet (sprintf "BaselineJIT3.emitPrePostIncDec %A" target)

and private stmtListContainsReturn = function
    | [] -> false
    | SReturn _ :: _ -> true
    | SBlock body :: rest
    | SSeq body :: rest -> stmtListContainsReturn body || stmtListContainsReturn rest
    | STry(tryBody, _, catchBody, finallyBody) :: rest ->
        stmtListContainsReturn tryBody
        || stmtListContainsReturn catchBody
        || (finallyBody |> Option.exists stmtListContainsReturn)
        || stmtListContainsReturn rest
    | _ :: rest -> stmtListContainsReturn rest

and private emitExitUnwindRegions (state: CompilerState) (buf: CodeBuffer) (targetDepth: int) =
    let exitCount = max 0 ((activeUnwindDepth state) - targetDepth)
    let cleanupState =
        { state with
            ActiveExceptionHandlers = 0
            ActiveFinallyCleanups = []
            ActiveUnwindRegions = [] }
    state.ActiveUnwindRegions
    |> List.truncate exitCount
    |> List.iter (fun region ->
        if region.HasExceptionHandler then
            emitPopOneExceptionHandler buf
        match region.FinallyCleanup with
        | Some cleanup ->
            for item in cleanup do
                emitStmt cleanupState buf item
        | None -> ())

and private emitJumpToTargetWithUnwind (state: CompilerState) (buf: CodeBuffer) (target: JumpTarget) =
    emitExitUnwindRegions state buf target.UnwindDepth
    buf.Emit(X64.jmpRel32 0)
    target.Patches.Add(buf.Position - 4)

and private emitActiveFinallyCleanups (state: CompilerState) (buf: CodeBuffer) =
    let cleanupState =
        { state with
            ActiveExceptionHandlers = 0
            ActiveFinallyCleanups = []
            ActiveUnwindRegions = [] }
    for cleanup in state.ActiveFinallyCleanups do
        for item in cleanup do
            emitStmt cleanupState buf item

and private emitReturnWithActiveFinallyCleanups (state: CompilerState) (buf: CodeBuffer) =
    if List.isEmpty state.ActiveUnwindRegions then
        emitReturnFromFunction buf
    else
        storeControlStateFromRax buf PendingThrow
        emitExitUnwindRegions state buf 0
        loadControlStateToReg buf PendingThrow Reg.RAX
        emitReturnFromFunction buf

and private emitStmt (state: CompilerState) (buf: CodeBuffer) stmt =
    clearOperandHomeState ()
    match stmt with
    | SEmpty ->
        ()
    | SExpr expr ->
        if traceItFlow then
            match expr with
            | ECall(EProperty(EVar "it", "next"), _) ->
                eprintfn "[blv3-stmt] expr it.next()"
            | _ -> ()
        emitExpr state buf expr
        clearOperandHomeState ()
    | SBlock body
    | SSeq body ->
        for item in body do
            emitStmt state buf item
    | SVar(name, None) ->
        // `var x;` is a declaration, not an assignment. Slots/globals are
        // initialized during environment setup, so executing this statement
        // must not clobber an earlier write in the same function.
        if name.StartsWith("blv3_tmp_", StringComparison.Ordinal) then
            eprintfn "[blv3-svar-none] %s local=%b scriptGlobal=%b no-op"
                name
                (tryResolveLocal state name |> Option.isSome)
                (isScriptGlobalName state name)
        normalizeJoinNoResult ()
    | SVar(name, Some initExpr) ->
        if name.StartsWith("blv3_tmp_", StringComparison.Ordinal) then
            eprintfn "[blv3-svar-init] %s local=%b scriptGlobal=%b boxed=%b"
                name
                (tryResolveLocal state name |> Option.isSome)
                (isScriptGlobalName state name)
                (Set.contains name state.NeedsBoxing)
        emitExpr state buf initExpr
        if traceItFlow && name = "it" then
            loadCurrentExprResultToRax buf
            eprintfn "[blv3-var-it-init]"
            setSingleJsResultFromRax buf
        match tryResolveLocal state name with
        | Some disp ->
            if Set.contains name state.NeedsBoxing then
                emitStoreLocalBoxValue buf disp
            else
                storeLocalSlotFromCurrentExpr buf disp
            if isScriptGlobalName state name then
                if Set.contains name state.NeedsBoxing then
                    emitLoadLocalBoxValue buf disp
                else
                    loadLocalSlot buf disp
                emitStoreGlobalNamedFromRax state buf name
        | None ->
            emitStoreGlobalNamedFromCurrentExpr state buf name
        normalizeJoinNoResult ()
    | SLet(name, None) ->
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        match tryResolveLocal state name with
        | Some disp when Set.contains name state.NeedsBoxing ->
            emitStoreLocalBoxValueFromRax buf disp
        | Some disp ->
            storeLocalSlotFromRax buf disp
        | None ->
            emitStoreGlobalNamedFromRax state buf name
        normalizeJoinNoResult ()
    | SLet(name, Some initExpr) ->
        emitExpr state buf initExpr
        match tryResolveLocal state name with
        | Some disp ->
            if Set.contains name state.NeedsBoxing then
                emitStoreLocalBoxValue buf disp
            else
                storeLocalSlotFromCurrentExpr buf disp
            if isScriptGlobalName state name then
                if Set.contains name state.NeedsBoxing then
                    emitLoadLocalBoxValue buf disp
                else
                    loadLocalSlot buf disp
                emitStoreGlobalNamedFromRax state buf name
        | None ->
            emitStoreGlobalNamedFromCurrentExpr state buf name
        normalizeJoinNoResult ()
    | SConst(name, initExpr) ->
        emitExpr state buf initExpr
        match tryResolveLocal state name with
        | Some disp ->
            if Set.contains name state.NeedsBoxing then
                emitStoreLocalBoxValue buf disp
            else
                storeLocalSlotFromCurrentExpr buf disp
            if isScriptGlobalName state name then
                if Set.contains name state.NeedsBoxing then
                    emitLoadLocalBoxValue buf disp
                else
                    loadLocalSlot buf disp
                emitStoreGlobalNamedFromRax state buf name
        | None ->
            emitStoreGlobalNamedFromCurrentExpr state buf name
        normalizeJoinNoResult ()
    | SFunction(name, parameters, body) ->
        let skipPatch =
            if isScriptGlobalName state name then
                None
            else
                match tryResolveLocal state name with
                | Some disp ->
                    if Set.contains name state.NeedsBoxing then
                        emitLoadLocalBoxValue buf disp
                    else
                        loadLocalSlot buf disp
                    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsUndefined))
                    buf.Emit(X64.jneRel32 0)
                    Some (buf.Position - 4)
                | None ->
                    emitLoadGlobalNamed buf name
                    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsUndefined))
                    buf.Emit(X64.jneRel32 0)
                    Some (buf.Position - 4)
        emitCreateFunctionObject state buf IncomingThisArg (Some name) parameters false false (not (baselineV3ActivationStubsEnabled())) false body
        match tryResolveLocal state name with
        | Some disp ->
            if Set.contains name state.NeedsBoxing then
                emitStoreLocalBoxValueFromRax buf disp
            else
                storeLocalSlotFromRax buf disp
            if isScriptGlobalName state name then emitStoreGlobalNamedFromRax state buf name
        | None -> emitStoreGlobalNamedFromRax state buf name
        match skipPatch with
        | Some patch -> patchRel32 buf patch buf.Position
        | None -> ()
        normalizeJoinNoResult ()
    | SAsyncFunction(name, parameters, body) ->
        let skipPatch =
            if isScriptGlobalName state name then
                None
            else
                match tryResolveLocal state name with
                | Some disp ->
                    if Set.contains name state.NeedsBoxing then
                        emitLoadLocalBoxValue buf disp
                    else
                        loadLocalSlot buf disp
                    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsUndefined))
                    buf.Emit(X64.jneRel32 0)
                    Some (buf.Position - 4)
                | None ->
                    emitLoadGlobalNamed buf name
                    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsUndefined))
                    buf.Emit(X64.jneRel32 0)
                    Some (buf.Position - 4)
        emitCreateFunctionObject state buf IncomingThisArg (Some name) parameters true false (not (baselineV3ActivationStubsEnabled())) false body
        match tryResolveLocal state name with
        | Some disp ->
            if Set.contains name state.NeedsBoxing then
                emitStoreLocalBoxValueFromRax buf disp
            else
                storeLocalSlotFromRax buf disp
            if isScriptGlobalName state name then emitStoreGlobalNamedFromRax state buf name
        | None -> emitStoreGlobalNamedFromRax state buf name
        match skipPatch with
        | Some patch -> patchRel32 buf patch buf.Position
        | None -> ()
        normalizeJoinNoResult ()
    | SGeneratorFunction(name, parameters, body) ->
        let skipPatch =
            if isScriptGlobalName state name then
                None
            else
                match tryResolveLocal state name with
                | Some disp ->
                    if Set.contains name state.NeedsBoxing then
                        emitLoadLocalBoxValue buf disp
                    else
                        loadLocalSlot buf disp
                    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsUndefined))
                    buf.Emit(X64.jneRel32 0)
                    Some (buf.Position - 4)
                | None ->
                    emitLoadGlobalNamed buf name
                    buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsUndefined))
                    buf.Emit(X64.jneRel32 0)
                    Some (buf.Position - 4)
        emitCreateFunctionObject state buf IncomingThisArg (Some name) parameters false true (not (baselineV3ActivationStubsEnabled())) false body
        match tryResolveLocal state name with
        | Some disp ->
            if Set.contains name state.NeedsBoxing then
                emitStoreLocalBoxValueFromRax buf disp
            else
                storeLocalSlotFromRax buf disp
            if isScriptGlobalName state name then emitStoreGlobalNamedFromRax state buf name
        | None -> emitStoreGlobalNamedFromRax state buf name
        match skipPatch with
        | Some patch -> patchRel32 buf patch buf.Position
        | None -> ()
        normalizeJoinNoResult ()
    | SPrivateSymbolDecl _ ->
        ()
    | SIf(EBinary(Or, left, right), thenStmt, None) ->
        emitExpr state buf left
        emitToBooleanIntoRax buf
        buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
        clearOperandHomeState ()
        buf.Emit(X64.jeRel32 0)
        let jeThenFromLeftPatch = buf.Position - 4
        emitExpr state buf right
        emitToBooleanIntoRax buf
        buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
        clearOperandHomeState ()
        buf.Emit(X64.jneRel32 0)
        let jneDonePatch = buf.Position - 4
        let thenPos = buf.Position
        patchRel32 buf jeThenFromLeftPatch thenPos
        emitStmt state buf thenStmt
        let donePos = buf.Position
        patchRel32 buf jneDonePatch donePos
        normalizeJoinNoResult ()
    | SIf(cond, thenStmt, elseStmt) ->
        emitExpr state buf cond
        emitToBooleanIntoRax buf
        buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
        clearOperandHomeState ()
        match elseStmt with
        | Some elseBranch ->
            buf.Emit(X64.jneRel32 0)
            let jneElsePatch = buf.Position - 4
            emitStmt state buf thenStmt
            buf.Emit(X64.jmpRel32 0)
            let jmpDonePatch = buf.Position - 4
            let elsePos = buf.Position
            patchRel32 buf jneElsePatch elsePos
            emitStmt state buf elseBranch
            let donePos = buf.Position
            patchRel32 buf jmpDonePatch donePos
        | None ->
            buf.Emit(X64.jneRel32 0)
            let jneDonePatch = buf.Position - 4
            emitStmt state buf thenStmt
            let donePos = buf.Position
            patchRel32 buf jneDonePatch donePos
        normalizeJoinNoResult ()
    | SWhile(cond, body) ->
        let loopCtrl : LoopControl = { BreakTarget = makeJumpTarget state; ContinueTarget = makeJumpTarget state }
        let state' = bindPendingLabel state loopCtrl.BreakTarget (Some loopCtrl.ContinueTarget)
        let bodyState = { state' with LoopStack = loopCtrl :: state'.LoopStack; BreakStack = loopCtrl.BreakTarget :: state'.BreakStack }
        let loopPos = buf.Position
        emitExpr state' buf cond
        emitToBooleanIntoRax buf
        buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
        buf.Emit(X64.jneRel32 0)
        let jneDonePatch = buf.Position - 4
        emitStmt bodyState buf body
        for patch in loopCtrl.ContinueTarget.Patches do
            patchRel32 buf patch loopPos
        buf.Emit(X64.jmpRel32 0)
        let jmpLoopPatch = buf.Position - 4
        patchRel32 buf jmpLoopPatch loopPos
        if traceLoopPatches then
            eprintfn "[blv3-loop] while loopPos=%d jmpPatch=%d delta=%d"
                loopPos jmpLoopPatch (loopPos - (jmpLoopPatch + 4))
        let donePos = buf.Position
        patchRel32 buf jneDonePatch donePos
        for patch in loopCtrl.BreakTarget.Patches do
            patchRel32 buf patch donePos
        normalizeJoinNoResult ()
    | SDoWhile(body, cond) ->
        let loopCtrl : LoopControl = { BreakTarget = makeJumpTarget state; ContinueTarget = makeJumpTarget state }
        let state' = bindPendingLabel state loopCtrl.BreakTarget (Some loopCtrl.ContinueTarget)
        let bodyState = { state' with LoopStack = loopCtrl :: state'.LoopStack; BreakStack = loopCtrl.BreakTarget :: state'.BreakStack }
        let loopPos = buf.Position
        emitStmt bodyState buf body
        let continuePos = buf.Position
        for patch in loopCtrl.ContinueTarget.Patches do
            patchRel32 buf patch continuePos
        emitExpr state' buf cond
        emitToBooleanIntoRax buf
        buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
        buf.Emit(X64.jeRel32 0)
        let jeLoopPatch = buf.Position - 4
        if traceLoopPatches then
            eprintfn "[blv3-loop] do-while loopPos=%d jePatch=%d delta=%d"
                loopPos jeLoopPatch (loopPos - (jeLoopPatch + 4))
        let donePos = buf.Position
        patchRel32 buf jeLoopPatch loopPos
        for patch in loopCtrl.BreakTarget.Patches do
            patchRel32 buf patch donePos
        normalizeJoinNoResult ()
    | SFor(init, cond, incr, body) ->
        let loopCtrl : LoopControl = { BreakTarget = makeJumpTarget state; ContinueTarget = makeJumpTarget state }
        let state' =
            match state.PendingLabel with
            | Some _ -> bindPendingLabel state loopCtrl.BreakTarget (Some loopCtrl.ContinueTarget)
            | None -> { state with PendingLabel = None }
        match init with
        | Some stmt -> emitStmt state' buf stmt
        | None -> ()
        let bodyState = { state' with LoopStack = loopCtrl :: state'.LoopStack; BreakStack = loopCtrl.BreakTarget :: state'.BreakStack }
        let loopPos = buf.Position
        match cond with
        | Some condExpr ->
            emitExpr state' buf condExpr
            emitToBooleanIntoRax buf
            buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
            buf.Emit(X64.jneRel32 0)
            let jneDonePatch = buf.Position - 4
            emitStmt bodyState buf body
            let continuePos = buf.Position
            for patch in loopCtrl.ContinueTarget.Patches do
                patchRel32 buf patch continuePos
            match incr with
            | Some incrExpr -> emitExpr state' buf incrExpr
            | None -> ()
            buf.Emit(X64.jmpRel32 0)
            let jmpLoopPatch = buf.Position - 4
            patchRel32 buf jmpLoopPatch loopPos
            if traceLoopPatches then
                eprintfn "[blv3-loop] for loopPos=%d jmpPatch=%d delta=%d"
                    loopPos jmpLoopPatch (loopPos - (jmpLoopPatch + 4))
            let donePos = buf.Position
            patchRel32 buf jneDonePatch donePos
            for patch in loopCtrl.BreakTarget.Patches do
                patchRel32 buf patch donePos
            normalizeJoinNoResult ()
        | None ->
            emitStmt bodyState buf body
            let continuePos = buf.Position
            for patch in loopCtrl.ContinueTarget.Patches do
                patchRel32 buf patch continuePos
            match incr with
            | Some incrExpr -> emitExpr state' buf incrExpr
            | None -> ()
            buf.Emit(X64.jmpRel32 0)
            let jmpLoopPatch = buf.Position - 4
            patchRel32 buf jmpLoopPatch loopPos
            let donePos = buf.Position
            for patch in loopCtrl.BreakTarget.Patches do
                patchRel32 buf patch donePos
            normalizeJoinNoResult ()
    | SForIn(varDecl, obj, body) ->
        let loopCtrl : LoopControl = { BreakTarget = makeJumpTarget state; ContinueTarget = makeJumpTarget state }
        let state' =
            match state.PendingLabel with
            | Some _ -> bindPendingLabel state loopCtrl.BreakTarget (Some loopCtrl.ContinueTarget)
            | None -> { state with PendingLabel = None }
        emitExpr state' buf (ECall(EVar "forInKeysIter", [ obj ]))
        storeLoopStateFromRax buf LoopIter
        emitBuiltinCall1WithRawRax buf (getBuiltinAddr "arr_len_smi")
        storeLoopStateWithRawRax buf LoopLen
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 0)))
        storeLoopStateWithRawRax buf LoopIdx
        let bodyState = { state' with LoopStack = loopCtrl :: state'.LoopStack; BreakStack = loopCtrl.BreakTarget :: state'.BreakStack }
        let loopPos = buf.Position
        loadLoopStateToReg buf LoopIdx Reg.RAX
        loadLoopStateToReg buf LoopLen Reg.RCX
        buf.Emit(X64.cmpRegReg Reg.RCX Reg.RAX)
        buf.Emit(X64.jleRel32 0)
        let jgeDonePatch = buf.Position - 4
        loadLoopStateToReg buf LoopIter Reg.RDI
        loadLoopStateToReg buf LoopIdx Reg.RSI
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "arr_get")
        emitStoreVarFromRax bodyState buf (forDeclName varDecl)
        emitStmt bodyState buf body
        let continuePos = buf.Position
        for patch in loopCtrl.ContinueTarget.Patches do
            patchRel32 buf patch continuePos
        loadLoopStateToReg buf LoopIdx Reg.RAX
        buf.Emit(X64.addImm32 Reg.RAX 8)
        storeLoopStateWithRawRax buf LoopIdx
        buf.Emit(X64.jmpRel32 0)
        let jmpLoopPatch = buf.Position - 4
        patchRel32 buf jmpLoopPatch loopPos
        let donePos = buf.Position
        patchRel32 buf jgeDonePatch donePos
        for patch in loopCtrl.BreakTarget.Patches do
            patchRel32 buf patch donePos
        normalizeJoinNoResult ()
    | SForOf(varDecl, iterable, body) ->
        let iterHelperDisp = rootedValueSlotDisp state RootedValue
        let loopCtrl : LoopControl = { BreakTarget = makeJumpTarget state; ContinueTarget = makeJumpTarget state }
        let state' =
            match state.PendingLabel with
            | Some _ -> bindPendingLabel state loopCtrl.BreakTarget (Some loopCtrl.ContinueTarget)
            | None -> { state with PendingLabel = None }
        emitExpr state' buf iterable
        storeLoopStateFromRax buf LoopSource
        emitLoadGlobalNamed buf "forOfIter"
        storeRootedValueSlotFromRax state buf RootedValue
        emitCreateEmptyArray buf
        storeArgsArrayTargetWithRawRax buf
        emitBuildNonSpreadCollectionFromValueLoaderList
            state'
            buf
            ArgsArrayTarget
            [
                (fun buf -> loadLoopStateToReg buf LoopSource Reg.RAX)
            ]
        loadLocalSlot buf iterHelperDisp
        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
        buf.Emit(X64.movImm64 Reg.RSI (uint64 Js.Value.Tagged.jsUndefined))
        loadArgsArrayTargetToReg buf Reg.RDX
        emitBuiltinCall3RdiRsiRdx buf (getBuiltinAddr "fn_apply")
        storeLoopStateFromRax buf LoopIter
        emitBuiltinCall1FromRax buf (getBuiltinAddr "arr_len_smi")
        storeLoopStateFromRax buf LoopLen
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkSmi 0)))
        storeLoopStateWithRawRax buf LoopIdx
        let bodyState = { state' with LoopStack = loopCtrl :: state'.LoopStack; BreakStack = loopCtrl.BreakTarget :: state'.BreakStack }
        let loopPos = buf.Position
        loadLoopStateToReg buf LoopIdx Reg.RAX
        loadLoopStateToReg buf LoopLen Reg.RCX
        buf.Emit(X64.cmpRegReg Reg.RCX Reg.RAX)
        buf.Emit(X64.jleRel32 0)
        let jgeDonePatch = buf.Position - 4
        loadLoopStateToReg buf LoopIter Reg.RDI
        loadLoopStateToReg buf LoopIdx Reg.RSI
        emitBuiltinCall2RdiRsi buf (getBuiltinAddr "arr_get")
        emitStoreVarFromRax bodyState buf (forDeclName varDecl)
        emitStmt bodyState buf body
        let continuePos = buf.Position
        for patch in loopCtrl.ContinueTarget.Patches do
            patchRel32 buf patch continuePos
        loadLoopStateToReg buf LoopIdx Reg.RAX
        buf.Emit(X64.addImm32 Reg.RAX 8)
        storeLoopStateWithRawRax buf LoopIdx
        buf.Emit(X64.jmpRel32 0)
        let jmpLoopPatch = buf.Position - 4
        patchRel32 buf jmpLoopPatch loopPos
        let donePos = buf.Position
        patchRel32 buf jgeDonePatch donePos
        for patch in loopCtrl.BreakTarget.Patches do
            patchRel32 buf patch donePos
        normalizeJoinNoResult ()
    | SSwitch(expr, cases) ->
        let scrutineeDisp = rootedValueSlotDisp state RootedReceiver
        let switchBreakTarget = makeJumpTarget state
        let state' =
            match state.PendingLabel with
            | Some _ -> bindPendingLabel state switchBreakTarget None
            | None -> { state with PendingLabel = None }
        emitExpr state' buf expr
        storeRootedValueSlotFromCurrentExpr state buf RootedReceiver
        let bodyState = { state' with BreakStack = switchBreakTarget :: state'.BreakStack }
        let caseEntries = ResizeArray<SwitchCase * int option>()
        let mutable defaultPatch : int option = None
        for case in cases do
            match case.Test with
            | Some testExpr ->
                emitExpr state' buf testExpr
                loadCurrentExprResultToRax buf
                buf.Emit(X64.movRegReg Reg.RSI Reg.RAX)
                loadLocalSlot buf scrutineeDisp
                buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
                emitBuiltinCall2RdiRsi buf (getBuiltinAddr "strictEqual")
                buf.Emit(X64.cmpImm32 Reg.RAX (int Js.Value.Tagged.jsTrue))
                buf.Emit(X64.jeRel32 0)
                caseEntries.Add(case, Some (buf.Position - 4))
            | None ->
                buf.Emit(X64.jmpRel32 0)
                defaultPatch <- Some (buf.Position - 4)
                caseEntries.Add(case, None)
        buf.Emit(X64.jmpRel32 0)
        let noMatchPatch = buf.Position - 4
        let mutable defaultCasePos : int option = None
        for (case, patchOpt) in caseEntries do
            let casePos = buf.Position
            match patchOpt with
            | Some patch -> patchRel32 buf patch casePos
            | None -> defaultCasePos <- Some casePos
            for stmt in case.Body do
                emitStmt bodyState buf stmt
        let donePos = buf.Position
        match defaultPatch with
        | Some patch ->
            let defaultCasePos =
                match defaultCasePos with
                | Some pos -> pos
                | None -> donePos
            patchRel32 buf patch defaultCasePos
            patchRel32 buf noMatchPatch defaultCasePos
        | None ->
            patchRel32 buf noMatchPatch donePos
        for patch in switchBreakTarget.Patches do
            patchRel32 buf patch donePos
        normalizeJoinNoResult ()
    | SBreak None ->
        match state.BreakStack with
        | breakTarget :: _ ->
            emitJumpToTargetWithUnwind state buf breakTarget
        | [] ->
            notYet "BaselineJIT3.emitStmt SBreak None outside breakable construct"
    | SContinue None ->
        match state.LoopStack with
        | loopCtrl :: _ ->
            emitJumpToTargetWithUnwind state buf loopCtrl.ContinueTarget
        | [] ->
            notYet "BaselineJIT3.emitStmt SContinue None outside loop"
    | SBreak (Some label) ->
        match Map.tryFind label state.Labels with
        | Some target ->
            emitJumpToTargetWithUnwind state buf target.BreakTarget
        | None ->
            notYet (sprintf "BaselineJIT3.emitStmt unknown break label %s" label)
    | SContinue (Some label) ->
        match Map.tryFind label state.Labels with
        | Some { ContinueTarget = Some continueTarget } ->
            emitJumpToTargetWithUnwind state buf continueTarget
        | Some _ ->
            notYet (sprintf "BaselineJIT3.emitStmt continue to non-loop label %s" label)
        | None ->
            notYet (sprintf "BaselineJIT3.emitStmt unknown continue label %s" label)
    | SLabel(label, inner) ->
        match inner with
        | SWhile _
        | SDoWhile _
        | SFor _
        | SForIn _
        | SForOf _
        | SSwitch _ ->
            emitStmt { state with PendingLabel = Some label } buf inner
        | _ ->
            let breakTarget = makeJumpTarget state
            let innerState =
                { state with
                    Labels = Map.add label { BreakTarget = breakTarget; ContinueTarget = None } state.Labels
                    PendingLabel = None }
            emitStmt innerState buf inner
            let donePos = buf.Position
            for patch in breakTarget.Patches do
                patchRel32 buf patch donePos
        normalizeJoinNoResult ()
    | SThrow expr ->
        emitExpr state buf expr
        loadCurrentExprResultToRax buf
        emitThrowValueInRax state buf
    | SReturn None ->
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        if state.IsAsyncFunction then
            emitWrapCurrentResultInPromiseStaticMethod state buf "resolve"
        emitReturnWithActiveFinallyCleanups state buf
    | SReturn (Some expr) ->
        emitExpr state buf expr
        loadCurrentExprResultToRax buf
        if state.IsAsyncFunction then
            emitWrapCurrentResultInPromiseStaticMethod state buf "resolve"
        emitReturnWithActiveFinallyCleanups state buf
    | STry(tryBody, exnVar, catchBody, finallyBody) ->
        match finallyBody with
        | None ->
            buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 exceptionHandlerChainDisp)
            buf.Emit(X64.subImm32 Reg.RSP 56)
            buf.Emit(movMemReg Reg.RSP Reg.RDX)
            let catchTargetPatch = emitLeaRipRel32Placeholder buf Reg.RDX
            buf.Emit(movMemDisp8Reg Reg.RSP 8y Reg.RDX)
            buf.Emit(movMemDisp8Reg Reg.RSP 16y Reg.RBP)
            buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 gcRootSpillBaseDisp)
            buf.Emit(movMemDisp8Reg Reg.RSP 24y Reg.RDX)
            buf.Emit(movMemDisp8Reg Reg.RSP 32y Reg.R13)
            buf.Emit(movMemDisp8Reg Reg.RSP 40y Reg.R14)
            buf.Emit(movMemDisp8Reg Reg.RSP 48y Reg.R15)
            buf.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.RSP)
            let tryState =
                { state with
                    ActiveExceptionHandlers = state.ActiveExceptionHandlers + 1
                    ActiveUnwindRegions = { HasExceptionHandler = true; FinallyCleanup = None } :: state.ActiveUnwindRegions }
            for i, item in tryBody |> List.indexed do
                traceDeferredStmt tryState "try" i tryBody.Length item
                let stmtStart = buf.Position
                emitStmt tryState buf item
                traceDeferredStmtSize tryState "try" i tryBody.Length item stmtStart buf.Position
            buf.Emit(movRegMem Reg.RDX Reg.RSP)
            buf.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.RDX)
            buf.Emit(X64.addImm32 Reg.RSP 56)
            buf.Emit(X64.jmpRel32 0)
            let jmpDonePatch = buf.Position - 4
            let catchPos = buf.Position
            patchRel32 buf catchTargetPatch catchPos
            buf.Emit(X64.addImm32 Reg.RSP 56)
            if exnVar <> "" && not (List.isEmpty catchBody) then
                emitStoreVarFromRax state buf exnVar
            for i, item in catchBody |> List.indexed do
                traceDeferredStmt state "catch" i catchBody.Length item
                let stmtStart = buf.Position
                emitStmt state buf item
                traceDeferredStmtSize state "catch" i catchBody.Length item stmtStart buf.Position
            buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
            setSingleJsResultFromRax buf
            let donePos = buf.Position
            patchRel32 buf jmpDonePatch donePos
            normalizeJoinNoResult ()
        | Some cleanup ->
            if exnVar <> "" || not (List.isEmpty catchBody) then
                emitStmt state buf (STry([ STry(tryBody, exnVar, catchBody, None) ], "", [], Some cleanup))
            else
                buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 exceptionHandlerChainDisp)
                buf.Emit(X64.subImm32 Reg.RSP 56)
                buf.Emit(movMemReg Reg.RSP Reg.RDX)
                let finallyThrowTargetPatch = emitLeaRipRel32Placeholder buf Reg.RDX
                buf.Emit(movMemDisp8Reg Reg.RSP 8y Reg.RDX)
                buf.Emit(movMemDisp8Reg Reg.RSP 16y Reg.RBP)
                buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 gcRootSpillBaseDisp)
                buf.Emit(movMemDisp8Reg Reg.RSP 24y Reg.RDX)
                buf.Emit(movMemDisp8Reg Reg.RSP 32y Reg.R13)
                buf.Emit(movMemDisp8Reg Reg.RSP 40y Reg.R14)
                buf.Emit(movMemDisp8Reg Reg.RSP 48y Reg.R15)
                buf.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.RSP)
                let tryState =
                    { state with
                        ActiveExceptionHandlers = state.ActiveExceptionHandlers + 1
                        ActiveFinallyCleanups = cleanup :: state.ActiveFinallyCleanups
                        ActiveUnwindRegions = { HasExceptionHandler = true; FinallyCleanup = Some cleanup } :: state.ActiveUnwindRegions }
                for i, item in tryBody |> List.indexed do
                    traceDeferredStmt tryState "try" i tryBody.Length item
                    let stmtStart = buf.Position
                    emitStmt tryState buf item
                    traceDeferredStmtSize tryState "try" i tryBody.Length item stmtStart buf.Position
                buf.Emit(movRegMem Reg.RDX Reg.RSP)
                buf.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.RDX)
                buf.Emit(X64.addImm32 Reg.RSP 56)
                let cleanupState =
                    { state with
                        ActiveExceptionHandlers = 0
                        ActiveFinallyCleanups = []
                        ActiveUnwindRegions = [] }
                for i, item in cleanup |> List.indexed do
                    traceDeferredStmt cleanupState "finally" i cleanup.Length item
                    let stmtStart = buf.Position
                    emitStmt cleanupState buf item
                    traceDeferredStmtSize cleanupState "finally" i cleanup.Length item stmtStart buf.Position
                buf.Emit(X64.jmpRel32 0)
                let jmpDonePatch = buf.Position - 4

                let finallyThrowPos = buf.Position
                patchRel32 buf finallyThrowTargetPatch finallyThrowPos
                buf.Emit(X64.addImm32 Reg.RSP 56)
                storeControlStateFromRax buf PendingThrow
                for i, item in cleanup |> List.indexed do
                    traceDeferredStmt cleanupState "finally" i cleanup.Length item
                    let stmtStart = buf.Position
                    emitStmt cleanupState buf item
                    traceDeferredStmtSize cleanupState "finally" i cleanup.Length item stmtStart buf.Position
                loadControlStateToReg buf PendingThrow Reg.RAX
                emitThrowValueInRax state buf

                let donePos = buf.Position
                patchRel32 buf jmpDonePatch donePos
                normalizeJoinNoResult ()
    | _ ->
        notYet (sprintf "BaselineJIT3.emitStmt %A" stmt)

and private collectEscapingFunctionRefsExpr (acc: Set<string>) = function
    | EVar name ->
        Set.add name acc
    | ECall(EVar _, args) ->
        // A direct local call is startup-reachable for b-v3 activation purposes;
        // the callee reference itself has not escaped.
        List.fold collectEscapingFunctionRefsExpr acc args
    | ECall(target, args)
    | ENew(target, args) ->
        let acc = collectEscapingFunctionRefsExpr acc target
        List.fold collectEscapingFunctionRefsExpr acc args
    | EProperty(obj, _) ->
        collectEscapingFunctionRefsExpr acc obj
    | EIndex(obj, key) ->
        let acc = collectEscapingFunctionRefsExpr acc obj
        collectEscapingFunctionRefsExpr acc key
    | EAssign(lhs, rhs)
    | ECompoundAssign(_, lhs, rhs)
    | EBinary(_, lhs, rhs) ->
        let acc = collectEscapingFunctionRefsExpr acc lhs
        collectEscapingFunctionRefsExpr acc rhs
    | EUnary(_, expr)
    | ESpread expr
    | EAwait expr ->
        collectEscapingFunctionRefsExpr acc expr
    | ETernary(cond, thenExpr, elseExpr) ->
        let acc = collectEscapingFunctionRefsExpr acc cond
        let acc = collectEscapingFunctionRefsExpr acc thenExpr
        collectEscapingFunctionRefsExpr acc elseExpr
    | EObject props ->
        (acc, props)
        ||> List.fold (fun acc (key, valueExpr) ->
            let acc =
                match key with
                | PropExpr keyExpr -> collectEscapingFunctionRefsExpr acc keyExpr
                | _ -> acc
            collectEscapingFunctionRefsExpr acc valueExpr)
    | EArray items
    | EComma items ->
        List.fold collectEscapingFunctionRefsExpr acc items
    | _ ->
        acc

and private collectEscapingFunctionRefsStmt (acc: Set<string>) = function
    | SExpr expr
    | SReturn(Some expr)
    | SThrow expr
    | SVar(_, Some expr)
    | SLet(_, Some expr)
    | SConst(_, expr) ->
        collectEscapingFunctionRefsExpr acc expr
    | SBlock body
    | SSeq body ->
        List.fold collectEscapingFunctionRefsStmt acc body
    | SIf(cond, thenStmt, elseStmtOpt) ->
        let acc = collectEscapingFunctionRefsExpr acc cond
        let acc = collectEscapingFunctionRefsStmt acc thenStmt
        elseStmtOpt |> Option.map (collectEscapingFunctionRefsStmt acc) |> Option.defaultValue acc
    | SWhile(cond, body) ->
        collectEscapingFunctionRefsStmt (collectEscapingFunctionRefsExpr acc cond) body
    | SFor(initOpt, condOpt, stepOpt, body) ->
        let acc = initOpt |> Option.map (collectEscapingFunctionRefsStmt acc) |> Option.defaultValue acc
        let acc = condOpt |> Option.map (collectEscapingFunctionRefsExpr acc) |> Option.defaultValue acc
        let acc = stepOpt |> Option.map (collectEscapingFunctionRefsExpr acc) |> Option.defaultValue acc
        collectEscapingFunctionRefsStmt acc body
    | SForIn(_, source, body)
    | SForOf(_, source, body) ->
        collectEscapingFunctionRefsStmt (collectEscapingFunctionRefsExpr acc source) body
    | SSwitch(scrutinee, cases) ->
        let acc = collectEscapingFunctionRefsExpr acc scrutinee
        let acc =
            (acc, cases)
            ||> List.fold (fun acc case ->
                let acc = case.Test |> Option.map (collectEscapingFunctionRefsExpr acc) |> Option.defaultValue acc
                List.fold collectEscapingFunctionRefsStmt acc case.Body)
        acc
    | STry(tryBody, _, catchBody, finallyOpt) ->
        let acc = List.fold collectEscapingFunctionRefsStmt acc tryBody
        let acc = List.fold collectEscapingFunctionRefsStmt acc catchBody
        finallyOpt |> Option.map (List.fold collectEscapingFunctionRefsStmt acc) |> Option.defaultValue acc
    | _ ->
        acc

and private collectEscapingFunctionRefs (body: Stmt list) =
    List.fold collectEscapingFunctionRefsStmt Set.empty body

and private emitHoistedFunctionDeclarations (state: CompilerState) (buf: CodeBuffer) (body: Stmt list) =
    let hoistedFunctions =
        body
        |> List.choose (function
            | SFunction(name, parameters, fnBody) -> Some(name, parameters, false, false, false, fnBody)
            | SAsyncFunction(name, parameters, fnBody) -> Some(name, parameters, true, false, true, fnBody)
            | SGeneratorFunction(name, parameters, fnBody) -> Some(name, parameters, false, true, true, fnBody)
            | _ -> None)
    if not (List.isEmpty hoistedFunctions) then
        let escapingFunctionRefs = collectEscapingFunctionRefs body
        for name, parameters, isAsync, isGenerator, activationLazyDefault, fnBody in hoistedFunctions do
            let activationLazy = activationLazyDefault || Set.contains name escapingFunctionRefs
            emitCreateFunctionObject state buf IncomingThisArg (Some name) parameters isAsync isGenerator activationLazy false fnBody
            match tryResolveLocal state name with
            | Some disp ->
                if Set.contains name state.NeedsBoxing then
                    emitStoreLocalBoxValueFromRax buf disp
                else
                    storeLocalSlotFromRax buf disp
                if isScriptGlobalName state name then emitStoreGlobalNamedFromRax state buf name
            | None -> emitStoreGlobalNamedFromRax state buf name
            normalizeJoinNoResult ()

and private emitFunctionBody (state: CompilerState) (parameters: string list) (body: Stmt list) =
    let estimatedBytes = max 1024 (body.Length * 128)
    let buf = CodeBuffer(estimatedBytes)
    let previousState = currentEmitterState
    let traceBodySetup = traceDeferredCompilation() && body.Length >= 50
    let logBodySetup stage =
        if traceBodySetup then
            eprintfn
                "[blv3-defer] emit-setup function=%s stage=%s elapsed=%dms locals=%d"
                (defaultArg state.CurrentFunctionName "<anon>")
                stage
                (currentDeferredEmitElapsedMs())
                state.Scope.Locals.Count
    currentEmitterState <- Some state
    try
        logBodySetup "start"
        emitFramePrologue buf (functionFrameSize state)
        logBodySetup "prologue"
        emitInitializeJsRootRegion state buf
        logBodySetup "roots"
        emitInitializeLocalSlotsToUndefined state buf
        logBodySetup "locals-undefined"
        emitInitializeFixedParameters state parameters buf
        logBodySetup "fixed-params"
        emitInitializeRestParameters state parameters buf
        logBodySetup "rest-params"
        let boxedLocalBindings =
            state.NeedsBoxing
            |> Seq.choose (fun name ->
                match Map.tryFind name state.Scope.Locals with
                | Some disp -> Some(name, disp)
                | None -> None)
            |> Seq.toArray
        emitEnsureInlineBoxCapacity buf boxedLocalBindings.Length
        for name, disp in boxedLocalBindings do
            emitBoxSlotIfNeeded state buf name disp
        logBodySetup "boxing"
        if List.isEmpty body then
            buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        else
            emitHoistedFunctionDeclarations state buf body
            logBodySetup "hoisted"
            for i, stmt in body |> List.indexed do
                if traceDeferredCompilation() && body.Length >= 50 then
                    eprintfn "[blv3-defer] emit-stmt-start function=%s %d/%d %s elapsed=%dms" (defaultArg state.CurrentFunctionName "<anon>") (i + 1) body.Length (stmtShape stmt) (currentDeferredEmitElapsedMs())
                let stmtStart = buf.Position
                emitStmt state buf stmt
                traceDeferredStmtSize state "stmt" i body.Length stmt stmtStart buf.Position
                if traceDeferredCompilation() && body.Length >= 50 then
                    eprintfn "[blv3-defer] emit-stmt-done function=%s %d/%d %s elapsed=%dms" (defaultArg state.CurrentFunctionName "<anon>") (i + 1) body.Length (stmtShape stmt) (currentDeferredEmitElapsedMs())
            buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        if state.IsAsyncFunction then
            emitWrapCurrentResultInPromiseStaticMethod state buf "resolve"
        emitFrameEpilogue buf (functionFrameSize state)
    finally
        currentEmitterState <- previousState
    buf.ToArray()

and private compileDeferredFunctionBody (ftIdx: int32) : int64 =
    let idx = int ftIdx
    match deferredFunctionCompileInfos.TryGetValue idx with
    | true, info ->
        try
            if traceDeferredCompilation() then
                eprintfn "[blv3-defer] compile ftIdx=%d name=%s stmts=%d" idx (defaultArg info.NameOpt "<anon>") info.Body.Length
            let sw = if traceDeferredCompilation() then Some (System.Diagnostics.Stopwatch.StartNew()) else None
            let fullPlan = planFunctionLayout info.Parent info.Plan.ThisBinding info.Parameters info.Body
            match sw with
            | Some sw -> eprintfn "[blv3-defer] plan ftIdx=%d elapsed=%dms" idx sw.ElapsedMilliseconds
            | None -> ()
            let state = createFunctionState info.Parent fullPlan info.NameOpt info.IsAsync (Some idx) info.Body
            match sw with
            | Some sw -> eprintfn "[blv3-defer] state ftIdx=%d elapsed=%dms" idx sw.ElapsedMilliseconds
            | None -> ()
            if traceDeferredCompilation() then
                resetDeferredEmitTiming ()
                currentDeferredEmitStartTicks <- System.Diagnostics.Stopwatch.GetTimestamp()
            let code = emitFunctionBody state info.Parameters info.Body
            match sw with
            | Some sw ->
                eprintfn
                    "[blv3-defer] emit ftIdx=%d elapsed=%dms bytes=%d fnObjs=%d fnInfo=%dms closurePlan=%dms stubs=%dms"
                    idx
                    sw.ElapsedMilliseconds
                    code.Length
                    deferredEmitTiming.FunctionObjects
                    (ticksToMs deferredEmitTiming.FunctionInfoTicks)
                    (ticksToMs deferredEmitTiming.ClosurePlanTicks)
                    (ticksToMs deferredEmitTiming.DeferredStubTicks)
            | None -> ()
            currentDeferredEmitStartTicks <- 0L
            let addr = int64 (info.Parent.Jit.WriteCode(code))
            Js.Runtime.FuncTable.patch idx addr
            deferredFunctionCompileInfos.Remove idx |> ignore
            if traceDeferredCompilation() then
                eprintfn "[blv3-defer] patched ftIdx=%d addr=0x%X" idx addr
            addr
        with ex ->
            eprintfn "[blv3-defer] ERROR compiling ftIdx=%d: %s" idx ex.Message
            0L
    | _ ->
        let addr = Js.Runtime.FuncTable.lookup idx
        if addr = 0L then
            eprintfn "[blv3-defer] ERROR missing deferred metadata for ftIdx=%d" idx
        addr

and private ensureDeferredCompileDelegate () =
    if isNull deferredCompileDelegate then
        deferredCompileDelegate <- BaselineV3DeferredCompileDelegate(compileDeferredFunctionBody)
    deferredCompileDelegate

and private compileDeferredFunctionStub (jit: JitCompiler) (ftIdx: int) =
    let timingStart = System.Diagnostics.Stopwatch.GetTimestamp()
    let callbackPtr = Marshal.GetFunctionPointerForDelegate(ensureDeferredCompileDelegate())
    let buf = CodeBuffer()
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.push Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.R14)
    buf.Emit(X64.push Reg.R15)
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RSP)
    buf.Emit(andImm32 Reg.RAX 15)
    buf.Emit(subRegReg Reg.RSP Reg.RAX)
    buf.Emit([| 0xBFuy |])
    buf.Emit(System.BitConverter.GetBytes(int32 ftIdx))
    buf.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
    buf.Emit(X64.callReg Reg.RAX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.R14)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.R12)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(jmpReg Reg.RAX)
    let addr = int64 (jit.WriteCode(buf.ToArray()))
    if traceDeferredCompilation() then
        deferredEmitTiming.DeferredStubTicks <- deferredEmitTiming.DeferredStubTicks + (System.Diagnostics.Stopwatch.GetTimestamp() - timingStart)
    addr

and private compileFunctionInfo
    (parent: CompilerState)
    (thisBinding: ThisBinding)
    (nameOpt: string option)
    (parameters: string list)
    (isAsync: bool)
    (isGenerator: bool)
    (activationLazy: bool)
    (body: Stmt list)
    =
    let functionInfoStart = System.Diagnostics.Stopwatch.GetTimestamp()
    let traceLargeFunction = System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_FUNCTION_TIMING") = "1"
    let sw = if traceLargeFunction then Some (System.Diagnostics.Stopwatch.StartNew()) else None
    let logStage stage =
        match sw with
        | Some sw when body.Length >= 50 || sw.ElapsedMilliseconds >= 1000L ->
            eprintfn "[blv3-fn-stage] name=%s stmts=%d stage=%s elapsed=%dms" (defaultArg nameOpt "<anon>") body.Length stage sw.ElapsedMilliseconds
        | None -> ()
        | _ -> ()
    let deferBody = (not isGenerator) && shouldDeferFunctionBody()
    let planStart = System.Diagnostics.Stopwatch.GetTimestamp()
    let plan =
        if deferBody then
            planDeferredFunctionClosure parent thisBinding parameters body
        else
            planFunctionLayout parent thisBinding parameters body
    if traceDeferredCompilation() then
        deferredEmitTiming.ClosurePlanTicks <- deferredEmitTiming.ClosurePlanTicks + (System.Diagnostics.Stopwatch.GetTimestamp() - planStart)
    logStage "layout"
    let funcIdx =
        if isGenerator then
            // Generators are compiled through the shared HL pipeline on demand.
            Js.Runtime.FuncTable.register 0L
        elif deferBody then
            let idx = Js.Runtime.FuncTable.allocSlot()
            if traceDeferredCompilation() && body.Length >= 50 then
                eprintfn "[blv3-defer] register ftIdx=%d name=%s stmts=%d" idx (defaultArg nameOpt "<anon>") body.Length
            deferredFunctionCompileInfos.[idx] <- {
                Parent = parent
                Plan = plan
                NameOpt = nameOpt
                Parameters = parameters
                IsAsync = isAsync
                Body = body
            }
            let stubAddr = compileDeferredFunctionStub parent.Jit idx
            Js.Runtime.FuncTable.patch idx stubAddr
            idx
        else
            let idx = Js.Runtime.FuncTable.allocSlot()
            let state = createFunctionState parent plan nameOpt isAsync (Some idx) body
            logStage "before-emit-body"
            let code = emitFunctionBody state parameters body
            logStage "emit-body"
            let addr = int64 (parent.Jit.WriteCode(code))
            if activationLazy && baselineV3ActivationStubsEnabled() then
                let stubAddr = compileActivationStub parent.Jit idx addr
                Js.Runtime.FuncTable.patch idx stubAddr
                idx
            else
                Js.Runtime.FuncTable.patch idx addr
                idx
    let functionKind =
        match isGenerator, thisBinding, isAsync with
        | true, _, _ -> GeneratorFunction
        | false, NoThisBinding, _ -> ArrowFunction
        | false, _, true -> AsyncFunction
        | _ -> OrdinaryFunction
    let tierName =
        match nameOpt with
        | Some name when not (String.IsNullOrWhiteSpace name) -> name
        | _ -> sprintf "__blv3_ft_%d" funcIdx
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_FUNCTIONS") = "1" then
        let bodyPreview =
            let text = sprintf "%A" body
            if text.Length > 1200 then text.Substring(0, 1200) + "..." else text
        eprintfn "[blv3-function] ftIdx=%d name=%s params=%s async=%b generator=%b captures=%d body=%s"
            funcIdx tierName (String.concat "," parameters) isAsync isGenerator plan.EnvLayout.Captures.Length bodyPreview
    registerTierUpFunctionInfo funcIdx {
        Name = tierName
        NameOpt = nameOpt
        Parameters = parameters
        Body = body
        FunctionKind = functionKind
        HasClosure = not (List.isEmpty plan.EnvLayout.Captures)
    }
    if traceDeferredCompilation() then
        deferredEmitTiming.FunctionObjects <- deferredEmitTiming.FunctionObjects + 1L
        deferredEmitTiming.FunctionInfoTicks <- deferredEmitTiming.FunctionInfoTicks + (System.Diagnostics.Stopwatch.GetTimestamp() - functionInfoStart)
    let funcIdxSmiBits = int64 ((funcIdx <<< 3) ||| 1)
    let nameBits =
        match nameOpt with
        | Some name -> getStringLiteralBits name
        | None -> int64 Js.Value.Tagged.jsUndefined
    { FuncIdxSmiBits = funcIdxSmiBits
      NameBits = nameBits
      Plan = plan }

and private emitCreateFunctionObject
    (state: CompilerState)
    (buf: CodeBuffer)
    (thisBinding: ThisBinding)
    (nameOpt: string option)
    (parameters: string list)
    (isAsync: bool)
    (isGenerator: bool)
    (activationLazy: bool)
    (eagerCompanionHint: bool)
    (body: Stmt list)
    =
    if isGenerator then
        failwith "BaselineJIT3: generator functions must bail out before b-v3 emission"
    let info = compileFunctionInfo state thisBinding nameOpt parameters isAsync isGenerator activationLazy body
    let plan = info.Plan
    let emitPreparedFuncIdxToRax (buf: CodeBuffer) =
        buf.Emit(X64.movImm64 Reg.RAX (uint64 info.FuncIdxSmiBits))
    match plan.EnvLayout.Captures with
    | [] ->
        let eagerCompanion = eagerCompanionHint
        if eagerCompanion then
            buf.Emit(X64.movImm64 Reg.RAX 0UL)
            emitBuiltinCall1WithRawRax buf (getBuiltinAddr "obj_create_default")
            buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            buf.Emit(X64.movRegReg Reg.R12 Reg.RDX)
            buf.Emit(X64.addRegReg Reg.R12 Reg.R14)
            buf.Emit(X64.addImm32 Reg.R12 512)
            emitSyncAllocPtrToContext buf
        buf.Emit(X64.movRegReg Reg.RAX Reg.R12)
        buf.Emit(subRegReg Reg.RAX Reg.R14)
        buf.Emit(X64.movImm64 Reg.RCX (uint64 (3L ||| (0x42L <<< 8) ||| (3L <<< 16))))
        buf.Emit(movMemDisp32Reg32 Reg.R12 0 Reg.RCX)
        buf.Emit(X64.movImm64 Reg.RCX (uint64 info.FuncIdxSmiBits))
        buf.Emit(movMemDisp32Reg32 Reg.R12 4 Reg.RCX)
        if eagerCompanion then
            buf.Emit(movMemDisp32Reg32 Reg.R12 8 Reg.RDX)
        else
            buf.Emit(X64.movImm64 Reg.RCX (uint64 Js.Value.Tagged.jsUndefined))
            buf.Emit(movMemDisp32Reg32 Reg.R12 8 Reg.RCX)
        buf.Emit(X64.movImm64 Reg.RCX (uint64 info.NameBits))
        buf.Emit(movMemDisp32Reg32 Reg.R12 12 Reg.RCX)
        buf.Emit(X64.addImm32 Reg.R12 16)
        emitSyncAllocPtrToContext buf
    | [ cap ] ->
        emitLoadBindingForClosureEnv state buf cap.Name cap.CellKind
        storeRootedValueSlotFromRax state buf RootedValue
        buf.Emit(X64.movRegReg Reg.RAX Reg.R12)
        buf.Emit(subRegReg Reg.RAX Reg.R14)
        buf.Emit(X64.movImm64 Reg.RCX (uint64 (3L ||| (0x42L <<< 8) ||| (4L <<< 16))))
        buf.Emit(movMemDisp32Reg32 Reg.R12 0 Reg.RCX)
        buf.Emit(X64.movImm64 Reg.RCX (uint64 info.FuncIdxSmiBits))
        buf.Emit(movMemDisp32Reg32 Reg.R12 4 Reg.RCX)
        buf.Emit(X64.movImm64 Reg.RCX (uint64 Js.Value.Tagged.jsUndefined))
        buf.Emit(movMemDisp32Reg32 Reg.R12 8 Reg.RCX)
        buf.Emit(X64.movImm64 Reg.RCX (uint64 info.NameBits))
        buf.Emit(movMemDisp32Reg32 Reg.R12 12 Reg.RCX)
        loadRootedValueSlotToReg state buf RootedValue Reg.RCX
        buf.Emit(movMemDisp32Reg32 Reg.R12 16 Reg.RCX)
        buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
        buf.Emit(movMemDisp32Reg32 Reg.R12 20 Reg.RCX)
        buf.Emit(X64.addImm32 Reg.R12 24)
        emitSyncAllocPtrToContext buf
    | [ cap0; cap1 ] ->
        emitLoadBindingForClosureEnv state buf cap0.Name cap0.CellKind
        storeRootedValueSlotFromRax state buf RootedValue
        emitLoadBindingForClosureEnv state buf cap1.Name cap1.CellKind
        storeRootedValueSlotFromRax state buf RootedComputedKey
        buf.Emit(X64.movRegReg Reg.RAX Reg.R12)
        buf.Emit(subRegReg Reg.RAX Reg.R14)
        buf.Emit(X64.movImm64 Reg.RCX (uint64 (3L ||| (0x42L <<< 8) ||| (6L <<< 16))))
        buf.Emit(movMemDisp32Reg32 Reg.R12 0 Reg.RCX)
        buf.Emit(X64.movImm64 Reg.RCX (uint64 info.FuncIdxSmiBits))
        buf.Emit(movMemDisp32Reg32 Reg.R12 4 Reg.RCX)
        buf.Emit(X64.movImm64 Reg.RCX (uint64 Js.Value.Tagged.jsUndefined))
        buf.Emit(movMemDisp32Reg32 Reg.R12 8 Reg.RCX)
        buf.Emit(X64.movImm64 Reg.RCX (uint64 info.NameBits))
        buf.Emit(movMemDisp32Reg32 Reg.R12 12 Reg.RCX)
        loadRootedValueSlotToReg state buf RootedValue Reg.RCX
        buf.Emit(movMemDisp32Reg32 Reg.R12 16 Reg.RCX)
        loadRootedValueSlotToReg state buf RootedComputedKey Reg.RCX
        buf.Emit(movMemDisp32Reg32 Reg.R12 20 Reg.RCX)
        buf.Emit(X64.movImm64 Reg.RCX (uint64 Js.Value.Tagged.jsUndefined))
        buf.Emit(movMemDisp32Reg32 Reg.R12 24 Reg.RCX)
        buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
        buf.Emit(movMemDisp32Reg32 Reg.R12 28 Reg.RCX)
        buf.Emit(X64.addImm32 Reg.R12 32)
        emitSyncAllocPtrToContext buf
    | [ cap0; cap1; cap2 ] ->
        emitLoadBindingForClosureEnv state buf cap0.Name cap0.CellKind
        storeRootedValueSlotFromRax state buf RootedValue
        emitLoadBindingForClosureEnv state buf cap1.Name cap1.CellKind
        storeRootedValueSlotFromRax state buf RootedComputedKey
        emitLoadBindingForClosureEnv state buf cap2.Name cap2.CellKind
        storeRootedValueSlotFromRax state buf RootedAssignKey
        buf.Emit(X64.movRegReg Reg.RAX Reg.R12)
        buf.Emit(subRegReg Reg.RAX Reg.R14)
        buf.Emit(X64.movImm64 Reg.RCX (uint64 (3L ||| (0x42L <<< 8) ||| (6L <<< 16))))
        buf.Emit(movMemDisp32Reg32 Reg.R12 0 Reg.RCX)
        buf.Emit(X64.movImm64 Reg.RCX (uint64 info.FuncIdxSmiBits))
        buf.Emit(movMemDisp32Reg32 Reg.R12 4 Reg.RCX)
        buf.Emit(X64.movImm64 Reg.RCX (uint64 Js.Value.Tagged.jsUndefined))
        buf.Emit(movMemDisp32Reg32 Reg.R12 8 Reg.RCX)
        buf.Emit(X64.movImm64 Reg.RCX (uint64 info.NameBits))
        buf.Emit(movMemDisp32Reg32 Reg.R12 12 Reg.RCX)
        loadRootedValueSlotToReg state buf RootedValue Reg.RCX
        buf.Emit(movMemDisp32Reg32 Reg.R12 16 Reg.RCX)
        loadRootedValueSlotToReg state buf RootedComputedKey Reg.RCX
        buf.Emit(movMemDisp32Reg32 Reg.R12 20 Reg.RCX)
        loadRootedValueSlotToReg state buf RootedAssignKey Reg.RCX
        buf.Emit(movMemDisp32Reg32 Reg.R12 24 Reg.RCX)
        buf.Emit(X64.xorRegReg Reg.RCX Reg.RCX)
        buf.Emit(movMemDisp32Reg32 Reg.R12 28 Reg.RCX)
        buf.Emit(X64.addImm32 Reg.R12 32)
        emitSyncAllocPtrToContext buf
    | captures when captures.Length <= 6 ->
        let slots =
            [ RootedValue
              RootedComputedKey
              RootedAssignKey
              RootedAssignReceiver
              RootedOuterCallValue
              RootedOuterCallReceiver ]
        captures
        |> List.iteri (fun i cap ->
            let slot = slots[i]
            emitLoadBindingForClosureEnv state buf cap.Name cap.CellKind
            storeRootedValueSlotFromRax state buf slot)
        emitPreparedFuncIdxToRax buf
        storeRootedValueSlotFromRax state buf RootedReceiver
        let pushImmediate (bits: int64) =
            buf.Emit(X64.movImm64 Reg.RAX (uint64 bits))
            buf.Emit(X64.push Reg.RAX)
        let pushSlot slot =
            loadRootedValueSlotToRax state buf slot
            buf.Emit(X64.push Reg.RAX)
        emitGcSafeRawCallSyncAndRefreshAllocPtr buf (getBuiltinAddr "closure_create6") 9 (fun () ->
            if captures.Length > 5 then pushSlot RootedOuterCallReceiver else pushImmediate (int64 Js.Value.Tagged.jsUndefined)
            if captures.Length > 4 then pushSlot RootedOuterCallValue else pushImmediate (int64 Js.Value.Tagged.jsUndefined)
            if captures.Length > 3 then pushSlot RootedAssignReceiver else pushImmediate (int64 Js.Value.Tagged.jsUndefined)
            pushSlot RootedAssignKey
            pushSlot RootedComputedKey
            pushSlot RootedValue
            pushImmediate info.NameBits
            pushImmediate (int64 Js.Value.Tagged.jsUndefined)
            pushSlot RootedReceiver)
    | captures ->
        emitPreparedFuncIdxToRax buf
        buf.Emit(X64.movRegReg Reg.RDI Reg.RAX)
        buf.Emit(X64.movImm64 Reg.RSI (uint64 Js.Value.Tagged.jsUndefined))
        buf.Emit(X64.movImm64 Reg.RDX (uint64 info.NameBits))
        buf.Emit(X64.movImm64 Reg.RCX (uint64 (Js.Value.Tagged.mkSmi captures.Length)))
        emitBuiltinCall4RdiRsiRdxRcx buf (getBuiltinAddr "closure_create_empty_env")
        storeRootedValueSlotFromRax state buf RootedReceiver
        captures
        |> List.iteri (fun i cap ->
            emitLoadBindingForClosureEnv state buf cap.Name cap.CellKind
            buf.Emit(X64.movRegReg Reg.RDX Reg.RAX)
            loadRootedValueSlotToReg state buf RootedReceiver Reg.RCX
            buf.Emit(X64.movImm64 Reg.RAX (uint64 -8L))
            buf.Emit(andRegReg Reg.RCX Reg.RAX)
            buf.Emit(X64.addRegReg Reg.RCX Reg.R14)
            buf.Emit(movMemDisp32Reg Reg.RCX (16 + i * 4) Reg.RDX))
        loadRootedValueSlotToRax state buf RootedReceiver
    storeRootedValueSlotFromRax state buf RootedReceiver
    loadRootedValueSlotToRax state buf RootedReceiver

let private emitScriptBody (state: CompilerState) (program: Program) =
    let buf = CodeBuffer()
    let previousState = currentEmitterState
    currentEmitterState <- Some state
    try
        emitFramePrologue buf (functionFrameSize state)
        emitScriptContextInit buf
        emitInitializeJsRootRegion state buf
        let boxedLocalBindings =
            state.NeedsBoxing
            |> Seq.choose (fun name ->
                match Map.tryFind name state.Scope.Locals with
                | Some disp -> Some(name, disp)
                | None -> None)
            |> Seq.toArray
        emitEnsureInlineBoxCapacity buf boxedLocalBindings.Length
        for name, disp in boxedLocalBindings do
            emitBoxSlotIfNeeded state buf name disp
        if List.isEmpty program then
            buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        else
            let leading, lastStmt =
                program
                |> List.rev
                |> function
                    | last :: revLeading -> List.rev revLeading, last
                    | [] -> [], SEmpty
            for stmt in leading do
                emitStmt state buf stmt
            match lastStmt with
            | SExpr expr ->
                clearOperandHomeState ()
                emitExpr state buf expr
            | stmt ->
                emitStmt state buf stmt
            match currentEmitterState with
            | Some emitterState when emitterState.HasTos ->
                loadCurrentExprResultToRax buf
            | _ ->
                buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        emitFrameEpilogue buf (functionFrameSize state)
    finally
        currentEmitterState <- previousState
    { Code = buf.ToArray(); LabelOffsets = Map.empty; AddrPatches = List.ofSeq state.AddrPatches }

let compileScriptAst (jit: JitCompiler) (builtins: BuiltinRegistry) (program: Program) : CompileResult =
    let traceTiming = System.Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_COMPILE_TIMING") = "1"
    let sw = if traceTiming then Some (System.Diagnostics.Stopwatch.StartNew()) else None
    let logStage stage =
        match sw with
        | Some sw -> eprintfn "[blv3-compile-stage] %s=%dms" stage sw.ElapsedMilliseconds
        | None -> ()
    runThreadedEmitterSelfTest jit
    seedJsIrFrameSafepoints program
    logStage "seed-jsir"
    let program = normalizeWithProgram program
    logStage "normalize"
    let state =
        createState jit builtins Script
        |> resolveScript program
        |> fun state ->
            { state with
                MutableLocals = collectMutableLocals [] program
                NeedsBoxing = collectNeedsBoxing [] program }
    logStage "resolve-analysis"
    emitScriptBody state program
    |> fun result ->
        logStage "emit"
        result

let compileModuleAst (jit: JitCompiler) (builtins: BuiltinRegistry) (program: Program) : CompileResult =
    seedJsIrFrameSafepoints program
    let program = normalizeWithProgram program
    let state =
        createState jit builtins Module
        |> resolveScript program
        |> fun state ->
            { state with
                MutableLocals = collectMutableLocals [] program
                NeedsBoxing = collectNeedsBoxing [] program }
    if program |> List.forall isNoOpStmt then
        emitReturnUndefined ()
    else
        emitScriptBody state program
