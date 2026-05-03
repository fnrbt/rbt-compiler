module Js.Compile.BaselineV3OsrContinuation

open System
open Js.Asm.Jit
open Js.Compile.BaselineV3OsrTypes
module HL = Js.IR.HighLang
module CpsConvert = Js.IR.CpsConvert
module Linearity = Js.IR.Linearity
module LowerToLowIR = Js.IR.LowerToLowIR
type ContinuationCompileEnv = {
    CompileModuleToCps: HL.Module -> CpsConvert.CpsProgram
    ConfigureIndirectCallSafety: JitCompiler -> unit
    PreseedIndices: unit -> (string * int) list
    ReadHeapBase: unit -> int64
    PatchFuncTable: int -> int64 -> unit
    BuiltinRegistry: unit -> Js.IR.Types.BuiltinRegistry
    ThrowCompletionMarker: int
}

let private stmtForFunction (fnInfo: Js.Compile.BaselineJIT3.TierUpFunctionInfo) =
    match fnInfo.FunctionKind with
    | Js.Compile.BaselineJIT3.AsyncFunction -> Js.Lang.Ast.SAsyncFunction(fnInfo.Name, fnInfo.Parameters, fnInfo.Body)
    | _ -> Js.Lang.Ast.SFunction(fnInfo.Name, fnInfo.Parameters, fnInfo.Body)

let private dumpJsIrFrameStateIfRequested stmt =
    match Environment.GetEnvironmentVariable("JS_BASELINE_V3_OSR_DUMP_JSIR_FRAMESTATE") with
    | null | "" -> ()
    | path ->
        try
            let jsir = Js.Compile.JsAstToJsIR.compileProgram [stmt]
            let sps = Js.Compile.JsIRFrameState.analyzeProgram jsir
            let text = sps |> List.map Js.Compile.JsIRFrameState.formatSafepoint |> String.concat "\n"
            IO.File.WriteAllText(path, text)
        with ex -> eprintfn "[blv3-osr-jsir-frame-state] failed: %s" ex.Message

let private descriptorsAndResultEvents fnName pointInfo stmt =
    try
        let jsir = Js.Compile.JsAstToJsIR.compileProgram [stmt]
        let descriptors = Js.Compile.BaselineV3OsrDescriptors.awaitSafepointDescriptorsForPoint pointInfo
        let events = Js.Compile.BaselineV3OsrDescriptors.functionResultOriginEvents fnName jsir
        descriptors, events
    with _ -> [], []

let tryCompileRealAwaitContinuation
    (env: ContinuationCompileEnv)
    (jit: JitCompiler)
    (resumeMode: BaselineV3OsrResumeMode)
    (fnInfo: Js.Compile.BaselineJIT3.TierUpFunctionInfo)
    (pointInfo: Js.Compile.BaselineJIT3.OsrPointInfo) : BaselineV3OsrCompiledContinuation option =
    try
        let stmt = stmtForFunction fnInfo
        dumpJsIrFrameStateIfRequested stmt
        let awaitSafepointDescriptors, jsResultEvents = descriptorsAndResultEvents fnInfo.Name pointInfo stmt
        let hlProg = Js.Compile.JsToHL.compileProgramToIRWithRegistryWithOptions true false (Js.Object.Shape.ShapeRegistry()) [stmt]
        Js.IR.FrameState.seedAwaitSafepoints (List.rev awaitSafepointDescriptors)
        Js.IR.FrameState.seedJsResultOriginEvents (jsResultEvents |> List.map (fun e -> e.Kind, e.Origin))

        env.ConfigureIndirectCallSafety jit
        LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
        LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
        LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
        LowerToLowIR.preseedIndices <- env.PreseedIndices()
        LowerToLowIR.heapBaseAddr <- env.ReadHeapBase()
        let allocPermString s = int64 (Js.Runtime.Heap.get().AllocPermanentStringValue(s).Bits)
        LowerToLowIR.allocPermanentString <- allocPermString
        Js.IR.CpsEmit.allocPermanentString <- allocPermString

        let cpsProg = env.CompileModuleToCps hlProg
        let linearProg = Linearity.linearizeProgram cpsProg
        match Environment.GetEnvironmentVariable("JS_BASELINE_V3_OSR_DUMP_SOURCE_LINEARITY") with
        | null | "" -> ()
        | path ->
            try
                let text =
                    [ yield "=== Functions ==="
                      for f in linearProg.Functions do
                          yield sprintf "--- %s ---" (Js.IR.Ident.toLabel f.Name)
                          yield Linearity.prettyExpr "" f.Body
                      yield "=== Main ==="
                      yield Linearity.prettyExpr "" linearProg.Main ]
                    |> String.concat "\n"
                IO.File.WriteAllText(path, text)
            with ex -> eprintfn "[blv3-osr-source-dump-linearity] failed: %s" ex.Message
        let awaitInfos = Linearity.collectAwaitResumeInfos linearProg
        let selected, matchingAwaitInfos = Js.Compile.BaselineV3OsrDescriptors.trySelectAwaitResumeInfo fnInfo.Name pointInfo awaitInfos
        if selected.IsNone && Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_OSR") = "1" then
            Js.Compile.BaselineV3OsrDescriptors.traceAwaitResumeSelectionMiss fnInfo.Name pointInfo matchingAwaitInfos

        match selected with
        | None -> None
        | Some info ->
            match Js.Compile.BaselineV3OsrCompletion.tryThrowCompletionState pointInfo.CanonicalControlStack with
            | Some completionState when Environment.GetEnvironmentVariable("JS_BASELINE_V3_OSR_DISABLE_THROW_COMPLETION") = "1" ->
                if Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_OSR") = "1" then
                    eprintfn "[blv3-osr-real-compile] disabled throw-completion OSR fn=%s point=%d completion={%s}" fnInfo.Name pointInfo.Id (Js.Compile.BaselineV3OsrCompletion.formatCompletionState completionState)
                Some emptyCompiledContinuation
            | _ ->
                let completionState = Js.Compile.BaselineV3OsrCompletion.completionState pointInfo.CanonicalControlStack
                let useRejectedControlEntry =
                    resumeMode = RejectedAwaitResume
                    && info.RejectedContName.IsSome
                    && completionState.Kind.IsNone
                let osrShape = Js.Compile.BaselineV3OsrContinuationShape.buildAwaitResumeProgram env.ThrowCompletionMarker useRejectedControlEntry linearProg info
                let capturePlan = Js.Compile.BaselineV3OsrCapturePlan.build fnInfo.Name pointInfo resumeMode osrShape.Program info osrShape.SelectedCaptureInfo jsResultEvents
                let selectedCaptureAtoms = capturePlan.SelectedCaptureAtoms
                let closurePlans = capturePlan.ClosurePlans
                let originalEnvCaptures = capturePlan.OriginalEnvCaptures
                let neededFunctionLabels = Set.add osrShape.WrapperLabel capturePlan.NeededFunctionLabels

                if Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_OSR") = "1" then
                    eprintfn "[blv3-osr-stack-map] fn=%s point=%d captures=[%s] closures={%s}" fnInfo.Name pointInfo.Id capturePlan.CaptureOriginSummary capturePlan.ClosurePlanSummary
                let unmappableCaptures = capturePlan.UnmappableCaptures
                if not unmappableCaptures.IsEmpty then
                    if Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_OSR") = "1" then
                        eprintfn "[blv3-osr-real-compile] unsupported captures fn=%s point=%d [%s] details=[%s]" fnInfo.Name pointInfo.Id (String.concat "," unmappableCaptures) capturePlan.CaptureDetails
                    Some emptyCompiledContinuation
                else

                match Environment.GetEnvironmentVariable("JS_BASELINE_V3_OSR_DUMP_REAL_LINEARITY") with
                | null | "" -> ()
                | path ->
                    try Js.Compile.BaselineV3OsrContinuationShape.dumpLinearityIfRequested path osrShape info
                    with ex -> eprintfn "[blv3-osr-real-dump-linearity] failed: %s" ex.Message

                let dumpLowPath =
                    match Environment.GetEnvironmentVariable("JS_BASELINE_V3_OSR_DUMP_REAL_LOWIR") with
                    | null | "" -> None
                    | path -> Some path
                let compiledOsr =
                    Js.Compile.BaselineV3OsrCodegen.compileAwaitResumeProgram
                        jit.WriteCode
                        env.PatchFuncTable
                        (env.BuiltinRegistry())
                        dumpLowPath
                        neededFunctionLabels
                        osrShape.ContLabel
                        osrShape.WrapperLabel
                        osrShape.Program
                if compiledOsr.ContAddress = 0L || compiledOsr.WrapperAddress = 0L then None else
                Some {
                    Address = compiledOsr.WrapperAddress
                    RealAwaitResume = true
                    RejectedControlEntry = useRejectedControlEntry
                    CaptureLabels = capturePlan.SelectedCaptureLabels
                    CaptureAtoms = selectedCaptureAtoms
                    InnerContinuationAddress = Some compiledOsr.ContAddress
                    ContinuationClosures = closurePlans
                    FunctionTableIndices = compiledOsr.FunctionTableIndices
                    OriginalEnvCaptures = originalEnvCaptures
                }
    with ex ->
        if Environment.GetEnvironmentVariable("JS_BASELINE_V3_TRACE_OSR") = "1" then
            eprintfn "[blv3-osr-real-compile] ERROR fn=%s: %s" fnInfo.Name ex.Message
        None
