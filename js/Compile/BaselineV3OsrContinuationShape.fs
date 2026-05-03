module Js.Compile.BaselineV3OsrContinuationShape

open Js.Compile.BaselineV3OsrTypes

module Id = Js.IR.Ident
module Linearity = Js.IR.Linearity

type AwaitResumeProgramShape = {
    ResumeParam: Js.IR.Ident.Ident
    WrapperName: Js.IR.Ident.Ident
    ContLabel: string
    WrapperLabel: string
    Program: Linearity.LProgram
    SelectedCaptureInfo: Linearity.ContinuationCaptureInfo option
    RejectedControlEntry: bool
}

module Rewrite = Js.Compile.BaselineV3OsrLinearityRewrite

let buildAwaitResumeProgram
    (throwCompletionMarker: int)
    (awaitOutcome: BaselineV3OsrAwaitOutcome)
    (completionKind: Js.IR.FrameState.CompletionKind option)
    (linearProg: Linearity.LProgram)
    (info: Linearity.AwaitResumeInfo) =
    let osrResumeParam = Id.gen "osrAwaited"
    let osrOutcomeTagParam = Id.gen "osrOutcomeTag"
    let osrThrowMarkerBits = int64 (Js.Value.Tagged.mkSmi throwCompletionMarker)
    let useRejectedControlEntry =
        resumeModeOfAwaitOutcome awaitOutcome = RejectedAwaitResume
        && info.RejectedContName.IsSome
        && completionKind.IsNone
    let rejectedContName = if useRejectedControlEntry then info.RejectedContName else None
    let awaitResumeInput : Linearity.AwaitResumeOsrInput = {
        ContName = info.ContName
        OutcomeTagParam = osrOutcomeTagParam
        RejectedOutcomeTagBits = tagBitsOfAwaitOutcome (OsrAwaitRejected 3L)
        ResumeValueParam = osrResumeParam
        ThrowMarkerBits = osrThrowMarkerBits
        RejectedContName = rejectedContName
    }
    let osrLinearProg0 = Linearity.makeAwaitResumeOsrProgram awaitResumeInput linearProg
    let osrLinearProg0 = Rewrite.rewriteThrowsToOsrMarkers osrThrowMarkerBits osrLinearProg0
    let osrLinearProg0 = Rewrite.propagateAlwaysThrowMarkerDirectCalls osrThrowMarkerBits osrLinearProg0
    let osrLinearProg0 =
        if Rewrite.targetContUsesGlobalThis info.ContName osrLinearProg0 then
            let globalCapture = Id.gen "osrGlobalThis"
            Js.IR.FrameState.set globalCapture Js.IR.FrameState.FrameGlobalThis
            Rewrite.rewriteTargetContGlobalThis info.ContName globalCapture osrLinearProg0
        else osrLinearProg0
    let osrLinearProg0 = Rewrite.rewriteFunctionGlobalThisLoadsToThisParam osrLinearProg0
    let wrapperName = Id.gen "blv3_osr_real_wrapper"
    let wrapperEnvParam = Id.gen "osrWrapperEnv"
    let wrapperClosureParam = Id.gen "osrContClosure"
    let wrapperOutcomeTagParam = Id.gen "osrOutcomeTag"
    let wrapperValueParam = Id.gen "osrAwaitedValue"
    let wrapperResult = Id.gen "osrResult"
    let wrapperFun : Linearity.LFunDef = {
        Name = wrapperName
        Params = [wrapperEnvParam; wrapperClosureParam; wrapperOutcomeTagParam; wrapperValueParam]
        HasThisParam = false
        HasEnvParam = true
        Body =
                Linearity.LDrop(
                    wrapperEnvParam,
                    Linearity.LClosureCall(
                        wrapperResult,
                        Linearity.LVar wrapperClosureParam,
                        [Linearity.LConst(int64 Js.Value.Tagged.jsUndefined); Linearity.LVar wrapperOutcomeTagParam; Linearity.LVar wrapperValueParam],
                        Linearity.LHalt(Linearity.LVar wrapperResult)))
    }
    let program = { osrLinearProg0 with Functions = osrLinearProg0.Functions @ [wrapperFun] }
    info.AwaitResumeOrigin |> Option.iter (fun origin -> Js.IR.FrameState.set osrResumeParam origin)
    Linearity.propagateLinearFrameOrigins program
    let priorOrigins =
        (info.ClosureCaptureValues, info.ClosureCaptureOrigins)
        ||> List.fold2 (fun acc value origin ->
            match value with
            | Linearity.LVar id -> Map.add (Id.toLabel id) origin acc
            | Linearity.LConst _ -> acc) Map.empty
    { ResumeParam = osrResumeParam
      WrapperName = wrapperName
      ContLabel = Id.toLabel info.ContName
      WrapperLabel = Id.toLabel wrapperName
      Program = program
      SelectedCaptureInfo = Linearity.describeContinuationCapturesWithOrigins info.ContName priorOrigins program
      RejectedControlEntry = useRejectedControlEntry }

let dumpLinearityIfRequested (path: string) (shape: AwaitResumeProgramShape) (info: Linearity.AwaitResumeInfo) =
    let text =
        [ yield sprintf "selected=%s resumeParam=%s wrapper=%s" (Id.toLabel info.ContName) (Id.toLabel shape.ResumeParam) (Id.toLabel shape.WrapperName)
          yield "=== Functions ==="
          for f in shape.Program.Functions do
              yield sprintf "--- %s ---" (Id.toLabel f.Name)
              yield Linearity.prettyExpr "" f.Body
          yield "=== Main ==="
          yield Linearity.prettyExpr "" shape.Program.Main ]
        |> String.concat "\n"
    System.IO.File.WriteAllText(path, text)
