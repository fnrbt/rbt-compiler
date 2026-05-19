module Js.Compile.BaselineV3OsrDescriptors

open Js.Compile.BaselineV3OsrTypes

let awaitSafepointDescriptorsForPoint (pointInfo: Js.Compile.BaselineJIT3.OsrPointInfo) =
    Js.Compile.BaselineJIT3.getOsrPointsSnapshot()
    |> List.filter (fun p -> p.FunctionName = pointInfo.FunctionName && p.Kind = Js.Compile.BaselineOsr.AwaitPoint)
    |> List.sortBy (fun p -> p.Id)
    |> List.choose (fun p ->
        match p.CanonicalPending, p.CanonicalResume with
        | Some pending, Some resume ->
            Some { Js.IR.FrameState.Pending = pending
                   Js.IR.FrameState.ResumeValue = resume
                   Js.IR.FrameState.EvalStack = p.CanonicalEvalStack
                   Js.IR.FrameState.ControlStack = p.CanonicalControlStack }
        | _ -> None)

let functionResultOriginEvents (sourceFunctionName: string) (jsir: Js.Compile.JsIR.Program) =
    let rec findFnExpr e =
        match e with
        | Js.Compile.JsIR.EFunction fn when fn.Name = Some sourceFunctionName -> Some fn
        | Js.Compile.JsIR.EFunction _ -> None
        | Js.Compile.JsIR.EObject props -> props |> List.tryPick (snd >> findFnExpr)
        | Js.Compile.JsIR.EArray items | Js.Compile.JsIR.ESequence items -> items |> List.tryPick findFnExpr
        | Js.Compile.JsIR.ERead(b, Js.Compile.JsIR.Computed k, _) | Js.Compile.JsIR.EDelete(b, Js.Compile.JsIR.Computed k) -> findFnExpr b |> Option.orElseWith (fun () -> findFnExpr k)
        | Js.Compile.JsIR.ERead(b, _, _) | Js.Compile.JsIR.EDelete(b, _) -> findFnExpr b
        | Js.Compile.JsIR.EWrite(b, Js.Compile.JsIR.Computed k, v, _) -> findFnExpr b |> Option.orElseWith (fun () -> findFnExpr k) |> Option.orElseWith (fun () -> findFnExpr v)
        | Js.Compile.JsIR.EWrite(b, _, v, _) -> findFnExpr b |> Option.orElseWith (fun () -> findFnExpr v)
        | Js.Compile.JsIR.ECall(t, thisArg, args, _, _) -> findFnExpr t |> Option.orElseWith (fun () -> thisArg |> Option.bind findFnExpr) |> Option.orElseWith (fun () -> args |> List.tryPick findFnExpr)
        | Js.Compile.JsIR.EBuiltinCall(_, args) -> args |> List.tryPick findFnExpr
        | Js.Compile.JsIR.EAwait e | Js.Compile.JsIR.EUnary(_, e) | Js.Compile.JsIR.ETypeOf e -> findFnExpr e
        | Js.Compile.JsIR.EYield e -> e |> Option.bind findFnExpr
        | Js.Compile.JsIR.EBinary(_, a, b) | Js.Compile.JsIR.EAssign(a, b) | Js.Compile.JsIR.EInstanceOf(a, b) | Js.Compile.JsIR.EIn(a, b) -> findFnExpr a |> Option.orElseWith (fun () -> findFnExpr b)
        | Js.Compile.JsIR.EConditional(c, t, e) -> findFnExpr c |> Option.orElseWith (fun () -> findFnExpr t) |> Option.orElseWith (fun () -> findFnExpr e)
        | Js.Compile.JsIR.ELiteral _ | Js.Compile.JsIR.EVar _ | Js.Compile.JsIR.EThis | Js.Compile.JsIR.EGlobalThis -> None
    let rec findFnStmt s =
        match s with
        | Js.Compile.JsIR.SFunctionDecl(name, fn) when name = sourceFunctionName -> Some fn
        | Js.Compile.JsIR.SFunctionDecl(_, fn) -> fn.Body |> List.tryPick findFnStmt
        | Js.Compile.JsIR.SExpr e | Js.Compile.JsIR.SReturn(Some e) | Js.Compile.JsIR.SThrow e | Js.Compile.JsIR.SExportDefault e -> findFnExpr e
        | Js.Compile.JsIR.SVarDecl decls -> decls |> List.tryPick (fun d -> d.Value |> Option.bind findFnExpr)
        | Js.Compile.JsIR.SBlock body | Js.Compile.JsIR.SLabel(_, body) | Js.Compile.JsIR.SWith(_, body) -> body |> List.tryPick findFnStmt
        | Js.Compile.JsIR.SIf(c, t, e) -> findFnExpr c |> Option.orElseWith (fun () -> t |> List.tryPick findFnStmt) |> Option.orElseWith (fun () -> e |> Option.bind (List.tryPick findFnStmt))
        | Js.Compile.JsIR.STry(body, catchClause, finallyBody) -> body |> List.tryPick findFnStmt |> Option.orElseWith (fun () -> catchClause |> Option.bind (fun c -> c.Body |> List.tryPick findFnStmt)) |> Option.orElseWith (fun () -> finallyBody |> Option.bind (List.tryPick findFnStmt))
        | Js.Compile.JsIR.SSwitch(e, cases) -> findFnExpr e |> Option.orElseWith (fun () -> cases |> List.tryPick (fun c -> c.Test |> Option.bind findFnExpr |> Option.orElseWith (fun () -> c.Body |> List.tryPick findFnStmt)))
        | Js.Compile.JsIR.SLoop(_, init, cond, step, body) -> init |> Option.bind findFnStmt |> Option.orElseWith (fun () -> cond |> Option.bind findFnExpr) |> Option.orElseWith (fun () -> body |> List.tryPick findFnStmt) |> Option.orElseWith (fun () -> step |> Option.bind findFnExpr)
        | Js.Compile.JsIR.SReturn None | Js.Compile.JsIR.SBreak _ | Js.Compile.JsIR.SContinue _ | Js.Compile.JsIR.SExportNamed _ -> None
    jsir.Body |> List.tryPick findFnStmt
    |> Option.map Js.Compile.JsIRFrameState.collectFunctionResultOriginEvents
    |> Option.defaultValue []

let trySelectAwaitResumeInfo
    (functionName: string)
    (pointInfo: Js.Compile.BaselineJIT3.OsrPointInfo)
    (awaitInfos: Js.IR.Linearity.AwaitResumeInfo list) =
    let matchingAwaitInfos =
        awaitInfos
        |> List.filter (fun info ->
            match info.EnclosingFunction with
            | Some f -> Js.IR.Ident.name f = functionName
            | None -> false)
    let selected =
        match pointInfo.CanonicalPending, pointInfo.CanonicalResume with
        | Some pending, Some resume ->
            matchingAwaitInfos
            |> List.tryFind (fun info ->
                info.AwaitPendingOrigin = Some pending
                && info.AwaitResumeOrigin = Some resume
                && info.AwaitControlStack = pointInfo.CanonicalControlStack)
        | Some pending, None ->
            matchingAwaitInfos
            |> List.tryFind (fun info ->
                info.AwaitPendingOrigin = Some pending
                && info.AwaitControlStack = pointInfo.CanonicalControlStack)
        | None, _ -> None
    selected, matchingAwaitInfos

let traceAwaitResumeSelectionMiss functionName (pointInfo: Js.Compile.BaselineJIT3.OsrPointInfo) matchingAwaitInfos =
    let fmtOptOrigin = function Some o -> Js.Compile.JsIRFrameState.formatOrigin o | None -> "-"
    let fmtOrigins xs = xs |> List.map Js.Compile.JsIRFrameState.formatOrigin |> String.concat ","
    let candidates =
        matchingAwaitInfos
        |> List.map (fun (info: Js.IR.Linearity.AwaitResumeInfo) ->
            sprintf "cont=%s pending=%s resume=%s control=[%s]" (Js.IR.Ident.toLabel info.ContName) (fmtOptOrigin info.AwaitPendingOrigin) (fmtOptOrigin info.AwaitResumeOrigin) (fmtOrigins info.AwaitControlStack))
        |> String.concat "; "
    eprintfn "[blv3-osr-real-select-miss] fn=%s point=%d want pending=%s resume=%s control=[%s] candidates={%s}"
        functionName pointInfo.Id
        (pointInfo.CanonicalPending |> Option.map Js.Compile.JsIRFrameState.formatOrigin |> Option.defaultValue "-")
        (pointInfo.CanonicalResume |> Option.map Js.Compile.JsIRFrameState.formatOrigin |> Option.defaultValue "-")
        (fmtOrigins pointInfo.CanonicalControlStack)
        candidates
