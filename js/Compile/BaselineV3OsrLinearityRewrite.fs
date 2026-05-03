module Js.Compile.BaselineV3OsrLinearityRewrite

module Linearity = Js.IR.Linearity

let rec private existsExpr (predicate: Linearity.LExpr -> bool) expr =
    predicate expr ||
    match expr with
    | Linearity.LLetVal(_, _, body)
    | Linearity.LLetPrim(_, _, _, body)
    | Linearity.LLetDup(_, _, _, body)
    | Linearity.LDrop(_, body)
    | Linearity.LLetLoad(_, _, _, body)
    | Linearity.LStore(_, _, _, body)
    | Linearity.LLetAllocBox(_, _, body)
    | Linearity.LLetLoadBox(_, _, body)
    | Linearity.LStoreBox(_, _, body)
    | Linearity.LLetMakeClosure(_, _, _, body)
    | Linearity.LLetEnvGet(_, _, _, body)
    | Linearity.LLetJsPropGet(_, _, _, body)
    | Linearity.LJsPropSet(_, _, _, body)
    | Linearity.LLetJsPropGetDyn(_, _, _, body)
    | Linearity.LJsPropSetDyn(_, _, _, body)
    | Linearity.LLetJsArrayGet(_, _, _, body)
    | Linearity.LJsArraySet(_, _, _, body)
    | Linearity.LLetJsNewArray(_, _, body)
    | Linearity.LLetJsNewObject(_, _, body)
    | Linearity.LLetFuncAddr(_, _, body)
    | Linearity.LLetICGet(_, _, _, _, body)
    | Linearity.LLetAwait(_, _, _, _, body)
    | Linearity.LCall(_, _, _, body)
    | Linearity.LCallIndirect(_, _, _, body)
    | Linearity.LClosureCall(_, _, _, body) -> existsExpr predicate body
    | Linearity.LLetCont(_, _, _, contBody, body) -> existsExpr predicate contBody || existsExpr predicate body
    | Linearity.LIf(_, t, e) -> existsExpr predicate t || existsExpr predicate e
    | Linearity.LTry(body, catches, catchAll) ->
        existsExpr predicate body
        || (catches |> List.exists (fun (_, _, h) -> existsExpr predicate h))
        || (catchAll |> Option.exists (existsExpr predicate))
    | Linearity.LAppCont _ | Linearity.LThrow _ | Linearity.LRethrow _ | Linearity.LHalt _ -> false

let rec private mapExpr (rewrite: Linearity.LExpr -> Linearity.LExpr option) expr =
    let mapped =
        match expr with
        | Linearity.LLetVal(v, x, body) -> Linearity.LLetVal(v, x, mapExpr rewrite body)
        | Linearity.LLetPrim(v, p, args, body) -> Linearity.LLetPrim(v, p, args, mapExpr rewrite body)
        | Linearity.LLetDup(a, b, v, body) -> Linearity.LLetDup(a, b, v, mapExpr rewrite body)
        | Linearity.LDrop(v, body) -> Linearity.LDrop(v, mapExpr rewrite body)
        | Linearity.LLetLoad(v, w, p, body) -> Linearity.LLetLoad(v, w, p, mapExpr rewrite body)
        | Linearity.LStore(p, w, v, body) -> Linearity.LStore(p, w, v, mapExpr rewrite body)
        | Linearity.LLetAllocBox(v, init, body) -> Linearity.LLetAllocBox(v, init, mapExpr rewrite body)
        | Linearity.LLetLoadBox(v, bx, body) -> Linearity.LLetLoadBox(v, bx, mapExpr rewrite body)
        | Linearity.LStoreBox(bx, v, body) -> Linearity.LStoreBox(bx, v, mapExpr rewrite body)
        | Linearity.LLetMakeClosure(v, f, caps, body) -> Linearity.LLetMakeClosure(v, f, caps, mapExpr rewrite body)
        | Linearity.LLetEnvGet(v, env, slot, body) -> Linearity.LLetEnvGet(v, env, slot, mapExpr rewrite body)
        | Linearity.LLetJsPropGet(v, o, p, body) -> Linearity.LLetJsPropGet(v, o, p, mapExpr rewrite body)
        | Linearity.LJsPropSet(o, p, v, body) -> Linearity.LJsPropSet(o, p, v, mapExpr rewrite body)
        | Linearity.LLetJsPropGetDyn(v, o, k, body) -> Linearity.LLetJsPropGetDyn(v, o, k, mapExpr rewrite body)
        | Linearity.LJsPropSetDyn(o, k, v, body) -> Linearity.LJsPropSetDyn(o, k, v, mapExpr rewrite body)
        | Linearity.LLetJsArrayGet(v, a, i, body) -> Linearity.LLetJsArrayGet(v, a, i, mapExpr rewrite body)
        | Linearity.LJsArraySet(a, i, v, body) -> Linearity.LJsArraySet(a, i, v, mapExpr rewrite body)
        | Linearity.LLetJsNewArray(v, elems, body) -> Linearity.LLetJsNewArray(v, elems, mapExpr rewrite body)
        | Linearity.LLetJsNewObject(v, props, body) -> Linearity.LLetJsNewObject(v, props, mapExpr rewrite body)
        | Linearity.LLetFuncAddr(v, f, body) -> Linearity.LLetFuncAddr(v, f, mapExpr rewrite body)
        | Linearity.LLetICGet(v, o, h, ic, body) -> Linearity.LLetICGet(v, o, h, ic, mapExpr rewrite body)
        | Linearity.LLetAwait(v, p, ap, k, body) -> Linearity.LLetAwait(v, p, ap, k, mapExpr rewrite body)
        | Linearity.LCall(v, f, args, body) -> Linearity.LCall(v, f, args, mapExpr rewrite body)
        | Linearity.LCallIndirect(v, f, args, body) -> Linearity.LCallIndirect(v, f, args, mapExpr rewrite body)
        | Linearity.LClosureCall(v, f, args, body) -> Linearity.LClosureCall(v, f, args, mapExpr rewrite body)
        | Linearity.LLetCont(n, ps, k, contBody, body) -> Linearity.LLetCont(n, ps, k, mapExpr rewrite contBody, mapExpr rewrite body)
        | Linearity.LIf(c, t, e) -> Linearity.LIf(c, mapExpr rewrite t, mapExpr rewrite e)
        | Linearity.LTry(body, catches, catchAll) ->
            Linearity.LTry(
                mapExpr rewrite body,
                catches |> List.map (fun (tag, ps, h) -> tag, ps, mapExpr rewrite h),
                catchAll |> Option.map (mapExpr rewrite))
        | e -> e
    rewrite mapped |> Option.defaultValue mapped

let private mapProgram rewrite (prog: Linearity.LProgram) =
    { prog with
        Functions = prog.Functions |> List.map (fun f -> { f with Body = mapExpr rewrite f.Body })
        Main = mapExpr rewrite prog.Main }

let targetContUsesGlobalThis (contName: Js.IR.Ident.Ident) (prog: Linearity.LProgram) =
    let isGlobalThisLoad = function
        | Linearity.LLetPrim(_, Linearity.LBuiltin "load_global_this", [], _) -> true
        | _ -> false
    let isTargetContWithGlobalThis = function
        | Linearity.LLetCont(name, _, Linearity.AwaitResume, contBody, _) when name = contName -> existsExpr isGlobalThisLoad contBody
        | _ -> false
    (prog.Functions |> List.exists (fun f -> existsExpr isTargetContWithGlobalThis f.Body)) || existsExpr isTargetContWithGlobalThis prog.Main

let private maxEnvGetSlot expr =
    let rec loop expr =
        let here =
            match expr with
            | Linearity.LLetEnvGet(_, _, slot, _) -> slot
            | _ -> -1
        let childMax =
            match expr with
            | Linearity.LLetVal(_, _, body)
            | Linearity.LLetPrim(_, _, _, body)
            | Linearity.LLetDup(_, _, _, body)
            | Linearity.LDrop(_, body)
            | Linearity.LLetLoad(_, _, _, body)
            | Linearity.LStore(_, _, _, body)
            | Linearity.LLetAllocBox(_, _, body)
            | Linearity.LLetLoadBox(_, _, body)
            | Linearity.LStoreBox(_, _, body)
            | Linearity.LLetMakeClosure(_, _, _, body)
            | Linearity.LLetEnvGet(_, _, _, body)
            | Linearity.LLetJsPropGet(_, _, _, body)
            | Linearity.LJsPropSet(_, _, _, body)
            | Linearity.LLetJsPropGetDyn(_, _, _, body)
            | Linearity.LJsPropSetDyn(_, _, _, body)
            | Linearity.LLetJsArrayGet(_, _, _, body)
            | Linearity.LJsArraySet(_, _, _, body)
            | Linearity.LLetJsNewArray(_, _, body)
            | Linearity.LLetJsNewObject(_, _, body)
            | Linearity.LLetFuncAddr(_, _, body)
            | Linearity.LLetICGet(_, _, _, _, body)
            | Linearity.LLetAwait(_, _, _, _, body)
            | Linearity.LCall(_, _, _, body)
            | Linearity.LCallIndirect(_, _, _, body)
            | Linearity.LClosureCall(_, _, _, body) -> loop body
            | Linearity.LLetCont(_, _, _, contBody, body) -> max (loop contBody) (loop body)
            | Linearity.LIf(_, t, e) -> max (loop t) (loop e)
            | Linearity.LTry(body, catches, catchAll) ->
                let catchMax = catches |> List.fold (fun m (_, _, h) -> max m (loop h)) -1
                max (max (loop body) catchMax) (catchAll |> Option.map loop |> Option.defaultValue -1)
            | Linearity.LAppCont _ | Linearity.LThrow _ | Linearity.LRethrow _ | Linearity.LHalt _ -> -1
        max here childMax
    loop expr

let private rewriteGlobalThisLoads envParam extraSlot expr =
    mapExpr
        (function
        | Linearity.LLetPrim(v, Linearity.LBuiltin "load_global_this", [], body) ->
            Some(Linearity.LLetEnvGet(v, envParam, extraSlot, body))
        | _ -> None)
        expr

let closeOverDirectCalls (needed: Set<string>) (prog: Linearity.LProgram) =
    let bodies = System.Collections.Generic.Dictionary<string, Linearity.LExpr>()
    let directCallsInExpr expr =
        let labels = System.Collections.Generic.HashSet<string>()
        existsExpr
            (function
            | Linearity.LCall(_, func, _, _) ->
                labels.Add(Js.IR.Ident.toLabel func) |> ignore
                false
            | _ -> false)
            expr
        |> ignore
        labels |> Seq.toList
    let rec collectBodies expr =
        match expr with
        | Linearity.LLetCont(name, _, _, contBody, body) ->
            bodies.[Js.IR.Ident.toLabel name] <- contBody
            collectBodies contBody
            collectBodies body
        | Linearity.LLetVal(_, _, body)
        | Linearity.LLetPrim(_, _, _, body)
        | Linearity.LLetDup(_, _, _, body)
        | Linearity.LDrop(_, body)
        | Linearity.LLetLoad(_, _, _, body)
        | Linearity.LStore(_, _, _, body)
        | Linearity.LLetAllocBox(_, _, body)
        | Linearity.LLetLoadBox(_, _, body)
        | Linearity.LStoreBox(_, _, body)
        | Linearity.LLetMakeClosure(_, _, _, body)
        | Linearity.LLetEnvGet(_, _, _, body)
        | Linearity.LLetJsPropGet(_, _, _, body)
        | Linearity.LJsPropSet(_, _, _, body)
        | Linearity.LLetJsPropGetDyn(_, _, _, body)
        | Linearity.LJsPropSetDyn(_, _, _, body)
        | Linearity.LLetJsArrayGet(_, _, _, body)
        | Linearity.LJsArraySet(_, _, _, body)
        | Linearity.LLetJsNewArray(_, _, body)
        | Linearity.LLetJsNewObject(_, _, body)
        | Linearity.LLetFuncAddr(_, _, body)
        | Linearity.LLetICGet(_, _, _, _, body)
        | Linearity.LLetAwait(_, _, _, _, body)
        | Linearity.LCall(_, _, _, body)
        | Linearity.LCallIndirect(_, _, _, body)
        | Linearity.LClosureCall(_, _, _, body) -> collectBodies body
        | Linearity.LIf(_, t, e) -> collectBodies t; collectBodies e
        | Linearity.LTry(body, catches, catchAll) ->
            collectBodies body
            catches |> List.iter (fun (_, _, h) -> collectBodies h)
            catchAll |> Option.iter collectBodies
        | Linearity.LAppCont _ | Linearity.LThrow _ | Linearity.LRethrow _ | Linearity.LHalt _ -> ()
    for f in prog.Functions do
        let label = Js.IR.Ident.toLabel f.Name
        bodies.[label] <- f.Body
        collectBodies f.Body
    collectBodies prog.Main
    let rec loop needed =
        let expanded =
            needed
            |> Seq.fold (fun acc label ->
                match bodies.TryGetValue label with
                | true, body -> directCallsInExpr body |> List.fold (fun s l -> if bodies.ContainsKey l then Set.add l s else s) acc
                | _ -> acc) needed
        if expanded = needed then needed else loop expanded
    loop needed

let rewriteThrowsToOsrMarkers (throwMarkerBits: int64) (prog: Linearity.LProgram) =
    mapProgram
        (function
        | Linearity.LThrow(_, value :: _) ->
            let arr = Js.IR.Ident.gen "osrThrow"
            Some(Linearity.LLetJsNewArray(arr, [Linearity.LConst throwMarkerBits; value], Linearity.LHalt(Linearity.LVar arr)))
        | Linearity.LThrow _ ->
            let arr = Js.IR.Ident.gen "osrThrow"
            Some(Linearity.LLetJsNewArray(arr, [Linearity.LConst throwMarkerBits; Linearity.LConst(int64 Js.Value.Tagged.jsUndefined)], Linearity.LHalt(Linearity.LVar arr)))
        | _ -> None)
        prog

let propagateAlwaysThrowMarkerDirectCalls (throwMarkerBits: int64) (prog: Linearity.LProgram) =
    let contBodies = System.Collections.Generic.Dictionary<string, Linearity.LExpr>()
    let rec collectContBodies expr =
        match expr with
        | Linearity.LLetCont(name, _, _, contBody, body) ->
            contBodies.[Js.IR.Ident.toLabel name] <- contBody
            collectContBodies contBody
            collectContBodies body
        | Linearity.LLetVal(_, _, body)
        | Linearity.LLetPrim(_, _, _, body)
        | Linearity.LLetDup(_, _, _, body)
        | Linearity.LDrop(_, body)
        | Linearity.LLetLoad(_, _, _, body)
        | Linearity.LStore(_, _, _, body)
        | Linearity.LLetAllocBox(_, _, body)
        | Linearity.LLetLoadBox(_, _, body)
        | Linearity.LStoreBox(_, _, body)
        | Linearity.LLetMakeClosure(_, _, _, body)
        | Linearity.LLetEnvGet(_, _, _, body)
        | Linearity.LLetJsPropGet(_, _, _, body)
        | Linearity.LJsPropSet(_, _, _, body)
        | Linearity.LLetJsPropGetDyn(_, _, _, body)
        | Linearity.LJsPropSetDyn(_, _, _, body)
        | Linearity.LLetJsArrayGet(_, _, _, body)
        | Linearity.LJsArraySet(_, _, _, body)
        | Linearity.LLetJsNewArray(_, _, body)
        | Linearity.LLetJsNewObject(_, _, body)
        | Linearity.LLetFuncAddr(_, _, body)
        | Linearity.LLetICGet(_, _, _, _, body)
        | Linearity.LLetAwait(_, _, _, _, body)
        | Linearity.LCall(_, _, _, body)
        | Linearity.LCallIndirect(_, _, _, body)
        | Linearity.LClosureCall(_, _, _, body) -> collectContBodies body
        | Linearity.LIf(_, t, e) -> collectContBodies t; collectContBodies e
        | Linearity.LTry(body, catches, catchAll) ->
            collectContBodies body
            catches |> List.iter (fun (_, _, h) -> collectContBodies h)
            catchAll |> Option.iter collectContBodies
        | Linearity.LAppCont _ | Linearity.LThrow _ | Linearity.LRethrow _ | Linearity.LHalt _ -> ()
    for f in prog.Functions do collectContBodies f.Body
    collectContBodies prog.Main

    let rec continuationPathInvokesClosure seen expr =
        match expr with
        | Linearity.LClosureCall _ -> true
        | Linearity.LAppCont(cont, _) ->
            let label = Js.IR.Ident.toLabel cont
            if Set.contains label seen then false
            else
                match contBodies.TryGetValue label with
                | true, body -> continuationPathInvokesClosure (Set.add label seen) body
                | _ -> false
        | Linearity.LLetVal(_, _, body)
        | Linearity.LLetPrim(_, _, _, body)
        | Linearity.LLetDup(_, _, _, body)
        | Linearity.LDrop(_, body)
        | Linearity.LLetLoad(_, _, _, body)
        | Linearity.LStore(_, _, _, body)
        | Linearity.LLetAllocBox(_, _, body)
        | Linearity.LLetLoadBox(_, _, body)
        | Linearity.LStoreBox(_, _, body)
        | Linearity.LLetMakeClosure(_, _, _, body)
        | Linearity.LLetEnvGet(_, _, _, body)
        | Linearity.LLetJsPropGet(_, _, _, body)
        | Linearity.LJsPropSet(_, _, _, body)
        | Linearity.LLetJsPropGetDyn(_, _, _, body)
        | Linearity.LJsPropSetDyn(_, _, _, body)
        | Linearity.LLetJsArrayGet(_, _, _, body)
        | Linearity.LJsArraySet(_, _, _, body)
        | Linearity.LLetJsNewArray(_, _, body)
        | Linearity.LLetJsNewObject(_, _, body)
        | Linearity.LLetFuncAddr(_, _, body)
        | Linearity.LLetICGet(_, _, _, _, body)
        | Linearity.LLetAwait(_, _, _, _, body)
        | Linearity.LCall(_, _, _, body)
        | Linearity.LCallIndirect(_, _, _, body) -> continuationPathInvokesClosure seen body
        | Linearity.LLetCont(_, _, _, contBody, body) -> continuationPathInvokesClosure seen contBody || continuationPathInvokesClosure seen body
        | Linearity.LIf(_, t, e) -> continuationPathInvokesClosure seen t || continuationPathInvokesClosure seen e
        | Linearity.LTry(body, catches, catchAll) ->
            continuationPathInvokesClosure seen body
            || (catches |> List.exists (fun (_, _, h) -> continuationPathInvokesClosure seen h))
            || (catchAll |> Option.exists (continuationPathInvokesClosure seen))
        | Linearity.LThrow _ | Linearity.LRethrow _ | Linearity.LHalt _ -> false

    let rec alwaysThrowMarker = function
        | Linearity.LLetJsNewArray(arr, [Linearity.LConst marker; _], Linearity.LHalt(Linearity.LVar result)) when marker = throwMarkerBits && arr = result -> true
        | Linearity.LLetVal(_, _, body)
        | Linearity.LLetPrim(_, _, _, body)
        | Linearity.LLetDup(_, _, _, body)
        | Linearity.LDrop(_, body)
        | Linearity.LLetLoad(_, _, _, body)
        | Linearity.LStore(_, _, _, body)
        | Linearity.LLetAllocBox(_, _, body)
        | Linearity.LLetLoadBox(_, _, body)
        | Linearity.LStoreBox(_, _, body)
        | Linearity.LLetMakeClosure(_, _, _, body)
        | Linearity.LLetEnvGet(_, _, _, body)
        | Linearity.LLetJsPropGet(_, _, _, body)
        | Linearity.LJsPropSet(_, _, _, body)
        | Linearity.LLetJsPropGetDyn(_, _, _, body)
        | Linearity.LJsPropSetDyn(_, _, _, body)
        | Linearity.LLetJsArrayGet(_, _, _, body)
        | Linearity.LJsArraySet(_, _, _, body)
        | Linearity.LLetJsNewArray(_, _, body)
        | Linearity.LLetJsNewObject(_, _, body)
        | Linearity.LLetFuncAddr(_, _, body)
        | Linearity.LLetICGet(_, _, _, _, body)
        | Linearity.LLetAwait(_, _, _, _, body)
        | Linearity.LCall(_, _, _, body)
        | Linearity.LCallIndirect(_, _, _, body)
        | Linearity.LClosureCall(_, _, _, body) -> alwaysThrowMarker body
        | Linearity.LIf(_, t, e) -> alwaysThrowMarker t && alwaysThrowMarker e
        | Linearity.LTry(body, catches, catchAll) ->
            alwaysThrowMarker body
            && (catches |> List.forall (fun (_, _, h) -> alwaysThrowMarker h))
            && (catchAll |> Option.forall alwaysThrowMarker)
        | _ -> false
    let throwFns =
        prog.Functions
        |> List.choose (fun f -> if alwaysThrowMarker f.Body then Some(Js.IR.Ident.toLabel f.Name) else None)
        |> Set.ofList
    mapProgram
        (function
        | Linearity.LCall(v, f, args, body) when Set.contains (Js.IR.Ident.toLabel f) throwFns && not (continuationPathInvokesClosure Set.empty body) ->
            Some(Linearity.LCall(v, f, args, Linearity.LHalt(Linearity.LVar v)))
        | _ -> None)
        prog

let rewriteFunctionGlobalThisLoadsToThisParam (prog: Linearity.LProgram) =
    { prog with
        Functions =
            prog.Functions
            |> List.map (fun f ->
                match f.HasThisParam, f.Params with
                | true, thisParam :: _ ->
                    let body =
                        mapExpr
                            (function
                            | Linearity.LLetPrim(v, Linearity.LBuiltin "load_global_this", [], body) ->
                                Some(Linearity.LLetVal(v, Linearity.LVar thisParam, body))
                            | _ -> None)
                            f.Body
                    { f with Body = body }
                | _ -> f) }

let rewriteTargetContGlobalThis (contName: Js.IR.Ident.Ident) (captureId: Js.IR.Ident.Ident) (prog: Linearity.LProgram) =
    mapProgram
        (function
        | Linearity.LLetCont(name, pars, Linearity.AwaitResume, contBody, body) when name = contName ->
            let extraSlot = maxEnvGetSlot contBody + 1
            let contBody' =
                match pars with
                | envParam :: _ -> rewriteGlobalThisLoads envParam extraSlot contBody
                | [] -> contBody
            Some(Linearity.LLetCont(name, pars, Linearity.AwaitResume, contBody', body))
        | Linearity.LLetMakeClosure(v, f, caps, body) when f = contName ->
            Some(Linearity.LLetPrim(
                captureId,
                Linearity.LBuiltin "load_global_this",
                [],
                Linearity.LLetMakeClosure(v, f, caps @ [Linearity.LVar captureId], body)))
        | _ -> None)
        prog
