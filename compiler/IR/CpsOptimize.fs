/// Source-independent optimizations over the CPS IR.
module Js.IR.CpsOptimize

open Js.IR.Ident
open Js.IR.Types
open Js.IR.CpsConvert

type ProgramMetrics = {
    Nodes: int64
    Continuations: int64
}

type OptimizeStats = {
    Before: ProgramMetrics
    After: ProgramMetrics
    FixedPointIterations: int
    AdminContinuationsRemoved: int64
    ContinuationsForwarded: int64
    ContinuationAppsRetargeted: int64
    ContinuationsInlined: int64
    ContinuationBetaSubstitutions: int64
    ContinuationsMultiInlined: int64
    ContinuationMultiBetaSubstitutions: int64
    ContinuationParamsRemoved: int64
    ContinuationArgsRemoved: int64
    ContinuationsRemoved: int64
    LetBindingsRemoved: int64
    PrimitiveBindingsRemoved: int64
    BranchesFolded: int64
}

type OptimizeOptions = {
    AdminContinuations: bool
    ForwardContinuations: bool
    InlineSingleUseContinuations: bool
    InlineSmallMultiUseContinuations: bool
    PruneContinuationParams: bool
    Cleanup: bool
    FoldConstantBranches: bool
    PurePrimitiveDce: bool
    RemoveUnusedContinuations: bool
    MaxIterations: int
    MaxInlineNodes: int64
    MaxMultiInlineNodes: int64
    MaxMultiInlineTotalNodes: int64
    MaxMultiInlineUses: int
}

type private PassStats = {
    AdminContinuationsRemoved: int64
    ContinuationsForwarded: int64
    ContinuationAppsRetargeted: int64
    ContinuationsInlined: int64
    ContinuationBetaSubstitutions: int64
    ContinuationsMultiInlined: int64
    ContinuationMultiBetaSubstitutions: int64
    ContinuationParamsRemoved: int64
    ContinuationArgsRemoved: int64
    ContinuationsRemoved: int64
    LetBindingsRemoved: int64
    PrimitiveBindingsRemoved: int64
    BranchesFolded: int64
}

let private emptyPassStats = {
    AdminContinuationsRemoved = 0L
    ContinuationsForwarded = 0L
    ContinuationAppsRetargeted = 0L
    ContinuationsInlined = 0L
    ContinuationBetaSubstitutions = 0L
    ContinuationsMultiInlined = 0L
    ContinuationMultiBetaSubstitutions = 0L
    ContinuationParamsRemoved = 0L
    ContinuationArgsRemoved = 0L
    ContinuationsRemoved = 0L
    LetBindingsRemoved = 0L
    PrimitiveBindingsRemoved = 0L
    BranchesFolded = 0L
}

let private tryRawBoolLiteral =
    function
    | 0L -> Some false
    | 1L -> Some true
    | _ -> None

let private tryJsBoolLiteral =
    function
    | n when n = Tag.False -> Some false
    | n when n = Tag.True -> Some true
    | _ -> None

let private addPassStats a b = {
    AdminContinuationsRemoved = a.AdminContinuationsRemoved + b.AdminContinuationsRemoved
    ContinuationsForwarded = a.ContinuationsForwarded + b.ContinuationsForwarded
    ContinuationAppsRetargeted = a.ContinuationAppsRetargeted + b.ContinuationAppsRetargeted
    ContinuationsInlined = a.ContinuationsInlined + b.ContinuationsInlined
    ContinuationBetaSubstitutions = a.ContinuationBetaSubstitutions + b.ContinuationBetaSubstitutions
    ContinuationsMultiInlined = a.ContinuationsMultiInlined + b.ContinuationsMultiInlined
    ContinuationMultiBetaSubstitutions = a.ContinuationMultiBetaSubstitutions + b.ContinuationMultiBetaSubstitutions
    ContinuationParamsRemoved = a.ContinuationParamsRemoved + b.ContinuationParamsRemoved
    ContinuationArgsRemoved = a.ContinuationArgsRemoved + b.ContinuationArgsRemoved
    ContinuationsRemoved = a.ContinuationsRemoved + b.ContinuationsRemoved
    LetBindingsRemoved = a.LetBindingsRemoved + b.LetBindingsRemoved
    PrimitiveBindingsRemoved = a.PrimitiveBindingsRemoved + b.PrimitiveBindingsRemoved
    BranchesFolded = a.BranchesFolded + b.BranchesFolded
}

let private passStatsChanged s =
    s.AdminContinuationsRemoved <> 0L
    || s.ContinuationsForwarded <> 0L
    || s.ContinuationAppsRetargeted <> 0L
    || s.ContinuationsInlined <> 0L
    || s.ContinuationBetaSubstitutions <> 0L
    || s.ContinuationsMultiInlined <> 0L
    || s.ContinuationMultiBetaSubstitutions <> 0L
    || s.ContinuationParamsRemoved <> 0L
    || s.ContinuationArgsRemoved <> 0L
    || s.ContinuationsRemoved <> 0L
    || s.LetBindingsRemoved <> 0L
    || s.PrimitiveBindingsRemoved <> 0L
    || s.BranchesFolded <> 0L

let private continuationTopologyChanged s =
    s.AdminContinuationsRemoved <> 0L
    || s.ContinuationsForwarded <> 0L
    || s.ContinuationAppsRetargeted <> 0L
    || s.ContinuationsInlined <> 0L
    || s.ContinuationBetaSubstitutions <> 0L
    || s.ContinuationsMultiInlined <> 0L
    || s.ContinuationMultiBetaSubstitutions <> 0L
    || s.ContinuationsRemoved <> 0L

let private residualCleanupProgress s =
    s.ContinuationParamsRemoved
    + s.ContinuationArgsRemoved
    + s.LetBindingsRemoved
    + s.PrimitiveBindingsRemoved
    + s.BranchesFolded

let private minResidualIterationProgress () =
    match System.Int64.TryParse(System.Environment.GetEnvironmentVariable("JS_CPS_OPT_MIN_ITERATION_PROGRESS")) with
    | true, n when n >= 0L -> n
    | _ -> 32L

let private shouldContinueIteration minResidualProgress iterationStats =
    passStatsChanged iterationStats
    && (continuationTopologyChanged iterationStats
        || residualCleanupProgress iterationStats >= minResidualProgress)

let private valueUses name =
    function
    | CpsConst _ -> false
    | CpsVar v -> v = name

let private valuesUse name values =
    values |> List.exists (valueUses name)

let private recExprUsesContOrValue (name: Ident) (expr: CpsExpr) =
    let rec go e =
        match e with
        | CpsLetVal(v, value, body) ->
            valueUses name value || (v <> name && go body)
        | CpsLetPrim(v, _, args, body) ->
            valuesUse name args || (v <> name && go body)
        | CpsLetLoad(v, _, ptr, body) ->
            valueUses name ptr || (v <> name && go body)
        | CpsStore(_, ptr, value, body) ->
            valueUses name ptr || valueUses name value || go body
        | CpsLetAllocBox(v, initial, body) ->
            valueUses name initial || (v <> name && go body)
        | CpsLetLoadBox(v, box, body) ->
            valueUses name box || (v <> name && go body)
        | CpsStoreBox(box, value, body) ->
            valueUses name box || valueUses name value || go body
        | CpsLetMakeClosure(v, funcName, captures, body) ->
            funcName = name || valuesUse name captures || (v <> name && go body)
        | CpsLetEnvGet(v, _, body) ->
            v <> name && go body
        | CpsLetJsPropGet(v, obj, _, body) ->
            valueUses name obj || (v <> name && go body)
        | CpsJsPropSet(obj, _, value, body) ->
            valueUses name obj || valueUses name value || go body
        | CpsLetJsPropGetDyn(v, obj, key, body) ->
            valueUses name obj || valueUses name key || (v <> name && go body)
        | CpsJsPropSetDyn(obj, key, value, body) ->
            valueUses name obj || valueUses name key || valueUses name value || go body
        | CpsLetJsArrayGet(v, arr, idx, body) ->
            valueUses name arr || valueUses name idx || (v <> name && go body)
        | CpsJsArraySet(arr, idx, value, body) ->
            valueUses name arr || valueUses name idx || valueUses name value || go body
        | CpsLetJsNewArray(v, elems, body) ->
            valuesUse name elems || (v <> name && go body)
        | CpsLetJsNewObject(v, props, body) ->
            (props |> List.exists (snd >> valueUses name)) || (v <> name && go body)
        | CpsLetFuncAddr(v, funcName, body) ->
            funcName = name || (v <> name && go body)
        | CpsLetICGet(v, obj, _, _, body) ->
            valueUses name obj || (v <> name && go body)
        | CpsPushCatch(handler, body) ->
            handler = name || go body
        | CpsPopCatch body ->
            go body
        | CpsLetCont(k, pars, _, contBody, body) ->
            (k <> name && go body)
            || (k <> name && not (List.contains name pars) && go contBody)
        | CpsAppCont(k, args) ->
            k = name || valuesUse name args
        | CpsIfJsBool(cond, thn, els)
        | CpsIfRawBool(cond, thn, els) ->
            valueUses name cond || go thn || go els
        | CpsAppFun(func, args, cont) ->
            func = name || cont = name || valuesUse name args
        | CpsAppFunIndirect(addr, args, cont) ->
            valueUses name addr || cont = name || valuesUse name args
        | CpsAppJsFun(func, args, cont) ->
            func = name || cont = name || valuesUse name args
        | CpsAppJsFunIndirect(addr, args, cont) ->
            valueUses name addr || cont = name || valuesUse name args
        | CpsAppJsClosure(closure, args, cont) ->
            valueUses name closure || cont = name || valuesUse name args
        | CpsAppInternalClosure(closure, args, cont) ->
            valueUses name closure || cont = name || valuesUse name args
        | CpsAppFSharpClosure(closure, args, cont) ->
            valueUses name closure || cont = name || valuesUse name args
        | CpsTry(body, catches, catchAll) ->
            go body
            || (catches |> List.exists (fun (_, pars, h) -> not (List.contains name pars) && go h))
            || (catchAll |> Option.exists go)
        | CpsThrow(_, payload) ->
            valuesUse name payload
        | CpsRethrow _ ->
            false
        | CpsLetRec(funs, body) ->
            let funNames = funs |> List.map _.Name
            let inBody = not (List.contains name funNames) && go body
            let inFuns =
                funs
                |> List.exists (fun f ->
                    f.Name <> name && not (List.contains name f.Params) && go f.Body)
            inBody || inFuns
        | CpsHalt v ->
            valueUses name v
    go expr

let measureExpr (expr: CpsExpr) : ProgramMetrics =
    let mutable nodes = 0L
    let mutable continuations = 0L
    let work = System.Collections.Generic.Stack<CpsExpr>()
    work.Push expr
    while work.Count > 0 do
        nodes <- nodes + 1L
        match work.Pop() with
        | CpsLetCont(_, _, _, contBody, body) ->
            continuations <- continuations + 1L
            work.Push body
            work.Push contBody
        | CpsLetVal(_, _, body)
        | CpsLetPrim(_, _, _, body)
        | CpsLetLoad(_, _, _, body)
        | CpsStore(_, _, _, body)
        | CpsLetAllocBox(_, _, body)
        | CpsLetLoadBox(_, _, body)
        | CpsStoreBox(_, _, body)
        | CpsLetMakeClosure(_, _, _, body)
        | CpsLetEnvGet(_, _, body)
        | CpsLetJsPropGet(_, _, _, body)
        | CpsJsPropSet(_, _, _, body)
        | CpsLetJsPropGetDyn(_, _, _, body)
        | CpsJsPropSetDyn(_, _, _, body)
        | CpsLetJsArrayGet(_, _, _, body)
        | CpsJsArraySet(_, _, _, body)
        | CpsLetJsNewArray(_, _, body)
        | CpsLetJsNewObject(_, _, body)
        | CpsLetFuncAddr(_, _, body)
        | CpsLetICGet(_, _, _, _, body)
        | CpsPushCatch(_, body)
        | CpsPopCatch body ->
            work.Push body
        | CpsIfJsBool(_, thn, els)
        | CpsIfRawBool(_, thn, els) ->
            work.Push thn
            work.Push els
        | CpsTry(body, catches, catchAll) ->
            work.Push body
            catches |> List.iter (fun (_, _, h) -> work.Push h)
            catchAll |> Option.iter work.Push
        | CpsLetRec(funs, body) ->
            work.Push body
            funs |> List.iter (fun f -> work.Push f.Body)
        | CpsAppFun _
        | CpsAppFunIndirect _
        | CpsAppJsFun _
        | CpsAppJsFunIndirect _
        | CpsAppJsClosure _
        | CpsAppInternalClosure _
        | CpsAppFSharpClosure _
        | CpsAppCont _
        | CpsThrow _
        | CpsRethrow _
        | CpsHalt _ ->
            ()
    { Nodes = nodes; Continuations = continuations }

let measureProgram (program: CpsProgram) : ProgramMetrics =
    let main = measureExpr program.Main
    let funs =
        program.Functions
        |> List.map (fun f -> measureExpr f.Body)
        |> List.fold (fun acc m ->
            { Nodes = acc.Nodes + m.Nodes
              Continuations = acc.Continuations + m.Continuations }) { Nodes = 0L; Continuations = 0L }
    { Nodes = main.Nodes + funs.Nodes
      Continuations = main.Continuations + funs.Continuations }

let private isAdminSafe name contBody =
    not (recExprUsesContOrValue name contBody)

let private collectContinuationSelfUses (expr: CpsExpr) =
    let active = System.Collections.Generic.HashSet<Ident>()
    let selfUses = System.Collections.Generic.HashSet<Ident>()

    let markIdent name =
        if active.Contains name then
            selfUses.Add name |> ignore

    let markValue = function
        | CpsConst _ -> ()
        | CpsVar v -> markIdent v

    let markValues values =
        values |> List.iter markValue

    let withInactive name f =
        let wasActive = active.Remove name
        try
            f()
        finally
            if wasActive then
                active.Add name |> ignore

    let withInactiveMany names f =
        let removed =
            names
            |> List.choose (fun name ->
                if active.Remove name then Some name else None)
        try
            f()
        finally
            removed |> List.iter (fun name -> active.Add name |> ignore)

    let withActive name f =
        let added = active.Add name
        try
            f()
        finally
            if added then
                active.Remove name |> ignore

    let rec go e =
        match e with
        | CpsLetVal(v, value, body) ->
            markValue value
            withInactive v (fun () -> go body)
        | CpsLetPrim(v, _, args, body) ->
            markValues args
            withInactive v (fun () -> go body)
        | CpsLetLoad(v, _, ptr, body) ->
            markValue ptr
            withInactive v (fun () -> go body)
        | CpsStore(_, ptr, value, body) ->
            markValue ptr
            markValue value
            go body
        | CpsLetAllocBox(v, initial, body) ->
            markValue initial
            withInactive v (fun () -> go body)
        | CpsLetLoadBox(v, box, body) ->
            markValue box
            withInactive v (fun () -> go body)
        | CpsStoreBox(box, value, body) ->
            markValue box
            markValue value
            go body
        | CpsLetMakeClosure(v, funcName, captures, body) ->
            markIdent funcName
            markValues captures
            withInactive v (fun () -> go body)
        | CpsLetEnvGet(v, _, body) ->
            withInactive v (fun () -> go body)
        | CpsLetJsPropGet(v, obj, _, body) ->
            markValue obj
            withInactive v (fun () -> go body)
        | CpsJsPropSet(obj, _, value, body) ->
            markValue obj
            markValue value
            go body
        | CpsLetJsPropGetDyn(v, obj, key, body) ->
            markValue obj
            markValue key
            withInactive v (fun () -> go body)
        | CpsJsPropSetDyn(obj, key, value, body) ->
            markValue obj
            markValue key
            markValue value
            go body
        | CpsLetJsArrayGet(v, arr, idx, body) ->
            markValue arr
            markValue idx
            withInactive v (fun () -> go body)
        | CpsJsArraySet(arr, idx, value, body) ->
            markValue arr
            markValue idx
            markValue value
            go body
        | CpsLetJsNewArray(v, elems, body) ->
            markValues elems
            withInactive v (fun () -> go body)
        | CpsLetJsNewObject(v, props, body) ->
            props |> List.iter (snd >> markValue)
            withInactive v (fun () -> go body)
        | CpsLetFuncAddr(v, funcName, body) ->
            markIdent funcName
            withInactive v (fun () -> go body)
        | CpsLetICGet(v, obj, _, _, body) ->
            markValue obj
            withInactive v (fun () -> go body)
        | CpsPushCatch(handler, body) ->
            markIdent handler
            go body
        | CpsPopCatch body ->
            go body
        | CpsLetCont(name, pars, _, contBody, body) ->
            withActive name (fun () -> withInactiveMany pars (fun () -> go contBody))
            go body
        | CpsAppCont(k, args) ->
            markIdent k
            markValues args
        | CpsIfJsBool(cond, thn, els)
        | CpsIfRawBool(cond, thn, els) ->
            markValue cond
            go thn
            go els
        | CpsAppFun(func, args, cont) ->
            markIdent func
            markIdent cont
            markValues args
        | CpsAppFunIndirect(addr, args, cont) ->
            markValue addr
            markIdent cont
            markValues args
        | CpsAppJsFun(func, args, cont) ->
            markIdent func
            markIdent cont
            markValues args
        | CpsAppJsFunIndirect(addr, args, cont) ->
            markValue addr
            markIdent cont
            markValues args
        | CpsAppJsClosure(closure, args, cont) ->
            markValue closure
            markIdent cont
            markValues args
        | CpsAppInternalClosure(closure, args, cont) ->
            markValue closure
            markIdent cont
            markValues args
        | CpsAppFSharpClosure(closure, args, cont) ->
            markValue closure
            markIdent cont
            markValues args
        | CpsTry(body, catches, catchAll) ->
            go body
            catches |> List.iter (fun (_, pars, h) -> withInactiveMany pars (fun () -> go h))
            catchAll |> Option.iter go
        | CpsThrow(_, payload) ->
            markValues payload
        | CpsRethrow _ ->
            ()
        | CpsLetRec(funs, body) ->
            let funNames = funs |> List.map _.Name
            withInactiveMany funNames (fun () -> go body)
            funs |> List.iter (fun f -> withInactiveMany (f.Name :: f.Params) (fun () -> go f.Body))
        | CpsHalt v ->
            markValue v

    go expr
    selfUses

let private tryRewriteAdminCont name pars kind contBody body adminSafe =
    match kind, pars, body with
    | OneShot, [p], CpsLetVal(v, value, CpsAppCont(k, [CpsVar arg]))
        when k = name && v = p && arg = p && adminSafe ->
        Some(CpsLetVal(v, value, contBody))
    | OneShot, [p], CpsLetPrim(v, prim, args, CpsAppCont(k, [CpsVar arg]))
        when k = name && v = p && arg = p && adminSafe ->
        Some(CpsLetPrim(v, prim, args, contBody))
    | OneShot, [p], CpsLetLoad(v, width, ptr, CpsAppCont(k, [CpsVar arg]))
        when k = name && v = p && arg = p && adminSafe ->
        Some(CpsLetLoad(v, width, ptr, contBody))
    | OneShot, [p], CpsLetAllocBox(v, initial, CpsAppCont(k, [CpsVar arg]))
        when k = name && v = p && arg = p && adminSafe ->
        Some(CpsLetAllocBox(v, initial, contBody))
    | OneShot, [p], CpsLetLoadBox(v, box, CpsAppCont(k, [CpsVar arg]))
        when k = name && v = p && arg = p && adminSafe ->
        Some(CpsLetLoadBox(v, box, contBody))
    | OneShot, [p], CpsLetMakeClosure(v, funcName, captures, CpsAppCont(k, [CpsVar arg]))
        when k = name && v = p && arg = p && adminSafe ->
        Some(CpsLetMakeClosure(v, funcName, captures, contBody))
    | OneShot, [p], CpsLetEnvGet(v, slot, CpsAppCont(k, [CpsVar arg]))
        when k = name && v = p && arg = p && adminSafe ->
        Some(CpsLetEnvGet(v, slot, contBody))
    | OneShot, [p], CpsLetJsPropGet(v, obj, prop, CpsAppCont(k, [CpsVar arg]))
        when k = name && v = p && arg = p && adminSafe ->
        Some(CpsLetJsPropGet(v, obj, prop, contBody))
    | OneShot, [p], CpsLetJsPropGetDyn(v, obj, key, CpsAppCont(k, [CpsVar arg]))
        when k = name && v = p && arg = p && adminSafe ->
        Some(CpsLetJsPropGetDyn(v, obj, key, contBody))
    | OneShot, [p], CpsLetJsArrayGet(v, arr, idx, CpsAppCont(k, [CpsVar arg]))
        when k = name && v = p && arg = p && adminSafe ->
        Some(CpsLetJsArrayGet(v, arr, idx, contBody))
    | OneShot, [p], CpsLetJsNewArray(v, elems, CpsAppCont(k, [CpsVar arg]))
        when k = name && v = p && arg = p && adminSafe ->
        Some(CpsLetJsNewArray(v, elems, contBody))
    | OneShot, [p], CpsLetJsNewObject(v, props, CpsAppCont(k, [CpsVar arg]))
        when k = name && v = p && arg = p && adminSafe ->
        Some(CpsLetJsNewObject(v, props, contBody))
    | OneShot, [p], CpsLetFuncAddr(v, funcName, CpsAppCont(k, [CpsVar arg]))
        when k = name && v = p && arg = p && adminSafe ->
        Some(CpsLetFuncAddr(v, funcName, contBody))
    | OneShot, [p], CpsLetICGet(v, obj, propHash, icDataAddr, CpsAppCont(k, [CpsVar arg]))
        when k = name && v = p && arg = p && adminSafe ->
        Some(CpsLetICGet(v, obj, propHash, icDataAddr, contBody))
    | OneShot, [], CpsStore(width, ptr, value, CpsAppCont(k, []))
        when k = name && adminSafe ->
        Some(CpsStore(width, ptr, value, contBody))
    | OneShot, [], CpsStoreBox(box, value, CpsAppCont(k, []))
        when k = name && adminSafe ->
        Some(CpsStoreBox(box, value, contBody))
    | OneShot, [], CpsJsPropSet(obj, prop, value, CpsAppCont(k, []))
        when k = name && adminSafe ->
        Some(CpsJsPropSet(obj, prop, value, contBody))
    | OneShot, [], CpsJsPropSetDyn(obj, key, value, CpsAppCont(k, []))
        when k = name && adminSafe ->
        Some(CpsJsPropSetDyn(obj, key, value, contBody))
    | OneShot, [], CpsJsArraySet(arr, idx, value, CpsAppCont(k, []))
        when k = name && adminSafe ->
        Some(CpsJsArraySet(arr, idx, value, contBody))
    | _ ->
        None

let optimizeExpr (expr: CpsExpr) : CpsExpr * int64 =
    let mutable removed = 0L
    let selfReferentialContinuations = collectContinuationSelfUses expr

    let rec go e =
        match e with
        | CpsLetVal(v, value, body) -> CpsLetVal(v, value, go body)
        | CpsLetPrim(v, prim, args, body) -> CpsLetPrim(v, prim, args, go body)
        | CpsLetLoad(v, width, ptr, body) -> CpsLetLoad(v, width, ptr, go body)
        | CpsStore(width, ptr, value, body) -> CpsStore(width, ptr, value, go body)
        | CpsLetAllocBox(v, initial, body) -> CpsLetAllocBox(v, initial, go body)
        | CpsLetLoadBox(v, box, body) -> CpsLetLoadBox(v, box, go body)
        | CpsStoreBox(box, value, body) -> CpsStoreBox(box, value, go body)
        | CpsLetMakeClosure(v, funcName, captures, body) -> CpsLetMakeClosure(v, funcName, captures, go body)
        | CpsLetEnvGet(v, slot, body) -> CpsLetEnvGet(v, slot, go body)
        | CpsLetJsPropGet(v, obj, prop, body) -> CpsLetJsPropGet(v, obj, prop, go body)
        | CpsJsPropSet(obj, prop, value, body) -> CpsJsPropSet(obj, prop, value, go body)
        | CpsLetJsPropGetDyn(v, obj, key, body) -> CpsLetJsPropGetDyn(v, obj, key, go body)
        | CpsJsPropSetDyn(obj, key, value, body) -> CpsJsPropSetDyn(obj, key, value, go body)
        | CpsLetJsArrayGet(v, arr, idx, body) -> CpsLetJsArrayGet(v, arr, idx, go body)
        | CpsJsArraySet(arr, idx, value, body) -> CpsJsArraySet(arr, idx, value, go body)
        | CpsLetJsNewArray(v, elems, body) -> CpsLetJsNewArray(v, elems, go body)
        | CpsLetJsNewObject(v, props, body) -> CpsLetJsNewObject(v, props, go body)
        | CpsLetFuncAddr(v, funcName, body) -> CpsLetFuncAddr(v, funcName, go body)
        | CpsLetICGet(v, obj, propHash, icDataAddr, body) -> CpsLetICGet(v, obj, propHash, icDataAddr, go body)
        | CpsPushCatch(handler, body) -> CpsPushCatch(handler, go body)
        | CpsPopCatch body -> CpsPopCatch(go body)
        | CpsLetCont(name, pars, kind, contBody, body) ->
            let contBody' = go contBody
            let body' = go body
            let adminSafe = not (selfReferentialContinuations.Contains name)
            match tryRewriteAdminCont name pars kind contBody' body' adminSafe with
            | Some rewritten ->
                removed <- removed + 1L
                rewritten
            | None ->
                CpsLetCont(name, pars, kind, contBody', body')
        | CpsIfJsBool(cond, thn, els) -> CpsIfJsBool(cond, go thn, go els)
        | CpsIfRawBool(cond, thn, els) -> CpsIfRawBool(cond, go thn, go els)
        | CpsTry(body, catches, catchAll) ->
            CpsTry(
                go body,
                catches |> List.map (fun (tag, pars, h) -> tag, pars, go h),
                catchAll |> Option.map go)
        | CpsLetRec(funs, body) ->
            CpsLetRec(
                funs |> List.map (fun f -> { f with Body = go f.Body }),
                go body)
        | CpsAppFun _
        | CpsAppFunIndirect _
        | CpsAppJsFun _
        | CpsAppJsFunIndirect _
        | CpsAppJsClosure _
        | CpsAppInternalClosure _
        | CpsAppFSharpClosure _
        | CpsAppCont _
        | CpsThrow _
        | CpsRethrow _
        | CpsHalt _ ->
            e

    let result = go expr
    result, removed

let private labelOf name =
    Ident.toLabel name

type private ContinuationDef = {
    Kind: LambdaKind
    Params: Ident list
    Body: CpsExpr
}

type private ContinuationFacts = {
    Defs: System.Collections.Generic.Dictionary<Ident, ContinuationDef>
    Unsafe: System.Collections.Generic.HashSet<Ident>
    DirectCalls: System.Collections.Generic.Dictionary<Ident, int>
}

let private collectContinuationFacts (program: CpsProgram) =
    let defs = System.Collections.Generic.Dictionary<Ident, ContinuationDef>()
    let unsafe = System.Collections.Generic.HashSet<Ident>()
    let directCalls = System.Collections.Generic.Dictionary<Ident, int>()

    let addDef name kind pars contBody =
        defs.[name] <- { Kind = kind; Params = pars; Body = contBody }
        match kind with
        | OneShot -> ()
        | AwaitResume
        | Escaping -> unsafe.Add name |> ignore

    let addDirectCall name =
        match directCalls.TryGetValue name with
        | true, count -> directCalls.[name] <- count + 1
        | false, _ -> directCalls.[name] <- 1

    let rec collectDefs e =
        match e with
        | CpsLetCont(name, pars, kind, contBody, body) ->
            addDef name kind pars contBody
            collectDefs contBody
            collectDefs body
        | CpsLetVal(_, _, body)
        | CpsLetPrim(_, _, _, body)
        | CpsLetLoad(_, _, _, body)
        | CpsStore(_, _, _, body)
        | CpsLetAllocBox(_, _, body)
        | CpsLetLoadBox(_, _, body)
        | CpsStoreBox(_, _, body)
        | CpsLetMakeClosure(_, _, _, body)
        | CpsLetEnvGet(_, _, body)
        | CpsLetJsPropGet(_, _, _, body)
        | CpsJsPropSet(_, _, _, body)
        | CpsLetJsPropGetDyn(_, _, _, body)
        | CpsJsPropSetDyn(_, _, _, body)
        | CpsLetJsArrayGet(_, _, _, body)
        | CpsJsArraySet(_, _, _, body)
        | CpsLetJsNewArray(_, _, body)
        | CpsLetJsNewObject(_, _, body)
        | CpsLetFuncAddr(_, _, body)
        | CpsLetICGet(_, _, _, _, body)
        | CpsPushCatch(_, body)
        | CpsPopCatch body ->
            collectDefs body
        | CpsIfJsBool(_, thn, els)
        | CpsIfRawBool(_, thn, els) ->
            collectDefs thn
            collectDefs els
        | CpsTry(body, catches, catchAll) ->
            collectDefs body
            catches |> List.iter (fun (_, _, h) -> collectDefs h)
            catchAll |> Option.iter collectDefs
        | CpsLetRec(funs, body) ->
            funs |> List.iter (fun f -> collectDefs f.Body)
            collectDefs body
        | CpsAppFun _
        | CpsAppFunIndirect _
        | CpsAppJsFun _
        | CpsAppJsFunIndirect _
        | CpsAppJsClosure _
        | CpsAppInternalClosure _
        | CpsAppFSharpClosure _
        | CpsAppCont _
        | CpsThrow _
        | CpsRethrow _
        | CpsHalt _ ->
            ()

    program.Functions |> List.iter (fun f -> collectDefs f.Body)
    collectDefs program.Main

    let markValue = function
        | CpsConst _ -> ()
        | CpsVar v ->
            if defs.ContainsKey v then unsafe.Add v |> ignore

    let markValues values =
        values |> List.iter markValue

    let markFuncName name =
        if defs.ContainsKey name then unsafe.Add name |> ignore

    let markPushCatch handler =
        if defs.ContainsKey handler then unsafe.Add handler |> ignore

    let rec collectUnsafe e =
        match e with
        | CpsLetVal(_, value, body) ->
            markValue value
            collectUnsafe body
        | CpsLetPrim(_, _, args, body) ->
            markValues args
            collectUnsafe body
        | CpsLetLoad(_, _, ptr, body) ->
            markValue ptr
            collectUnsafe body
        | CpsStore(_, ptr, value, body) ->
            markValue ptr
            markValue value
            collectUnsafe body
        | CpsLetAllocBox(_, initial, body) ->
            markValue initial
            collectUnsafe body
        | CpsLetLoadBox(_, box, body) ->
            markValue box
            collectUnsafe body
        | CpsStoreBox(box, value, body) ->
            markValue box
            markValue value
            collectUnsafe body
        | CpsLetMakeClosure(_, funcName, captures, body) ->
            markFuncName funcName
            markValues captures
            collectUnsafe body
        | CpsLetEnvGet(_, _, body) ->
            collectUnsafe body
        | CpsLetJsPropGet(_, obj, _, body) ->
            markValue obj
            collectUnsafe body
        | CpsJsPropSet(obj, _, value, body) ->
            markValue obj
            markValue value
            collectUnsafe body
        | CpsLetJsPropGetDyn(_, obj, key, body) ->
            markValue obj
            markValue key
            collectUnsafe body
        | CpsJsPropSetDyn(obj, key, value, body) ->
            markValue obj
            markValue key
            markValue value
            collectUnsafe body
        | CpsLetJsArrayGet(_, arr, idx, body) ->
            markValue arr
            markValue idx
            collectUnsafe body
        | CpsJsArraySet(arr, idx, value, body) ->
            markValue arr
            markValue idx
            markValue value
            collectUnsafe body
        | CpsLetJsNewArray(_, elems, body) ->
            markValues elems
            collectUnsafe body
        | CpsLetJsNewObject(_, props, body) ->
            props |> List.iter (snd >> markValue)
            collectUnsafe body
        | CpsLetFuncAddr(_, funcName, body) ->
            markFuncName funcName
            collectUnsafe body
        | CpsLetICGet(_, obj, _, _, body) ->
            markValue obj
            collectUnsafe body
        | CpsPushCatch(handler, body) ->
            markPushCatch handler
            collectUnsafe body
        | CpsPopCatch body ->
            collectUnsafe body
        | CpsLetCont(_, _, _, contBody, body) ->
            collectUnsafe contBody
            collectUnsafe body
        | CpsAppCont(_, args) ->
            markValues args
        | CpsIfJsBool(cond, thn, els)
        | CpsIfRawBool(cond, thn, els) ->
            markValue cond
            collectUnsafe thn
            collectUnsafe els
        | CpsAppFun(func, args, cont) ->
            markFuncName func
            markValues args
            if defs.ContainsKey cont then unsafe.Add cont |> ignore
        | CpsAppFunIndirect(addr, args, cont) ->
            markValue addr
            markValues args
            if defs.ContainsKey cont then unsafe.Add cont |> ignore
        | CpsAppJsFun(func, args, cont) ->
            markFuncName func
            markValues args
            if defs.ContainsKey cont then unsafe.Add cont |> ignore
        | CpsAppJsFunIndirect(addr, args, cont) ->
            markValue addr
            markValues args
            if defs.ContainsKey cont then unsafe.Add cont |> ignore
        | CpsAppJsClosure(closure, args, cont) ->
            markValue closure
            markValues args
            if defs.ContainsKey cont then unsafe.Add cont |> ignore
        | CpsAppInternalClosure(closure, args, cont) ->
            markValue closure
            markValues args
            if defs.ContainsKey cont then unsafe.Add cont |> ignore
        | CpsAppFSharpClosure(closure, args, cont) ->
            markValue closure
            markValues args
            if defs.ContainsKey cont then unsafe.Add cont |> ignore
        | CpsTry(body, catches, catchAll) ->
            collectUnsafe body
            catches |> List.iter (fun (_, _, h) -> collectUnsafe h)
            catchAll |> Option.iter collectUnsafe
        | CpsThrow(_, payload) ->
            markValues payload
        | CpsRethrow _ ->
            ()
        | CpsLetRec(funs, body) ->
            funs |> List.iter (fun f -> collectUnsafe f.Body)
            collectUnsafe body
        | CpsHalt v ->
            markValue v

    let rec collectDirectCalls e =
        match e with
        | CpsLetCont(_, _, _, contBody, body) ->
            collectDirectCalls contBody
            collectDirectCalls body
        | CpsLetVal(_, _, body)
        | CpsLetPrim(_, _, _, body)
        | CpsLetLoad(_, _, _, body)
        | CpsStore(_, _, _, body)
        | CpsLetAllocBox(_, _, body)
        | CpsLetLoadBox(_, _, body)
        | CpsStoreBox(_, _, body)
        | CpsLetMakeClosure(_, _, _, body)
        | CpsLetEnvGet(_, _, body)
        | CpsLetJsPropGet(_, _, _, body)
        | CpsJsPropSet(_, _, _, body)
        | CpsLetJsPropGetDyn(_, _, _, body)
        | CpsJsPropSetDyn(_, _, _, body)
        | CpsLetJsArrayGet(_, _, _, body)
        | CpsJsArraySet(_, _, _, body)
        | CpsLetJsNewArray(_, _, body)
        | CpsLetJsNewObject(_, _, body)
        | CpsLetFuncAddr(_, _, body)
        | CpsLetICGet(_, _, _, _, body)
        | CpsPushCatch(_, body)
        | CpsPopCatch body ->
            collectDirectCalls body
        | CpsAppCont(name, _) ->
            addDirectCall name
        | CpsIfJsBool(_, thn, els)
        | CpsIfRawBool(_, thn, els) ->
            collectDirectCalls thn
            collectDirectCalls els
        | CpsTry(body, catches, catchAll) ->
            collectDirectCalls body
            catches |> List.iter (fun (_, _, h) -> collectDirectCalls h)
            catchAll |> Option.iter collectDirectCalls
        | CpsLetRec(funs, body) ->
            funs |> List.iter (fun f -> collectDirectCalls f.Body)
            collectDirectCalls body
        | CpsAppFun _
        | CpsAppFunIndirect _
        | CpsAppJsFun _
        | CpsAppJsFunIndirect _
        | CpsAppJsClosure _
        | CpsAppInternalClosure _
        | CpsAppFSharpClosure _
        | CpsThrow _
        | CpsRethrow _
        | CpsHalt _ ->
            ()

    program.Functions |> List.iter (fun f -> collectUnsafe f.Body)
    collectUnsafe program.Main

    program.Functions |> List.iter (fun f -> collectDirectCalls f.Body)
    collectDirectCalls program.Main

    { Defs = defs
      Unsafe = unsafe
      DirectCalls = directCalls }

let private directCallCount facts name =
    match facts.DirectCalls.TryGetValue name with
    | true, count -> count
    | false, _ -> 0

let private safeOneShotContinuation facts name kind =
    kind = OneShot && not (facts.Unsafe.Contains name)

type private ContParamInfo = {
    Params: Ident list
    Keep: bool list
}

let private collectContinuationParamInfo (program: CpsProgram) =
    let facts = collectContinuationFacts program
    let result = System.Collections.Generic.Dictionary<Ident, ContParamInfo>()
    for KeyValue(name, def) in facts.Defs do
        if safeOneShotContinuation facts name def.Kind then
            let keep = def.Params |> List.map (fun p -> recExprUsesContOrValue p def.Body)
            if List.length keep = List.length def.Params && List.exists not keep then
                result.[name] <- { Params = def.Params; Keep = keep }
    result

let private pruneContinuationParams (program: CpsProgram) =
    let info = collectContinuationParamInfo program
    let mutable paramsRemoved = 0L
    let mutable argsRemoved = 0L

    let filterArgs (name: Ident) (args: CpsValue list) =
        match info.TryGetValue name with
        | true, pinfo when pinfo.Keep.Length = args.Length ->
            let kept =
                List.zip pinfo.Keep args
                |> List.choose (fun (keep, arg) -> if keep then Some arg else None)
            argsRemoved <- argsRemoved + int64 (args.Length - kept.Length)
            kept
        | _ -> args

    let rec go e =
        match e with
        | CpsLetVal(v, value, body) -> CpsLetVal(v, value, go body)
        | CpsLetPrim(v, prim, args, body) -> CpsLetPrim(v, prim, args, go body)
        | CpsLetLoad(v, width, ptr, body) -> CpsLetLoad(v, width, ptr, go body)
        | CpsStore(width, ptr, value, body) -> CpsStore(width, ptr, value, go body)
        | CpsLetAllocBox(v, initial, body) -> CpsLetAllocBox(v, initial, go body)
        | CpsLetLoadBox(v, box, body) -> CpsLetLoadBox(v, box, go body)
        | CpsStoreBox(box, value, body) -> CpsStoreBox(box, value, go body)
        | CpsLetMakeClosure(v, funcName, captures, body) -> CpsLetMakeClosure(v, funcName, captures, go body)
        | CpsLetEnvGet(v, slot, body) -> CpsLetEnvGet(v, slot, go body)
        | CpsLetJsPropGet(v, obj, prop, body) -> CpsLetJsPropGet(v, obj, prop, go body)
        | CpsJsPropSet(obj, prop, value, body) -> CpsJsPropSet(obj, prop, value, go body)
        | CpsLetJsPropGetDyn(v, obj, key, body) -> CpsLetJsPropGetDyn(v, obj, key, go body)
        | CpsJsPropSetDyn(obj, key, value, body) -> CpsJsPropSetDyn(obj, key, value, go body)
        | CpsLetJsArrayGet(v, arr, idx, body) -> CpsLetJsArrayGet(v, arr, idx, go body)
        | CpsJsArraySet(arr, idx, value, body) -> CpsJsArraySet(arr, idx, value, go body)
        | CpsLetJsNewArray(v, elems, body) -> CpsLetJsNewArray(v, elems, go body)
        | CpsLetJsNewObject(v, props, body) -> CpsLetJsNewObject(v, props, go body)
        | CpsLetFuncAddr(v, funcName, body) -> CpsLetFuncAddr(v, funcName, go body)
        | CpsLetICGet(v, obj, propHash, icDataAddr, body) -> CpsLetICGet(v, obj, propHash, icDataAddr, go body)
        | CpsPushCatch(handler, body) -> CpsPushCatch(handler, go body)
        | CpsPopCatch body -> CpsPopCatch(go body)
        | CpsLetCont(name, pars, kind, contBody, body) ->
            let pars' =
                match info.TryGetValue name with
                | true, pinfo when pinfo.Params.Length = pars.Length ->
                    let kept =
                        List.zip pinfo.Keep pars
                        |> List.choose (fun (keep, param) -> if keep then Some param else None)
                    paramsRemoved <- paramsRemoved + int64 (pars.Length - kept.Length)
                    kept
                | _ -> pars
            CpsLetCont(name, pars', kind, go contBody, go body)
        | CpsAppCont(name, args) ->
            CpsAppCont(name, filterArgs name args)
        | CpsIfJsBool(cond, thn, els) -> CpsIfJsBool(cond, go thn, go els)
        | CpsIfRawBool(cond, thn, els) -> CpsIfRawBool(cond, go thn, go els)
        | CpsTry(body, catches, catchAll) ->
            CpsTry(
                go body,
                catches |> List.map (fun (tag, pars, h) -> tag, pars, go h),
                catchAll |> Option.map go)
        | CpsLetRec(funs, body) ->
            CpsLetRec(
                funs |> List.map (fun f -> { f with Body = go f.Body }),
                go body)
        | CpsAppFun _
        | CpsAppFunIndirect _
        | CpsAppJsFun _
        | CpsAppJsFunIndirect _
        | CpsAppJsClosure _
        | CpsAppInternalClosure _
        | CpsAppFSharpClosure _
        | CpsThrow _
        | CpsRethrow _
        | CpsHalt _ ->
            e

    { Functions = program.Functions |> List.map (fun f -> { f with Body = go f.Body })
      Main = go program.Main },
    paramsRemoved,
    argsRemoved

let private tryBuildSubstitution pars args =
    if List.length pars = List.length args then
        Some(List.zip pars args |> Map.ofList)
    else
        None

let private substituteValue (subst: Map<Ident, CpsValue>) value =
    match value with
    | CpsConst _ -> value
    | CpsVar v ->
        match Map.tryFind v subst with
        | Some replacement -> replacement
        | None -> value

let private removeSubst name subst =
    if Map.containsKey name subst then Map.remove name subst else subst

let private removeManySubst names subst =
    names |> List.fold (fun acc name -> removeSubst name acc) subst

let private substituteExpr subst expr =
    let rec go subst e =
        if Map.isEmpty subst then e
        else
            match e with
            | CpsLetVal(v, value, body) ->
                CpsLetVal(v, substituteValue subst value, go (removeSubst v subst) body)
            | CpsLetPrim(v, prim, args, body) ->
                CpsLetPrim(v, prim, args |> List.map (substituteValue subst), go (removeSubst v subst) body)
            | CpsLetLoad(v, width, ptr, body) ->
                CpsLetLoad(v, width, substituteValue subst ptr, go (removeSubst v subst) body)
            | CpsStore(width, ptr, value, body) ->
                CpsStore(width, substituteValue subst ptr, substituteValue subst value, go subst body)
            | CpsLetAllocBox(v, initial, body) ->
                CpsLetAllocBox(v, substituteValue subst initial, go (removeSubst v subst) body)
            | CpsLetLoadBox(v, box, body) ->
                CpsLetLoadBox(v, substituteValue subst box, go (removeSubst v subst) body)
            | CpsStoreBox(box, value, body) ->
                CpsStoreBox(substituteValue subst box, substituteValue subst value, go subst body)
            | CpsLetMakeClosure(v, funcName, captures, body) ->
                CpsLetMakeClosure(v, funcName, captures |> List.map (substituteValue subst), go (removeSubst v subst) body)
            | CpsLetEnvGet(v, slot, body) ->
                CpsLetEnvGet(v, slot, go (removeSubst v subst) body)
            | CpsLetJsPropGet(v, obj, prop, body) ->
                CpsLetJsPropGet(v, substituteValue subst obj, prop, go (removeSubst v subst) body)
            | CpsJsPropSet(obj, prop, value, body) ->
                CpsJsPropSet(substituteValue subst obj, prop, substituteValue subst value, go subst body)
            | CpsLetJsPropGetDyn(v, obj, key, body) ->
                CpsLetJsPropGetDyn(v, substituteValue subst obj, substituteValue subst key, go (removeSubst v subst) body)
            | CpsJsPropSetDyn(obj, key, value, body) ->
                CpsJsPropSetDyn(substituteValue subst obj, substituteValue subst key, substituteValue subst value, go subst body)
            | CpsLetJsArrayGet(v, arr, idx, body) ->
                CpsLetJsArrayGet(v, substituteValue subst arr, substituteValue subst idx, go (removeSubst v subst) body)
            | CpsJsArraySet(arr, idx, value, body) ->
                CpsJsArraySet(substituteValue subst arr, substituteValue subst idx, substituteValue subst value, go subst body)
            | CpsLetJsNewArray(v, elems, body) ->
                CpsLetJsNewArray(v, elems |> List.map (substituteValue subst), go (removeSubst v subst) body)
            | CpsLetJsNewObject(v, props, body) ->
                let props' = props |> List.map (fun (name, value) -> name, substituteValue subst value)
                CpsLetJsNewObject(v, props', go (removeSubst v subst) body)
            | CpsLetFuncAddr(v, funcName, body) ->
                CpsLetFuncAddr(v, funcName, go (removeSubst v subst) body)
            | CpsLetICGet(v, obj, propHash, icDataAddr, body) ->
                CpsLetICGet(v, substituteValue subst obj, propHash, icDataAddr, go (removeSubst v subst) body)
            | CpsPushCatch(handler, body) ->
                CpsPushCatch(handler, go subst body)
            | CpsPopCatch body ->
                CpsPopCatch(go subst body)
            | CpsLetCont(name, pars, kind, contBody, body) ->
                CpsLetCont(name, pars, kind, go (removeManySubst pars subst) contBody, go subst body)
            | CpsAppCont(name, args) ->
                CpsAppCont(name, args |> List.map (substituteValue subst))
            | CpsIfJsBool(cond, thn, els) ->
                CpsIfJsBool(substituteValue subst cond, go subst thn, go subst els)
            | CpsIfRawBool(cond, thn, els) ->
                CpsIfRawBool(substituteValue subst cond, go subst thn, go subst els)
            | CpsAppFun(func, args, cont) ->
                CpsAppFun(func, args |> List.map (substituteValue subst), cont)
            | CpsAppFunIndirect(addr, args, cont) ->
                CpsAppFunIndirect(substituteValue subst addr, args |> List.map (substituteValue subst), cont)
            | CpsAppJsFun(func, args, cont) ->
                CpsAppJsFun(func, args |> List.map (substituteValue subst), cont)
            | CpsAppJsFunIndirect(addr, args, cont) ->
                CpsAppJsFunIndirect(substituteValue subst addr, args |> List.map (substituteValue subst), cont)
            | CpsAppJsClosure(closure, args, cont) ->
                CpsAppJsClosure(substituteValue subst closure, args |> List.map (substituteValue subst), cont)
            | CpsAppInternalClosure(closure, args, cont) ->
                CpsAppInternalClosure(substituteValue subst closure, args |> List.map (substituteValue subst), cont)
            | CpsAppFSharpClosure(closure, args, cont) ->
                CpsAppFSharpClosure(substituteValue subst closure, args |> List.map (substituteValue subst), cont)
            | CpsTry(body, catches, catchAll) ->
                let catches' =
                    catches
                    |> List.map (fun (tag, pars, handler) ->
                        tag, pars, go (removeManySubst pars subst) handler)
                CpsTry(go subst body, catches', catchAll |> Option.map (go subst))
            | CpsThrow(tag, payload) ->
                CpsThrow(tag, payload |> List.map (substituteValue subst))
            | CpsLetRec(funs, body) ->
                let funs' =
                    funs
                    |> List.map (fun f -> { f with Body = go (removeManySubst f.Params subst) f.Body })
                CpsLetRec(funs', go subst body)
            | CpsHalt v ->
                CpsHalt(substituteValue subst v)
            | CpsRethrow _ ->
                e
    go subst expr

let private collectValueUseCounts (program: CpsProgram) =
    let counts = System.Collections.Generic.Dictionary<Ident, int64>()
    let addIdent name =
        match counts.TryGetValue name with
        | true, count -> counts.[name] <- count + 1L
        | false, _ -> counts.[name] <- 1L
    let addValue = function
        | CpsConst _ -> ()
        | CpsVar v -> addIdent v
    let addValues values =
        values |> List.iter addValue
    let rec go e =
        match e with
        | CpsLetVal(_, value, body) ->
            addValue value
            go body
        | CpsLetPrim(_, _, args, body) ->
            addValues args
            go body
        | CpsLetLoad(_, _, ptr, body) ->
            addValue ptr
            go body
        | CpsStore(_, ptr, value, body) ->
            addValue ptr
            addValue value
            go body
        | CpsLetAllocBox(_, initial, body) ->
            addValue initial
            go body
        | CpsLetLoadBox(_, box, body) ->
            addValue box
            go body
        | CpsStoreBox(box, value, body) ->
            addValue box
            addValue value
            go body
        | CpsLetMakeClosure(_, _, captures, body) ->
            addValues captures
            go body
        | CpsLetEnvGet(_, _, body) ->
            go body
        | CpsLetJsPropGet(_, obj, _, body) ->
            addValue obj
            go body
        | CpsJsPropSet(obj, _, value, body) ->
            addValue obj
            addValue value
            go body
        | CpsLetJsPropGetDyn(_, obj, key, body) ->
            addValue obj
            addValue key
            go body
        | CpsJsPropSetDyn(obj, key, value, body) ->
            addValue obj
            addValue key
            addValue value
            go body
        | CpsLetJsArrayGet(_, arr, idx, body) ->
            addValue arr
            addValue idx
            go body
        | CpsJsArraySet(arr, idx, value, body) ->
            addValue arr
            addValue idx
            addValue value
            go body
        | CpsLetJsNewArray(_, elems, body) ->
            addValues elems
            go body
        | CpsLetJsNewObject(_, props, body) ->
            props |> List.iter (snd >> addValue)
            go body
        | CpsLetFuncAddr(_, _, body) ->
            go body
        | CpsLetICGet(_, obj, _, _, body) ->
            addValue obj
            go body
        | CpsPushCatch(_, body)
        | CpsPopCatch body ->
            go body
        | CpsLetCont(_, _, _, contBody, body) ->
            go contBody
            go body
        | CpsAppCont(_, args) ->
            addValues args
        | CpsIfJsBool(cond, thn, els)
        | CpsIfRawBool(cond, thn, els) ->
            addValue cond
            go thn
            go els
        | CpsAppFun(_, args, _) ->
            addValues args
        | CpsAppFunIndirect(addr, args, _) ->
            addValue addr
            addValues args
        | CpsAppJsFun(_, args, _) ->
            addValues args
        | CpsAppJsFunIndirect(addr, args, _) ->
            addValue addr
            addValues args
        | CpsAppJsClosure(closure, args, _) ->
            addValue closure
            addValues args
        | CpsAppInternalClosure(closure, args, _) ->
            addValue closure
            addValues args
        | CpsAppFSharpClosure(closure, args, _) ->
            addValue closure
            addValues args
        | CpsTry(body, catches, catchAll) ->
            go body
            catches |> List.iter (fun (_, _, handler) -> go handler)
            catchAll |> Option.iter go
        | CpsThrow(_, payload) ->
            addValues payload
        | CpsLetRec(funs, body) ->
            funs |> List.iter (fun f -> go f.Body)
            go body
        | CpsRethrow _
        | CpsHalt (CpsConst _) ->
            ()
        | CpsHalt (CpsVar v) ->
            addIdent v
    program.Functions |> List.iter (fun f -> go f.Body)
    go program.Main
    counts

let private valueUseCount (counts: System.Collections.Generic.Dictionary<Ident, int64>) name =
    match counts.TryGetValue name with
    | true, count -> count
    | false, _ -> 0L

let private mapProgramBodies f program =
    { Functions = program.Functions |> List.map (fun fn -> { fn with Body = f fn.Body })
      Main = f program.Main }

let private instantiateForwardArgs pars callArgs targetArgs =
    match tryBuildSubstitution pars callArgs with
    | Some subst -> Some(targetArgs |> List.map (substituteValue subst))
    | None -> None

let private forwardJumpContinuations (program: CpsProgram) =
    let facts = collectContinuationFacts program
    let mutable forwarded = 0L
    let mutable retargeted = 0L

    let rec retarget name pars target targetArgs e =
        match e with
        | CpsAppCont(k, args) when k = name ->
            match instantiateForwardArgs pars args targetArgs with
            | Some args' ->
                retargeted <- retargeted + 1L
                CpsAppCont(target, args')
            | None ->
                e
        | CpsLetVal(v, value, body) -> CpsLetVal(v, value, retarget name pars target targetArgs body)
        | CpsLetPrim(v, prim, args, body) -> CpsLetPrim(v, prim, args, retarget name pars target targetArgs body)
        | CpsLetLoad(v, width, ptr, body) -> CpsLetLoad(v, width, ptr, retarget name pars target targetArgs body)
        | CpsStore(width, ptr, value, body) -> CpsStore(width, ptr, value, retarget name pars target targetArgs body)
        | CpsLetAllocBox(v, initial, body) -> CpsLetAllocBox(v, initial, retarget name pars target targetArgs body)
        | CpsLetLoadBox(v, box, body) -> CpsLetLoadBox(v, box, retarget name pars target targetArgs body)
        | CpsStoreBox(box, value, body) -> CpsStoreBox(box, value, retarget name pars target targetArgs body)
        | CpsLetMakeClosure(v, funcName, captures, body) -> CpsLetMakeClosure(v, funcName, captures, retarget name pars target targetArgs body)
        | CpsLetEnvGet(v, slot, body) -> CpsLetEnvGet(v, slot, retarget name pars target targetArgs body)
        | CpsLetJsPropGet(v, obj, prop, body) -> CpsLetJsPropGet(v, obj, prop, retarget name pars target targetArgs body)
        | CpsJsPropSet(obj, prop, value, body) -> CpsJsPropSet(obj, prop, value, retarget name pars target targetArgs body)
        | CpsLetJsPropGetDyn(v, obj, key, body) -> CpsLetJsPropGetDyn(v, obj, key, retarget name pars target targetArgs body)
        | CpsJsPropSetDyn(obj, key, value, body) -> CpsJsPropSetDyn(obj, key, value, retarget name pars target targetArgs body)
        | CpsLetJsArrayGet(v, arr, idx, body) -> CpsLetJsArrayGet(v, arr, idx, retarget name pars target targetArgs body)
        | CpsJsArraySet(arr, idx, value, body) -> CpsJsArraySet(arr, idx, value, retarget name pars target targetArgs body)
        | CpsLetJsNewArray(v, elems, body) -> CpsLetJsNewArray(v, elems, retarget name pars target targetArgs body)
        | CpsLetJsNewObject(v, props, body) -> CpsLetJsNewObject(v, props, retarget name pars target targetArgs body)
        | CpsLetFuncAddr(v, funcName, body) -> CpsLetFuncAddr(v, funcName, retarget name pars target targetArgs body)
        | CpsLetICGet(v, obj, propHash, icDataAddr, body) -> CpsLetICGet(v, obj, propHash, icDataAddr, retarget name pars target targetArgs body)
        | CpsPushCatch(handler, body) -> CpsPushCatch(handler, retarget name pars target targetArgs body)
        | CpsPopCatch body -> CpsPopCatch(retarget name pars target targetArgs body)
        | CpsLetCont(k, ps, kind, contBody, body) when k <> name ->
            CpsLetCont(k, ps, kind, retarget name pars target targetArgs contBody, retarget name pars target targetArgs body)
        | CpsIfJsBool(cond, thn, els) ->
            CpsIfJsBool(cond, retarget name pars target targetArgs thn, retarget name pars target targetArgs els)
        | CpsIfRawBool(cond, thn, els) ->
            CpsIfRawBool(cond, retarget name pars target targetArgs thn, retarget name pars target targetArgs els)
        | CpsTry(body, catches, catchAll) ->
            CpsTry(
                retarget name pars target targetArgs body,
                catches |> List.map (fun (tag, ps, h) -> tag, ps, retarget name pars target targetArgs h),
                catchAll |> Option.map (retarget name pars target targetArgs))
        | CpsLetRec(funs, body) ->
            CpsLetRec(
                funs |> List.map (fun f -> { f with Body = retarget name pars target targetArgs f.Body }),
                retarget name pars target targetArgs body)
        | CpsLetCont _
        | CpsAppCont _
        | CpsAppFun _
        | CpsAppFunIndirect _
        | CpsAppJsFun _
        | CpsAppJsFunIndirect _
        | CpsAppJsClosure _
        | CpsAppInternalClosure _
        | CpsAppFSharpClosure _
        | CpsThrow _
        | CpsRethrow _
        | CpsHalt _ ->
            e

    let rec go e =
        match e with
        | CpsLetCont(name, pars, kind, contBody, body) ->
            let contBody' = go contBody
            let body' = go body
            match contBody' with
            | CpsAppCont(target, targetArgs)
                when target <> name
                     && safeOneShotContinuation facts name kind
                     && directCallCount facts name > 0 ->
                let before = retargeted
                let body'' = retarget name pars target targetArgs body'
                if retargeted > before then
                    forwarded <- forwarded + 1L
                    body''
                else
                    CpsLetCont(name, pars, kind, contBody', body')
            | _ ->
                CpsLetCont(name, pars, kind, contBody', body')
        | CpsLetVal(v, value, body) -> CpsLetVal(v, value, go body)
        | CpsLetPrim(v, prim, args, body) -> CpsLetPrim(v, prim, args, go body)
        | CpsLetLoad(v, width, ptr, body) -> CpsLetLoad(v, width, ptr, go body)
        | CpsStore(width, ptr, value, body) -> CpsStore(width, ptr, value, go body)
        | CpsLetAllocBox(v, initial, body) -> CpsLetAllocBox(v, initial, go body)
        | CpsLetLoadBox(v, box, body) -> CpsLetLoadBox(v, box, go body)
        | CpsStoreBox(box, value, body) -> CpsStoreBox(box, value, go body)
        | CpsLetMakeClosure(v, funcName, captures, body) -> CpsLetMakeClosure(v, funcName, captures, go body)
        | CpsLetEnvGet(v, slot, body) -> CpsLetEnvGet(v, slot, go body)
        | CpsLetJsPropGet(v, obj, prop, body) -> CpsLetJsPropGet(v, obj, prop, go body)
        | CpsJsPropSet(obj, prop, value, body) -> CpsJsPropSet(obj, prop, value, go body)
        | CpsLetJsPropGetDyn(v, obj, key, body) -> CpsLetJsPropGetDyn(v, obj, key, go body)
        | CpsJsPropSetDyn(obj, key, value, body) -> CpsJsPropSetDyn(obj, key, value, go body)
        | CpsLetJsArrayGet(v, arr, idx, body) -> CpsLetJsArrayGet(v, arr, idx, go body)
        | CpsJsArraySet(arr, idx, value, body) -> CpsJsArraySet(arr, idx, value, go body)
        | CpsLetJsNewArray(v, elems, body) -> CpsLetJsNewArray(v, elems, go body)
        | CpsLetJsNewObject(v, props, body) -> CpsLetJsNewObject(v, props, go body)
        | CpsLetFuncAddr(v, funcName, body) -> CpsLetFuncAddr(v, funcName, go body)
        | CpsLetICGet(v, obj, propHash, icDataAddr, body) -> CpsLetICGet(v, obj, propHash, icDataAddr, go body)
        | CpsPushCatch(handler, body) -> CpsPushCatch(handler, go body)
        | CpsPopCatch body -> CpsPopCatch(go body)
        | CpsIfJsBool(cond, thn, els) -> CpsIfJsBool(cond, go thn, go els)
        | CpsIfRawBool(cond, thn, els) -> CpsIfRawBool(cond, go thn, go els)
        | CpsTry(body, catches, catchAll) ->
            CpsTry(
                go body,
                catches |> List.map (fun (tag, pars, h) -> tag, pars, go h),
                catchAll |> Option.map go)
        | CpsLetRec(funs, body) ->
            CpsLetRec(funs |> List.map (fun f -> { f with Body = go f.Body }), go body)
        | CpsAppFun _
        | CpsAppFunIndirect _
        | CpsAppJsFun _
        | CpsAppJsFunIndirect _
        | CpsAppJsClosure _
        | CpsAppInternalClosure _
        | CpsAppFSharpClosure _
        | CpsAppCont _
        | CpsThrow _
        | CpsRethrow _
        | CpsHalt _ ->
            e

    mapProgramBodies go program,
    forwarded,
    retargeted

let private inlineSingleUseContinuations maxInlineNodes (program: CpsProgram) =
    let facts = collectContinuationFacts program
    let mutable inlined = 0L
    let mutable substitutions = 0L

    let rec replaceCall name pars contBody e =
        match e with
        | CpsAppCont(k, args) when k = name ->
            match tryBuildSubstitution pars args with
            | Some subst ->
                substitutions <- substitutions + int64 args.Length
                Some(substituteExpr subst contBody)
            | None ->
                None
        | CpsLetVal(v, value, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsLetVal(v, value, body'))
        | CpsLetPrim(v, prim, args, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsLetPrim(v, prim, args, body'))
        | CpsLetLoad(v, width, ptr, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsLetLoad(v, width, ptr, body'))
        | CpsStore(width, ptr, value, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsStore(width, ptr, value, body'))
        | CpsLetAllocBox(v, initial, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsLetAllocBox(v, initial, body'))
        | CpsLetLoadBox(v, box, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsLetLoadBox(v, box, body'))
        | CpsStoreBox(box, value, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsStoreBox(box, value, body'))
        | CpsLetMakeClosure(v, funcName, captures, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsLetMakeClosure(v, funcName, captures, body'))
        | CpsLetEnvGet(v, slot, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsLetEnvGet(v, slot, body'))
        | CpsLetJsPropGet(v, obj, prop, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsLetJsPropGet(v, obj, prop, body'))
        | CpsJsPropSet(obj, prop, value, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsJsPropSet(obj, prop, value, body'))
        | CpsLetJsPropGetDyn(v, obj, key, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsLetJsPropGetDyn(v, obj, key, body'))
        | CpsJsPropSetDyn(obj, key, value, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsJsPropSetDyn(obj, key, value, body'))
        | CpsLetJsArrayGet(v, arr, idx, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsLetJsArrayGet(v, arr, idx, body'))
        | CpsJsArraySet(arr, idx, value, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsJsArraySet(arr, idx, value, body'))
        | CpsLetJsNewArray(v, elems, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsLetJsNewArray(v, elems, body'))
        | CpsLetJsNewObject(v, props, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsLetJsNewObject(v, props, body'))
        | CpsLetFuncAddr(v, funcName, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsLetFuncAddr(v, funcName, body'))
        | CpsLetICGet(v, obj, propHash, icDataAddr, body) -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsLetICGet(v, obj, propHash, icDataAddr, body'))
        | CpsPushCatch(handler, body) ->
            replaceCall name pars contBody body |> Option.map (fun body' -> CpsPushCatch(handler, body'))
        | CpsPopCatch body ->
            replaceCall name pars contBody body |> Option.map CpsPopCatch
        | CpsLetCont(k, ps, kind, nestedContBody, body) when k <> name ->
            match replaceCall name pars contBody nestedContBody with
            | Some nestedContBody' -> Some(CpsLetCont(k, ps, kind, nestedContBody', body))
            | None ->
                replaceCall name pars contBody body
                |> Option.map (fun body' -> CpsLetCont(k, ps, kind, nestedContBody, body'))
        | CpsIfJsBool(cond, thn, els) ->
            match replaceCall name pars contBody thn with
            | Some thn' -> Some(CpsIfJsBool(cond, thn', els))
            | None -> replaceCall name pars contBody els |> Option.map (fun els' -> CpsIfJsBool(cond, thn, els'))
        | CpsIfRawBool(cond, thn, els) ->
            match replaceCall name pars contBody thn with
            | Some thn' -> Some(CpsIfRawBool(cond, thn', els))
            | None -> replaceCall name pars contBody els |> Option.map (fun els' -> CpsIfRawBool(cond, thn, els'))
        | CpsTry(body, catches, catchAll) ->
            match replaceCall name pars contBody body with
            | Some body' -> Some(CpsTry(body', catches, catchAll))
            | None ->
                let rec replaceCatch acc remaining =
                    match remaining with
                    | [] -> None
                    | (tag, ps, h) :: rest ->
                        match replaceCall name pars contBody h with
                        | Some h' -> Some(CpsTry(body, List.rev acc @ ((tag, ps, h') :: rest), catchAll))
                        | None -> replaceCatch ((tag, ps, h) :: acc) rest
                match replaceCatch [] catches with
                | Some e' -> Some e'
                | None ->
                    match catchAll with
                    | Some h -> replaceCall name pars contBody h |> Option.map (fun h' -> CpsTry(body, catches, Some h'))
                    | None -> None
        | CpsLetRec(funs, body) ->
            let rec replaceFun (acc: CpsFunDef list) (remaining: CpsFunDef list) =
                match remaining with
                | [] -> None
                | f :: rest ->
                    match replaceCall name pars contBody f.Body with
                    | Some body' -> Some(CpsLetRec(List.rev acc @ ({ f with Body = body' } :: rest), body))
                    | None -> replaceFun (f :: acc) rest
            match replaceFun [] funs with
            | Some e' -> Some e'
            | None -> replaceCall name pars contBody body |> Option.map (fun body' -> CpsLetRec(funs, body'))
        | CpsLetCont _
        | CpsAppCont _
        | CpsAppFun _
        | CpsAppFunIndirect _
        | CpsAppJsFun _
        | CpsAppJsFunIndirect _
        | CpsAppJsClosure _
        | CpsAppInternalClosure _
        | CpsAppFSharpClosure _
        | CpsThrow _
        | CpsRethrow _
        | CpsHalt _ ->
            None

    let rec go e =
        match e with
        | CpsLetCont(name, pars, kind, contBody, body) ->
            let contBody' = go contBody
            let body' = go body
            let contNodes = (measureExpr contBody').Nodes
            if safeOneShotContinuation facts name kind
               && directCallCount facts name = 1
               && contNodes <= maxInlineNodes
               && not (recExprUsesContOrValue name contBody') then
                match replaceCall name pars contBody' body' with
                | Some body'' ->
                    inlined <- inlined + 1L
                    body''
                | None ->
                    CpsLetCont(name, pars, kind, contBody', body')
            else
                CpsLetCont(name, pars, kind, contBody', body')
        | CpsLetVal(v, value, body) -> CpsLetVal(v, value, go body)
        | CpsLetPrim(v, prim, args, body) -> CpsLetPrim(v, prim, args, go body)
        | CpsLetLoad(v, width, ptr, body) -> CpsLetLoad(v, width, ptr, go body)
        | CpsStore(width, ptr, value, body) -> CpsStore(width, ptr, value, go body)
        | CpsLetAllocBox(v, initial, body) -> CpsLetAllocBox(v, initial, go body)
        | CpsLetLoadBox(v, box, body) -> CpsLetLoadBox(v, box, go body)
        | CpsStoreBox(box, value, body) -> CpsStoreBox(box, value, go body)
        | CpsLetMakeClosure(v, funcName, captures, body) -> CpsLetMakeClosure(v, funcName, captures, go body)
        | CpsLetEnvGet(v, slot, body) -> CpsLetEnvGet(v, slot, go body)
        | CpsLetJsPropGet(v, obj, prop, body) -> CpsLetJsPropGet(v, obj, prop, go body)
        | CpsJsPropSet(obj, prop, value, body) -> CpsJsPropSet(obj, prop, value, go body)
        | CpsLetJsPropGetDyn(v, obj, key, body) -> CpsLetJsPropGetDyn(v, obj, key, go body)
        | CpsJsPropSetDyn(obj, key, value, body) -> CpsJsPropSetDyn(obj, key, value, go body)
        | CpsLetJsArrayGet(v, arr, idx, body) -> CpsLetJsArrayGet(v, arr, idx, go body)
        | CpsJsArraySet(arr, idx, value, body) -> CpsJsArraySet(arr, idx, value, go body)
        | CpsLetJsNewArray(v, elems, body) -> CpsLetJsNewArray(v, elems, go body)
        | CpsLetJsNewObject(v, props, body) -> CpsLetJsNewObject(v, props, go body)
        | CpsLetFuncAddr(v, funcName, body) -> CpsLetFuncAddr(v, funcName, go body)
        | CpsLetICGet(v, obj, propHash, icDataAddr, body) -> CpsLetICGet(v, obj, propHash, icDataAddr, go body)
        | CpsPushCatch(handler, body) -> CpsPushCatch(handler, go body)
        | CpsPopCatch body -> CpsPopCatch(go body)
        | CpsIfJsBool(cond, thn, els) -> CpsIfJsBool(cond, go thn, go els)
        | CpsIfRawBool(cond, thn, els) -> CpsIfRawBool(cond, go thn, go els)
        | CpsTry(body, catches, catchAll) ->
            CpsTry(
                go body,
                catches |> List.map (fun (tag, pars, h) -> tag, pars, go h),
                catchAll |> Option.map go)
        | CpsLetRec(funs, body) ->
            CpsLetRec(funs |> List.map (fun f -> { f with Body = go f.Body }), go body)
        | CpsAppFun _
        | CpsAppFunIndirect _
        | CpsAppJsFun _
        | CpsAppJsFunIndirect _
        | CpsAppJsClosure _
        | CpsAppInternalClosure _
        | CpsAppFSharpClosure _
        | CpsAppCont _
        | CpsThrow _
        | CpsRethrow _
        | CpsHalt _ ->
            e

    mapProgramBodies go program,
    inlined,
    substitutions

let private continuationBodyCanDuplicate expr =
    let rec go e =
        match e with
        | CpsIfJsBool(_, thn, els)
        | CpsIfRawBool(_, thn, els) ->
            go thn && go els
        | CpsAppFun _
        | CpsAppFunIndirect _
        | CpsAppJsFun _
        | CpsAppJsFunIndirect _
        | CpsAppJsClosure _
        | CpsAppInternalClosure _
        | CpsAppFSharpClosure _
        | CpsAppCont _
        | CpsThrow _
        | CpsRethrow _
        | CpsHalt _ ->
            true
        | CpsLetVal _
        | CpsLetPrim _
        | CpsLetLoad _
        | CpsStore _
        | CpsLetAllocBox _
        | CpsLetLoadBox _
        | CpsStoreBox _
        | CpsLetMakeClosure _
        | CpsLetEnvGet _
        | CpsLetJsPropGet _
        | CpsJsPropSet _
        | CpsLetJsPropGetDyn _
        | CpsJsPropSetDyn _
        | CpsLetJsArrayGet _
        | CpsJsArraySet _
        | CpsLetJsNewArray _
        | CpsLetJsNewObject _
        | CpsLetFuncAddr _
        | CpsLetICGet _
        | CpsPushCatch _
        | CpsPopCatch _
        | CpsLetCont _
        | CpsTry _
        | CpsLetRec _ ->
            false
    go expr

let private inlineSmallMultiUseContinuations maxInlineNodes maxTotalNodes maxUses (program: CpsProgram) =
    let facts = collectContinuationFacts program
    let mutable inlined = 0L
    let mutable substitutions = 0L

    let rec replaceCalls name pars contBody e =
        match e with
        | CpsAppCont(k, args) when k = name ->
            match tryBuildSubstitution pars args with
            | Some subst ->
                substitutions <- substitutions + int64 args.Length
                1, substituteExpr subst contBody
            | None ->
                0, e
        | CpsLetVal(v, value, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsLetVal(v, value, body')
        | CpsLetPrim(v, prim, args, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsLetPrim(v, prim, args, body')
        | CpsLetLoad(v, width, ptr, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsLetLoad(v, width, ptr, body')
        | CpsStore(width, ptr, value, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsStore(width, ptr, value, body')
        | CpsLetAllocBox(v, initial, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsLetAllocBox(v, initial, body')
        | CpsLetLoadBox(v, box, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsLetLoadBox(v, box, body')
        | CpsStoreBox(box, value, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsStoreBox(box, value, body')
        | CpsLetMakeClosure(v, funcName, captures, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsLetMakeClosure(v, funcName, captures, body')
        | CpsLetEnvGet(v, slot, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsLetEnvGet(v, slot, body')
        | CpsLetJsPropGet(v, obj, prop, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsLetJsPropGet(v, obj, prop, body')
        | CpsJsPropSet(obj, prop, value, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsJsPropSet(obj, prop, value, body')
        | CpsLetJsPropGetDyn(v, obj, key, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsLetJsPropGetDyn(v, obj, key, body')
        | CpsJsPropSetDyn(obj, key, value, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsJsPropSetDyn(obj, key, value, body')
        | CpsLetJsArrayGet(v, arr, idx, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsLetJsArrayGet(v, arr, idx, body')
        | CpsJsArraySet(arr, idx, value, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsJsArraySet(arr, idx, value, body')
        | CpsLetJsNewArray(v, elems, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsLetJsNewArray(v, elems, body')
        | CpsLetJsNewObject(v, props, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsLetJsNewObject(v, props, body')
        | CpsLetFuncAddr(v, funcName, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsLetFuncAddr(v, funcName, body')
        | CpsLetICGet(v, obj, propHash, icDataAddr, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsLetICGet(v, obj, propHash, icDataAddr, body')
        | CpsPushCatch(handler, body) ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsPushCatch(handler, body')
        | CpsPopCatch body ->
            let count, body' = replaceCalls name pars contBody body
            count, CpsPopCatch body'
        | CpsLetCont(k, ps, kind, nestedContBody, body) when k <> name ->
            let contCount, nestedContBody' = replaceCalls name pars contBody nestedContBody
            let bodyCount, body' = replaceCalls name pars contBody body
            contCount + bodyCount, CpsLetCont(k, ps, kind, nestedContBody', body')
        | CpsIfJsBool(cond, thn, els) ->
            let thnCount, thn' = replaceCalls name pars contBody thn
            let elsCount, els' = replaceCalls name pars contBody els
            thnCount + elsCount, CpsIfJsBool(cond, thn', els')
        | CpsIfRawBool(cond, thn, els) ->
            let thnCount, thn' = replaceCalls name pars contBody thn
            let elsCount, els' = replaceCalls name pars contBody els
            thnCount + elsCount, CpsIfRawBool(cond, thn', els')
        | CpsTry(body, catches, catchAll) ->
            let bodyCount, body' = replaceCalls name pars contBody body
            let mutable catchCount = 0
            let catches' =
                catches
                |> List.map (fun (tag, ps, h) ->
                    let count, h' = replaceCalls name pars contBody h
                    catchCount <- catchCount + count
                    tag, ps, h')
            let catchAllCount, catchAll' =
                match catchAll with
                | Some h ->
                    let count, h' = replaceCalls name pars contBody h
                    count, Some h'
                | None ->
                    0, None
            bodyCount + catchCount + catchAllCount, CpsTry(body', catches', catchAll')
        | CpsLetRec(funs, body) ->
            let mutable funCount = 0
            let funs' =
                funs
                |> List.map (fun f ->
                    let count, body' = replaceCalls name pars contBody f.Body
                    funCount <- funCount + count
                    { f with Body = body' })
            let bodyCount, body' = replaceCalls name pars contBody body
            funCount + bodyCount, CpsLetRec(funs', body')
        | CpsLetCont _
        | CpsAppCont _
        | CpsAppFun _
        | CpsAppFunIndirect _
        | CpsAppJsFun _
        | CpsAppJsFunIndirect _
        | CpsAppJsClosure _
        | CpsAppInternalClosure _
        | CpsAppFSharpClosure _
        | CpsThrow _
        | CpsRethrow _
        | CpsHalt _ ->
            0, e

    let rec go e =
        match e with
        | CpsLetCont(name, pars, kind, contBody, body) ->
            let contBody' = go contBody
            let body' = go body
            let calls = directCallCount facts name
            let contNodes = (measureExpr contBody').Nodes
            if safeOneShotContinuation facts name kind
               && calls > 1
               && calls <= maxUses
               && contNodes <= maxInlineNodes
               && contNodes * int64 calls <= maxTotalNodes
               && continuationBodyCanDuplicate contBody'
               && not (recExprUsesContOrValue name contBody') then
                let substitutionsBefore = substitutions
                let replaced, body'' = replaceCalls name pars contBody' body'
                if replaced = calls then
                    inlined <- inlined + 1L
                    body''
                else
                    substitutions <- substitutionsBefore
                    CpsLetCont(name, pars, kind, contBody', body')
            else
                CpsLetCont(name, pars, kind, contBody', body')
        | CpsLetVal(v, value, body) -> CpsLetVal(v, value, go body)
        | CpsLetPrim(v, prim, args, body) -> CpsLetPrim(v, prim, args, go body)
        | CpsLetLoad(v, width, ptr, body) -> CpsLetLoad(v, width, ptr, go body)
        | CpsStore(width, ptr, value, body) -> CpsStore(width, ptr, value, go body)
        | CpsLetAllocBox(v, initial, body) -> CpsLetAllocBox(v, initial, go body)
        | CpsLetLoadBox(v, box, body) -> CpsLetLoadBox(v, box, go body)
        | CpsStoreBox(box, value, body) -> CpsStoreBox(box, value, go body)
        | CpsLetMakeClosure(v, funcName, captures, body) -> CpsLetMakeClosure(v, funcName, captures, go body)
        | CpsLetEnvGet(v, slot, body) -> CpsLetEnvGet(v, slot, go body)
        | CpsLetJsPropGet(v, obj, prop, body) -> CpsLetJsPropGet(v, obj, prop, go body)
        | CpsJsPropSet(obj, prop, value, body) -> CpsJsPropSet(obj, prop, value, go body)
        | CpsLetJsPropGetDyn(v, obj, key, body) -> CpsLetJsPropGetDyn(v, obj, key, go body)
        | CpsJsPropSetDyn(obj, key, value, body) -> CpsJsPropSetDyn(obj, key, value, go body)
        | CpsLetJsArrayGet(v, arr, idx, body) -> CpsLetJsArrayGet(v, arr, idx, go body)
        | CpsJsArraySet(arr, idx, value, body) -> CpsJsArraySet(arr, idx, value, go body)
        | CpsLetJsNewArray(v, elems, body) -> CpsLetJsNewArray(v, elems, go body)
        | CpsLetJsNewObject(v, props, body) -> CpsLetJsNewObject(v, props, go body)
        | CpsLetFuncAddr(v, funcName, body) -> CpsLetFuncAddr(v, funcName, go body)
        | CpsLetICGet(v, obj, propHash, icDataAddr, body) -> CpsLetICGet(v, obj, propHash, icDataAddr, go body)
        | CpsPushCatch(handler, body) -> CpsPushCatch(handler, go body)
        | CpsPopCatch body -> CpsPopCatch(go body)
        | CpsIfJsBool(cond, thn, els) -> CpsIfJsBool(cond, go thn, go els)
        | CpsIfRawBool(cond, thn, els) -> CpsIfRawBool(cond, go thn, go els)
        | CpsTry(body, catches, catchAll) ->
            CpsTry(
                go body,
                catches |> List.map (fun (tag, pars, h) -> tag, pars, go h),
                catchAll |> Option.map go)
        | CpsLetRec(funs, body) ->
            CpsLetRec(funs |> List.map (fun f -> { f with Body = go f.Body }), go body)
        | CpsAppFun _
        | CpsAppFunIndirect _
        | CpsAppJsFun _
        | CpsAppJsFunIndirect _
        | CpsAppJsClosure _
        | CpsAppInternalClosure _
        | CpsAppFSharpClosure _
        | CpsAppCont _
        | CpsThrow _
        | CpsRethrow _
        | CpsHalt _ ->
            e

    mapProgramBodies go program,
    inlined,
    substitutions

let private removeUnusedContinuations (program: CpsProgram) =
    let facts = collectContinuationFacts program
    let mutable removed = 0L

    let rec go e =
        match e with
        | CpsLetCont(name, pars, kind, contBody, body) ->
            let body' = go body
            if safeOneShotContinuation facts name kind && directCallCount facts name = 0 then
                removed <- removed + 1L
                body'
            else
                CpsLetCont(name, pars, kind, go contBody, body')
        | CpsLetVal(v, value, body) -> CpsLetVal(v, value, go body)
        | CpsLetPrim(v, prim, args, body) -> CpsLetPrim(v, prim, args, go body)
        | CpsLetLoad(v, width, ptr, body) -> CpsLetLoad(v, width, ptr, go body)
        | CpsStore(width, ptr, value, body) -> CpsStore(width, ptr, value, go body)
        | CpsLetAllocBox(v, initial, body) -> CpsLetAllocBox(v, initial, go body)
        | CpsLetLoadBox(v, box, body) -> CpsLetLoadBox(v, box, go body)
        | CpsStoreBox(box, value, body) -> CpsStoreBox(box, value, go body)
        | CpsLetMakeClosure(v, funcName, captures, body) -> CpsLetMakeClosure(v, funcName, captures, go body)
        | CpsLetEnvGet(v, slot, body) -> CpsLetEnvGet(v, slot, go body)
        | CpsLetJsPropGet(v, obj, prop, body) -> CpsLetJsPropGet(v, obj, prop, go body)
        | CpsJsPropSet(obj, prop, value, body) -> CpsJsPropSet(obj, prop, value, go body)
        | CpsLetJsPropGetDyn(v, obj, key, body) -> CpsLetJsPropGetDyn(v, obj, key, go body)
        | CpsJsPropSetDyn(obj, key, value, body) -> CpsJsPropSetDyn(obj, key, value, go body)
        | CpsLetJsArrayGet(v, arr, idx, body) -> CpsLetJsArrayGet(v, arr, idx, go body)
        | CpsJsArraySet(arr, idx, value, body) -> CpsJsArraySet(arr, idx, value, go body)
        | CpsLetJsNewArray(v, elems, body) -> CpsLetJsNewArray(v, elems, go body)
        | CpsLetJsNewObject(v, props, body) -> CpsLetJsNewObject(v, props, go body)
        | CpsLetFuncAddr(v, funcName, body) -> CpsLetFuncAddr(v, funcName, go body)
        | CpsLetICGet(v, obj, propHash, icDataAddr, body) -> CpsLetICGet(v, obj, propHash, icDataAddr, go body)
        | CpsPushCatch(handler, body) -> CpsPushCatch(handler, go body)
        | CpsPopCatch body -> CpsPopCatch(go body)
        | CpsIfJsBool(cond, thn, els) -> CpsIfJsBool(cond, go thn, go els)
        | CpsIfRawBool(cond, thn, els) -> CpsIfRawBool(cond, go thn, go els)
        | CpsTry(body, catches, catchAll) ->
            CpsTry(
                go body,
                catches |> List.map (fun (tag, pars, h) -> tag, pars, go h),
                catchAll |> Option.map go)
        | CpsLetRec(funs, body) ->
            CpsLetRec(funs |> List.map (fun f -> { f with Body = go f.Body }), go body)
        | CpsAppFun _
        | CpsAppFunIndirect _
        | CpsAppJsFun _
        | CpsAppJsFunIndirect _
        | CpsAppJsClosure _
        | CpsAppInternalClosure _
        | CpsAppFSharpClosure _
        | CpsAppCont _
        | CpsThrow _
        | CpsRethrow _
        | CpsHalt _ ->
            e

    mapProgramBodies go program, removed

let private purePrimitiveCanDrop = function
    | CpsOp op ->
        match op with
        | IAdd _
        | ISub _
        | IMul _
        | IAnd _
        | IOr _
        | IXor _
        | IShl _
        | IShr _
        | IShrU _
        | ICmp _
        | ICmpU _ -> true
        | IDiv _
        | IDivU _
        | IRem _
        | IRemU _ -> false
    | _ ->
        false

let private cleanupExprs foldBranches purePrimDce (program: CpsProgram) =
    let counts = collectValueUseCounts program
    let mutable letsRemoved = 0L
    let mutable primsRemoved = 0L
    let mutable branchesFolded = 0L

    let canRemoveLetValue v value =
        not (valueUses v value)
        &&
        match value with
        | CpsVar _ -> true
        | CpsConst _ -> valueUseCount counts v = 0L

    let rec go subst e =
        match e with
        | CpsLetVal(v, value, body) ->
            let value' = substituteValue subst value
            let substForBody = removeSubst v subst
            if canRemoveLetValue v value' then
                letsRemoved <- letsRemoved + 1L
                match value' with
                | CpsVar _ ->
                    go (Map.add v value' substForBody) body
                | CpsConst _ ->
                    go substForBody body
            else
                CpsLetVal(v, value', go substForBody body)
        | CpsLetPrim(v, prim, args, body) when purePrimDce && valueUseCount counts v = 0L && purePrimitiveCanDrop prim ->
            primsRemoved <- primsRemoved + 1L
            go (removeSubst v subst) body
        | CpsLetPrim(v, prim, args, body) ->
            CpsLetPrim(v, prim, args |> List.map (substituteValue subst), go (removeSubst v subst) body)
        | CpsLetLoad(v, width, ptr, body) ->
            CpsLetLoad(v, width, substituteValue subst ptr, go (removeSubst v subst) body)
        | CpsStore(width, ptr, value, body) ->
            CpsStore(width, substituteValue subst ptr, substituteValue subst value, go subst body)
        | CpsLetAllocBox(v, initial, body) ->
            CpsLetAllocBox(v, substituteValue subst initial, go (removeSubst v subst) body)
        | CpsLetLoadBox(v, box, body) ->
            CpsLetLoadBox(v, substituteValue subst box, go (removeSubst v subst) body)
        | CpsStoreBox(box, value, body) ->
            CpsStoreBox(substituteValue subst box, substituteValue subst value, go subst body)
        | CpsLetMakeClosure(v, funcName, captures, body) ->
            CpsLetMakeClosure(v, funcName, captures |> List.map (substituteValue subst), go (removeSubst v subst) body)
        | CpsLetEnvGet(v, slot, body) ->
            CpsLetEnvGet(v, slot, go (removeSubst v subst) body)
        | CpsLetJsPropGet(v, obj, prop, body) ->
            CpsLetJsPropGet(v, substituteValue subst obj, prop, go (removeSubst v subst) body)
        | CpsJsPropSet(obj, prop, value, body) ->
            CpsJsPropSet(substituteValue subst obj, prop, substituteValue subst value, go subst body)
        | CpsLetJsPropGetDyn(v, obj, key, body) ->
            CpsLetJsPropGetDyn(v, substituteValue subst obj, substituteValue subst key, go (removeSubst v subst) body)
        | CpsJsPropSetDyn(obj, key, value, body) ->
            CpsJsPropSetDyn(substituteValue subst obj, substituteValue subst key, substituteValue subst value, go subst body)
        | CpsLetJsArrayGet(v, arr, idx, body) ->
            CpsLetJsArrayGet(v, substituteValue subst arr, substituteValue subst idx, go (removeSubst v subst) body)
        | CpsJsArraySet(arr, idx, value, body) ->
            CpsJsArraySet(substituteValue subst arr, substituteValue subst idx, substituteValue subst value, go subst body)
        | CpsLetJsNewArray(v, elems, body) ->
            CpsLetJsNewArray(v, elems |> List.map (substituteValue subst), go (removeSubst v subst) body)
        | CpsLetJsNewObject(v, props, body) ->
            let props' = props |> List.map (fun (name, value) -> name, substituteValue subst value)
            CpsLetJsNewObject(v, props', go (removeSubst v subst) body)
        | CpsLetFuncAddr(v, funcName, body) ->
            CpsLetFuncAddr(v, funcName, go (removeSubst v subst) body)
        | CpsLetICGet(v, obj, propHash, icDataAddr, body) ->
            CpsLetICGet(v, substituteValue subst obj, propHash, icDataAddr, go (removeSubst v subst) body)
        | CpsPushCatch(handler, body) ->
            CpsPushCatch(handler, go subst body)
        | CpsPopCatch body ->
            CpsPopCatch(go subst body)
        | CpsLetCont(name, pars, kind, contBody, body) ->
            CpsLetCont(name, pars, kind, go (removeManySubst pars subst) contBody, go subst body)
        | CpsIfJsBool(cond, thn, els) ->
            let cond' = substituteValue subst cond
            match cond' with
            | CpsConst n when foldBranches ->
                match tryJsBoolLiteral n with
                | Some true ->
                    branchesFolded <- branchesFolded + 1L
                    go subst thn
                | Some false ->
                    branchesFolded <- branchesFolded + 1L
                    go subst els
                | None ->
                    CpsIfJsBool(cond', go subst thn, go subst els)
            | _ ->
                CpsIfJsBool(cond', go subst thn, go subst els)
        | CpsIfRawBool(cond, thn, els) ->
            let cond' = substituteValue subst cond
            match cond' with
            | CpsConst n when foldBranches ->
                match tryRawBoolLiteral n with
                | Some true ->
                    branchesFolded <- branchesFolded + 1L
                    go subst thn
                | Some false ->
                    branchesFolded <- branchesFolded + 1L
                    go subst els
                | None ->
                    CpsIfRawBool(cond', go subst thn, go subst els)
            | _ ->
                CpsIfRawBool(cond', go subst thn, go subst els)
        | CpsTry(body, catches, catchAll) ->
            CpsTry(
                go subst body,
                catches |> List.map (fun (tag, pars, h) -> tag, pars, go (removeManySubst pars subst) h),
                catchAll |> Option.map (go subst))
        | CpsLetRec(funs, body) ->
            CpsLetRec(
                funs |> List.map (fun f -> { f with Body = go (removeManySubst f.Params subst) f.Body }),
                go subst body)
        | CpsAppFun(func, args, cont) ->
            CpsAppFun(func, args |> List.map (substituteValue subst), cont)
        | CpsAppFunIndirect(addr, args, cont) ->
            CpsAppFunIndirect(substituteValue subst addr, args |> List.map (substituteValue subst), cont)
        | CpsAppJsFun(func, args, cont) ->
            CpsAppJsFun(func, args |> List.map (substituteValue subst), cont)
        | CpsAppJsFunIndirect(addr, args, cont) ->
            CpsAppJsFunIndirect(substituteValue subst addr, args |> List.map (substituteValue subst), cont)
        | CpsAppJsClosure(closure, args, cont) ->
            CpsAppJsClosure(substituteValue subst closure, args |> List.map (substituteValue subst), cont)
        | CpsAppInternalClosure(closure, args, cont) ->
            CpsAppInternalClosure(substituteValue subst closure, args |> List.map (substituteValue subst), cont)
        | CpsAppFSharpClosure(closure, args, cont) ->
            CpsAppFSharpClosure(substituteValue subst closure, args |> List.map (substituteValue subst), cont)
        | CpsAppCont(cont, args) ->
            CpsAppCont(cont, args |> List.map (substituteValue subst))
        | CpsThrow(tag, payload) ->
            CpsThrow(tag, payload |> List.map (substituteValue subst))
        | CpsRethrow _ ->
            e
        | CpsHalt value ->
            CpsHalt(substituteValue subst value)

    mapProgramBodies (go Map.empty) program,
    letsRemoved,
    primsRemoved,
    branchesFolded

let optionsFromEnvironment () =
    { AdminContinuations = System.Environment.GetEnvironmentVariable("JS_CPS_OPT_ADMIN") <> "0"
      ForwardContinuations = System.Environment.GetEnvironmentVariable("JS_CPS_OPT_FORWARD") <> "0"
      InlineSingleUseContinuations = System.Environment.GetEnvironmentVariable("JS_CPS_OPT_INLINE") <> "0"
      InlineSmallMultiUseContinuations = System.Environment.GetEnvironmentVariable("JS_CPS_OPT_MULTI_INLINE") <> "0"
      PruneContinuationParams = System.Environment.GetEnvironmentVariable("JS_CPS_OPT_PRUNE_PARAMS") <> "0"
      Cleanup = System.Environment.GetEnvironmentVariable("JS_CPS_OPT_CLEANUP") <> "0"
      FoldConstantBranches = System.Environment.GetEnvironmentVariable("JS_CPS_OPT_FOLD_BRANCHES") <> "0"
      PurePrimitiveDce = System.Environment.GetEnvironmentVariable("JS_CPS_OPT_PRIM_DCE") <> "0"
      RemoveUnusedContinuations = System.Environment.GetEnvironmentVariable("JS_CPS_OPT_UNUSED_CONTS") <> "0"
      MaxIterations =
        match System.Int32.TryParse(System.Environment.GetEnvironmentVariable("JS_CPS_OPT_MAX_ITERATIONS")) with
        | true, n when n > 0 -> n
        | _ -> 6
      MaxInlineNodes =
        match System.Int64.TryParse(System.Environment.GetEnvironmentVariable("JS_CPS_OPT_INLINE_MAX_NODES")) with
        | true, n when n > 0L -> n
        | _ -> 80L
      MaxMultiInlineNodes =
        match System.Int64.TryParse(System.Environment.GetEnvironmentVariable("JS_CPS_OPT_MULTI_INLINE_MAX_NODES")) with
        | true, n when n > 0L -> n
        | _ -> 1L
      MaxMultiInlineTotalNodes =
        match System.Int64.TryParse(System.Environment.GetEnvironmentVariable("JS_CPS_OPT_MULTI_INLINE_MAX_TOTAL_NODES")) with
        | true, n when n > 0L -> n
        | _ -> 24L
      MaxMultiInlineUses =
        match System.Int32.TryParse(System.Environment.GetEnvironmentVariable("JS_CPS_OPT_MULTI_INLINE_MAX_USES")) with
        | true, n when n > 1 -> n
        | _ -> 8 }

let private disabledOptions = {
    AdminContinuations = false
    ForwardContinuations = false
    InlineSingleUseContinuations = false
    InlineSmallMultiUseContinuations = false
    PruneContinuationParams = false
    Cleanup = false
    FoldConstantBranches = false
    PurePrimitiveDce = false
    RemoveUnusedContinuations = false
    MaxIterations = 1
    MaxInlineNodes = 80L
    MaxMultiInlineNodes = 1L
    MaxMultiInlineTotalNodes = 24L
    MaxMultiInlineUses = 8
}

let private anyPassEnabled options =
    options.AdminContinuations
    || options.ForwardContinuations
    || options.InlineSingleUseContinuations
    || options.InlineSmallMultiUseContinuations
    || options.PruneContinuationParams
    || options.Cleanup
    || options.RemoveUnusedContinuations

let private optTraceEnabled () =
    System.Environment.GetEnvironmentVariable("JS_TRACE") = "1"
    || System.Environment.GetEnvironmentVariable("JS_CPS_OPT_TRACE") = "1"

let private eliminateAdminContinuations (program: CpsProgram) =
    let functions, removedFunctions =
        (([], 0L), program.Functions)
        ||> List.fold (fun (acc, removed) f ->
            let body, removedBody = optimizeExpr f.Body
            ({ f with Body = body } :: acc, removed + removedBody))
    let main, removedMain = optimizeExpr program.Main
    { Functions = List.rev functions
      Main = main },
    removedFunctions + removedMain

let private optimizeOneIteration trace iteration options program =
    let mutable current = program
    let mutable stats = emptyPassStats
    let runPass name apply describe =
        let sw =
            if trace then Some(System.Diagnostics.Stopwatch.StartNew())
            else None
        let result = apply()
        match sw with
        | Some timer ->
            eprintfn "[cps-opt-pass] iter=%d pass=%s ms=%d %s" iteration name timer.ElapsedMilliseconds (describe result)
        | None -> ()
        result

    if options.AdminContinuations then
        let optimized, removed =
            runPass
                "admin"
                (fun () -> eliminateAdminContinuations current)
                (fun (_, removed) -> sprintf "removed=%d" removed)
        current <- optimized
        stats <- addPassStats stats { emptyPassStats with AdminContinuationsRemoved = removed }

    if options.ForwardContinuations then
        let optimized, forwarded, retargeted =
            runPass
                "forward"
                (fun () -> forwardJumpContinuations current)
                (fun (_, forwarded, retargeted) -> sprintf "forwarded=%d retargeted=%d" forwarded retargeted)
        current <- optimized
        stats <- addPassStats stats { emptyPassStats with ContinuationsForwarded = forwarded; ContinuationAppsRetargeted = retargeted }

    if options.InlineSingleUseContinuations then
        let optimized, inlined, substitutions =
            runPass
                "inline"
                (fun () -> inlineSingleUseContinuations options.MaxInlineNodes current)
                (fun (_, inlined, substitutions) -> sprintf "inlined=%d substitutions=%d" inlined substitutions)
        current <- optimized
        stats <- addPassStats stats { emptyPassStats with ContinuationsInlined = inlined; ContinuationBetaSubstitutions = substitutions }

    if options.InlineSmallMultiUseContinuations then
        let optimized, inlined, substitutions =
            runPass
                "multi-inline"
                (fun () ->
                    inlineSmallMultiUseContinuations
                        options.MaxMultiInlineNodes
                        options.MaxMultiInlineTotalNodes
                        options.MaxMultiInlineUses
                        current)
                (fun (_, inlined, substitutions) -> sprintf "inlined=%d substitutions=%d" inlined substitutions)
        current <- optimized
        stats <- addPassStats stats { emptyPassStats with ContinuationsMultiInlined = inlined; ContinuationMultiBetaSubstitutions = substitutions }

    if options.PruneContinuationParams then
        let optimized, prunedParams, prunedArgs =
            runPass
                "prune"
                (fun () -> pruneContinuationParams current)
                (fun (_, prunedParams, prunedArgs) -> sprintf "params=%d args=%d" prunedParams prunedArgs)
        current <- optimized
        stats <- addPassStats stats { emptyPassStats with ContinuationParamsRemoved = prunedParams; ContinuationArgsRemoved = prunedArgs }

    if options.Cleanup then
        let optimized, letsRemoved, primsRemoved, branchesFolded =
            runPass
                "cleanup"
                (fun () -> cleanupExprs options.FoldConstantBranches options.PurePrimitiveDce current)
                (fun (_, letsRemoved, primsRemoved, branchesFolded) ->
                    sprintf "lets=%d prims=%d branches=%d" letsRemoved primsRemoved branchesFolded)
        current <- optimized
        stats <- addPassStats stats {
            emptyPassStats with
                LetBindingsRemoved = letsRemoved
                PrimitiveBindingsRemoved = primsRemoved
                BranchesFolded = branchesFolded
        }

    if options.RemoveUnusedContinuations then
        let optimized, removed =
            runPass
                "unused"
                (fun () -> removeUnusedContinuations current)
                (fun (_, removed) -> sprintf "removed=%d" removed)
        current <- optimized
        stats <- addPassStats stats { emptyPassStats with ContinuationsRemoved = removed }

    current, stats

let optimizeProgramWithOptions (options: OptimizeOptions) (program: CpsProgram) : CpsProgram * OptimizeStats =
    let before = measureProgram program
    let mutable current = program
    let mutable totalStats = emptyPassStats
    let mutable iterations = 0
    let trace = optTraceEnabled()

    if anyPassEnabled options then
        let maxIterations = max 1 options.MaxIterations
        let minResidualProgress = minResidualIterationProgress()
        let mutable keepGoing = true
        while keepGoing && iterations < maxIterations do
            iterations <- iterations + 1
            let optimized, iterationStats = optimizeOneIteration trace iterations options current
            current <- optimized
            totalStats <- addPassStats totalStats iterationStats
            keepGoing <- shouldContinueIteration minResidualProgress iterationStats
            if trace && passStatsChanged iterationStats && not keepGoing && iterations < maxIterations then
                eprintfn
                    "[cps-opt] stopping after iter=%d residualProgress=%d minResidualProgress=%d"
                    iterations
                    (residualCleanupProgress iterationStats)
                    minResidualProgress

    let after = measureProgram current
    current,
    { Before = before
      After = after
      FixedPointIterations = iterations
      AdminContinuationsRemoved = totalStats.AdminContinuationsRemoved
      ContinuationsForwarded = totalStats.ContinuationsForwarded
      ContinuationAppsRetargeted = totalStats.ContinuationAppsRetargeted
      ContinuationsInlined = totalStats.ContinuationsInlined
      ContinuationBetaSubstitutions = totalStats.ContinuationBetaSubstitutions
      ContinuationsMultiInlined = totalStats.ContinuationsMultiInlined
      ContinuationMultiBetaSubstitutions = totalStats.ContinuationMultiBetaSubstitutions
      ContinuationParamsRemoved = totalStats.ContinuationParamsRemoved
      ContinuationArgsRemoved = totalStats.ContinuationArgsRemoved
      ContinuationsRemoved = totalStats.ContinuationsRemoved
      LetBindingsRemoved = totalStats.LetBindingsRemoved
      PrimitiveBindingsRemoved = totalStats.PrimitiveBindingsRemoved
      BranchesFolded = totalStats.BranchesFolded }

let optimizeProgramWithStats (program: CpsProgram) : CpsProgram * OptimizeStats =
    optimizeProgramWithOptions (optionsFromEnvironment()) program

let optimizeProgram program =
    optimizeProgramWithStats program |> fst

let optimizeProgramAdminOnly program =
    optimizeProgramWithOptions { disabledOptions with AdminContinuations = true } program |> fst

let optimizeProgramPruneOnly program =
    optimizeProgramWithOptions { disabledOptions with PruneContinuationParams = true } program |> fst
