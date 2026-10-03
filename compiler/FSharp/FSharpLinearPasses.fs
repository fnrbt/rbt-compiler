/// F#-front-end pass over the linear IR: scalar replacement of fresh F#
/// aggregates (tuples / records / union cases / list cells / arrays whose
/// constructor result is only ever projected, never escapes).
///
/// Supplied to the generic pipeline through the F# language pack
/// (FSharpPack.fs); the JS engine does not run it.
module Js.FSharpBackend.LinearPasses

open Js.IR
open Js.IR.Ident
open Js.IR.Types
open Js.IR.SemanticDomains
open Js.IR.Linearity

let private rebuildIfLike raw cond thn els =
    if raw then LIfRawBool(cond, thn, els) else LIfJsBool(cond, thn, els)

type private LinearFSharpAggregateStats = {
    ConstructorsRemoved: int64
    ProjectionsForwarded: int64
    LengthsForwarded: int64
}

let private emptyLinearFSharpAggregateStats = {
    ConstructorsRemoved = 0L
    ProjectionsForwarded = 0L
    LengthsForwarded = 0L
}

let private addLinearFSharpAggregateStats a b = {
    ConstructorsRemoved = a.ConstructorsRemoved + b.ConstructorsRemoved
    ProjectionsForwarded = a.ProjectionsForwarded + b.ProjectionsForwarded
    LengthsForwarded = a.LengthsForwarded + b.LengthsForwarded
}

let private linearFSharpAggregateOptimizeEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_FSHARP_AGG") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private shouldTraceLinearFSharpAggregateOptimize () =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_FSHARP_AGG_TRACE") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let private isFSharpAggregateConstructorName name =
    BuiltinMetadata.isFSharpLinearAggregateConstructorName name

let private isFSharpAggregateConstructorPrim prim =
    match lprimBuiltinName prim with
    | Some name -> isFSharpAggregateConstructorName name
    | None -> false

type private FreshAggregateUsePlan = {
    SlotUses: Map<int64, int>
    Projections: int64
    Lengths: int64
}

let private emptyFreshAggregateUsePlan = {
    SlotUses = Map.empty
    Projections = 0L
    Lengths = 0L
}

let private addFreshAggregateSlotUse slot plan =
    let count =
        plan.SlotUses
        |> Map.tryFind slot
        |> Option.defaultValue 0
    { plan with
        SlotUses = Map.add slot (count + 1) plan.SlotUses
        Projections = plan.Projections + 1L }

let private addFreshAggregateLengthUse plan =
    { plan with Lengths = plan.Lengths + 1L }

let private smiConst (n: int) =
    int64 ((n <<< 3) ||| 1)

let private valueUsesAny aliases = function
    | LVar id -> Set.contains id aliases
    | LConst _ -> false

let private valuesUseAny aliases values =
    values |> List.exists (valueUsesAny aliases)

let private propsUseAny aliases props =
    props |> List.exists (fun (_, value) -> valueUsesAny aliases value)

let rec private exprMentionsAliases aliases expr =
    if Set.isEmpty aliases then
        false
    else
        let many values = values |> List.exists (valueUsesAny aliases)
        match expr with
        | LLetVal(var, value, body) ->
            valueUsesAny aliases value
            || exprMentionsAliases (Set.remove var aliases) body
        | LLetPrim(var, _, args, body) ->
            many args
            || exprMentionsAliases (Set.remove var aliases) body
        | LLetLoad(var, _, ptr, body) ->
            valueUsesAny aliases ptr
            || exprMentionsAliases (Set.remove var aliases) body
        | LStore(_, ptr, value, body) ->
            valueUsesAny aliases ptr
            || valueUsesAny aliases value
            || exprMentionsAliases aliases body
        | LLetAllocBox(var, initial, body) ->
            valueUsesAny aliases initial
            || exprMentionsAliases (Set.remove var aliases) body
        | LLetLoadBox(var, box, body) ->
            valueUsesAny aliases box
            || exprMentionsAliases (Set.remove var aliases) body
        | LStoreBox(box, value, body) ->
            valueUsesAny aliases box
            || valueUsesAny aliases value
            || exprMentionsAliases aliases body
        | LLetMakeClosure(var, _, captures, body) ->
            many captures
            || exprMentionsAliases (Set.remove var aliases) body
        | LLetEnvGet(var, env, _, body) ->
            Set.contains env aliases
            || exprMentionsAliases (Set.remove var aliases) body
        | LLetJsPropGet(var, obj, _, body) ->
            valueUsesAny aliases obj
            || exprMentionsAliases (Set.remove var aliases) body
        | LJsPropSet(obj, _, value, body) ->
            valueUsesAny aliases obj
            || valueUsesAny aliases value
            || exprMentionsAliases aliases body
        | LLetJsPropGetDyn(var, obj, key, body)
        | LLetJsArrayGet(var, obj, key, body) ->
            valueUsesAny aliases obj
            || valueUsesAny aliases key
            || exprMentionsAliases (Set.remove var aliases) body
        | LJsPropSetDyn(obj, key, value, body)
        | LJsArraySet(obj, key, value, body) ->
            valueUsesAny aliases obj
            || valueUsesAny aliases key
            || valueUsesAny aliases value
            || exprMentionsAliases aliases body
        | LLetJsNewArray(var, elems, body) ->
            many elems
            || exprMentionsAliases (Set.remove var aliases) body
        | LLetJsNewObject(var, props, body) ->
            propsUseAny aliases props
            || exprMentionsAliases (Set.remove var aliases) body
        | LLetFuncAddr(var, _, body) ->
            exprMentionsAliases (Set.remove var aliases) body
        | LLetICGet(var, obj, _, _, body) ->
            valueUsesAny aliases obj
            || exprMentionsAliases (Set.remove var aliases) body
        | LPushCatch(handler, body) ->
            Set.contains handler aliases
            || exprMentionsAliases aliases body
        | LPopCatch body ->
            exprMentionsAliases aliases body
        | LLetAwait(var, promise, asyncPromise, resumeCont, resumeBody) ->
            valueUsesAny aliases promise
            || Set.contains asyncPromise aliases
            || Set.contains resumeCont aliases
            || exprMentionsAliases (Set.remove var aliases) resumeBody
        | LLetCont(name, pars, _, contBody, body) ->
            let aliasesForCont =
                pars
                |> List.fold (fun acc p -> Set.remove p acc) aliases
                |> Set.remove name
            let aliasesForBody = Set.remove name aliases
            exprMentionsAliases aliasesForCont contBody
            || exprMentionsAliases aliasesForBody body
        | LAppCont(cont, args) ->
            Set.contains cont aliases || many args
        | LIfJsBool(cond, thn, els)
        | LIfRawBool(cond, thn, els) ->
            valueUsesAny aliases cond
            || exprMentionsAliases aliases thn
            || exprMentionsAliases aliases els
        | LCall(var, func, args, body) ->
            Set.contains func aliases
            || many args
            || exprMentionsAliases (Set.remove var aliases) body
        | LJsCall(var, func, args, body) ->
            Set.contains func aliases
            || many args
            || exprMentionsAliases (Set.remove var aliases) body
        | LCallIndirect(var, addr, args, body) ->
            valueUsesAny aliases addr
            || many args
            || exprMentionsAliases (Set.remove var aliases) body
        | LJsCallIndirect(var, addr, args, body) ->
            valueUsesAny aliases addr
            || many args
            || exprMentionsAliases (Set.remove var aliases) body
        | LJsClosureCall(var, closure, args, body) ->
            valueUsesAny aliases closure
            || many args
            || exprMentionsAliases (Set.remove var aliases) body
        | LInternalClosureCall(var, closure, args, body) ->
            valueUsesAny aliases closure
            || many args
            || exprMentionsAliases (Set.remove var aliases) body
        | LFSharpClosureCall(var, closure, args, body) ->
            valueUsesAny aliases closure
            || many args
            || exprMentionsAliases (Set.remove var aliases) body
        | LTry(body, catches, catchAll) ->
            exprMentionsAliases aliases body
            || (catches
                |> List.exists (fun (_, pars, handler) ->
                    let aliasesForHandler =
                        pars |> List.fold (fun acc p -> Set.remove p acc) aliases
                    exprMentionsAliases aliasesForHandler handler))
            || (catchAll |> Option.exists (exprMentionsAliases aliases))
        | LThrow(_, payload) ->
            many payload
        | LRethrow _ ->
            false
        | LHalt value ->
            valueUsesAny aliases value

let private tryConstNonNegativeSlot elems index =
    if index >= 0L && index < int64 (List.length elems) then
        Some index
    else
        None

let private tryFreshAggregateProjectionSlot aliases elems prim args =
    match prim, args with
    | BuiltinName name, [LVar aggregate] when Set.contains aggregate aliases ->
        match BuiltinMetadata.tryFreshAggregateProjectionShape name with
        | Some (BuiltinMetadata.FixedSlotProjection index) ->
            tryConstNonNegativeSlot elems index
            |> Option.map (fun slot -> aggregate, slot)
        | _ ->
            None
    | BuiltinName name, [LVar aggregate; LConst index] when Set.contains aggregate aliases ->
        match BuiltinMetadata.tryFreshAggregateProjectionShape name with
        | Some BuiltinMetadata.IndexedSlotProjection ->
            tryConstNonNegativeSlot elems index
            |> Option.map (fun slot -> aggregate, slot)
        | _ ->
            None
    | BuiltinName name, [LVar aggregate; LConst index; LConst length]
        when Set.contains aggregate aliases ->
        match BuiltinMetadata.tryFreshAggregateProjectionShape name with
        | Some BuiltinMetadata.IndexedSlotWithKnownLengthProjection when length = int64 (List.length elems) ->
            tryConstNonNegativeSlot elems index
            |> Option.map (fun slot -> aggregate, slot)
        | _ ->
            None
    | _ ->
        None

let private tryFreshAggregateLengthRead aliases prim args =
    match prim, args with
    | BuiltinName name, [LVar aggregate] when Set.contains aggregate aliases && BuiltinMetadata.isFreshAggregateLengthReadBuiltinName name ->
        Some aggregate
    | _ -> None

/// Every slot the plan forwards must name an element we can substitute for it.
/// A constant element can be substituted at any number of use sites; a variable
/// element is substituted by name, so re-reading the same variable slot would
/// duplicate that name. Both are fine now that names are not linear, but the
/// pass has never forwarded a repeated variable slot and this keeps that shape
/// stable. Elements must also be pairwise distinct: repeating a variable across
/// two slots would make the slot->element map ambiguous.
let private aggregatePlanIsSubstitutable elems plan =
    let elemVars =
        elems
        |> List.choose (function LVar id -> Some id | LConst _ -> None)
    let distinctElemVars = elemVars.Length = (elemVars |> Set.ofList |> Set.count)
    distinctElemVars
    && (plan.SlotUses
        |> Map.forall (fun slot count ->
            match List.tryItem (int slot) elems with
            | Some (LConst _) -> true
            | Some (LVar _) -> count <= 1
            | None -> false))

/// Removing the constructor is a win as soon as it forwards a read: the
/// elements stay bound where they already were, and any element left unread
/// just becomes a dead binding for LowIR DCE to collect.
let private aggregatePlanIsProfitable plan =
    plan.Projections + plan.Lengths > 0L

let private optimizeLinearFSharpAggregates (prog: LProgram) =
    if not (linearFSharpAggregateOptimizeEnabled()) then
        prog, emptyLinearFSharpAggregateStats
    else
        let rec optExpr expr : LExpr * LinearFSharpAggregateStats =
            match expr with
            | LLetPrim(var, prim, elems, body) when isFSharpAggregateConstructorPrim prim ->
                match tryEliminateFreshAggregate var elems body with
                | Some(body', stats) ->
                    body', { stats with ConstructorsRemoved = stats.ConstructorsRemoved + 1L }
                | None ->
                    let body', stats = optExpr body
                    LLetPrim(var, prim, elems, body'), stats
            | LLetVal(var, value, body) ->
                let body', stats = optExpr body
                LLetVal(var, value, body'), stats
            | LLetPrim(var, prim, args, body) ->
                let body', stats = optExpr body
                LLetPrim(var, prim, args, body'), stats
            | LLetLoad(var, width, ptr, body) ->
                let body', stats = optExpr body
                LLetLoad(var, width, ptr, body'), stats
            | LStore(width, ptr, value, body) ->
                let body', stats = optExpr body
                LStore(width, ptr, value, body'), stats
            | LLetAllocBox(var, initial, body) ->
                let body', stats = optExpr body
                LLetAllocBox(var, initial, body'), stats
            | LLetLoadBox(var, box, body) ->
                let body', stats = optExpr body
                LLetLoadBox(var, box, body'), stats
            | LStoreBox(box, value, body) ->
                let body', stats = optExpr body
                LStoreBox(box, value, body'), stats
            | LLetMakeClosure(var, funcName, captures, body) ->
                let body', stats = optExpr body
                LLetMakeClosure(var, funcName, captures, body'), stats
            | LLetEnvGet(var, env, slot, body) ->
                let body', stats = optExpr body
                LLetEnvGet(var, env, slot, body'), stats
            | LLetJsPropGet(var, obj, prop, body) ->
                let body', stats = optExpr body
                LLetJsPropGet(var, obj, prop, body'), stats
            | LJsPropSet(obj, prop, value, body) ->
                let body', stats = optExpr body
                LJsPropSet(obj, prop, value, body'), stats
            | LLetJsPropGetDyn(var, obj, key, body) ->
                let body', stats = optExpr body
                LLetJsPropGetDyn(var, obj, key, body'), stats
            | LJsPropSetDyn(obj, key, value, body) ->
                let body', stats = optExpr body
                LJsPropSetDyn(obj, key, value, body'), stats
            | LLetJsArrayGet(var, arr, idx, body) ->
                let body', stats = optExpr body
                LLetJsArrayGet(var, arr, idx, body'), stats
            | LJsArraySet(arr, idx, value, body) ->
                let body', stats = optExpr body
                LJsArraySet(arr, idx, value, body'), stats
            | LLetJsNewArray(var, elems, body) ->
                let body', stats = optExpr body
                LLetJsNewArray(var, elems, body'), stats
            | LLetJsNewObject(var, props, body) ->
                let body', stats = optExpr body
                LLetJsNewObject(var, props, body'), stats
            | LLetFuncAddr(var, funcName, body) ->
                let body', stats = optExpr body
                LLetFuncAddr(var, funcName, body'), stats
            | LLetICGet(var, obj, propHash, icDataAddr, body) ->
                let body', stats = optExpr body
                LLetICGet(var, obj, propHash, icDataAddr, body'), stats
            | LPushCatch(handler, body) ->
                let body', stats = optExpr body
                LPushCatch(handler, body'), stats
            | LPopCatch body ->
                let body', stats = optExpr body
                LPopCatch body', stats
            | LLetAwait(var, promise, asyncPromise, resumeCont, resumeBody) ->
                let resumeBody', stats = optExpr resumeBody
                LLetAwait(var, promise, asyncPromise, resumeCont, resumeBody'), stats
            | LLetCont(name, pars, kind, contBody, body) ->
                let contBody', contStats = optExpr contBody
                let body', bodyStats = optExpr body
                LLetCont(name, pars, kind, contBody', body'), addLinearFSharpAggregateStats contStats bodyStats
            | LIfJsBool(cond, thn, els)
            | LIfRawBool(cond, thn, els) ->
                let raw = match expr with LIfRawBool _ -> true | _ -> false
                let thn', thnStats = optExpr thn
                let els', elsStats = optExpr els
                rebuildIfLike raw cond thn' els', addLinearFSharpAggregateStats thnStats elsStats
            | LCall(var, func, args, body) ->
                let body', stats = optExpr body
                LCall(var, func, args, body'), stats
            | LJsCall(var, func, args, body) ->
                let body', stats = optExpr body
                LJsCall(var, func, args, body'), stats
            | LCallIndirect(var, addr, args, body) ->
                let body', stats = optExpr body
                LCallIndirect(var, addr, args, body'), stats
            | LJsCallIndirect(var, addr, args, body) ->
                let body', stats = optExpr body
                LJsCallIndirect(var, addr, args, body'), stats
            | LJsClosureCall(var, closure, args, body) ->
                let body', stats = optExpr body
                LJsClosureCall(var, closure, args, body'), stats
            | LInternalClosureCall(var, closure, args, body) ->
                let body', stats = optExpr body
                LInternalClosureCall(var, closure, args, body'), stats
            | LFSharpClosureCall(var, closure, args, body) ->
                let body', stats = optExpr body
                LFSharpClosureCall(var, closure, args, body'), stats
            | LTry(body, catches, catchAll) ->
                let body', bodyStats = optExpr body
                let catches', catchStats =
                    (([], emptyLinearFSharpAggregateStats), catches)
                    ||> List.fold (fun (items, stats) (tag, pars, handler) ->
                        let handler', handlerStats = optExpr handler
                        (tag, pars, handler') :: items, addLinearFSharpAggregateStats stats handlerStats)
                let catchAll', allStats =
                    match catchAll with
                    | Some handler ->
                        let handler', handlerStats = optExpr handler
                        Some handler', handlerStats
                    | None ->
                        None, emptyLinearFSharpAggregateStats
                LTry(body', List.rev catches', catchAll'),
                    addLinearFSharpAggregateStats bodyStats (addLinearFSharpAggregateStats catchStats allStats)
            | LAppCont _
            | LThrow _
            | LRethrow _
            | LHalt _ ->
                expr, emptyLinearFSharpAggregateStats

        and tryAnalyzeFreshAggregate aliases elems plan expr =
            if Set.isEmpty aliases then
                Some plan
            else
                match expr with
                | LLetVal(alias, LVar source, body) when Set.contains source aliases ->
                    // A name is no longer consumed by being used, so `source`
                    // stays an alias alongside the new one.
                    tryAnalyzeFreshAggregate (Set.add alias aliases) elems plan body
                | LLetVal(alias, value, body) ->
                    if Set.contains alias aliases || valueUsesAny aliases value then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LLetPrim(var, prim, args, body) ->
                    match tryFreshAggregateProjectionSlot aliases elems prim args with
                    | Some(_, slot) ->
                        // Reading through an alias does not retire it; the plan's
                        // per-slot counts are what bound the rewrite.
                        tryAnalyzeFreshAggregate aliases elems (addFreshAggregateSlotUse slot plan) body
                    | None ->
                        match tryFreshAggregateLengthRead aliases prim args with
                        | Some _ ->
                            tryAnalyzeFreshAggregate aliases elems (addFreshAggregateLengthUse plan) body
                        | None ->
                            if Set.contains var aliases || valuesUseAny aliases args then None
                            else tryAnalyzeFreshAggregate aliases elems plan body
                | LLetLoad(var, _, ptr, body) ->
                    if Set.contains var aliases || valueUsesAny aliases ptr then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LStore(_, ptr, value, body) ->
                    if valueUsesAny aliases ptr || valueUsesAny aliases value then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LLetAllocBox(var, initial, body) ->
                    if Set.contains var aliases || valueUsesAny aliases initial then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LLetLoadBox(var, box, body) ->
                    if Set.contains var aliases || valueUsesAny aliases box then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LStoreBox(box, value, body) ->
                    if valueUsesAny aliases box || valueUsesAny aliases value then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LLetMakeClosure(var, _, captures, body) ->
                    if Set.contains var aliases || valuesUseAny aliases captures then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LLetEnvGet(var, env, _, body) ->
                    if Set.contains var aliases || Set.contains env aliases then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LLetJsPropGet(var, obj, _, body) ->
                    if Set.contains var aliases || valueUsesAny aliases obj then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LJsPropSet(obj, _, value, body) ->
                    if valueUsesAny aliases obj || valueUsesAny aliases value then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LLetJsPropGetDyn(var, obj, key, body) ->
                    if Set.contains var aliases || valueUsesAny aliases obj || valueUsesAny aliases key then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LJsPropSetDyn(obj, key, value, body) ->
                    if valueUsesAny aliases obj || valueUsesAny aliases key || valueUsesAny aliases value then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LLetJsArrayGet(var, arr, idx, body) ->
                    if Set.contains var aliases || valueUsesAny aliases arr || valueUsesAny aliases idx then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LJsArraySet(arr, idx, value, body) ->
                    if valueUsesAny aliases arr || valueUsesAny aliases idx || valueUsesAny aliases value then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LLetJsNewArray(var, arrayElems, body) ->
                    if Set.contains var aliases || valuesUseAny aliases arrayElems then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LLetJsNewObject(var, props, body) ->
                    if Set.contains var aliases || propsUseAny aliases props then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LLetFuncAddr(var, _, body) ->
                    if Set.contains var aliases then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LLetICGet(var, obj, _, _, body) ->
                    if Set.contains var aliases || valueUsesAny aliases obj then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LPushCatch _
                | LPopCatch _ ->
                    None
                | LLetAwait(var, promise, asyncPromise, resumeCont, resumeBody) ->
                    if Set.contains var aliases || valueUsesAny aliases promise || Set.contains asyncPromise aliases || Set.contains resumeCont aliases || exprMentionsAliases aliases resumeBody then None
                    else Some plan
                | LCall(var, func, args, body) ->
                    if Set.contains var aliases || Set.contains func aliases || valuesUseAny aliases args then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LJsCall(var, func, args, body) ->
                    if Set.contains var aliases || Set.contains func aliases || valuesUseAny aliases args then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LCallIndirect(var, addr, args, body) ->
                    if Set.contains var aliases || valueUsesAny aliases addr || valuesUseAny aliases args then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LJsCallIndirect(var, addr, args, body) ->
                    if Set.contains var aliases || valueUsesAny aliases addr || valuesUseAny aliases args then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LJsClosureCall(var, closure, args, body) ->
                    if Set.contains var aliases || valueUsesAny aliases closure || valuesUseAny aliases args then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LInternalClosureCall(var, closure, args, body) ->
                    if Set.contains var aliases || valueUsesAny aliases closure || valuesUseAny aliases args then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LFSharpClosureCall(var, closure, args, body) ->
                    if Set.contains var aliases || valueUsesAny aliases closure || valuesUseAny aliases args then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LLetCont _
                | LIfJsBool _
                | LIfRawBool _
                | LTry _
                | LAppCont _
                | LThrow _
                | LRethrow _
                | LHalt _ ->
                    if exprMentionsAliases aliases expr then None else Some plan

        and rewriteFreshAggregateUses aliases elems expr =
            if Set.isEmpty aliases then
                optExpr expr
            else
                match expr with
                | LLetVal(alias, LVar source, body) when Set.contains source aliases ->
                    rewriteFreshAggregateUses (Set.add alias aliases) elems body
                | LLetVal(var, value, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LLetVal(var, value, body'), stats
                | LLetPrim(var, prim, args, body) ->
                    match tryFreshAggregateProjectionSlot aliases elems prim args with
                    | Some(_, slot) ->
                        let body', stats = rewriteFreshAggregateUses aliases elems body
                        let value = List.item (int slot) elems
                        LLetVal(var, value, body'),
                            { stats with ProjectionsForwarded = stats.ProjectionsForwarded + 1L }
                    | None ->
                        match tryFreshAggregateLengthRead aliases prim args with
                        | Some _ ->
                            let body', stats = rewriteFreshAggregateUses aliases elems body
                            LLetVal(var, LConst(smiConst elems.Length), body'),
                                { stats with LengthsForwarded = stats.LengthsForwarded + 1L }
                        | None ->
                            let body', stats = rewriteFreshAggregateUses aliases elems body
                            LLetPrim(var, prim, args, body'), stats
                | LLetLoad(var, width, ptr, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LLetLoad(var, width, ptr, body'), stats
                | LStore(width, ptr, value, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LStore(width, ptr, value, body'), stats
                | LLetAllocBox(var, initial, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LLetAllocBox(var, initial, body'), stats
                | LLetLoadBox(var, box, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LLetLoadBox(var, box, body'), stats
                | LStoreBox(box, value, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LStoreBox(box, value, body'), stats
                | LLetMakeClosure(var, funcName, captures, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LLetMakeClosure(var, funcName, captures, body'), stats
                | LLetEnvGet(var, env, slot, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LLetEnvGet(var, env, slot, body'), stats
                | LLetJsPropGet(var, obj, prop, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LLetJsPropGet(var, obj, prop, body'), stats
                | LJsPropSet(obj, prop, value, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LJsPropSet(obj, prop, value, body'), stats
                | LLetJsPropGetDyn(var, obj, key, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LLetJsPropGetDyn(var, obj, key, body'), stats
                | LJsPropSetDyn(obj, key, value, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LJsPropSetDyn(obj, key, value, body'), stats
                | LLetJsArrayGet(var, arr, idx, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LLetJsArrayGet(var, arr, idx, body'), stats
                | LJsArraySet(arr, idx, value, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LJsArraySet(arr, idx, value, body'), stats
                | LLetJsNewArray(var, arrayElems, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LLetJsNewArray(var, arrayElems, body'), stats
                | LLetJsNewObject(var, props, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LLetJsNewObject(var, props, body'), stats
                | LLetFuncAddr(var, funcName, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LLetFuncAddr(var, funcName, body'), stats
                | LLetICGet(var, obj, propHash, icDataAddr, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LLetICGet(var, obj, propHash, icDataAddr, body'), stats
                | LCall(var, func, args, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LCall(var, func, args, body'), stats
                | LCallIndirect(var, addr, args, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LCallIndirect(var, addr, args, body'), stats
                | LJsClosureCall(var, closure, args, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LJsClosureCall(var, closure, args, body'), stats
                | LInternalClosureCall(var, closure, args, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LInternalClosureCall(var, closure, args, body'), stats
                | LFSharpClosureCall(var, closure, args, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LFSharpClosureCall(var, closure, args, body'), stats
                | _ ->
                    if exprMentionsAliases aliases expr then
                        failwith "unexpected escaping use while rewriting fresh F# aggregate"
                    else
                        optExpr expr

        and tryEliminateFreshAggregate aggregate elems body =
            let aliases = Set.singleton aggregate
            match tryAnalyzeFreshAggregate aliases elems emptyFreshAggregateUsePlan body with
            | Some plan when aggregatePlanIsSubstitutable elems plan && aggregatePlanIsProfitable plan ->
                Some(rewriteFreshAggregateUses aliases elems body)
            | _ ->
                None

        let functions, functionStats =
            (([], emptyLinearFSharpAggregateStats), prog.Functions)
            ||> List.fold (fun (items, stats) f ->
                let body', bodyStats = optExpr f.Body
                ({ f with Body = body' } :: items, addLinearFSharpAggregateStats stats bodyStats))
        let main, mainStats = optExpr prog.Main
        { Functions = List.rev functions; Main = main },
            addLinearFSharpAggregateStats functionStats mainStats

let private runFreshAggregateElimination (prog: LProgram) : LProgram =
    let optimized, aggregateStats = optimizeLinearFSharpAggregates prog
    if shouldTraceLinearFSharpAggregateOptimize()
       && (aggregateStats.ConstructorsRemoved <> 0L
           || aggregateStats.ProjectionsForwarded <> 0L
           || aggregateStats.LengthsForwarded <> 0L) then
        eprintfn
            "[linear-fsharp-agg] constructorsRemoved=%d projectionsForwarded=%d lengthsForwarded=%d"
            aggregateStats.ConstructorsRemoved
            aggregateStats.ProjectionsForwarded
            aggregateStats.LengthsForwarded
    optimized

let programPasses : ProgramPass list =
    [ { Name = "fsharp-fresh-aggregate-elimination"
        Run = runFreshAggregateElimination } ]
