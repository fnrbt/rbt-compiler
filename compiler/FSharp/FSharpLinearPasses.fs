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

// ============================================================================
// Let-chains
//
// Functions can nest through either the ordinary binding body or a structured child.
// The walkers below keep both kinds of pending work off the native stack.
// ============================================================================

/// The rest of the chain after a node that goes on in exactly one place: every let-like node,
/// every call, LPushCatch / LPopCatch, and the BODY of LLetCont (not its continuation body).
/// None for a branch or a terminator.
let private tryChainBody (e: LExpr) : LExpr option =
    match e with
    | LLetVal(_, _, body)
    | LLetPrim(_, _, _, body)
    | LLetLoad(_, _, _, _, body)
    | LStore(_, _, _, body)
    | LLetAllocBox(_, _, body)
    | LLetLoadBox(_, _, body)
    | LStoreBox(_, _, body)
    | LLetMakeClosure(_, _, _, body)
    | LLetEnvGet(_, _, _, body)
    | LLetJsPropGet(_, _, _, body)
    | LJsPropSet(_, _, _, body)
    | LLetJsPropGetDyn(_, _, _, body)
    | LJsPropSetDyn(_, _, _, body)
    | LLetJsNewArray(_, _, body)
    | LLetFuncAddr(_, _, body)
    | LLetICGet(_, _, _, _, body)
    | LLetCont(_, _, _, _, body)
    | LCall(_, _, _, body)
    | LCallIndirect(_, _, _, body)
    | LJsCall(_, _, _, body)
    | LJsCallIndirect(_, _, _, body)
    | LJsClosureCall(_, _, _, body)
    | LInternalClosureCall(_, _, _, body)
    | LPushCatch(_, body)
    | LPopCatch body -> Some body
    | LAppCont _ | LIfTaggedBool _ | LIfRawBool _ | LTry _ | LThrow _ | LHalt _ -> None

/// The same node with the rest of its chain replaced (see tryChainBody).
let private withChainBody (node: LExpr) (body: LExpr) : LExpr =
    match node with
    | LLetVal(v, value, _) -> LLetVal(v, value, body)
    | LLetPrim(v, prim, args, _) -> LLetPrim(v, prim, args, body)
    | LLetLoad(v, width, kind, ptr, _) -> LLetLoad(v, width, kind, ptr, body)
    | LStore(width, ptr, value, _) -> LStore(width, ptr, value, body)
    | LLetAllocBox(v, initial, _) -> LLetAllocBox(v, initial, body)
    | LLetLoadBox(v, box, _) -> LLetLoadBox(v, box, body)
    | LStoreBox(box, value, _) -> LStoreBox(box, value, body)
    | LLetMakeClosure(v, funcName, captures, _) -> LLetMakeClosure(v, funcName, captures, body)
    | LLetEnvGet(v, env, slot, _) -> LLetEnvGet(v, env, slot, body)
    | LLetJsPropGet(v, obj, prop, _) -> LLetJsPropGet(v, obj, prop, body)
    | LJsPropSet(obj, prop, value, _) -> LJsPropSet(obj, prop, value, body)
    | LLetJsPropGetDyn(v, obj, key, _) -> LLetJsPropGetDyn(v, obj, key, body)
    | LJsPropSetDyn(obj, key, value, _) -> LJsPropSetDyn(obj, key, value, body)
    | LLetJsNewArray(v, elems, _) -> LLetJsNewArray(v, elems, body)
    | LLetFuncAddr(v, funcName, _) -> LLetFuncAddr(v, funcName, body)
    | LLetICGet(v, obj, propHash, icDataAddr, _) -> LLetICGet(v, obj, propHash, icDataAddr, body)
    | LLetCont(name, pars, kind, contBody, _) -> LLetCont(name, pars, kind, contBody, body)
    | LCall(v, func, args, _) -> LCall(v, func, args, body)
    | LCallIndirect(v, addr, args, _) -> LCallIndirect(v, addr, args, body)
    | LJsCall(v, func, args, _) -> LJsCall(v, func, args, body)
    | LJsCallIndirect(v, addr, args, _) -> LJsCallIndirect(v, addr, args, body)
    | LJsClosureCall(v, closure, args, _) -> LJsClosureCall(v, closure, args, body)
    | LInternalClosureCall(v, closure, args, _) -> LInternalClosureCall(v, closure, args, body)
    | LPushCatch(handler, _) -> LPushCatch(handler, body)
    | LPopCatch _ -> LPopCatch body
    | LAppCont _ | LIfTaggedBool _ | LIfRawBool _ | LTry _ | LThrow _ | LHalt _ ->
        failwith "withChainBody: not a chain node"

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
    HeapRecords.isLinearAggregateConstructorName name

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

/// Does `expr` use any of `aliases` (a binding of the same name hides it below)? An explicit work
/// list, not recursion: a function body nests as deep as it is long.
let private exprMentionsAliases (aliases: Set<_>) (expr: LExpr) : bool =
    let work = System.Collections.Generic.Stack<Set<_> * LExpr>()
    work.Push((aliases, expr))
    let mutable found = false
    while not found && work.Count > 0 do
        let aliases, expr = work.Pop()
        if not (Set.isEmpty aliases) then
            let many values = values |> List.exists (valueUsesAny aliases)
            let next a e = work.Push((a, e))
            let here =
                match expr with
                | LLetVal(var, value, body) ->
                    next (Set.remove var aliases) body
                    valueUsesAny aliases value
                | LLetPrim(var, _, args, body) ->
                    next (Set.remove var aliases) body
                    many args
                | LLetLoad(var, _, _, ptr, body) ->
                    next (Set.remove var aliases) body
                    valueUsesAny aliases ptr
                | LStore(_, ptr, value, body) ->
                    next aliases body
                    valueUsesAny aliases ptr || valueUsesAny aliases value
                | LLetAllocBox(var, initial, body) ->
                    next (Set.remove var aliases) body
                    valueUsesAny aliases initial
                | LLetLoadBox(var, box, body) ->
                    next (Set.remove var aliases) body
                    valueUsesAny aliases box
                | LStoreBox(box, value, body) ->
                    next aliases body
                    valueUsesAny aliases box || valueUsesAny aliases value
                | LLetMakeClosure(var, _, captures, body) ->
                    next (Set.remove var aliases) body
                    many captures
                | LLetEnvGet(var, env, _, body) ->
                    next (Set.remove var aliases) body
                    Set.contains env aliases
                | LLetJsPropGet(var, obj, _, body) ->
                    next (Set.remove var aliases) body
                    valueUsesAny aliases obj
                | LJsPropSet(obj, _, value, body) ->
                    next aliases body
                    valueUsesAny aliases obj || valueUsesAny aliases value
                | LLetJsPropGetDyn(var, obj, key, body) ->
                    next (Set.remove var aliases) body
                    valueUsesAny aliases obj || valueUsesAny aliases key
                | LJsPropSetDyn(obj, key, value, body) ->
                    next aliases body
                    valueUsesAny aliases obj || valueUsesAny aliases key || valueUsesAny aliases value
                | LLetJsNewArray(var, elems, body) ->
                    next (Set.remove var aliases) body
                    many elems
                | LLetFuncAddr(var, _, body) ->
                    next (Set.remove var aliases) body
                    false
                | LLetICGet(var, obj, _, _, body) ->
                    next (Set.remove var aliases) body
                    valueUsesAny aliases obj
                | LPushCatch(handler, body) ->
                    next aliases body
                    Set.contains handler aliases
                | LPopCatch body ->
                    next aliases body
                    false
                | LLetCont(name, pars, _, contBody, body) ->
                    let aliasesForCont =
                        pars
                        |> List.fold (fun acc p -> Set.remove p acc) aliases
                        |> Set.remove name
                    next (Set.remove name aliases) body
                    next aliasesForCont contBody
                    false
                | LAppCont(cont, args) ->
                    Set.contains cont aliases || many args
                | LIfTaggedBool(cond, thn, els)
                | LIfRawBool(cond, thn, els) ->
                    next aliases els
                    next aliases thn
                    valueUsesAny aliases cond
                | LCall(var, func, args, body)
                | LJsCall(var, func, args, body) ->
                    next (Set.remove var aliases) body
                    Set.contains func aliases || many args
                | LCallIndirect(var, addr, args, body)
                | LJsCallIndirect(var, addr, args, body)
                | LJsClosureCall(var, addr, args, body)
                | LInternalClosureCall(var, addr, args, body) ->
                    next (Set.remove var aliases) body
                    valueUsesAny aliases addr || many args
                | LTry(body, catches, catchAll) ->
                    catchAll |> Option.iter (next aliases)
                    for (_, pars, handler) in List.rev catches do
                        next (pars |> List.fold (fun acc p -> Set.remove p acc) aliases) handler
                    next aliases body
                    false
                | LThrow(_, payload) ->
                    many payload
                | LHalt value ->
                    valueUsesAny aliases value
            if here then found <- true
    found

let private tryConstNonNegativeSlot elems index =
    if index >= 0L && index < int64 (List.length elems) then
        Some index
    else
        None

let private tryFreshAggregateProjectionSlot aliases elems prim args =
    match prim, args with
    | BuiltinName name, [LVar aggregate] when Set.contains aggregate aliases ->
        match Js.FSharpBackend.BuiltinNames.tryFreshAggregateProjectionShape name with
        | Some (Js.FSharpBackend.BuiltinNames.FixedSlotProjection index) ->
            tryConstNonNegativeSlot elems index
            |> Option.map (fun slot -> aggregate, slot)
        | _ ->
            None
    | BuiltinName name, [LVar aggregate; LConst index] when Set.contains aggregate aliases ->
        match Js.FSharpBackend.BuiltinNames.tryFreshAggregateProjectionShape name with
        | Some Js.FSharpBackend.BuiltinNames.IndexedSlotProjection ->
            tryConstNonNegativeSlot elems index
            |> Option.map (fun slot -> aggregate, slot)
        | _ ->
            None
    | BuiltinName name, [LVar aggregate; LConst index; LConst length]
        when Set.contains aggregate aliases ->
        match Js.FSharpBackend.BuiltinNames.tryFreshAggregateProjectionShape name with
        | Some Js.FSharpBackend.BuiltinNames.IndexedSlotWithKnownLengthProjection when length = int64 (List.length elems) ->
            tryConstNonNegativeSlot elems index
            |> Option.map (fun slot -> aggregate, slot)
        | _ ->
            None
    | _ ->
        None

let private tryFreshAggregateLengthRead aliases prim args =
    match prim, args with
    | BuiltinName name, [LVar aggregate] when Set.contains aggregate aliases && Js.FSharpBackend.BuiltinNames.isFreshAggregateLengthReadBuiltinName name ->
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
        // The analysis of one constructor's uses: the chain after it, up to the first node that is
        // not a plain binding (a branch, a continuation, a try), which must not mention the
        // aggregate at all. A loop over the chain.
        let tryAnalyzeFreshAggregate aliases elems plan expr =
            let mutable aliases = aliases
            let mutable plan = plan
            let mutable expr = expr
            let mutable result = None
            let mutable going = true
            while going do
                if Set.isEmpty aliases then
                    result <- Some plan
                    going <- false
                else
                    match expr with
                    | LLetVal(alias, LVar source, body) when Set.contains source aliases ->
                        // A name is no longer consumed by being used, so `source`
                        // stays an alias alongside the new one.
                        aliases <- Set.add alias aliases
                        expr <- body
                    | LLetVal(alias, value, body) ->
                        if Set.contains alias aliases || valueUsesAny aliases value then going <- false else expr <- body
                    | LLetPrim(var, prim, args, body) ->
                        match tryFreshAggregateProjectionSlot aliases elems prim args with
                        | Some(_, slot) ->
                            // Reading through an alias does not retire it; the plan's
                            // per-slot counts are what bound the rewrite.
                            plan <- addFreshAggregateSlotUse slot plan
                            expr <- body
                        | None ->
                            match tryFreshAggregateLengthRead aliases prim args with
                            | Some _ ->
                                plan <- addFreshAggregateLengthUse plan
                                expr <- body
                            | None ->
                                if Set.contains var aliases || valuesUseAny aliases args then going <- false else expr <- body
                    | LLetLoad(var, _, _, ptr, body) ->
                        if Set.contains var aliases || valueUsesAny aliases ptr then going <- false else expr <- body
                    | LStore(_, ptr, value, body) ->
                        if valueUsesAny aliases ptr || valueUsesAny aliases value then going <- false else expr <- body
                    | LLetAllocBox(var, initial, body) ->
                        if Set.contains var aliases || valueUsesAny aliases initial then going <- false else expr <- body
                    | LLetLoadBox(var, box, body) ->
                        if Set.contains var aliases || valueUsesAny aliases box then going <- false else expr <- body
                    | LStoreBox(box, value, body) ->
                        if valueUsesAny aliases box || valueUsesAny aliases value then going <- false else expr <- body
                    | LLetMakeClosure(var, _, captures, body) ->
                        if Set.contains var aliases || valuesUseAny aliases captures then going <- false else expr <- body
                    | LLetEnvGet(var, env, _, body) ->
                        if Set.contains var aliases || Set.contains env aliases then going <- false else expr <- body
                    | LLetJsPropGet(var, obj, _, body) ->
                        if Set.contains var aliases || valueUsesAny aliases obj then going <- false else expr <- body
                    | LJsPropSet(obj, _, value, body) ->
                        if valueUsesAny aliases obj || valueUsesAny aliases value then going <- false else expr <- body
                    | LLetJsPropGetDyn(var, obj, key, body) ->
                        if Set.contains var aliases || valueUsesAny aliases obj || valueUsesAny aliases key then going <- false else expr <- body
                    | LJsPropSetDyn(obj, key, value, body) ->
                        if valueUsesAny aliases obj || valueUsesAny aliases key || valueUsesAny aliases value then going <- false else expr <- body
                    | LLetJsNewArray(var, arrayElems, body) ->
                        if Set.contains var aliases || valuesUseAny aliases arrayElems then going <- false else expr <- body
                    | LLetFuncAddr(var, _, body) ->
                        if Set.contains var aliases then going <- false else expr <- body
                    | LLetICGet(var, obj, _, _, body) ->
                        if Set.contains var aliases || valueUsesAny aliases obj then going <- false else expr <- body
                    | LPushCatch _
                    | LPopCatch _ ->
                        going <- false
                    | LCall(var, func, args, body)
                    | LJsCall(var, func, args, body) ->
                        if Set.contains var aliases || Set.contains func aliases || valuesUseAny aliases args then going <- false else expr <- body
                    | LCallIndirect(var, addr, args, body)
                    | LJsCallIndirect(var, addr, args, body)
                    | LJsClosureCall(var, addr, args, body)
                    | LInternalClosureCall(var, addr, args, body) ->
                        if Set.contains var aliases || valueUsesAny aliases addr || valuesUseAny aliases args then going <- false else expr <- body
                    | LLetCont _
                    | LIfTaggedBool _
                    | LIfRawBool _
                    | LTry _
                    | LAppCont _
                    | LThrow _
                    | LHalt _ ->
                        if not (exprMentionsAliases aliases expr) then result <- Some plan
                        going <- false
            result

        let tryEliminableFreshAggregate aggregate elems body =
            match tryAnalyzeFreshAggregate (Set.singleton aggregate) elems emptyFreshAggregateUsePlan body with
            | Some plan -> aggregatePlanIsSubstitutable elems plan && aggregatePlanIsProfitable plan
            | None -> false

        // A frame holds an unfinished node and its first child result. Ordinary
        // bindings run in a cursor; branches start new cursors with no aliases.
        let optExpr (expr: LExpr) =
            let work = System.Collections.Generic.Stack<struct (LExpr * int)>()
            let results = ResizeArray<LExpr>()
            let visit e = work.Push(struct (e, -1))
            let mutable constructors, projections, lengths = 0L, 0L, 0L
            visit expr
            while work.Count <> 0 do
                let struct (node, first) = work.Pop()
                if first >= 0 then
                    let mutable i = first
                    let next () = let child = results.[i] in i <- i + 1; child
                    let rebuilt =
                        match node with
                        | LLetCont(name, pars, kind, _, _) -> LLetCont(name, pars, kind, next(), next())
                        | LIfTaggedBool(cond, _, _) -> LIfTaggedBool(cond, next(), next())
                        | LIfRawBool(cond, _, _) -> LIfRawBool(cond, next(), next())
                        | LTry(_, catches, catchAll) ->
                            let body = next()
                            let handlers = catches |> List.map (fun (tag, ps, _) -> tag, ps, next())
                            LTry(body, handlers, Option.map (fun _ -> next()) catchAll)
                        | _ ->
                            let child = next()
                            match tryChainBody node with
                            | Some old when obj.ReferenceEquals(child, old) -> node
                            | _ -> withChainBody node child
                    results.RemoveRange(first, results.Count - first)
                    results.Add rebuilt
                else
                    let mutable cur = node
                    let mutable rewriting : (Set<_> * LValue list) option = None
                    let mutable walking = true
                    let keep parent body =
                        work.Push(struct (parent, results.Count))
                        cur <- body
                    let branch () =
                        work.Push(struct (cur, results.Count))
                        walking <- false
                    while walking do
                        match rewriting with
                        | Some(aliases, elems) when not (Set.isEmpty aliases) ->
                            match cur with
                            | LLetVal(alias, LVar source, body) when Set.contains source aliases ->
                                rewriting <- Some(Set.add alias aliases, elems)
                                cur <- body
                            | LLetPrim(var, prim, args, body) ->
                                match tryFreshAggregateProjectionSlot aliases elems prim args with
                                | Some(_, slot) ->
                                    let value = List.item (int slot) elems
                                    projections <- projections + 1L
                                    keep (LLetVal(var, value, body)) body
                                | None ->
                                    match tryFreshAggregateLengthRead aliases prim args with
                                    | Some _ ->
                                        lengths <- lengths + 1L
                                        keep (LLetVal(var, LConst(smiConst elems.Length), body)) body
                                    | None ->
                                        keep cur body
                            | LLetVal(_, _, body)
                            | LLetLoad(_, _, _, _, body)
                            | LStore(_, _, _, body)
                            | LLetAllocBox(_, _, body)
                            | LLetLoadBox(_, _, body)
                            | LStoreBox(_, _, body)
                            | LLetMakeClosure(_, _, _, body)
                            | LLetEnvGet(_, _, _, body)
                            | LLetJsPropGet(_, _, _, body)
                            | LJsPropSet(_, _, _, body)
                            | LLetJsPropGetDyn(_, _, _, body)
                            | LJsPropSetDyn(_, _, _, body)
                            | LLetJsNewArray(_, _, body)
                            | LLetFuncAddr(_, _, body)
                            | LLetICGet(_, _, _, _, body)
                            | LCall(_, _, _, body)
                            | LCallIndirect(_, _, _, body)
                            | LJsClosureCall(_, _, _, body)
                            | LInternalClosureCall(_, _, _, body) ->
                                keep cur body
                            | _ ->
                                if exprMentionsAliases aliases cur then
                                    failwith "unexpected escaping use while rewriting fresh F# aggregate"
                                rewriting <- None
                        | _ ->
                            rewriting <- None
                            match cur with
                            | LLetPrim(var, prim, elems, body)
                                when isFSharpAggregateConstructorPrim prim && tryEliminableFreshAggregate var elems body ->
                                constructors <- constructors + 1L
                                rewriting <- Some(Set.singleton var, elems)
                                cur <- body
                            | LLetCont(_, _, _, a, b) | LIfTaggedBool(_, a, b) | LIfRawBool(_, a, b) ->
                                branch(); visit b; visit a
                            | LTry(body, catches, catchAll) ->
                                branch()
                                Option.iter visit catchAll
                                for _, _, handler in List.rev catches do visit handler
                                visit body
                            | LAppCont _ | LThrow _ | LHalt _ ->
                                results.Add cur
                                walking <- false
                            | node ->
                                match tryChainBody node with
                                | Some body -> keep node body
                                | None -> failwith "fresh aggregate elimination: unexpected node"
            results.[0], { ConstructorsRemoved = constructors; ProjectionsForwarded = projections; LengthsForwarded = lengths }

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
