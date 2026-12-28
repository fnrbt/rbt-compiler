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
    JoinContsScalarized: int64
}

let private emptyLinearFSharpAggregateStats = {
    ConstructorsRemoved = 0L
    ProjectionsForwarded = 0L
    LengthsForwarded = 0L
    JoinContsScalarized = 0L
}

let private addLinearFSharpAggregateStats a b = {
    ConstructorsRemoved = a.ConstructorsRemoved + b.ConstructorsRemoved
    ProjectionsForwarded = a.ProjectionsForwarded + b.ProjectionsForwarded
    LengthsForwarded = a.LengthsForwarded + b.LengthsForwarded
    JoinContsScalarized = a.JoinContsScalarized + b.JoinContsScalarized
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

let private isUnionConstructorName (name: string) =
    name.StartsWith("fsharp_union_new:", System.StringComparison.Ordinal)

let private isRecordOrTupleConstructorName (name: string) =
    name = "fsharp_tuple_new"
    || name.StartsWith("fsharp_tuple_new:", System.StringComparison.Ordinal)
    || name.StartsWith("fsharp_record_new:", System.StringComparison.Ordinal)

let private isListConsConstructorName (name: string) =
    name = "fsharp_list_cons"
    || name.StartsWith("fsharp_list_cons:", System.StringComparison.Ordinal)

let private isJoinScalarizableConstructorName (name: string) =
    isUnionConstructorName name
    || isRecordOrTupleConstructorName name
    || isListConsConstructorName name

let private isSmiImmediateTag (c: int64) =
    (c &&& 7L) = Tag.Smi

let private isNonHeapConst (c: int64) =
    c = 0L || (c &&& 7L) <> 0L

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

let private addPlans a b =
    let slotUses =
        (a.SlotUses, b.SlotUses)
        ||> Map.fold (fun acc slot count ->
            let cur = Map.tryFind slot acc |> Option.defaultValue 0
            Map.add slot (cur + count) acc)
    { SlotUses = slotUses
      Projections = a.Projections + b.Projections
      Lengths = a.Lengths + b.Lengths }

let private mergeBranchPlans a b =
    let slotUses =
        (a.SlotUses, b.SlotUses)
        ||> Map.fold (fun acc slot count ->
            let cur = Map.tryFind slot acc |> Option.defaultValue 0
            Map.add slot (max cur count) acc)
    { SlotUses = slotUses
      Projections = a.Projections + b.Projections
      Lengths = a.Lengths + b.Lengths }

let private smiConst (n: int) =
    int64 ((n <<< 3) ||| 1)

let private valueUsesAny isAlias = function
    | LVar id -> isAlias id
    | LConst _ -> false

let private valuesUseAny aliases values =
    values |> List.exists (valueUsesAny aliases)

let private propsUseAny aliases props =
    props |> List.exists (fun (_, value) -> valueUsesAny aliases value)

let private tryChainInspect (node: LExpr) : (Ident option * ((Ident -> bool) -> bool) * LExpr) option =
    match node with
    | LLetVal(v, value, body) -> Some(Some v, (fun a -> valueUsesAny a value), body)
    | LLetPrim(v, _, args, body) -> Some(Some v, (fun a -> valuesUseAny a args), body)
    | LLetLoad(v, _, _, ptr, body) -> Some(Some v, (fun a -> valueUsesAny a ptr), body)
    | LStore(_, ptr, value, body) -> Some(None, (fun a -> valueUsesAny a ptr || valueUsesAny a value), body)
    | LLetAllocBox(v, initial, body) -> Some(Some v, (fun a -> valueUsesAny a initial), body)
    | LLetLoadBox(v, box, body) -> Some(Some v, (fun a -> valueUsesAny a box), body)
    | LStoreBox(box, value, body) -> Some(None, (fun a -> valueUsesAny a box || valueUsesAny a value), body)
    | LLetMakeClosure(v, funcName, captures, body) ->
        Some(Some v, (fun a -> a funcName || valuesUseAny a captures), body)
    | LLetEnvGet(v, env, _, body) -> Some(Some v, (fun a -> a env), body)
    | LLetJsPropGet(v, obj, _, body) -> Some(Some v, (fun a -> valueUsesAny a obj), body)
    | LJsPropSet(obj, _, value, body) -> Some(None, (fun a -> valueUsesAny a obj || valueUsesAny a value), body)
    | LLetJsPropGetDyn(v, obj, key, body) ->
        Some(Some v, (fun a -> valueUsesAny a obj || valueUsesAny a key), body)
    | LJsPropSetDyn(obj, key, value, body) ->
        Some(None, (fun a -> valueUsesAny a obj || valueUsesAny a key || valueUsesAny a value), body)
    | LLetJsNewArray(v, elems, body) -> Some(Some v, (fun a -> valuesUseAny a elems), body)
    | LLetFuncAddr(v, funcName, body) -> Some(Some v, (fun a -> a funcName), body)
    | LLetICGet(v, obj, _, _, body) -> Some(Some v, (fun a -> valueUsesAny a obj), body)
    | LPushCatch(handler, body) -> Some(None, (fun a -> a handler), body)
    | LPopCatch body -> Some(None, (fun _ -> false), body)
    | LCall(v, func, args, body)
    | LJsCall(v, func, args, body) ->
        Some(Some v, (fun a -> a func || valuesUseAny a args), body)
    | LCallIndirect(v, addr, args, body)
    | LJsCallIndirect(v, addr, args, body)
    | LJsClosureCall(v, addr, args, body)
    | LInternalClosureCall(v, addr, args, body) ->
        Some(Some v, (fun a -> valueUsesAny a addr || valuesUseAny a args), body)
    | LLetCont _ | LAppCont _ | LIfTaggedBool _ | LIfRawBool _ | LTry _ | LThrow _ | LHalt _ -> None

/// Does `expr` use any of `aliases` (a binding of the same name hides it below)? An explicit work
/// list, not recursion: a function body nests as deep as it is long.
let private exprMentionsAliases (aliases: Set<_>) (expr: LExpr) : bool =
    let work = System.Collections.Generic.Stack<Set<_> * LExpr>()
    work.Push((aliases, expr))
    let mutable found = false
    while not found && work.Count > 0 do
        let aliases, expr = work.Pop()
        if not (Set.isEmpty aliases) then
            let many values = valuesUseAny aliases.Contains values
            let next a e = work.Push((a, e))
            let here =
                match tryChainInspect expr with
                | Some(boundOpt, uses, body) ->
                    let bodyAliases =
                        match boundOpt with
                        | Some v -> Set.remove v aliases
                        | None -> aliases
                    next bodyAliases body
                    uses aliases.Contains
                | None ->
                    match expr with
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
                        valueUsesAny aliases.Contains cond
                    | LTry(body, catches, catchAll) ->
                        catchAll |> Option.iter (next aliases)
                        for (_, pars, handler) in List.rev catches do
                            next (pars |> List.fold (fun acc p -> Set.remove p acc) aliases) handler
                        next aliases body
                        false
                    | LThrow(_, payload) ->
                        many payload
                    | LHalt value ->
                        valueUsesAny aliases.Contains value
                    | _ -> false
            if here then found <- true
    found

let private tryConstNonNegativeSlot elems index =
    if index >= 0L && index < int64 (List.length elems) then
        Some index
    else
        None

// Probe the current scope directly. Rebuilding a set of all in-scope
// constructors at every primitive grows quadratically along a let-chain.
let private tryFreshAggregateProjectionShapeAndSlot isAlias prim args =
    match prim, args with
    | BuiltinName name, [LVar aggregate] when isAlias aggregate ->
        match Js.FSharpBackend.BuiltinNames.tryFreshAggregateProjectionShape name with
        | Some (Js.FSharpBackend.BuiltinNames.FixedSlotProjection index) when index >= 0L ->
            Some(name, aggregate, index, None)
        | _ -> None
    | BuiltinName name, [LVar aggregate; LConst index] when isAlias aggregate ->
        match Js.FSharpBackend.BuiltinNames.tryFreshAggregateProjectionShape name with
        | Some Js.FSharpBackend.BuiltinNames.IndexedSlotProjection when index >= 0L ->
            Some(name, aggregate, index, None)
        | _ -> None
    | BuiltinName name, [LVar aggregate; LConst index; LConst length] when isAlias aggregate ->
        match Js.FSharpBackend.BuiltinNames.tryFreshAggregateProjectionShape name with
        | Some Js.FSharpBackend.BuiltinNames.IndexedSlotWithKnownLengthProjection when index >= 0L ->
            Some(name, aggregate, index, Some length)
        | _ -> None
    | _ -> None

let private tryFreshAggregateProjectionSlot aliases elems prim args =
    match tryFreshAggregateProjectionShapeAndSlot aliases prim args with
    | Some(_, aggregate, index, None) ->
        tryConstNonNegativeSlot elems index
        |> Option.map (fun slot -> aggregate, slot)
    | Some(_, aggregate, index, Some length) when length = int64 (List.length elems) ->
        tryConstNonNegativeSlot elems index
        |> Option.map (fun slot -> aggregate, slot)
    | _ ->
        None

let private tryFreshAggregateLengthRead isAlias prim args =
    match prim, args with
    | BuiltinName name, [LVar aggregate] when isAlias aggregate && Js.FSharpBackend.BuiltinNames.isFreshAggregateLengthReadBuiltinName name ->
        Some aggregate
    | _ -> None

let private tryConstTagCompare isAlias prim args =
    match prim, args with
    | LOp(ICmp(W64, (Eq | Ne as cmp))), [LVar aggregate; LConst c]
    | LOp(ICmp(W64, (Eq | Ne as cmp))), [LConst c; LVar aggregate]
        when isAlias aggregate && isNonHeapConst c ->
        Some(aggregate, cmp, c)
    | _ -> None

let private slotIsGcRootFromCtor (ctorName: string) (slotCount: int) (slot: int64) : bool =
    if isUnionConstructorName ctorName && slot = 0L then
        false
    else
        match Js.IR.LowIR.rootMaskOfConstructorName ctorName with
        | Some mask ->
            if slotCount >= 32 && mask = 0xFFFFFFFFL then true
            elif slot >= 0L && slot < 32L then (mask &&& (1L <<< int slot)) <> 0L
            else false
        | None -> true

let private projectionRequiresRootSlot (primName: string) (boundVar: Ident) : Result<bool option, unit> =
    let varReq =
        match Ident.kind boundVar with
        | ValueSome(ValueKind.Value | ValueKind.Ref) -> Some true
        | ValueSome(ValueKind.Int | ValueKind.RawAddr | ValueKind.Float) -> Some false
        | ValueNone -> None
    let builtinReq =
        match Js.IR.BuiltinMetadata.resultRootKind primName with
        | Js.IR.BuiltinMetadata.ResultIsRoot -> Some true
        | Js.IR.BuiltinMetadata.ResultIsNonRoot
        | Js.IR.BuiltinMetadata.ResultIsRawAddress -> Some false
        | Js.IR.BuiltinMetadata.ResultRootUnknown -> None
    match varReq, builtinReq with
    | Some a, Some b when a <> b -> Error ()
    | Some a, _ -> Ok(Some a)
    | None, Some b -> Ok(Some b)
    | None, None -> Ok None

let private refEqComparer<'T when 'T : not struct> () =
    { new System.Collections.Generic.IEqualityComparer<'T> with
        member _.Equals(a, b) = obj.ReferenceEquals(a, b)
        member _.GetHashCode(a) = System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(a) }

let private existsNode predicate (expr: LExpr) : bool =
    let work = System.Collections.Generic.Stack<LExpr>()
    work.Push expr
    let mutable found = false
    while not found && work.Count > 0 do
        let node = work.Pop()
        match node with
        | _ when predicate node -> found <- true
        | LLetCont(_, _, _, contBody, body) -> work.Push body; work.Push contBody
        | LIfTaggedBool(_, thn, els) | LIfRawBool(_, thn, els) -> work.Push els; work.Push thn
        | LTry(body, catches, catchAll) ->
            Option.iter work.Push catchAll
            for (_, _, h) in catches do work.Push h
            work.Push body
        | _ -> Option.iter work.Push (tryChainBody node)
    found

let private existsLAppContFor contName =
    existsNode (function LAppCont(c, _) -> c = contName | _ -> false)

let private hasAggregateConstructor =
    existsNode (function
        | LLetPrim(_, BuiltinName name, _, _) ->
            isFSharpAggregateConstructorName name || isJoinScalarizableConstructorName name
        | _ -> false)

// Number nodes in the rewrite's preorder. A constructor's suffix matters only
// through the last use of its aliases or the last rebinding of an element
// (even a rebinding after the projection can cause a snapshot).
type private Occurrences = {
    mutable LastUse: int
    mutable LastBinding: int
}

let private indexOccurrences (expr: LExpr) =
    let index = System.Collections.Generic.Dictionary<Ident, Occurrences>()
    let mutable position = 0
    let entry id =
        match index.TryGetValue id with
        | true, e -> e
        | _ ->
            let e = { LastUse = 0; LastBinding = 0 }
            index.Add(id, e)
            e
    let bind id = (entry id).LastBinding <- position
    let note id =
        (entry id).LastUse <- position
        false // visit every operand, without short-circuiting
    let addVal = function LVar v -> note v |> ignore | LConst _ -> ()
    let work = System.Collections.Generic.Stack<LExpr>()
    work.Push expr
    while work.Count > 0 do
        position <- position + 1
        let node = work.Pop()
        match tryChainInspect node with
        | Some(bound, uses, body) ->
            Option.iter bind bound
            uses note |> ignore
            work.Push body
        | None ->
            match node with
            | LLetCont(name, pars, _, contBody, body) ->
                bind name
                List.iter bind pars
                work.Push body
                work.Push contBody
            | LAppCont(cont, args) -> note cont |> ignore; List.iter addVal args
            | LIfTaggedBool(cond, thn, els)
            | LIfRawBool(cond, thn, els) -> addVal cond; work.Push els; work.Push thn
            | LTry(body, catches, catchAll) ->
                Option.iter work.Push catchAll
                for (_, pars, h) in List.rev catches do
                    List.iter bind pars
                    work.Push h
                work.Push body
            | LThrow(_, payload) -> List.iter addVal payload
            | LHalt value -> addVal value
            | _ -> failwith "unexpected non-chain expression"
    index

type private IdentGen(used: System.Collections.Generic.Dictionary<Ident, Occurrences>) =
    let mutable counter = 0
    let rec nextWith (mk: string -> Ident) (prefix: string) =
        counter <- counter + 1
        let cand = mk (prefix + "_" + string counter)
        if used.TryAdd(cand, { LastUse = 0; LastBinding = 0 }) then cand else nextWith mk prefix
    member _.Fresh(prefix: string) = nextWith Ident.gen prefix
    member _.FreshStated(prefix: string, kind: ValueKind) = nextWith (fun n -> Ident.genStated n kind) prefix
    member _.FreshLike(proto: Ident, prefix: string) =
        nextWith (fun n -> Ident.renamed proto n Ident.Gen) prefix

/// Every slot the plan forwards must name an element we can substitute for it.
/// A constant element can be substituted at any number of use sites; a variable
/// element is substituted by name, so re-reading the same variable slot along one
/// execution path would duplicate that name. Both are fine now that names are not
/// linear, but keeping variable slots single-use per path preserves existing test
/// stability while allowing mutually-exclusive branches to each read a slot once.
let private aggregatePlanIsSubstitutable elems plan =
    plan.SlotUses
    |> Map.forall (fun slot count ->
        match List.tryItem (int slot) elems with
        | Some (LConst _) -> true
        | Some (LVar _) -> count <= 1
        | None -> false)

/// Removing the constructor is a win as soon as it forwards a read: the
/// elements stay bound where they already were, and any element left unread
/// just becomes a dead binding for LowIR DCE to collect.
let private aggregatePlanIsProfitable plan =
    plan.Projections + plan.Lengths > 0L

type private AnalyzeWork =
    | AnalyzeExpr of aliases: Set<Ident> * expr: LExpr
    | FinishSequential of before: FreshAggregateUsePlan
    | FinishBranch
    | FinishSeqPair
    | FinishTry of count: int

type private ActiveAgg = {
    Elems: LValue[]
    Length: int64
}

type private AggEnv = {
    Roots: Map<Ident, ActiveAgg>
    Aliases: Map<Ident, Ident>
}

let private emptyAggEnv = { Roots = Map.empty; Aliases = Map.empty }

let private removeAlias (id: Ident) (env: AggEnv) : AggEnv =
    if Map.containsKey id env.Aliases then { env with Aliases = Map.remove id env.Aliases } else env

let private removeAliases (ids: Ident list) (env: AggEnv) : AggEnv =
    (env, ids) ||> List.fold (fun acc id -> removeAlias id acc)

type private OptFrame =
    | RebuildNode of node: LExpr * first: int
    | VisitNode of expr: LExpr * env: AggEnv

[<AllowNullLiteral>]
type private CtorRecord(id: int, ctorNode: LExpr, var: Ident, primName: string, elems: LValue list) =
    member _.Id = id
    member _.CtorNode = ctorNode
    member _.Var = var
    member _.PrimName = primName
    member _.Elems = elems
    member val HasNonSafeUse = false with get, set
    member val SafeProjectionCount = 0 with get, set
    member val AppContTargets = ResizeArray<Ident>()
    member val AliasNodes = ResizeArray<LExpr>()
    member val ShadowedElems = Set.empty<Ident> with get, set

type private CtorArg =
    | ArgCtor of CtorRecord
    | ArgImmediateTag of int64

type private AppSite = {
    AppNode: LExpr
    Cont: Ident
    Args: LValue list
    ResolvedArgs: CtorArg option[]
}

[<NoEquality; NoComparison>]
type private ContInfo = {
    ContNode: LExpr
    Name: Ident
    Pars: Ident list
    Kind: LambdaKind
    ContBody: LExpr
    Body: LExpr
    Sites: ResizeArray<AppSite>
    mutable HasEscapingSite: bool
}

type private JoinSlotKind =
    | JoinRootSlot
    | JoinRawSlot

type private JoinParamPlan = {
    Slot: int64
    Kind: JoinSlotKind
    ParamIdent: Ident
    DummyAtom: LValue
}

type private JoinScalarPlan = {
    ContNode: LExpr
    ContName: Ident
    ParamIndex: int
    NewPars: Ident list
    SlotPlans: JoinParamPlan list
    SlotMap: Map<int64, Ident>
    DropCtorNodes: System.Collections.Generic.HashSet<LExpr>
    SnapshotCtors: Map<LExpr, (Ident * Ident) list>
}

type private JoinRebuildFrame =
    | JoinRebuild of node: LExpr * first: int
    | JoinVisit of expr: LExpr * activeRewrites: Map<Ident, JoinScalarPlan>

let private optimizeLinearFSharpAggregates (prog: LProgram) =
    if not (linearFSharpAggregateOptimizeEnabled()) then
        prog, emptyLinearFSharpAggregateStats
    else
        // Iterative cross-branch analysis of one constructor's uses across straight-line
        // bindings, LIfRawBool/LIfTaggedBool branches, local OneShot LLetConts, and LTry.
        let tryAnalyzeFreshAggregate (index: System.Collections.Generic.Dictionary<Ident, Occurrences>) start (aggregate: Ident) (elems: LValue list) (expr: LExpr) : (FreshAggregateUsePlan * Set<Ident>) option =
            let elemVars =
                elems
                |> List.choose (function LVar id -> Some id | LConst _ -> None)
                |> Set.ofList
            let mutable last = index.[aggregate].LastUse
            for v in elemVars do last <- max last index.[v].LastBinding
            // This walk follows preorder but can skip subtrees. Counting only
            // visited nodes gives a lower bound, so skipping can only delay exit.
            let mutable position = start
            let mutable shadowedElemVars = Set.empty
            let noteBinder (v: Ident) =
                if Set.contains v elemVars then
                    shadowedElemVars <- Set.add v shadowedElemVars

            let work = System.Collections.Generic.Stack<AnalyzeWork>()
            let results = System.Collections.Generic.Stack<FreshAggregateUsePlan>()

            let mutable failed = false
            let runExpr initialAliases startExpr =
                let mutable aliases: Set<Ident> = initialAliases
                let isAlias id = aliases.Contains id
                let mutable localPlan = emptyFreshAggregateUsePlan
                let mutable cur = startExpr
                let mutable walking = true
                while walking && not failed do
                    if position >= last || Set.isEmpty aliases then
                        results.Push localPlan
                        walking <- false
                    else
                        position <- position + 1
                        match cur with
                        | LLetVal(alias, LVar source, body) when Set.contains source aliases ->
                            noteBinder alias
                            last <- max last index.[alias].LastUse
                            aliases <- Set.add alias aliases
                            cur <- body
                        | LLetPrim(var, prim, args, body) ->
                            noteBinder var
                            match tryFreshAggregateProjectionSlot isAlias elems prim args with
                            | Some(_, slot) ->
                                localPlan <- addFreshAggregateSlotUse slot localPlan
                                aliases <- Set.remove var aliases
                                cur <- body
                            | None ->
                                match tryFreshAggregateLengthRead isAlias prim args with
                                | Some _ ->
                                    localPlan <- addFreshAggregateLengthUse localPlan
                                    aliases <- Set.remove var aliases
                                    cur <- body
                                | None ->
                                    match tryConstTagCompare isAlias prim args with
                                    | Some _ ->
                                        localPlan <- { localPlan with Projections = localPlan.Projections + 1L }
                                        aliases <- Set.remove var aliases
                                        cur <- body
                                    | None ->
                                        if valuesUseAny isAlias args then
                                            failed <- true
                                        else
                                            aliases <- Set.remove var aliases
                                            cur <- body
                        | LIfTaggedBool(cond, thn, els)
                        | LIfRawBool(cond, thn, els) ->
                            if valueUsesAny isAlias cond then
                                failed <- true
                            else
                                work.Push(FinishSequential localPlan)
                                work.Push(FinishBranch)
                                work.Push(AnalyzeExpr(aliases, els))
                                work.Push(AnalyzeExpr(aliases, thn))
                                walking <- false
                        | LLetCont(name, pars, kind, contBody, body) ->
                            noteBinder name
                            let aliasesForBody = Set.remove name aliases
                            let aliasesForCont =
                                pars |> List.fold (fun acc p -> Set.remove p acc) aliasesForBody
                            match kind with
                            | Escaping _ ->
                                if exprMentionsAliases aliasesForCont contBody then
                                    failed <- true
                                else
                                    aliases <- aliasesForBody
                                    cur <- body
                            | OneShot ->
                                for p in pars do noteBinder p
                                work.Push(FinishSequential localPlan)
                                work.Push(FinishSeqPair)
                                work.Push(AnalyzeExpr(aliasesForBody, body))
                                work.Push(AnalyzeExpr(aliasesForCont, contBody))
                                walking <- false
                        | LTry(tryBody, catches, catchAll) ->
                            for (_, pars, _) in catches do
                                for p in pars do noteBinder p
                            let handlerCount = catches.Length + (if catchAll.IsSome then 1 else 0)
                            work.Push(FinishSequential localPlan)
                            work.Push(FinishTry(1 + handlerCount))
                            Option.iter (fun h -> work.Push(AnalyzeExpr(aliases, h))) catchAll
                            for (_, pars, h) in List.rev catches do
                                let hAliases = pars |> List.fold (fun acc p -> Set.remove p acc) aliases
                                work.Push(AnalyzeExpr(hAliases, h))
                            work.Push(AnalyzeExpr(aliases, tryBody))
                            walking <- false
                        | LAppCont _ | LThrow _ | LHalt _ ->
                            if exprMentionsAliases aliases cur then
                                failed <- true
                            else
                                results.Push localPlan
                                walking <- false
                        | node ->
                            match tryChainInspect node with
                            | Some(boundOpt, uses, body) ->
                                Option.iter noteBinder boundOpt
                                if uses isAlias then
                                    failed <- true
                                else
                                    match boundOpt with
                                    | Some v -> aliases <- Set.remove v aliases
                                    | None -> ()
                                    cur <- body
                            | None ->
                                failed <- true

            // Seed with initial aliases and execute the iterative analysis stack.
            work.Push(AnalyzeExpr(Set.singleton aggregate, expr))
            while not failed && work.Count > 0 do
                match work.Pop() with
                | AnalyzeExpr(a, e) -> runExpr a e
                | FinishSequential before ->
                    let sub = results.Pop()
                    results.Push(addPlans before sub)
                | FinishBranch ->
                    let elsPlan = results.Pop()
                    let thnPlan = results.Pop()
                    results.Push(mergeBranchPlans thnPlan elsPlan)
                | FinishSeqPair ->
                    let secondPlan = results.Pop()
                    let firstPlan = results.Pop()
                    results.Push(addPlans firstPlan secondPlan)
                | FinishTry count ->
                    let mutable acc = emptyFreshAggregateUsePlan
                    for _ = 1 to count do
                        acc <- addPlans acc (results.Pop())
                    results.Push acc
            if failed then None
            else Some(results.Pop(), shadowedElemVars)

        let tryEliminableFreshAggregate index position aggregate elems body =
            match tryAnalyzeFreshAggregate index position aggregate elems body with
            | Some(plan, shadowed) ->
                if aggregatePlanIsSubstitutable elems plan && aggregatePlanIsProfitable plan then
                    Some shadowed
                else
                    None
            | None -> None

        // Cross-branch SROA pass over one function body (iterative, stack-safe).
        let optCrossBranchExpr (idGen: IdentGen) index (expr: LExpr) =
            let mutable position = 0
            let work = System.Collections.Generic.Stack<OptFrame>()
            let results = ResizeArray<LExpr>()
            let visit e env = work.Push(VisitNode(e, env))
            let mutable constructors, projections, lengths = 0L, 0L, 0L
            visit expr emptyAggEnv
            while work.Count <> 0 do
                match work.Pop() with
                | RebuildNode(node, first) ->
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
                | VisitNode(node, startEnv) ->
                    let mutable cur = node
                    let mutable env = startEnv
                    let mutable walking = true
                    let keep parent body =
                        work.Push(RebuildNode(parent, results.Count))
                        cur <- body
                    let branch () =
                        work.Push(RebuildNode(cur, results.Count))
                        walking <- false
                    let isAlias id = env.Aliases.ContainsKey id
                    while walking do
                        position <- position + 1
                        match cur with
                        | LLetVal(alias, LVar source, body) when Map.containsKey source env.Aliases ->
                            let root = Map.find source env.Aliases
                            env <- { env with Aliases = Map.add alias root env.Aliases }
                            cur <- body
                        | LLetPrim(var, prim, args, body) ->
                            // Look up matching projection against the referenced aggregate's elems
                            let matchedProj =
                                match tryFreshAggregateProjectionShapeAndSlot isAlias prim args with
                                | Some(_, aggregate, slot, lengthOpt) ->
                                    let root = Map.find aggregate env.Aliases
                                    let agg = Map.find root env.Roots
                                    let okLen =
                                        match lengthOpt with
                                        | None -> slot >= 0L && slot < agg.Length
                                        | Some len -> len = agg.Length && slot >= 0L && slot < agg.Length
                                    if okLen then Some(agg.Elems.[int slot]) else None
                                | None -> None
                            match matchedProj with
                            | Some value ->
                                projections <- projections + 1L
                                env <- removeAlias var env
                                keep (LLetVal(var, value, body)) body
                            | None ->
                                match tryFreshAggregateLengthRead isAlias prim args with
                                | Some aggregate ->
                                    let root = Map.find aggregate env.Aliases
                                    let agg = Map.find root env.Roots
                                    lengths <- lengths + 1L
                                    env <- removeAlias var env
                                    keep (LLetVal(var, LConst(smiConst (int agg.Length)), body)) body
                                | None ->
                                    match tryConstTagCompare isAlias prim args with
                                    | Some(_, cmp, _) ->
                                        let constResult = if cmp = Eq then 0L else 1L
                                        projections <- projections + 1L
                                        env <- removeAlias var env
                                        keep (LLetVal(var, LConst constResult, body)) body
                                    | None ->
                                        if isFSharpAggregateConstructorPrim prim then
                                            match tryEliminableFreshAggregate index position var args body with
                                            | Some shadowedElemVars ->
                                                constructors <- constructors + 1L
                                                let snapMap =
                                                    shadowedElemVars
                                                    |> Set.toList
                                                    |> List.map (fun v -> v, idGen.FreshLike(v, "sroa_snap"))
                                                    |> Map.ofList
                                                let elemsArr =
                                                    args
                                                    |> List.map (function
                                                        | LVar v when Map.containsKey v snapMap -> LVar(Map.find v snapMap)
                                                        | v -> v)
                                                    |> Array.ofList
                                                for KeyValue(orig, snap) in snapMap do
                                                    work.Push(RebuildNode(LLetVal(snap, LVar orig, body), results.Count))
                                                env <-
                                                    { Roots = Map.add var { Elems = elemsArr; Length = int64 elemsArr.Length } env.Roots
                                                      Aliases = Map.add var var env.Aliases }
                                                cur <- body
                                            | None ->
                                                env <- removeAlias var env
                                                keep cur body
                                        else
                                            env <- removeAlias var env
                                            keep cur body
                        | LLetCont(name, pars, kind, contBody, body) ->
                            let bodyEnv = removeAlias name env
                            let contEnv =
                                match kind with
                                | Escaping _ -> emptyAggEnv
                                | OneShot -> removeAliases (name :: pars) env
                            branch()
                            visit body bodyEnv
                            visit contBody contEnv
                        | LIfTaggedBool(_, thn, els)
                        | LIfRawBool(_, thn, els) ->
                            branch()
                            visit els env
                            visit thn env
                        | LTry(body, catches, catchAll) ->
                            branch()
                            Option.iter (fun h -> visit h env) catchAll
                            for _, pars, handler in List.rev catches do
                                visit handler (removeAliases pars env)
                            visit body env
                        | LAppCont _ | LThrow _ | LHalt _ ->
                            let escapes =
                                match cur with
                                | LAppCont(cont, args) -> isAlias cont || valuesUseAny isAlias args
                                | LThrow(_, payload) -> valuesUseAny isAlias payload
                                | LHalt v -> valueUsesAny isAlias v
                                | _ -> false
                            if escapes then
                                failwith "unexpected escaping use while rewriting fresh F# aggregate"
                            results.Add cur
                            walking <- false
                        | node ->
                            match tryChainInspect node with
                            | Some(boundOpt, uses, body) ->
                                if not (Map.isEmpty env.Aliases) && uses isAlias then
                                    failwith "unexpected escaping use while rewriting fresh F# aggregate"
                                match boundOpt with
                                | Some v -> env <- removeAlias v env
                                | None -> ()
                                keep node body
                            | None -> failwith "fresh aggregate elimination: unexpected node"
            results.[0], { ConstructorsRemoved = constructors; ProjectionsForwarded = projections; LengthsForwarded = lengths; JoinContsScalarized = 0L }

        // Analyze kBody for join-continuation scalarization of parameter `param`.
        let analyzeJoinContBody
            (param: Ident)
            (incoming: CtorArg option list)
            (kBody: LExpr)
            : (Map<int64, bool option> * int) option =
            let allUnionOrImm =
                incoming
                |> List.forall (function
                    | Some(ArgCtor c) -> isUnionConstructorName c.PrimName
                    | Some(ArgImmediateTag _) -> true
                    | None -> false)
            let allListCons =
                incoming
                |> List.forall (function
                    | Some(ArgCtor c) -> isListConsConstructorName c.PrimName
                    | _ -> false)

            let mutable slotReqs = Map.empty<int64, bool option>
            let mutable projCount = 0
            let mutable failed = false

            let recordSlotReq (slot: int64) (req: bool option) =
                // Check slot bounds across incoming constructors
                let boundsOk =
                    incoming
                    |> List.forall (function
                        | Some(ArgCtor c) when isRecordOrTupleConstructorName c.PrimName || isListConsConstructorName c.PrimName ->
                            slot >= 0L && slot < int64 c.Elems.Length
                        | Some(ArgCtor c) when isUnionConstructorName c.PrimName ->
                            slot >= 0L
                        | Some(ArgCtor _) -> false
                        | Some(ArgImmediateTag _) ->
                            slot >= 0L
                        | None -> false)
                let anyHasSlot =
                    incoming
                    |> List.exists (function
                        | Some(ArgCtor c) -> slot < int64 c.Elems.Length
                        | Some(ArgImmediateTag _) -> slot = 0L
                        | None -> false)
                if not boundsOk || not anyHasSlot then
                    failed <- true
                else
                    match Map.tryFind slot slotReqs, req with
                    | None, _ -> slotReqs <- Map.add slot req slotReqs
                    | Some None, Some r -> slotReqs <- Map.add slot (Some r) slotReqs
                    | Some(Some r1), Some r2 when r1 <> r2 -> failed <- true
                    | _ -> ()

            let work = System.Collections.Generic.Stack<Set<Ident> * LExpr>()
            work.Push(Set.singleton param, kBody)
            while not failed && work.Count > 0 do
                let mutable aliases, cur = work.Pop()
                let isAlias id = aliases.Contains id
                let mutable walking = true
                while walking && not failed do
                    if Set.isEmpty aliases then
                        walking <- false
                    else
                        match cur with
                        | LLetVal(alias, LVar source, body) when Set.contains source aliases ->
                            aliases <- Set.add alias aliases
                            cur <- body
                        | LLetPrim(var, prim, args, body) ->
                            match tryFreshAggregateProjectionShapeAndSlot isAlias prim args with
                            | Some(primName, _, slot, lengthOpt) ->
                                let primSupported =
                                    match lengthOpt with
                                    | Some _ -> false
                                    | None ->
                                        match primName with
                                        | "fsharp_private_union_tag" | "fsharp_union_tag" -> allUnionOrImm
                                        | "fsharp_list_head" | "fsharp_list_tail" -> allListCons
                                        | _ ->
                                            Js.FSharpBackend.BuiltinNames.tryFreshAggregateProjectionShape primName |> Option.isSome
                                if not primSupported then
                                    failed <- true
                                else
                                    match projectionRequiresRootSlot primName var with
                                    | Error () -> failed <- true
                                    | Ok req ->
                                        recordSlotReq slot req
                                        projCount <- projCount + 1
                                        aliases <- Set.remove var aliases
                                        cur <- body
                            | None ->
                                match tryConstTagCompare isAlias prim args with
                                | Some(_, _, cmpConst) ->
                                    // Valid only if every incoming branch is ImmediateTag or union with constant tag <> cmpConst
                                    let cmpOk =
                                        isSmiImmediateTag cmpConst
                                        && (incoming
                                            |> List.forall (function
                                                | Some(ArgImmediateTag _) -> true
                                                | Some(ArgCtor c) when isUnionConstructorName c.PrimName ->
                                                    match c.Elems with
                                                    | LConst tagConst :: _ -> tagConst <> cmpConst
                                                    | _ -> false
                                                | _ -> false))
                                    if not cmpOk then
                                        failed <- true
                                    else
                                        recordSlotReq 0L (Some false)
                                        projCount <- projCount + 1
                                        aliases <- Set.remove var aliases
                                        cur <- body
                                | None ->
                                    if valuesUseAny isAlias args then failed <- true
                                    else
                                        aliases <- Set.remove var aliases
                                        cur <- body
                        | LIfTaggedBool(cond, thn, els)
                        | LIfRawBool(cond, thn, els) ->
                            if valueUsesAny isAlias cond then failed <- true
                            else
                                work.Push(aliases, els)
                                work.Push(aliases, thn)
                                walking <- false
                        | LLetCont(name, pars, kind, cBody, body) ->
                            let bodyAliases = Set.remove name aliases
                            let cBodyAliases = pars |> List.fold (fun acc p -> Set.remove p acc) bodyAliases
                            match kind with
                            | Escaping _ ->
                                if exprMentionsAliases cBodyAliases cBody then failed <- true
                                else
                                    aliases <- bodyAliases
                                    cur <- body
                            | OneShot ->
                                work.Push(bodyAliases, body)
                                work.Push(cBodyAliases, cBody)
                                walking <- false
                        | LTry(tBody, catches, catchAll) ->
                            Option.iter (fun h -> work.Push(aliases, h)) catchAll
                            for (_, pars, h) in List.rev catches do
                                let hAliases = pars |> List.fold (fun acc p -> Set.remove p acc) aliases
                                work.Push(hAliases, h)
                            work.Push(aliases, tBody)
                            walking <- false
                        | LAppCont _ | LThrow _ | LHalt _ ->
                            if exprMentionsAliases aliases cur then failed <- true
                            walking <- false
                        | node ->
                            match tryChainInspect node with
                            | Some(boundOpt, uses, body) ->
                                if uses isAlias then failed <- true
                                else
                                    match boundOpt with
                                    | Some v -> aliases <- Set.remove v aliases
                                    | None -> ()
                                    cur <- body
                            | None -> failed <- true

            if failed || projCount = 0 || Map.isEmpty slotReqs then None
            else Some(slotReqs, projCount)

        let verifyJoinContArities (root: LExpr) : unit =
            let work = System.Collections.Generic.Stack<LExpr * Map<Ident, int>>()
            work.Push(root, Map.empty)
            while work.Count > 0 do
                let cur, contArities = work.Pop()
                match cur with
                | LLetCont(name, pars, _, contBody, body) ->
                    let bodyArities = Map.add name pars.Length contArities
                    let contArities' = pars |> List.fold (fun acc p -> Map.remove p acc) bodyArities
                    work.Push(body, bodyArities)
                    work.Push(contBody, contArities')
                | LAppCont(c, args) ->
                    match Map.tryFind c contArities with
                    | Some expected when args.Length <> expected ->
                        failwithf
                            "FSharpLinearPasses: LAppCont %s arity mismatch after join scalarization: expected %d, got %d"
                            (Ident.toLabel c)
                            expected
                            args.Length
                    | _ -> ()
                | LIfTaggedBool(_, thn, els)
                | LIfRawBool(_, thn, els) ->
                    work.Push(els, contArities)
                    work.Push(thn, contArities)
                | LTry(tBody, catches, catchAll) ->
                    Option.iter (fun h -> work.Push(h, contArities)) catchAll
                    for (_, pars, h) in catches do
                        let hArities = pars |> List.fold (fun acc p -> Map.remove p acc) contArities
                        work.Push(h, hArities)
                    work.Push(tBody, contArities)
                | LThrow _ | LHalt _ -> ()
                | n ->
                    match tryChainInspect n with
                    | Some(boundOpt, _, body) ->
                        let bodyArities =
                            match boundOpt with
                            | Some v -> Map.remove v contArities
                            | None -> contArities
                        work.Push(body, bodyArities)
                    | None -> ()

        // Single pass per function to scalarize eligible OneShot LLetCont join continuations.
        let scalarizeJoinContinuations (idGen: IdentGen) (expr: LExpr) : LExpr * int64 * int64 =
            let ctorsByNode = System.Collections.Generic.Dictionary<LExpr, CtorRecord>(refEqComparer ())
            let contInfos = ResizeArray<ContInfo>()
            let contInfoByNode = System.Collections.Generic.Dictionary<LExpr, ContInfo>(refEqComparer ())
            let contNameDefCounts = System.Collections.Generic.Dictionary<Ident, int>()
            let unresolvedConts = System.Collections.Generic.HashSet<Ident>()
            let allSites = ResizeArray<AppSite>()
            let nonAppContMentions = System.Collections.Generic.HashSet<Ident>()
            let mutable nextCtorId = 0

            // Top-down scan tracking in-scope ctors, constants, element shadowing, and lexical contScope.
            let scanWork =
                System.Collections.Generic.Stack<
                    LExpr
                    * Map<Ident, CtorRecord>
                    * Map<Ident, int64>
                    * Map<Ident, CtorRecord list>
                    * Map<Ident, ContInfo * int>
                    * int>()
            scanWork.Push(expr, Map.empty, Map.empty, Map.empty, Map.empty, 0)

            let markNonSafeIfUsed (ctors: Map<Ident, CtorRecord>) (usedId: Ident) =
                match Map.tryFind usedId ctors with
                | Some c -> c.HasNonSafeUse <- true
                | None -> ()

            let markNonSafeVal (ctors: Map<Ident, CtorRecord>) = function
                | LVar v -> markNonSafeIfUsed ctors v
                | LConst _ -> ()

            let bindShadow (v: Ident) (ctors: Map<Ident, CtorRecord>) (consts: Map<Ident, int64>) (elemToCtors: Map<Ident, CtorRecord list>) =
                match Map.tryFind v elemToCtors with
                | Some cs ->
                    for c in cs do c.ShadowedElems <- Set.add v c.ShadowedElems
                | None -> ()
                Map.remove v ctors, Map.remove v consts

            while scanWork.Count > 0 do
                let mutable node, ctors, consts, elemToCtors, contScope, currentEscapingDepth = scanWork.Pop()
                let mutable walking = true
                while walking do
                    match node with
                    | LLetVal(alias, LVar source, body) ->
                        let ctors', consts' = bindShadow alias ctors consts elemToCtors
                        let ctors'', consts'' =
                            match Map.tryFind source ctors with
                            | Some c ->
                                c.AliasNodes.Add node
                                Map.add alias c ctors', consts'
                            | None ->
                                match Map.tryFind source consts with
                                | Some k -> ctors', Map.add alias k consts'
                                | None -> ctors', consts'
                        if not (Map.containsKey source ctors) then
                            nonAppContMentions.Add source |> ignore
                        ctors <- ctors''
                        consts <- consts''
                        contScope <- Map.remove alias contScope
                        node <- body
                    | LLetVal(v, LConst c, body) ->
                        let ctors', consts' = bindShadow v ctors consts elemToCtors
                        ctors <- ctors'
                        consts <- if isSmiImmediateTag c then Map.add v c consts' else consts'
                        contScope <- Map.remove v contScope
                        node <- body
                    | LLetPrim(var, prim, args, body) ->
                        let ctors', consts' = bindShadow var ctors consts elemToCtors
                        // Check if this prim is a safe projection of an in-scope ctor
                        let isSafeProj =
                            if Map.isEmpty ctors then None
                            else
                                let isAlias id = ctors.ContainsKey id
                                match tryFreshAggregateProjectionShapeAndSlot isAlias prim args with
                                | Some(_, agg, _, _) -> Map.tryFind agg ctors
                                | None ->
                                    match tryConstTagCompare isAlias prim args with
                                    | Some(agg, _, _) -> Map.tryFind agg ctors
                                    | None -> None
                        match isSafeProj with
                        | Some c ->
                            c.SafeProjectionCount <- c.SafeProjectionCount + 1
                            for a in args do
                                match a with
                                | LVar id when not (Map.containsKey id ctors) -> nonAppContMentions.Add id |> ignore
                                | _ -> ()
                        | None ->
                            for a in args do
                                markNonSafeVal ctors a
                                match a with LVar id -> nonAppContMentions.Add id |> ignore | LConst _ -> ()
                        match lprimBuiltinName prim with
                        | Some name when isJoinScalarizableConstructorName name ->
                            nextCtorId <- nextCtorId + 1
                            let c = CtorRecord(nextCtorId, node, var, name, args)
                            if args |> List.exists (function LVar ev -> ev = var | LConst _ -> false) then
                                c.ShadowedElems <- Set.add var c.ShadowedElems
                            ctorsByNode.[node] <- c
                            let elemToCtors' =
                                (elemToCtors, args)
                                ||> List.fold (fun acc a ->
                                    match a with
                                    | LVar ev ->
                                        let cur = Map.tryFind ev acc |> Option.defaultValue []
                                        Map.add ev (c :: cur) acc
                                    | LConst _ -> acc)
                            elemToCtors <- elemToCtors'
                            ctors <- Map.add var c ctors'
                            consts <- consts'
                        | _ ->
                            ctors <- ctors'
                            consts <- consts'
                        contScope <- Map.remove var contScope
                        node <- body
                    | LAppCont(cont, args) ->
                        let resolved = Array.zeroCreate<CtorArg option> args.Length
                        args |> List.iteri (fun i a ->
                            match a with
                            | LVar id ->
                                nonAppContMentions.Add id |> ignore
                                match Map.tryFind id ctors with
                                | Some c ->
                                    c.AppContTargets.Add cont
                                    resolved.[i] <- Some(ArgCtor c)
                                | None ->
                                    match Map.tryFind id consts with
                                    | Some tag -> resolved.[i] <- Some(ArgImmediateTag tag)
                                    | None -> ()
                            | LConst k when isSmiImmediateTag k ->
                                resolved.[i] <- Some(ArgImmediateTag k)
                            | LConst _ -> ())
                        let site = { AppNode = node; Cont = cont; Args = args; ResolvedArgs = resolved }
                        allSites.Add site
                        match Map.tryFind cont contScope with
                        | Some(targetInfo, defEscDepth) ->
                            targetInfo.Sites.Add site
                            if defEscDepth <> currentEscapingDepth then
                                targetInfo.HasEscapingSite <- true
                        | None ->
                            unresolvedConts.Add cont |> ignore
                        walking <- false
                    | LLetCont(name, pars, kind, contBody, body) ->
                        let prevDefCount =
                            match contNameDefCounts.TryGetValue name with
                            | true, n -> n
                            | false, _ -> 0
                        contNameDefCounts.[name] <- prevDefCount + 1
                        let info =
                            { ContNode = node
                              Name = name
                              Pars = pars
                              Kind = kind
                              ContBody = contBody
                              Body = body
                              Sites = ResizeArray()
                              HasEscapingSite = false }
                        contInfos.Add info
                        contInfoByNode.[node] <- info
                        let ctorsB, constsB = bindShadow name ctors consts elemToCtors
                        let ctorsC, constsC =
                            match kind with
                            | Escaping _ ->
                                // Mark any in-scope ctor mentioned in Escaping contBody as non-safe
                                for KeyValue(id, c) in ctors do
                                    if exprMentionsAliases (Set.singleton id) contBody then
                                        c.HasNonSafeUse <- true
                                Map.empty, Map.empty
                            | OneShot ->
                                ( (ctorsB, constsB), pars )
                                ||> List.fold (fun (cs, ks) p -> bindShadow p cs ks elemToCtors)
                        let bodyContScope = Map.add name (info, currentEscapingDepth) contScope
                        let nextEscDepth =
                            match kind with
                            | Escaping _ -> currentEscapingDepth + 1
                            | OneShot -> currentEscapingDepth
                        let contBodyContScope =
                            pars |> List.fold (fun acc p -> Map.remove p acc) bodyContScope
                        scanWork.Push(body, ctorsB, constsB, elemToCtors, bodyContScope, currentEscapingDepth)
                        scanWork.Push(contBody, ctorsC, constsC, elemToCtors, contBodyContScope, nextEscDepth)
                        walking <- false
                    | LIfTaggedBool(cond, thn, els)
                    | LIfRawBool(cond, thn, els) ->
                        markNonSafeVal ctors cond
                        match cond with LVar id -> nonAppContMentions.Add id |> ignore | LConst _ -> ()
                        scanWork.Push(els, ctors, consts, elemToCtors, contScope, currentEscapingDepth)
                        scanWork.Push(thn, ctors, consts, elemToCtors, contScope, currentEscapingDepth)
                        walking <- false
                    | LTry(tBody, catches, catchAll) ->
                        Option.iter (fun h -> scanWork.Push(h, ctors, consts, elemToCtors, contScope, currentEscapingDepth)) catchAll
                        for (_, pars, h) in List.rev catches do
                            let ctorsH, constsH =
                                ((ctors, consts), pars) ||> List.fold (fun (cs, ks) p -> bindShadow p cs ks elemToCtors)
                            let hContScope = pars |> List.fold (fun acc p -> Map.remove p acc) contScope
                            scanWork.Push(h, ctorsH, constsH, elemToCtors, hContScope, currentEscapingDepth)
                        scanWork.Push(tBody, ctors, consts, elemToCtors, contScope, currentEscapingDepth)
                        walking <- false
                    | LThrow(_, payload) ->
                        for v in payload do
                            markNonSafeVal ctors v
                            match v with LVar id -> nonAppContMentions.Add id |> ignore | LConst _ -> ()
                        walking <- false
                    | LHalt value ->
                        markNonSafeVal ctors value
                        match value with LVar id -> nonAppContMentions.Add id |> ignore | LConst _ -> ()
                        walking <- false
                    | other ->
                        match tryChainInspect other with
                        | Some(boundOpt, uses, body) ->
                            // Note any ctors or cont names referenced by this chain node
                            for KeyValue(id, c) in ctors do
                                if uses ((=) id) then c.HasNonSafeUse <- true
                            // Also record non-AppCont mentions for continuation escaping check
                            match other with
                            | LLetLoad(_, _, _, ptr, _)
                            | LLetAllocBox(_, ptr, _)
                            | LLetLoadBox(_, ptr, _)
                            | LLetJsPropGet(_, ptr, _, _)
                            | LLetICGet(_, ptr, _, _, _) ->
                                match ptr with LVar id -> nonAppContMentions.Add id |> ignore | _ -> ()
                            | LStore(_, a, b, _)
                            | LStoreBox(a, b, _)
                            | LJsPropSet(a, _, b, _)
                            | LLetJsPropGetDyn(_, a, b, _) ->
                                match a with LVar id -> nonAppContMentions.Add id |> ignore | _ -> ()
                                match b with LVar id -> nonAppContMentions.Add id |> ignore | _ -> ()
                            | LJsPropSetDyn(a, b, c, _) ->
                                match a with LVar id -> nonAppContMentions.Add id |> ignore | _ -> ()
                                match b with LVar id -> nonAppContMentions.Add id |> ignore | _ -> ()
                                match c with LVar id -> nonAppContMentions.Add id |> ignore | _ -> ()
                            | LLetMakeClosure(_, fn, caps, _) ->
                                nonAppContMentions.Add fn |> ignore
                                for c in caps do match c with LVar id -> nonAppContMentions.Add id |> ignore | _ -> ()
                            | LLetEnvGet(_, env, _, _) -> nonAppContMentions.Add env |> ignore
                            | LLetJsNewArray(_, xs, _) ->
                                for x in xs do match x with LVar id -> nonAppContMentions.Add id |> ignore | _ -> ()
                            | LLetFuncAddr(_, fn, _) -> nonAppContMentions.Add fn |> ignore
                            | LPushCatch(h, _) -> nonAppContMentions.Add h |> ignore
                            | LPopCatch _ -> ()
                            | LCall(_, fn, args, _)
                            | LJsCall(_, fn, args, _) ->
                                nonAppContMentions.Add fn |> ignore
                                for a in args do match a with LVar id -> nonAppContMentions.Add id |> ignore | _ -> ()
                            | LCallIndirect(_, addr, args, _)
                            | LJsCallIndirect(_, addr, args, _)
                            | LJsClosureCall(_, addr, args, _)
                            | LInternalClosureCall(_, addr, args, _) ->
                                match addr with LVar id -> nonAppContMentions.Add id |> ignore | _ -> ()
                                for a in args do match a with LVar id -> nonAppContMentions.Add id |> ignore | _ -> ()
                            | _ -> ()
                            match boundOpt with
                            | Some v ->
                                let ctors', consts' = bindShadow v ctors consts elemToCtors
                                ctors <- ctors'
                                consts <- consts'
                                contScope <- Map.remove v contScope
                            | None -> ()
                            node <- body
                        | None ->
                            walking <- false

            // Helper: check if `targetNode` appears inside `rootExpr` (iterative).
            let contContainsNode (rootExpr: LExpr) (targetNode: LExpr) : bool =
                let s = System.Collections.Generic.Stack<LExpr>()
                s.Push rootExpr
                let mutable found = false
                while not found && s.Count > 0 do
                    let n = s.Pop()
                    if obj.ReferenceEquals(n, targetNode) then found <- true
                    else
                        match tryChainBody n with
                        | Some b -> s.Push b
                        | None ->
                            match n with
                            | LLetCont(_, _, _, cb, b) -> s.Push b; s.Push cb
                            | LIfTaggedBool(_, t, e) | LIfRawBool(_, t, e) -> s.Push e; s.Push t
                            | LTry(b, cs, ca) ->
                                Option.iter s.Push ca
                                for (_, _, h) in cs do s.Push h
                                s.Push b
                            | LAppCont _ | LThrow _ | LHalt _ -> ()
                            | _ -> ()
                found

            // Select eligible join continuations (skip overlapping contBodies or shared ctors; next iteration gets them).
            let selectedPlans = ResizeArray<JoinScalarPlan>()
            let claimedCtors = System.Collections.Generic.HashSet<int>()
            let claimedContBodyRoots = ResizeArray<LExpr>()

            for info in contInfos do
                let isInClaimedContBody =
                    claimedContBodyRoots |> Seq.exists (fun root -> contContainsNode root info.ContNode)
                let singleDef =
                    match contNameDefCounts.TryGetValue info.Name with
                    | true, n -> n = 1
                    | false, _ -> false
                if info.Kind = OneShot
                   && singleDef
                   && not isInClaimedContBody
                   && not (nonAppContMentions.Contains info.Name)
                   && not info.HasEscapingSite
                   && not (unresolvedConts.Contains info.Name)
                   && info.Sites.Count > 0 then
                    let sites = info.Sites
                    // Ensure non-recursive join (no LAppCont(info.Name, _) inside info.ContBody)
                    // and every site matches arity
                    let arityOk = sites |> Seq.forall (fun s -> s.Args.Length = info.Pars.Length)
                    let notRecursive = not (existsLAppContFor info.Name info.ContBody)
                    if arityOk && notRecursive then
                        let mutable picked : JoinScalarPlan option = None
                        let mutable idx = 0
                        while picked.IsNone && idx < info.Pars.Length do
                            let p = info.Pars.[idx]
                            let incoming = sites |> Seq.map (fun s -> s.ResolvedArgs.[idx]) |> List.ofSeq
                            let hasAtLeastOneSafeCtor =
                                incoming
                                |> List.exists (function
                                    | Some(ArgCtor c) -> not c.HasNonSafeUse && not (claimedCtors.Contains c.Id)
                                    | _ -> false)
                            let allKnownAndSafe =
                                incoming
                                |> List.forall (function
                                    | Some(ArgCtor c) -> not c.HasNonSafeUse && not (claimedCtors.Contains c.Id)
                                    | Some(ArgImmediateTag _) -> true
                                    | None -> false)
                            if hasAtLeastOneSafeCtor && allKnownAndSafe then
                                match analyzeJoinContBody p incoming info.ContBody with
                                | Some(slotReqs, _) ->
                                    let sortedSlots = slotReqs |> Map.toList |> List.sortBy fst
                                    let mutable consistent = true
                                    let slotPlans = ResizeArray<JoinParamPlan>()
                                    for (slot, reqOpt) in sortedSlots do
                                        if consistent then
                                            let mutable seenRoot : bool option = None
                                            for item in incoming do
                                                if consistent then
                                                    match item with
                                                    | Some(ArgCtor c) when int slot < c.Elems.Length ->
                                                        let ctorRoot = slotIsGcRootFromCtor c.PrimName c.Elems.Length slot
                                                        let elemKindOk =
                                                            match c.Elems.[int slot] with
                                                            | LVar v ->
                                                                match Ident.kind v with
                                                                | ValueSome(ValueKind.Value | ValueKind.Ref) -> ctorRoot
                                                                | ValueSome(ValueKind.Int | ValueKind.RawAddr | ValueKind.Float) -> not ctorRoot
                                                                | ValueNone -> true
                                                            | LConst _ -> true
                                                        if not elemKindOk then
                                                            consistent <- false
                                                        else
                                                            match seenRoot with
                                                            | None -> seenRoot <- Some ctorRoot
                                                            | Some prev when prev <> ctorRoot -> consistent <- false
                                                            | _ -> ()
                                                    | Some(ArgImmediateTag _) when slot = 0L ->
                                                        match seenRoot with
                                                        | None -> seenRoot <- Some false
                                                        | Some true -> consistent <- false
                                                        | _ -> ()
                                                    | _ -> ()
                                            match seenRoot, reqOpt with
                                            | Some isRoot, Some req when isRoot <> req ->
                                                consistent <- false
                                            | Some isRoot, _ ->
                                                let kind, paramId, dummy =
                                                    if isRoot then
                                                        JoinRootSlot,
                                                        idGen.FreshStated("sroa_" + Ident.name p + "_" + string slot, ValueKind.Value),
                                                        LConst Tag.Undefined
                                                    else
                                                        JoinRawSlot,
                                                        idGen.Fresh("sroa_" + Ident.name p + "_" + string slot),
                                                        LConst 0L
                                                slotPlans.Add { Slot = slot; Kind = kind; ParamIdent = paramId; DummyAtom = dummy }
                                            | None, _ ->
                                                consistent <- false
                                    if consistent && slotPlans.Count > 0 then
                                        let slotPlanList = List.ofSeq slotPlans
                                        let newParamIdents = slotPlanList |> List.map (fun sp -> sp.ParamIdent)
                                        let newPars =
                                            (info.Pars |> List.take idx)
                                            @ newParamIdents
                                            @ (info.Pars |> List.skip (idx + 1))
                                        let slotMap =
                                            slotPlanList |> List.map (fun sp -> sp.Slot, sp.ParamIdent) |> Map.ofList
                                        // Determine which constructors can be dropped immediately in this pass:
                                        // all AppContTargets are info.Name, SafeProjectionCount = 0, and every
                                        // LAppCont arg use of that ctor is at this param index (i.e. count matches).
                                        let ctorUseCountsHere = System.Collections.Generic.Dictionary<int, int>()
                                        let distinctCtors = System.Collections.Generic.Dictionary<int, CtorRecord>()
                                        for site in sites do
                                            match site.ResolvedArgs.[idx] with
                                            | Some(ArgCtor c) ->
                                                distinctCtors.[c.Id] <- c
                                                let cur = match ctorUseCountsHere.TryGetValue c.Id with true, n -> n | false, _ -> 0
                                                ctorUseCountsHere.[c.Id] <- cur + 1
                                            | _ -> ()
                                        let dropCtorNodes = System.Collections.Generic.HashSet<LExpr>(refEqComparer ())
                                        let mutable snapshotCtors = Map.empty<LExpr, (Ident * Ident) list>
                                        for KeyValue(cid, c) in distinctCtors do
                                            claimedCtors.Add cid |> ignore
                                            // Count total LAppCont arg uses of c across all sites
                                            let totalArgUsesOfC =
                                                allSites
                                                |> Seq.sumBy (fun s ->
                                                    s.ResolvedArgs
                                                    |> Array.sumBy (function Some(ArgCtor c2) when c2.Id = cid -> 1 | _ -> 0))
                                            if c.SafeProjectionCount = 0
                                               && not c.HasNonSafeUse
                                               && ctorUseCountsHere.[cid] = totalArgUsesOfC then
                                                dropCtorNodes.Add c.CtorNode |> ignore
                                                for aliasNode in c.AliasNodes do
                                                    dropCtorNodes.Add aliasNode |> ignore
                                            if not (Set.isEmpty c.ShadowedElems) then
                                                let snaps =
                                                    c.ShadowedElems
                                                    |> Set.toList
                                                    |> List.map (fun ev -> ev, idGen.FreshLike(ev, "sroa_snap"))
                                                snapshotCtors <- Map.add c.CtorNode snaps snapshotCtors
                                        claimedContBodyRoots.Add info.ContBody
                                        picked <-
                                            Some
                                                { ContNode = info.ContNode
                                                  ContName = info.Name
                                                  ParamIndex = idx
                                                  NewPars = newPars
                                                  SlotPlans = slotPlanList
                                                  SlotMap = slotMap
                                                  DropCtorNodes = dropCtorNodes
                                                  SnapshotCtors = snapshotCtors }
                                | None -> ()
                            idx <- idx + 1
                        match picked with
                        | Some plan -> selectedPlans.Add plan
                        | None -> ()

            if selectedPlans.Count = 0 then
                expr, 0L, 0L
            else
                let planByContNode = System.Collections.Generic.Dictionary<LExpr, JoinScalarPlan>(refEqComparer ())
                let dropNodes = System.Collections.Generic.HashSet<LExpr>(refEqComparer ())
                let snapByCtorNode = System.Collections.Generic.Dictionary<LExpr, Map<Ident, Ident>>(refEqComparer ())
                let appSiteByNode = System.Collections.Generic.Dictionary<LExpr, AppSite * JoinScalarPlan>(refEqComparer ())
                for plan in selectedPlans do
                    planByContNode.[plan.ContNode] <- plan
                    for dn in plan.DropCtorNodes do dropNodes.Add dn |> ignore
                    for KeyValue(cn, snaps) in plan.SnapshotCtors do
                        snapByCtorNode.[cn] <- Map.ofList snaps
                    for site in contInfoByNode.[plan.ContNode].Sites do
                        appSiteByNode.[site.AppNode] <- (site, plan)

                let mutable ctorsDropped = 0L

                // Rebuild the function body applying all selected join plans in a single pass
                // so both contBody projections and nested/outer LAppCont rewrites apply together.
                let fWork = System.Collections.Generic.Stack<JoinRebuildFrame>()
                let fRes = ResizeArray<LExpr>()
                fWork.Push(JoinVisit(expr, Map.empty))
                while fWork.Count > 0 do
                    match fWork.Pop() with
                    | JoinRebuild(node, first) ->
                        let mutable i = first
                        let next () = let child = fRes.[i] in i <- i + 1; child
                        let rebuilt =
                            match node with
                            | LLetCont(name, pars, kind, _, _) -> LLetCont(name, pars, kind, next(), next())
                            | LIfTaggedBool(c, _, _) -> LIfTaggedBool(c, next(), next())
                            | LIfRawBool(c, _, _) -> LIfRawBool(c, next(), next())
                            | LTry(_, cs, ca) ->
                                let b = next()
                                let hs = cs |> List.map (fun (t, ps, _) -> t, ps, next())
                                LTry(b, hs, Option.map (fun _ -> next()) ca)
                            | _ ->
                                let child = next()
                                match tryChainBody node with
                                | Some old when obj.ReferenceEquals(child, old) -> node
                                | _ -> withChainBody node child
                        fRes.RemoveRange(first, fRes.Count - first)
                        fRes.Add rebuilt
                    | JoinVisit(node, startRewrites) ->
                        let mutable cur = node
                        let mutable activeRewrites = startRewrites
                        let mutable walking = true
                        let keep p b =
                            fWork.Push(JoinRebuild(p, fRes.Count))
                            cur <- b
                        while walking do
                            match cur with
                            | LLetPrim(v, _, _, body) when dropNodes.Contains cur ->
                                ctorsDropped <- ctorsDropped + 1L
                                match snapByCtorNode.TryGetValue cur with
                                | true, snapMap ->
                                    for KeyValue(orig, snap) in snapMap do
                                        fWork.Push(JoinRebuild(LLetVal(snap, LVar orig, body), fRes.Count))
                                | false, _ -> ()
                                activeRewrites <- Map.remove v activeRewrites
                                cur <- body
                            | LLetVal(alias, _, body) when dropNodes.Contains cur ->
                                activeRewrites <- Map.remove alias activeRewrites
                                cur <- body
                            | LLetVal(alias, LVar source, body) when Map.containsKey source activeRewrites ->
                                let plan = Map.find source activeRewrites
                                activeRewrites <- Map.add alias plan activeRewrites
                                cur <- body
                            | LLetPrim(var, prim, args, body) ->
                                let rewrittenProj =
                                    if Map.isEmpty activeRewrites then None
                                    else
                                        let isAlias id = activeRewrites.ContainsKey id
                                        match tryFreshAggregateProjectionShapeAndSlot isAlias prim args with
                                        | Some(_, agg, slot, None) ->
                                            let plan = Map.find agg activeRewrites
                                            let slotParam = Map.find slot plan.SlotMap
                                            Some(LLetVal(var, LVar slotParam, body))
                                        | _ ->
                                            match tryConstTagCompare isAlias prim args with
                                            | Some(agg, cmp, c) ->
                                                let plan = Map.find agg activeRewrites
                                                let tagParam = Map.find 0L plan.SlotMap
                                                Some(LLetPrim(var, LOp(ICmp(W64, cmp)), [LVar tagParam; LConst c], body))
                                            | None -> None
                                match rewrittenProj with
                                | Some rebuiltNode ->
                                    activeRewrites <- Map.remove var activeRewrites
                                    keep rebuiltNode body
                                | None ->
                                    match snapByCtorNode.TryGetValue cur with
                                    | true, snapMap ->
                                        for KeyValue(orig, snap) in snapMap do
                                            fWork.Push(JoinRebuild(LLetVal(snap, LVar orig, body), fRes.Count))
                                    | false, _ -> ()
                                    activeRewrites <- Map.remove var activeRewrites
                                    keep cur body
                            | LLetCont(name, pars, kind, contBody, body) ->
                                let bodyRewrites = Map.remove name activeRewrites
                                match planByContNode.TryGetValue cur with
                                | true, plan ->
                                    let origParam = pars.[plan.ParamIndex]
                                    let contRewrites =
                                        (pars |> List.fold (fun acc x -> Map.remove x acc) bodyRewrites)
                                        |> Map.add origParam plan
                                    fWork.Push(JoinRebuild(LLetCont(name, plan.NewPars, kind, contBody, body), fRes.Count))
                                    fWork.Push(JoinVisit(body, bodyRewrites))
                                    fWork.Push(JoinVisit(contBody, contRewrites))
                                    walking <- false
                                | false, _ ->
                                    let contRewrites =
                                        match kind with
                                        | Escaping _ -> Map.empty
                                        | OneShot -> pars |> List.fold (fun acc x -> Map.remove x acc) bodyRewrites
                                    fWork.Push(JoinRebuild(cur, fRes.Count))
                                    fWork.Push(JoinVisit(body, bodyRewrites))
                                    fWork.Push(JoinVisit(contBody, contRewrites))
                                    walking <- false
                            | LAppCont(cont, args) ->
                                match appSiteByNode.TryGetValue cur with
                                | true, (site, plan) ->
                                    let snapMap =
                                        match site.ResolvedArgs.[plan.ParamIndex] with
                                        | Some(ArgCtor c) ->
                                            match snapByCtorNode.TryGetValue c.CtorNode with
                                            | true, m -> m
                                            | false, _ -> Map.empty
                                        | _ -> Map.empty
                                    let unpackedArgs =
                                        plan.SlotPlans
                                        |> List.map (fun sp ->
                                            match site.ResolvedArgs.[plan.ParamIndex] with
                                            | Some(ArgCtor c) when int sp.Slot < c.Elems.Length ->
                                                match c.Elems.[int sp.Slot] with
                                                | LVar ev when Map.containsKey ev snapMap -> LVar(Map.find ev snapMap)
                                                | v -> v
                                            | Some(ArgImmediateTag tagConst) when sp.Slot = 0L ->
                                                LConst tagConst
                                            | _ -> sp.DummyAtom)
                                    let newArgs =
                                        (args |> List.take plan.ParamIndex)
                                        @ unpackedArgs
                                        @ (args |> List.skip (plan.ParamIndex + 1))
                                    fRes.Add(LAppCont(cont, newArgs))
                                    walking <- false
                                | false, _ ->
                                    fRes.Add cur
                                    walking <- false
                            | LIfTaggedBool(_, thn, els)
                            | LIfRawBool(_, thn, els) ->
                                fWork.Push(JoinRebuild(cur, fRes.Count))
                                fWork.Push(JoinVisit(els, activeRewrites))
                                fWork.Push(JoinVisit(thn, activeRewrites))
                                walking <- false
                            | LTry(tBody, catches, catchAll) ->
                                fWork.Push(JoinRebuild(cur, fRes.Count))
                                Option.iter (fun h -> fWork.Push(JoinVisit(h, activeRewrites))) catchAll
                                for (_, ps, h) in List.rev catches do
                                    let hRewrites = ps |> List.fold (fun acc x -> Map.remove x acc) activeRewrites
                                    fWork.Push(JoinVisit(h, hRewrites))
                                fWork.Push(JoinVisit(tBody, activeRewrites))
                                walking <- false
                            | LThrow _ | LHalt _ ->
                                fRes.Add cur
                                walking <- false
                            | n ->
                                match tryChainInspect n with
                                | Some(boundOpt, _, body) ->
                                    match boundOpt with
                                    | Some v -> activeRewrites <- Map.remove v activeRewrites
                                    | None -> ()
                                    keep n body
                                | None -> failwith "join continuation rebuild: unexpected node"
                verifyJoinContArities fRes.[0]
                fRes.[0], int64 selectedPlans.Count, ctorsDropped

        let optimizeAggregates (expr: LExpr) =
            let initialIndex = indexOccurrences expr
            let idGen = IdentGen(initialIndex)
            let mutable cur = expr
            let mutable totalStats = emptyLinearFSharpAggregateStats
            let mutable iter = 0
            let mutable changed = true
            while changed && iter < 8 do
                iter <- iter + 1
                let cur1, joinCount, joinCtorsDropped = scalarizeJoinContinuations idGen cur
                let index = if obj.ReferenceEquals(cur1, expr) then initialIndex else indexOccurrences cur1
                let cur2, crossStats = optCrossBranchExpr idGen index cur1
                let iterStats =
                    { crossStats with
                        ConstructorsRemoved = crossStats.ConstructorsRemoved + joinCtorsDropped
                        JoinContsScalarized = joinCount }
                totalStats <- addLinearFSharpAggregateStats totalStats iterStats
                cur <- cur2
                changed <- iterStats <> emptyLinearFSharpAggregateStats && hasAggregateConstructor cur
            cur, totalStats

        let optExpr expr =
            if hasAggregateConstructor expr then optimizeAggregates expr
            else expr, emptyLinearFSharpAggregateStats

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
           || aggregateStats.LengthsForwarded <> 0L
           || aggregateStats.JoinContsScalarized <> 0L) then
        eprintfn
            "[linear-fsharp-agg] constructorsRemoved=%d projectionsForwarded=%d lengthsForwarded=%d joinContsScalarized=%d"
            aggregateStats.ConstructorsRemoved
            aggregateStats.ProjectionsForwarded
            aggregateStats.LengthsForwarded
            aggregateStats.JoinContsScalarized
    optimized

let programPasses : ProgramPass list =
    [ { Name = "fsharp-fresh-aggregate-elimination"
        Run = runFreshAggregateElimination } ]
