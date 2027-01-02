/// F#-front-end pass over the linear IR: scalar replacement of fresh F#
/// aggregates (tuples / records / union cases / list cells / arrays whose
/// constructor result never escapes).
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
    | LPopCatch body
    | LGuard(_, _, _, body) -> Some body
    | LAppCont _ | LIfTaggedBool _ | LIfRawBool _ | LTry _ | LThrow _ | LTransfer _ | LHalt _ -> None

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
    | LGuard(cond, siteId, liveArgs, _) -> LGuard(cond, siteId, liveArgs, body)
    | LAppCont _ | LIfTaggedBool _ | LIfRawBool _ | LTry _ | LThrow _ | LTransfer _ | LHalt _ ->
        failwith "withChainBody: not a chain node"

type private LinearFSharpAggregateStats = {
    ConstructorsRemoved: int64
    ValueOptionCtorsRemoved: int64
    StructTupleCtorsRemoved: int64
    ProjectionsForwarded: int64
    LengthsForwarded: int64
    JoinContsScalarized: int64
}

let private emptyLinearFSharpAggregateStats = {
    ConstructorsRemoved = 0L
    ValueOptionCtorsRemoved = 0L
    StructTupleCtorsRemoved = 0L
    ProjectionsForwarded = 0L
    LengthsForwarded = 0L
    JoinContsScalarized = 0L
}

let private addLinearFSharpAggregateStats a b = {
    ConstructorsRemoved = a.ConstructorsRemoved + b.ConstructorsRemoved
    ValueOptionCtorsRemoved = a.ValueOptionCtorsRemoved + b.ValueOptionCtorsRemoved
    StructTupleCtorsRemoved = a.StructTupleCtorsRemoved + b.StructTupleCtorsRemoved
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

// A reference slot stores its value unchanged. Raw setters can truncate the
// input to 32 bits and require a separate proof about the subsequent load.
[<return: Struct>]
let private (|SetReferenceSlot|_|) = function
    | LLetPrim(result, BuiltinName "fsharp_private_field_set_unchecked",
               [LVar target; LConst slot; LVar value], body) ->
        ValueSome(struct (result, target, slot, value, body))
    | _ -> ValueNone

let private isUnionConstructorName (name: string) =
    name.StartsWith("fsharp_union_new:", System.StringComparison.Ordinal)

let private isValueOptionConstructorName (name: string) =
    name.StartsWith("fsharp_union_new:__FSharpOption:", System.StringComparison.Ordinal)

let private isTupleConstructorName (name: string) =
    name = "fsharp_tuple_new"
    || name.StartsWith("fsharp_tuple_new:", System.StringComparison.Ordinal)

let private isRecordOrTupleConstructorName (name: string) =
    isTupleConstructorName name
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

let private isBoxSafeRootConst (c: int64) =
    (c = 0L || (c &&& 7L) <> 0L)
    && c >= int64 System.Int32.MinValue
    && c <= int64 System.Int32.MaxValue

let private isBoxSafeRawConst (c: int64) =
    c = 0L || (isSmiImmediateTag c && c >= 0L && c <= 0x7FFFFFFFL)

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
    | LGuard(cond, _, liveArgs, body) ->
        Some(None, (fun a -> valueUsesAny a cond || valuesUseAny a liveArgs), body)
    | LCall(v, func, args, body)
    | LJsCall(v, func, args, body) ->
        Some(Some v, (fun a -> a func || valuesUseAny a args), body)
    | LCallIndirect(v, addr, args, body)
    | LJsCallIndirect(v, addr, args, body)
    | LJsClosureCall(v, addr, args, body)
    | LInternalClosureCall(v, addr, args, body) ->
        Some(Some v, (fun a -> valueUsesAny a addr || valuesUseAny a args), body)
    | LLetCont _ | LAppCont _ | LIfTaggedBool _ | LIfRawBool _ | LTry _ | LThrow _ | LTransfer _ | LHalt _ -> None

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
                    | LTransfer(_, liveArgs) ->
                        many liveArgs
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
            | LTransfer(_, liveArgs) -> List.iter addVal liveArgs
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
    member val OwnerCtors = ResizeArray<CtorRecord>()
    member val ChildCtors = ResizeArray<CtorRecord>()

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

type private JoinParamScalarPlan = {
    ParamIndex: int
    OrigParam: Ident
    SlotPlans: JoinParamPlan list
    SlotMap: Map<int64, Ident>
}

type private JoinContPlan = {
    ContNode: LExpr
    ContName: Ident
    ParamPlans: Map<int, JoinParamScalarPlan>
    NewPars: Ident list
    DropCtorNodes: System.Collections.Generic.HashSet<LExpr>
    SnapshotCtors: Map<LExpr, (Ident * Ident) list>
}

type private JoinRebuildFrame =
    | JoinRebuild of node: LExpr * first: int
    | JoinVisit of expr: LExpr * activeRewrites: Map<Ident, JoinParamScalarPlan>

[<AllowNullLiteral>]
type private BoxRecord(id: int, allocNode: LExpr, var: Ident, initVal: LValue, initResolved: CtorArg option) =
    member _.Id = id
    member _.AllocNode = allocNode
    member _.Var = var
    member _.InitVal = initVal
    member _.InitResolved = initResolved
    member val Escaped = false with get, set
    member val Stores = ResizeArray<LExpr * LValue * CtorArg option>()
    member val Loads = ResizeArray<LExpr * Ident * LExpr>()

type private BoxSlotPlan = {
    Slot: int64
    Kind: JoinSlotKind
    BoxIdent: Ident
    DummyAtom: LValue
}

type private BoxScalarPlan = {
    BoxRec: BoxRecord
    SlotPlans: BoxSlotPlan list
    LoadTmpMaps: System.Collections.Generic.Dictionary<LExpr, Map<int64, Ident>>
    DropCtorNodes: System.Collections.Generic.HashSet<LExpr>
    SnapshotCtors: Map<LExpr, (Ident * Ident) list>
}

type private BoxLoadRewrite = {
    SlotMap: Map<int64, Ident>
}

type private BoxRebuildFrame =
    | BoxRebuild of node: LExpr * first: int
    | BoxVisit of expr: LExpr * activeRewrites: Map<Ident, BoxLoadRewrite>

let private optimizeLinearFSharpAggregates (prog: LProgram) =
    if not (linearFSharpAggregateOptimizeEnabled()) then
        prog, emptyLinearFSharpAggregateStats
    else
        // Iterative cross-branch analysis of one constructor's uses across straight-line
        // bindings, LIfRawBool/LIfTaggedBool branches, local OneShot LLetConts, and LTry.
        // Each projection reuses an already evaluated value, not its defining
        // expression. Reject escapes and snapshot shadowed element binders.
        let tryEliminableFreshAggregate (index: System.Collections.Generic.Dictionary<Ident, Occurrences>) start (ctorName: string) (aggregate: Ident) (elems: LValue list) (expr: LExpr) =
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

            let work = System.Collections.Generic.Stack<struct (Set<Ident> * LExpr)>()
            let mutable hasRead = false
            // All accepted stores must dominate the remaining reads. Stop at
            // the first control split, even a local continuation (loop backedge).
            let mutable straightLine = true

            let mutable failed = false
            let runExpr initialAliases startExpr =
                let mutable aliases: Set<Ident> = initialAliases
                let isAlias id = aliases.Contains id
                let mutable cur = startExpr
                let mutable walking = true
                while walking && not failed do
                    if position >= last || Set.isEmpty aliases then
                        walking <- false
                    else
                        position <- position + 1
                        match cur with
                        | LLetVal(alias, LVar source, body) when Set.contains source aliases ->
                            noteBinder alias
                            last <- max last index.[alias].LastUse
                            aliases <- Set.add alias aliases
                            cur <- body
                        | SetReferenceSlot(struct (result, target, slot, value, body)) when isAlias target ->
                            if straightLine && not (isAlias value)
                               && index.[value].LastBinding < position
                               && index.[aggregate].LastBinding = start
                               && slot >= 0L && slot < int64 elems.Length
                               && ctorName.StartsWith("fsharp_record_new:", System.StringComparison.Ordinal)
                               && slotIsGcRootFromCtor ctorName elems.Length slot then
                                noteBinder result
                                aliases <- Set.remove result aliases
                                cur <- body
                            else
                                failed <- true
                        | LLetPrim(var, prim, args, body) ->
                            noteBinder var
                            match tryFreshAggregateProjectionSlot isAlias elems prim args with
                            | Some _ ->
                                hasRead <- true
                                aliases <- Set.remove var aliases
                                cur <- body
                            | None ->
                                match tryFreshAggregateLengthRead isAlias prim args with
                                | Some _ ->
                                    hasRead <- true
                                    aliases <- Set.remove var aliases
                                    cur <- body
                                | None ->
                                    match tryConstTagCompare isAlias prim args with
                                    | Some _ ->
                                        hasRead <- true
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
                            straightLine <- false
                            if valueUsesAny isAlias cond then
                                failed <- true
                            else
                                work.Push(struct (aliases, els))
                                cur <- thn
                        | LLetCont(name, pars, kind, contBody, body) ->
                            straightLine <- false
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
                                work.Push(struct (aliasesForBody, body))
                                aliases <- aliasesForCont
                                cur <- contBody
                        | LTry(tryBody, catches, catchAll) ->
                            straightLine <- false
                            for (_, pars, _) in catches do
                                for p in pars do noteBinder p
                            Option.iter (fun h -> work.Push(struct (aliases, h))) catchAll
                            for (_, pars, h) in List.rev catches do
                                let hAliases = pars |> List.fold (fun acc p -> Set.remove p acc) aliases
                                work.Push(struct (hAliases, h))
                            cur <- tryBody
                        | LAppCont _ | LThrow _ | LHalt _ ->
                            if exprMentionsAliases aliases cur then failed <- true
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

            runExpr (Set.singleton aggregate) expr
            while not failed && work.Count > 0 do
                let struct (aliases, body) = work.Pop()
                runExpr aliases body
            if failed || not hasRead then None else Some shadowedElemVars

        // Cross-branch SROA pass over one function body (iterative, stack-safe).
        let optCrossBranchExpr (idGen: IdentGen) index (expr: LExpr) =
            let mutable position = 0
            let work = System.Collections.Generic.Stack<OptFrame>()
            let results = ResizeArray<LExpr>()
            let visit e env = work.Push(VisitNode(e, env))
            let mutable constructors, valueOptionCtors, structTupleCtors, projections, lengths = 0L, 0L, 0L, 0L, 0L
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
                        | SetReferenceSlot(struct (result, target, slot, value, body)) when isAlias target ->
                            // The scan allows writes only before any fork of this
                            // environment. Earlier reads already hold the old value.
                            env.Roots.[env.Aliases.[target]].Elems.[int slot] <- LVar value
                            env <- removeAlias result env
                            keep (LLetVal(result, LConst Tag.Undefined, body)) body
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
                                        match lprimBuiltinName prim with
                                        | Some name when isFSharpAggregateConstructorName name ->
                                            match tryEliminableFreshAggregate index position name var args body with
                                            | Some shadowedElemVars ->
                                                constructors <- constructors + 1L
                                                if isValueOptionConstructorName name then
                                                    valueOptionCtors <- valueOptionCtors + 1L
                                                elif isTupleConstructorName name then
                                                    structTupleCtors <- structTupleCtors + 1L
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
                                        | _ ->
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
                        | LAppCont _ | LThrow _ | LTransfer _ | LHalt _ ->
                            let escapes =
                                match cur with
                                | LAppCont(cont, args) -> isAlias cont || valuesUseAny isAlias args
                                | LThrow(_, payload) -> valuesUseAny isAlias payload
                                | LTransfer(_, liveArgs) -> valuesUseAny isAlias liveArgs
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
            results.[0], { ConstructorsRemoved = constructors; ValueOptionCtorsRemoved = valueOptionCtors; StructTupleCtorsRemoved = structTupleCtors; ProjectionsForwarded = projections; LengthsForwarded = lengths; JoinContsScalarized = 0L }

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
                | LThrow _ | LTransfer _ | LHalt _ -> ()
                | n ->
                    match tryChainInspect n with
                    | Some(boundOpt, _, body) ->
                        let bodyArities =
                            match boundOpt with
                            | Some v -> Map.remove v contArities
                            | None -> contArities
                        work.Push(body, bodyArities)
                    | None -> ()

        // Local pass before join scalarization: recognize non-escaping LLetAllocBox
        // whose only uses are LLetLoadBox and LStoreBox with ArgCtor / ArgImmediateTag values.
        // Because BoxLayout stores a single 32-bit GC-scanned word, JoinRootSlot holds tagged
        // GC roots (dummy Tag.Undefined) and JoinRawSlot is restricted to non-negative 31-bit
        // SMI / 0L constants (dummy 0L).
        let scalarizeLocalBoxes (idGen: IdentGen) (expr: LExpr) : LExpr * int64 * int64 * int64 * int64 =
            let ctorsByNode = System.Collections.Generic.Dictionary<LExpr, CtorRecord>(refEqComparer ())
            let allCtors = ResizeArray<CtorRecord>()
            let boxList = ResizeArray<BoxRecord>()
            let boxDefCounts = System.Collections.Generic.Dictionary<Ident, int>()
            let totalBoxUsesOfC = System.Collections.Generic.Dictionary<int, int>()
            let mutable nextCtorId = 0
            let mutable nextBoxId = 0

            let resolveBoxValue (ctors: Map<Ident, CtorRecord>) (consts: Map<Ident, int64>) (v: LValue) : CtorArg option =
                match v with
                | LVar id ->
                    match Map.tryFind id ctors with
                    | Some c -> Some(ArgCtor c)
                    | None ->
                        match Map.tryFind id consts with
                        | Some tag -> Some(ArgImmediateTag tag)
                        | None -> None
                | LConst k when isSmiImmediateTag k -> Some(ArgImmediateTag k)
                | LConst _ -> None

            let recordBoxCtorUse = function
                | Some(ArgCtor c) ->
                    let cur = match totalBoxUsesOfC.TryGetValue c.Id with true, n -> n | false, _ -> 0
                    totalBoxUsesOfC.[c.Id] <- cur + 1
                | _ -> ()

            let markCtorUnsafe (ctors: Map<Ident, CtorRecord>) (usedId: Ident) =
                match Map.tryFind usedId ctors with
                | Some c -> c.HasNonSafeUse <- true
                | None -> ()

            let markBoxEscaped (boxes: Map<Ident, BoxRecord>) (usedId: Ident) =
                match Map.tryFind usedId boxes with
                | Some b -> b.Escaped <- true
                | None -> ()

            let markValUnsafe (ctors: Map<Ident, CtorRecord>) (boxes: Map<Ident, BoxRecord>) = function
                | LVar v ->
                    markCtorUnsafe ctors v
                    markBoxEscaped boxes v
                | LConst _ -> ()

            let bindShadow (v: Ident) (ctors: Map<Ident, CtorRecord>) (consts: Map<Ident, int64>) (boxes: Map<Ident, BoxRecord>) (elemToCtors: Map<Ident, CtorRecord list>) =
                match Map.tryFind v elemToCtors with
                | Some cs ->
                    for c in cs do c.ShadowedElems <- Set.add v c.ShadowedElems
                | None -> ()
                Map.remove v ctors, Map.remove v consts, Map.remove v boxes

            let scanWork =
                System.Collections.Generic.Stack<
                    LExpr
                    * Map<Ident, CtorRecord>
                    * Map<Ident, int64>
                    * Map<Ident, BoxRecord>
                    * Map<Ident, CtorRecord list>>()
            scanWork.Push(expr, Map.empty, Map.empty, Map.empty, Map.empty)

            while scanWork.Count > 0 do
                let mutable node, ctors, consts, boxes, elemToCtors = scanWork.Pop()
                let mutable walking = true
                while walking do
                    match node with
                    | LLetAllocBox(v, initial, body) ->
                        let resolved = resolveBoxValue ctors consts initial
                        match initial with
                        | LVar id -> markBoxEscaped boxes id
                        | LConst _ -> ()
                        recordBoxCtorUse resolved
                        nextBoxId <- nextBoxId + 1
                        let b = BoxRecord(nextBoxId, node, v, initial, resolved)
                        boxList.Add b
                        let prevDef = match boxDefCounts.TryGetValue v with true, n -> n | false, _ -> 0
                        boxDefCounts.[v] <- prevDef + 1
                        let ctors', consts', boxes' = bindShadow v ctors consts boxes elemToCtors
                        ctors <- ctors'
                        consts <- consts'
                        boxes <- Map.add v b boxes'
                        node <- body
                    | LStoreBox(boxVal, valArg, body) ->
                        match valArg with
                        | LVar id -> markBoxEscaped boxes id
                        | LConst _ -> ()
                        match boxVal with
                        | LVar bv ->
                            markCtorUnsafe ctors bv
                            match Map.tryFind bv boxes with
                            | Some b ->
                                let resolved = resolveBoxValue ctors consts valArg
                                recordBoxCtorUse resolved
                                b.Stores.Add(node, valArg, resolved)
                            | None ->
                                markValUnsafe ctors boxes valArg
                        | LConst _ ->
                            markValUnsafe ctors boxes valArg
                        node <- body
                    | LLetLoadBox(lv, boxVal, body) ->
                        match boxVal with
                        | LVar bv ->
                            markCtorUnsafe ctors bv
                            match Map.tryFind bv boxes with
                            | Some b -> b.Loads.Add(node, lv, body)
                            | None -> ()
                        | LConst _ -> ()
                        let ctors', consts', boxes' = bindShadow lv ctors consts boxes elemToCtors
                        ctors <- ctors'
                        consts <- consts'
                        boxes <- boxes'
                        node <- body
                    | LLetVal(alias, LVar source, body) ->
                        markBoxEscaped boxes source
                        let ctors', consts', boxes' = bindShadow alias ctors consts boxes elemToCtors
                        let ctors'', consts'' =
                            match Map.tryFind source ctors with
                            | Some c ->
                                c.AliasNodes.Add node
                                Map.add alias c ctors', consts'
                            | None ->
                                match Map.tryFind source consts with
                                | Some k -> ctors', Map.add alias k consts'
                                | None -> ctors', consts'
                        ctors <- ctors''
                        consts <- consts''
                        boxes <- boxes'
                        node <- body
                    | LLetVal(v, LConst c, body) ->
                        let ctors', consts', boxes' = bindShadow v ctors consts boxes elemToCtors
                        ctors <- ctors'
                        consts <- if isSmiImmediateTag c then Map.add v c consts' else consts'
                        boxes <- boxes'
                        node <- body
                    | LLetPrim(var, prim, args, body) ->
                        let ctors', consts', boxes' = bindShadow var ctors consts boxes elemToCtors
                        for a in args do
                            match a with LVar id -> markBoxEscaped boxes id | LConst _ -> ()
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
                            ctors <- ctors'
                            consts <- consts'
                        | None ->
                            match lprimBuiltinName prim with
                            | Some name when isJoinScalarizableConstructorName name ->
                                nextCtorId <- nextCtorId + 1
                                let outer = CtorRecord(nextCtorId, node, var, name, args)
                                if args |> List.exists (function LVar ev -> ev = var | LConst _ -> false) then
                                    outer.ShadowedElems <- Set.add var outer.ShadowedElems
                                for a in args do
                                    match a with
                                    | LVar id ->
                                        match Map.tryFind id ctors with
                                        | Some inner ->
                                            inner.OwnerCtors.Add outer
                                            outer.ChildCtors.Add inner
                                        | None -> ()
                                    | LConst _ -> ()
                                ctorsByNode.[node] <- outer
                                allCtors.Add outer
                                let elemToCtors' =
                                    (elemToCtors, args)
                                    ||> List.fold (fun acc a ->
                                        match a with
                                        | LVar ev ->
                                            let cur = Map.tryFind ev acc |> Option.defaultValue []
                                            Map.add ev (outer :: cur) acc
                                        | LConst _ -> acc)
                                elemToCtors <- elemToCtors'
                                ctors <- Map.add var outer ctors'
                                consts <- consts'
                            | _ ->
                                for a in args do markValUnsafe ctors boxes a
                                ctors <- ctors'
                                consts <- consts'
                        boxes <- boxes'
                        node <- body
                    | LAppCont(_, args) ->
                        for a in args do markValUnsafe ctors boxes a
                        walking <- false
                    | LLetCont(name, pars, kind, contBody, body) ->
                        let ctorsB, constsB, boxesB = bindShadow name ctors consts boxes elemToCtors
                        let ctorsC, constsC, boxesC =
                            match kind with
                            | Escaping _ ->
                                for KeyValue(id, c) in ctors do
                                    if exprMentionsAliases (Set.singleton id) contBody then
                                        c.HasNonSafeUse <- true
                                for KeyValue(id, b) in boxes do
                                    if exprMentionsAliases (Set.singleton id) contBody then
                                        b.Escaped <- true
                                Map.empty, Map.empty, Map.empty
                            | OneShot ->
                                ((ctorsB, constsB, boxesB), pars)
                                ||> List.fold (fun (cs, ks, bs) p -> bindShadow p cs ks bs elemToCtors)
                        scanWork.Push(body, ctorsB, constsB, boxesB, elemToCtors)
                        scanWork.Push(contBody, ctorsC, constsC, boxesC, elemToCtors)
                        walking <- false
                    | LIfTaggedBool(cond, thn, els)
                    | LIfRawBool(cond, thn, els) ->
                        markValUnsafe ctors boxes cond
                        scanWork.Push(els, ctors, consts, boxes, elemToCtors)
                        scanWork.Push(thn, ctors, consts, boxes, elemToCtors)
                        walking <- false
                    | LTry(tBody, catches, catchAll) ->
                        Option.iter (fun h -> scanWork.Push(h, ctors, consts, boxes, elemToCtors)) catchAll
                        for (_, pars, h) in List.rev catches do
                            let ctorsH, constsH, boxesH =
                                ((ctors, consts, boxes), pars)
                                ||> List.fold (fun (cs, ks, bs) p -> bindShadow p cs ks bs elemToCtors)
                            scanWork.Push(h, ctorsH, constsH, boxesH, elemToCtors)
                        scanWork.Push(tBody, ctors, consts, boxes, elemToCtors)
                        walking <- false
                    | LThrow(_, payload) ->
                        for v in payload do markValUnsafe ctors boxes v
                        walking <- false
                    | LTransfer(_, liveArgs) ->
                        for v in liveArgs do markValUnsafe ctors boxes v
                        walking <- false
                    | LHalt value ->
                        markValUnsafe ctors boxes value
                        walking <- false
                    | other ->
                        match tryChainInspect other with
                        | Some(boundOpt, uses, body) ->
                            for KeyValue(id, c) in ctors do
                                if uses ((=) id) then c.HasNonSafeUse <- true
                            for KeyValue(id, b) in boxes do
                                if uses ((=) id) then b.Escaped <- true
                            match boundOpt with
                            | Some v ->
                                let ctors', consts', boxes' = bindShadow v ctors consts boxes elemToCtors
                                ctors <- ctors'
                                consts <- consts'
                                boxes <- boxes'
                            | None -> ()
                            node <- body
                        | None ->
                            walking <- false

            // Propagate HasNonSafeUse from unsafe outer ctors down to child ctors.
            let unsafeStack = System.Collections.Generic.Stack<CtorRecord>()
            for c in allCtors do
                if c.HasNonSafeUse then unsafeStack.Push c
            while unsafeStack.Count > 0 do
                let outer = unsafeStack.Pop()
                for child in outer.ChildCtors do
                    if not child.HasNonSafeUse then
                        child.HasNonSafeUse <- true
                        unsafeStack.Push child

            let selectedPlans = ResizeArray<BoxScalarPlan>()
            let claimedCtors = System.Collections.Generic.HashSet<int>()

            for b in boxList do
                let singleDef =
                    match boxDefCounts.TryGetValue b.Var with
                    | true, n -> n = 1
                    | false, _ -> false
                if not b.Escaped && singleDef && b.Loads.Count > 0 then
                    let incoming =
                        b.InitResolved :: (b.Stores |> Seq.map (fun (_, _, r) -> r) |> List.ofSeq)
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
                        let mutable mergedReqs = Map.empty<int64, bool option>
                        let mutable loadsOk = true
                        for (_, lv, lBody) in b.Loads do
                            if loadsOk then
                                match analyzeJoinContBody lv incoming lBody with
                                | Some(slotReqs, _) ->
                                    for KeyValue(slot, req) in slotReqs do
                                        match Map.tryFind slot mergedReqs, req with
                                        | None, _ -> mergedReqs <- Map.add slot req mergedReqs
                                        | Some None, Some r -> mergedReqs <- Map.add slot (Some r) mergedReqs
                                        | Some(Some r1), Some r2 when r1 <> r2 -> loadsOk <- false
                                        | _ -> ()
                                | None -> loadsOk <- false
                        if loadsOk && not (Map.isEmpty mergedReqs) then
                            let sortedSlots = mergedReqs |> Map.toList |> List.sortBy fst
                            let mutable consistent = true
                            let slotPlans = ResizeArray<BoxSlotPlan>()
                            for (slot, reqOpt) in sortedSlots do
                                if consistent then
                                    let mutable seenRoot : bool option = None
                                    for item in incoming do
                                        if consistent then
                                            match item with
                                            | Some(ArgCtor c) when int slot < c.Elems.Length ->
                                                let ctorRoot = slotIsGcRootFromCtor c.PrimName c.Elems.Length slot
                                                let elemOk =
                                                    if ctorRoot then
                                                        match c.Elems.[int slot] with
                                                        | LVar v ->
                                                            match Ident.kind v with
                                                            | ValueSome(ValueKind.Value | ValueKind.Ref)
                                                            | ValueNone -> true
                                                            | ValueSome(ValueKind.Int | ValueKind.RawAddr | ValueKind.Float) -> false
                                                        | LConst k -> isBoxSafeRootConst k
                                                    else
                                                        match c.Elems.[int slot] with
                                                        | LConst k -> isBoxSafeRawConst k
                                                        | LVar _ -> false
                                                if not elemOk then
                                                    consistent <- false
                                                else
                                                    match seenRoot with
                                                    | None -> seenRoot <- Some ctorRoot
                                                    | Some prev when prev <> ctorRoot -> consistent <- false
                                                    | _ -> ()
                                            | Some(ArgImmediateTag tagConst) when slot = 0L ->
                                                if not (isBoxSafeRawConst tagConst) then
                                                    consistent <- false
                                                else
                                                    match seenRoot with
                                                    | None -> seenRoot <- Some false
                                                    | Some true -> consistent <- false
                                                    | _ -> ()
                                            | _ -> ()
                                    match seenRoot, reqOpt with
                                    | Some isRoot, Some req when isRoot <> req ->
                                        consistent <- false
                                    | Some isRoot, _ ->
                                        let kind, boxId, dummy =
                                            if isRoot then
                                                JoinRootSlot,
                                                idGen.FreshStated("sroa_box_" + Ident.name b.Var + "_" + string slot, ValueKind.Ref),
                                                LConst Tag.Undefined
                                            else
                                                JoinRawSlot,
                                                idGen.FreshStated("sroa_box_" + Ident.name b.Var + "_" + string slot, ValueKind.Ref),
                                                LConst 0L
                                        slotPlans.Add { Slot = slot; Kind = kind; BoxIdent = boxId; DummyAtom = dummy }
                                    | None, _ ->
                                        consistent <- false
                            if consistent && slotPlans.Count > 0 then
                                let slotPlanList = List.ofSeq slotPlans
                                let loadTmpMaps = System.Collections.Generic.Dictionary<LExpr, Map<int64, Ident>>(refEqComparer ())
                                for (loadNode, lv, _) in b.Loads do
                                    let tmpMap =
                                        slotPlanList
                                        |> List.map (fun sp ->
                                            sp.Slot,
                                            idGen.FreshStated("sroa_ld_" + Ident.name lv + "_" + string sp.Slot, ValueKind.Value))
                                        |> Map.ofList
                                    loadTmpMaps.[loadNode] <- tmpMap
                                let ctorUseCountsHere = System.Collections.Generic.Dictionary<int, int>()
                                let distinctCtors = System.Collections.Generic.Dictionary<int, CtorRecord>()
                                for item in incoming do
                                    match item with
                                    | Some(ArgCtor c) ->
                                        distinctCtors.[c.Id] <- c
                                        let cur = match ctorUseCountsHere.TryGetValue c.Id with true, n -> n | false, _ -> 0
                                        ctorUseCountsHere.[c.Id] <- cur + 1
                                    | _ -> ()
                                let dropCtorNodes = System.Collections.Generic.HashSet<LExpr>(refEqComparer ())
                                let mutable snapshotCtors = Map.empty<LExpr, (Ident * Ident) list>
                                for KeyValue(cid, c) in distinctCtors do
                                    claimedCtors.Add cid |> ignore
                                    let totalUses = match totalBoxUsesOfC.TryGetValue cid with true, n -> n | false, _ -> 0
                                    if c.SafeProjectionCount = 0
                                       && not c.HasNonSafeUse
                                       && c.OwnerCtors.Count = 0
                                       && ctorUseCountsHere.[cid] = totalUses then
                                        dropCtorNodes.Add c.CtorNode |> ignore
                                        for aliasNode in c.AliasNodes do
                                            dropCtorNodes.Add aliasNode |> ignore
                                    if not (Set.isEmpty c.ShadowedElems) then
                                        let snaps =
                                            c.ShadowedElems
                                            |> Set.toList
                                            |> List.map (fun ev -> ev, idGen.FreshLike(ev, "sroa_snap"))
                                        snapshotCtors <- Map.add c.CtorNode snaps snapshotCtors
                                selectedPlans.Add
                                    { BoxRec = b
                                      SlotPlans = slotPlanList
                                      LoadTmpMaps = loadTmpMaps
                                      DropCtorNodes = dropCtorNodes
                                      SnapshotCtors = snapshotCtors }

            if selectedPlans.Count = 0 then
                expr, 0L, 0L, 0L, 0L
            else
                let planByAllocNode = System.Collections.Generic.Dictionary<LExpr, BoxScalarPlan>(refEqComparer ())
                let storeByNode = System.Collections.Generic.Dictionary<LExpr, BoxScalarPlan * CtorArg option>(refEqComparer ())
                let loadByNode = System.Collections.Generic.Dictionary<LExpr, BoxScalarPlan * Map<int64, Ident>>(refEqComparer ())
                let dropNodes = System.Collections.Generic.HashSet<LExpr>(refEqComparer ())
                let snapByCtorNode = System.Collections.Generic.Dictionary<LExpr, Map<Ident, Ident>>(refEqComparer ())
                for plan in selectedPlans do
                    planByAllocNode.[plan.BoxRec.AllocNode] <- plan
                    for (sn, _, res) in plan.BoxRec.Stores do
                        storeByNode.[sn] <- (plan, res)
                    for (ln, _, _) in plan.BoxRec.Loads do
                        loadByNode.[ln] <- (plan, plan.LoadTmpMaps.[ln])
                    for dn in plan.DropCtorNodes do dropNodes.Add dn |> ignore
                    for KeyValue(cn, snaps) in plan.SnapshotCtors do
                        if not (snapByCtorNode.ContainsKey cn) then
                            snapByCtorNode.[cn] <- Map.ofList snaps

                let resolveSlotAtom (sp: BoxSlotPlan) (resolved: CtorArg option) =
                    match resolved with
                    | Some(ArgCtor c) when int sp.Slot < c.Elems.Length ->
                        let snapMap =
                            match snapByCtorNode.TryGetValue c.CtorNode with
                            | true, m -> m
                            | false, _ -> Map.empty
                        match c.Elems.[int sp.Slot] with
                        | LVar ev when Map.containsKey ev snapMap -> LVar(Map.find ev snapMap)
                        | v -> v
                    | Some(ArgImmediateTag tagConst) when sp.Slot = 0L ->
                        LConst tagConst
                    | _ -> sp.DummyAtom

                let mutable ctorsDropped = 0L
                let mutable valueOptionCtorsDropped = 0L
                let mutable structTupleCtorsDropped = 0L

                let bWork = System.Collections.Generic.Stack<BoxRebuildFrame>()
                let bRes = ResizeArray<LExpr>()
                bWork.Push(BoxVisit(expr, Map.empty))
                while bWork.Count > 0 do
                    match bWork.Pop() with
                    | BoxRebuild(node, first) ->
                        let mutable i = first
                        let next () = let child = bRes.[i] in i <- i + 1; child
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
                        bRes.RemoveRange(first, bRes.Count - first)
                        bRes.Add rebuilt
                    | BoxVisit(node, startRewrites) ->
                        let mutable cur = node
                        let mutable activeRewrites = startRewrites
                        let mutable walking = true
                        let keep p b =
                            bWork.Push(BoxRebuild(p, bRes.Count))
                            cur <- b
                        while walking do
                            match cur with
                            | LLetPrim(v, prim, _, body) when dropNodes.Contains cur ->
                                ctorsDropped <- ctorsDropped + 1L
                                match lprimBuiltinName prim with
                                | Some name ->
                                    if isValueOptionConstructorName name then valueOptionCtorsDropped <- valueOptionCtorsDropped + 1L
                                    elif isTupleConstructorName name then structTupleCtorsDropped <- structTupleCtorsDropped + 1L
                                | None -> ()
                                match snapByCtorNode.TryGetValue cur with
                                | true, snapMap ->
                                    for KeyValue(orig, snap) in snapMap do
                                        bWork.Push(BoxRebuild(LLetVal(snap, LVar orig, body), bRes.Count))
                                | false, _ -> ()
                                activeRewrites <- Map.remove v activeRewrites
                                cur <- body
                            | LLetVal(alias, _, body) when dropNodes.Contains cur ->
                                activeRewrites <- Map.remove alias activeRewrites
                                cur <- body
                            | LLetAllocBox(bv, _, body) when planByAllocNode.ContainsKey cur ->
                                let plan = planByAllocNode.[cur]
                                let first = bRes.Count
                                for sp in plan.SlotPlans do
                                    let slotVal = resolveSlotAtom sp plan.BoxRec.InitResolved
                                    bWork.Push(BoxRebuild(LLetAllocBox(sp.BoxIdent, slotVal, body), first))
                                activeRewrites <- Map.remove bv activeRewrites
                                cur <- body
                            | LStoreBox(_, _, body) when storeByNode.ContainsKey cur ->
                                let plan, resolved = storeByNode.[cur]
                                let first = bRes.Count
                                for sp in plan.SlotPlans do
                                    let slotVal = resolveSlotAtom sp resolved
                                    bWork.Push(BoxRebuild(LStoreBox(LVar sp.BoxIdent, slotVal, body), first))
                                cur <- body
                            | LLetLoadBox(lv, _, body) when loadByNode.ContainsKey cur ->
                                let plan, tmpMap = loadByNode.[cur]
                                let first = bRes.Count
                                for sp in plan.SlotPlans do
                                    bWork.Push(BoxRebuild(LLetLoadBox(Map.find sp.Slot tmpMap, LVar sp.BoxIdent, body), first))
                                activeRewrites <- Map.add lv { SlotMap = tmpMap } activeRewrites
                                cur <- body
                            | LLetVal(alias, LVar source, body) when Map.containsKey source activeRewrites ->
                                let rw = Map.find source activeRewrites
                                activeRewrites <- Map.add alias rw activeRewrites
                                cur <- body
                            | LLetPrim(var, prim, args, body) ->
                                let rewrittenProj =
                                    if Map.isEmpty activeRewrites then None
                                    else
                                        let isAlias id = activeRewrites.ContainsKey id
                                        match tryFreshAggregateProjectionShapeAndSlot isAlias prim args with
                                        | Some(_, agg, slot, None) ->
                                            let rw = Map.find agg activeRewrites
                                            let slotTmp = Map.find slot rw.SlotMap
                                            Some(LLetVal(var, LVar slotTmp, body))
                                        | _ ->
                                            match tryConstTagCompare isAlias prim args with
                                            | Some(agg, cmp, c) ->
                                                let rw = Map.find agg activeRewrites
                                                let tagTmp = Map.find 0L rw.SlotMap
                                                Some(LLetPrim(var, LOp(ICmp(W64, cmp)), [LVar tagTmp; LConst c], body))
                                            | None -> None
                                match rewrittenProj with
                                | Some rebuiltNode ->
                                    activeRewrites <- Map.remove var activeRewrites
                                    keep rebuiltNode body
                                | None ->
                                    match snapByCtorNode.TryGetValue cur with
                                    | true, snapMap ->
                                        for KeyValue(orig, snap) in snapMap do
                                            bWork.Push(BoxRebuild(LLetVal(snap, LVar orig, body), bRes.Count))
                                    | false, _ -> ()
                                    activeRewrites <- Map.remove var activeRewrites
                                    keep cur body
                            | LLetCont(name, pars, kind, contBody, body) ->
                                let bodyRewrites = Map.remove name activeRewrites
                                let contRewrites =
                                    match kind with
                                    | Escaping _ -> Map.empty
                                    | OneShot -> pars |> List.fold (fun acc x -> Map.remove x acc) bodyRewrites
                                bWork.Push(BoxRebuild(cur, bRes.Count))
                                bWork.Push(BoxVisit(body, bodyRewrites))
                                bWork.Push(BoxVisit(contBody, contRewrites))
                                walking <- false
                            | LIfTaggedBool(_, thn, els)
                            | LIfRawBool(_, thn, els) ->
                                bWork.Push(BoxRebuild(cur, bRes.Count))
                                bWork.Push(BoxVisit(els, activeRewrites))
                                bWork.Push(BoxVisit(thn, activeRewrites))
                                walking <- false
                            | LTry(tBody, catches, catchAll) ->
                                bWork.Push(BoxRebuild(cur, bRes.Count))
                                Option.iter (fun h -> bWork.Push(BoxVisit(h, activeRewrites))) catchAll
                                for (_, ps, h) in List.rev catches do
                                    let hRewrites = ps |> List.fold (fun acc x -> Map.remove x acc) activeRewrites
                                    bWork.Push(BoxVisit(h, hRewrites))
                                bWork.Push(BoxVisit(tBody, activeRewrites))
                                walking <- false
                            | LAppCont _ | LThrow _ | LHalt _ ->
                                bRes.Add cur
                                walking <- false
                            | n ->
                                match tryChainInspect n with
                                | Some(boundOpt, _, body) ->
                                    match boundOpt with
                                    | Some v -> activeRewrites <- Map.remove v activeRewrites
                                    | None -> ()
                                    keep n body
                                | None -> failwith "local box scalarization rebuild: unexpected node"
                verifyJoinContArities bRes.[0]
                bRes.[0], int64 selectedPlans.Count, ctorsDropped, valueOptionCtorsDropped, structTupleCtorsDropped

        // Single pass per function to scalarize eligible OneShot LLetCont join continuations.
        let scalarizeJoinContinuations (idGen: IdentGen) (expr: LExpr) : LExpr * int64 * int64 * int64 * int64 =
            let ctorsByNode = System.Collections.Generic.Dictionary<LExpr, CtorRecord>(refEqComparer ())
            let allCtors = ResizeArray<CtorRecord>()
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
                            ctors <- ctors'
                            consts <- consts'
                        | None ->
                            match lprimBuiltinName prim with
                            | Some name when isJoinScalarizableConstructorName name ->
                                // Defer HasNonSafeUse for ctor-in-ctor edges so nested fresh
                                // struct tuples / ValueOptions scalarize outer -> inner across iterations.
                                nextCtorId <- nextCtorId + 1
                                let c = CtorRecord(nextCtorId, node, var, name, args)
                                if args |> List.exists (function LVar ev -> ev = var | LConst _ -> false) then
                                    c.ShadowedElems <- Set.add var c.ShadowedElems
                                for a in args do
                                    match a with
                                    | LVar id ->
                                        nonAppContMentions.Add id |> ignore
                                        match Map.tryFind id ctors with
                                        | Some inner ->
                                            inner.OwnerCtors.Add c
                                            c.ChildCtors.Add inner
                                        | None -> ()
                                    | LConst _ -> ()
                                ctorsByNode.[node] <- c
                                allCtors.Add c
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
                                for a in args do
                                    markNonSafeVal ctors a
                                    match a with LVar id -> nonAppContMentions.Add id |> ignore | LConst _ -> ()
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
                    | LTransfer(_, liveArgs) ->
                        for v in liveArgs do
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
                            | LGuard(cond, _, liveArgs, _) ->
                                match cond with LVar id -> nonAppContMentions.Add id |> ignore | LConst _ -> ()
                                for a in liveArgs do match a with LVar id -> nonAppContMentions.Add id |> ignore | LConst _ -> ()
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
                            | LAppCont _ | LThrow _ | LTransfer _ | LHalt _ -> ()
                            | _ -> ()
                found

            // Propagate HasNonSafeUse from unsafe outer ctors down to child ctors.
            let unsafeStack = System.Collections.Generic.Stack<CtorRecord>()
            for c in allCtors do
                if c.HasNonSafeUse then unsafeStack.Push c
            while unsafeStack.Count > 0 do
                let outer = unsafeStack.Pop()
                for child in outer.ChildCtors do
                    if not child.HasNonSafeUse then
                        child.HasNonSafeUse <- true
                        unsafeStack.Push child

            // Select eligible join continuations (skip overlapping contBodies or shared ctors; next iteration gets them).
            let selectedPlans = ResizeArray<JoinContPlan>()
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
                        let paramCounts = System.Collections.Generic.Dictionary<Ident, int>()
                        for p in info.Pars do
                            let cur = match paramCounts.TryGetValue p with true, n -> n | false, _ -> 0
                            paramCounts.[p] <- cur + 1
                        let mutable paramPlans = Map.empty<int, JoinParamScalarPlan>
                        for idx = 0 to info.Pars.Length - 1 do
                            let p = info.Pars.[idx]
                            if paramCounts.[p] = 1 then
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
                                            let slotMap =
                                                slotPlanList |> List.map (fun sp -> sp.Slot, sp.ParamIdent) |> Map.ofList
                                            paramPlans <-
                                                Map.add
                                                    idx
                                                    { ParamIndex = idx
                                                      OrigParam = p
                                                      SlotPlans = slotPlanList
                                                      SlotMap = slotMap }
                                                    paramPlans
                                    | None -> ()
                        if not (Map.isEmpty paramPlans) then
                            let newPars =
                                info.Pars
                                |> List.mapi (fun idx orig ->
                                    match Map.tryFind idx paramPlans with
                                    | Some pp -> pp.SlotPlans |> List.map (fun sp -> sp.ParamIdent)
                                    | None -> [ orig ])
                                |> List.concat
                            // Determine which constructors can be dropped immediately in this pass:
                            // all AppContTargets are info.Name, SafeProjectionCount = 0, no live
                            // OwnerCtors, and every LAppCont arg use of that ctor is accounted for
                            // by the selected param plans of this continuation.
                            let ctorUseCountsHere = System.Collections.Generic.Dictionary<int, int>()
                            let distinctCtors = System.Collections.Generic.Dictionary<int, CtorRecord>()
                            for KeyValue(idx, _) in paramPlans do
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
                                let totalArgUsesOfC =
                                    allSites
                                    |> Seq.sumBy (fun s ->
                                        s.ResolvedArgs
                                        |> Array.sumBy (function Some(ArgCtor c2) when c2.Id = cid -> 1 | _ -> 0))
                                if c.SafeProjectionCount = 0
                                   && not c.HasNonSafeUse
                                   && c.OwnerCtors.Count = 0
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
                            selectedPlans.Add
                                { ContNode = info.ContNode
                                  ContName = info.Name
                                  ParamPlans = paramPlans
                                  NewPars = newPars
                                  DropCtorNodes = dropCtorNodes
                                  SnapshotCtors = snapshotCtors }

            if selectedPlans.Count = 0 then
                expr, 0L, 0L, 0L, 0L
            else
                let planByContNode = System.Collections.Generic.Dictionary<LExpr, JoinContPlan>(refEqComparer ())
                let dropNodes = System.Collections.Generic.HashSet<LExpr>(refEqComparer ())
                let snapByCtorNode = System.Collections.Generic.Dictionary<LExpr, Map<Ident, Ident>>(refEqComparer ())
                let appSiteByNode = System.Collections.Generic.Dictionary<LExpr, AppSite * JoinContPlan>(refEqComparer ())
                for plan in selectedPlans do
                    planByContNode.[plan.ContNode] <- plan
                    for dn in plan.DropCtorNodes do dropNodes.Add dn |> ignore
                    for KeyValue(cn, snaps) in plan.SnapshotCtors do
                        if not (snapByCtorNode.ContainsKey cn) then
                            snapByCtorNode.[cn] <- Map.ofList snaps
                    for site in contInfoByNode.[plan.ContNode].Sites do
                        appSiteByNode.[site.AppNode] <- (site, plan)

                let mutable ctorsDropped = 0L
                let mutable valueOptionCtorsDropped = 0L
                let mutable structTupleCtorsDropped = 0L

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
                            | LLetPrim(v, prim, _, body) when dropNodes.Contains cur ->
                                ctorsDropped <- ctorsDropped + 1L
                                match lprimBuiltinName prim with
                                | Some name ->
                                    if isValueOptionConstructorName name then valueOptionCtorsDropped <- valueOptionCtorsDropped + 1L
                                    elif isTupleConstructorName name then structTupleCtorsDropped <- structTupleCtorsDropped + 1L
                                | None -> ()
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
                                    let cleared = pars |> List.fold (fun acc x -> Map.remove x acc) bodyRewrites
                                    let contRewrites =
                                        (cleared, plan.ParamPlans)
                                        ||> Map.fold (fun acc _ pp -> Map.add pp.OrigParam pp acc)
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
                                    let newArgs =
                                        List.mapi2 (fun idx origArg resolvedArg ->
                                            match Map.tryFind idx plan.ParamPlans with
                                            | Some pp ->
                                                let snapMap =
                                                    match resolvedArg with
                                                    | Some(ArgCtor c) ->
                                                        match snapByCtorNode.TryGetValue c.CtorNode with
                                                        | true, m -> m
                                                        | false, _ -> Map.empty
                                                    | _ -> Map.empty
                                                pp.SlotPlans
                                                |> List.map (fun sp ->
                                                    match resolvedArg with
                                                    | Some(ArgCtor c) when int sp.Slot < c.Elems.Length ->
                                                        match c.Elems.[int sp.Slot] with
                                                        | LVar ev when Map.containsKey ev snapMap -> LVar(Map.find ev snapMap)
                                                        | v -> v
                                                    | Some(ArgImmediateTag tagConst) when sp.Slot = 0L ->
                                                        LConst tagConst
                                                    | _ -> sp.DummyAtom)
                                            | None -> [ origArg ]) args (Array.toList site.ResolvedArgs)
                                        |> List.concat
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
                fRes.[0], int64 selectedPlans.Count, ctorsDropped, valueOptionCtorsDropped, structTupleCtorsDropped

        let optimizeAggregates (expr: LExpr) =
            let initialIndex = indexOccurrences expr
            let idGen = IdentGen(initialIndex)
            let mutable cur = expr
            let mutable totalStats = emptyLinearFSharpAggregateStats
            let mutable iter = 0
            let mutable changed = true
            while changed && iter < 32 do
                iter <- iter + 1
                let cur0, boxCount, boxCtorsDropped, boxValueOptionDropped, boxStructTupleDropped = scalarizeLocalBoxes idGen cur
                let cur1, joinCount, joinCtorsDropped, joinValueOptionDropped, joinStructTupleDropped = scalarizeJoinContinuations idGen cur0
                let index = if obj.ReferenceEquals(cur1, expr) then initialIndex else indexOccurrences cur1
                let cur2, crossStats = optCrossBranchExpr idGen index cur1
                let iterStats =
                    { crossStats with
                        ConstructorsRemoved = crossStats.ConstructorsRemoved + boxCtorsDropped + joinCtorsDropped
                        ValueOptionCtorsRemoved = crossStats.ValueOptionCtorsRemoved + boxValueOptionDropped + joinValueOptionDropped
                        StructTupleCtorsRemoved = crossStats.StructTupleCtorsRemoved + boxStructTupleDropped + joinStructTupleDropped
                        JoinContsScalarized = joinCount }
                totalStats <- addLinearFSharpAggregateStats totalStats iterStats
                cur <- cur2
                changed <- (boxCount > 0L || iterStats <> emptyLinearFSharpAggregateStats) && hasAggregateConstructor cur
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

// ============================================================================
// Wave 3: Escape-Driven Worker/Wrapper Unboxing Pass (Peyton Jones & Launchbury)
// ============================================================================

type WorkerWrapperStats = {
    WorkersCreated: int64
    CallSitesUnboxed: int64
    ParamsUnboxed: int64
}

let mutable lastWorkerWrapperStats : WorkerWrapperStats =
    { WorkersCreated = 0L; CallSitesUnboxed = 0L; ParamsUnboxed = 0L }

let private workerWrapperEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_WORKER_WRAPPER") with
    | "0" -> false
    | "1" -> true
    | _ ->
        Js.IR.CpsOptimize.wholeProgramActive
        || System.Environment.GetEnvironmentVariable("JS_CPS_WHOLE_PROGRAM") = "1"

type private WwSlotSpec = {
    Slot: int64
    Kind: ValueKind
    IsRoot: bool
    ParamIdent: Ident
    DummyAtom: LValue
}

type private WwParamPlan = {
    ParamIndex: int
    OrigParam: Ident
    Slots: WwSlotSpec list
    SlotMap: Map<int64, Ident>
}

type private WwFuncPlan = {
    OrigFunc: LFunDef
    WorkerName: Ident
    WorkerParams: Ident list
    ParamPlans: Map<int, WwParamPlan>
    DropOriginal: bool
}

let mutable private wwCounter = 0

let private freshWwIdent (prefix: string) (kind: ValueKind) : Ident =
    let n = System.Threading.Interlocked.Increment(&wwCounter)
    Ident.genStated (sprintf "%s_%d" prefix n) kind

let private valueKindIsRoot = function
    | ValueKind.Value | ValueKind.Ref -> true
    | ValueKind.Int | ValueKind.RawAddr | ValueKind.Float -> false

/// Inspect a single function body to verify that `param` is ONLY ever aliased or
/// projected via fixed-slot projections, collecting exact slot -> ValueKind requirements.
let private analyzeWorkerWrapperParam (param: Ident) (body: LExpr) : Map<int64, ValueKind> option =
    let mutable slots = Map.empty<int64, ValueKind>
    let mutable ok = true
    let work = System.Collections.Generic.Stack<Set<Ident> * LExpr>()
    work.Push(Set.singleton param, body)
    while ok && work.Count > 0 do
        let mutable aliases, cur = work.Pop()
        let isAlias id = aliases.Contains id
        let mutable walking = true
        while walking && ok do
            if Set.isEmpty aliases then
                walking <- false
            else
                match cur with
                | LLetVal(alias, LVar src, nextBody) when isAlias src ->
                    aliases <- Set.add alias aliases
                    cur <- nextBody
                | LLetPrim(res, prim, args, nextBody) ->
                    match tryFreshAggregateProjectionShapeAndSlot isAlias prim args with
                    | Some(primName, _, slot, None) when slot >= 0L && slot <= 16L ->
                        let resKindOpt =
                            match Ident.kind res with
                            | ValueSome k -> Some k
                            | ValueNone ->
                                match Js.IR.BuiltinMetadata.resultValueKind primName with
                                | Some k -> Some k
                                | None -> None
                        match resKindOpt with
                        | Some rk ->
                            match Map.tryFind slot slots with
                            | None -> slots <- Map.add slot rk slots
                            | Some prev when prev = rk -> ()
                            | Some _ -> ok <- false
                            aliases <- Set.remove res aliases
                            cur <- nextBody
                        | None -> ok <- false
                    | _ ->
                        if valuesUseAny isAlias args then ok <- false
                        else
                            aliases <- Set.remove res aliases
                            cur <- nextBody
                | LLetCont(name, pars, kind, contBody, nextBody) ->
                    let aliasesBody = Set.remove name aliases
                    let aliasesCont =
                        match kind with
                        | Escaping _ -> Set.empty
                        | OneShot -> pars |> List.fold (fun acc p -> Set.remove p acc) aliasesBody
                    if (match kind with Escaping _ -> exprMentionsAliases aliasesBody contBody | OneShot -> false) then
                        ok <- false
                    else
                        work.Push(aliasesBody, nextBody)
                        aliases <- aliasesCont
                        cur <- contBody
                | LIfTaggedBool(cond, thn, els)
                | LIfRawBool(cond, thn, els) ->
                    if valueUsesAny isAlias cond then ok <- false
                    else
                        work.Push(aliases, els)
                        cur <- thn
                | LTry(tBody, catches, catchAll) ->
                    Option.iter (fun h -> work.Push(aliases, h)) catchAll
                    for (_, ps, h) in List.rev catches do
                        work.Push(ps |> List.fold (fun acc p -> Set.remove p acc) aliases, h)
                    cur <- tBody
                | LAppCont _ | LThrow _ | LHalt _ ->
                    if exprMentionsAliases aliases cur then ok <- false
                    walking <- false
                | node ->
                    match tryChainInspect node with
                    | Some(boundOpt, uses, nextBody) ->
                        if uses isAlias then ok <- false
                        else
                            match boundOpt with
                            | Some v -> aliases <- Set.remove v aliases
                            | None -> ()
                            cur <- nextBody
                    | None -> ok <- false
    if ok && not (Map.isEmpty slots) && slots.Count <= 4 then Some slots
    else None

type private CallerCtorInfo = {
    CtorName: string
    Elems: LValue[]
}

/// Collect non-shadowed, immutable aggregate constructors in a single function body.
let private collectCallerFreshCtors (expr: LExpr) : System.Collections.Generic.Dictionary<Ident, CallerCtorInfo> * System.Collections.Generic.HashSet<Ident> =
    let ctors = System.Collections.Generic.Dictionary<Ident, CallerCtorInfo>()
    let seenBinders = System.Collections.Generic.HashSet<Ident>()
    let dupBinders = System.Collections.Generic.HashSet<Ident>()
    let mutated = System.Collections.Generic.HashSet<Ident>()
    let noteBinder v =
        if not (seenBinders.Add v) then dupBinders.Add v |> ignore
    iterLExpr (fun node ->
        match node with
        | LLetVal(v, _, _) | LLetLoad(v, _, _, _, _) | LLetAllocBox(v, _, _)
        | LLetLoadBox(v, _, _) | LLetMakeClosure(v, _, _, _) | LLetEnvGet(v, _, _, _)
        | LLetJsPropGet(v, _, _, _) | LLetJsPropGetDyn(v, _, _, _) | LLetJsNewArray(v, _, _)
        | LLetFuncAddr(v, _, _) | LLetICGet(v, _, _, _, _)
        | LCall(v, _, _, _) | LCallIndirect(v, _, _, _) | LJsCall(v, _, _, _)
        | LJsCallIndirect(v, _, _, _) | LJsClosureCall(v, _, _, _) | LInternalClosureCall(v, _, _, _) ->
            noteBinder v
        | LLetPrim(v, prim, args, _) ->
            noteBinder v
            match lprimBuiltinName prim with
            | Some name when isMutatingAggregateBuiltinName name ->
                match args with LVar target :: _ -> mutated.Add target |> ignore | _ -> ()
            | _ -> ()
        | LLetCont(_, pars, _, _, _) -> for p in pars do noteBinder p
        | LTry(_, catches, _) -> for _, pars, _ in catches do for p in pars do noteBinder p
        | _ -> ()) expr

    let aliases = System.Collections.Generic.Dictionary<Ident, Ident>()
    iterLExpr (fun node ->
        match node with
        | LLetPrim(v, BuiltinName name, args, _)
            when (isRecordOrTupleConstructorName name || isUnionConstructorName name || isListConsConstructorName name)
                 && not (dupBinders.Contains v)
                 && not (mutated.Contains v) ->
            let elemsOk =
                args |> List.forall (function
                    | LConst _ -> true
                    | LVar ev -> not (dupBinders.Contains ev))
            if elemsOk then
                ctors.[v] <- { CtorName = name; Elems = List.toArray args }
        | LLetVal(v, LVar src, _) when not (dupBinders.Contains v) && not (mutated.Contains v) ->
            let root =
                match aliases.TryGetValue src with
                | true, r -> r
                | false, _ -> src
            if ctors.ContainsKey root then
                aliases.[v] <- root
                ctors.[v] <- ctors.[root]
        | _ -> ()) expr
    ctors, dupBinders

let private elemMatchesSlotSpec (ctor: CallerCtorInfo) (spec: WwSlotSpec) : LValue option =
    let idx = int spec.Slot
    if idx < 0 || idx >= ctor.Elems.Length then
        if isUnionConstructorName ctor.CtorName && idx > 0 then Some spec.DummyAtom
        else None
    else
        let elem = ctor.Elems.[idx]
        let ctorSlotIsRoot = slotIsGcRootFromCtor ctor.CtorName ctor.Elems.Length spec.Slot
        match elem with
        | LVar ev ->
            match Ident.kind ev with
            | ValueSome ek when ek = spec.Kind -> Some elem
            | ValueSome _ -> None
            | ValueNone when ctorSlotIsRoot = spec.IsRoot -> Some elem
            | ValueNone -> None
        | LConst c ->
            if spec.IsRoot then
                if isBoxSafeRootConst c then Some elem else None
            elif spec.Kind = ValueKind.Int then
                Some elem
            else
                None

let private runWorkerWrapperUnboxing (prog: LProgram) : LProgram =
    if not (workerWrapperEnabled ()) || prog.Functions.IsEmpty then
        lastWorkerWrapperStats <- { WorkersCreated = 0L; CallSitesUnboxed = 0L; ParamsUnboxed = 0L }
        prog
    else
        let analysis = Linearity.analyzeProgram prog
        let funsArr = List.toArray prog.Functions
        let funByName = System.Collections.Generic.Dictionary<Ident, int>(funsArr.Length)
        let dupFunNames = System.Collections.Generic.HashSet<Ident>()
        for i = 0 to funsArr.Length - 1 do
            if not (funByName.TryAdd(funsArr.[i].Name, i)) then
                dupFunNames.Add funsArr.[i].Name |> ignore

        let isBatch =
            prog.Functions.Length > 1
            && match prog.Main with LHalt(LConst _) -> true | _ -> false

        // Pre-index fresh constructors per function body and Main.
        let funcCtors = Array.init funsArr.Length (fun i -> collectCallerFreshCtors funsArr.[i].Body |> fst)
        let mainCtors = collectCallerFreshCtors prog.Main |> fst

        // Collect all direct LCall sites targeting each function: (callerIdx (-1=Main), args)
        let callSites = Array.init funsArr.Length (fun _ -> ResizeArray<struct (int * LValue list)>())
        let badArity = Array.create funsArr.Length false
        let scanCalls callerIdx expr =
            iterLExpr (fun node ->
                match node with
                | LCall(_, fn, args, _) ->
                    match funByName.TryGetValue fn with
                    | true, fi ->
                        if args.Length <> funsArr.[fi].Params.Length then badArity.[fi] <- true
                        else callSites.[fi].Add(struct (callerIdx, args))
                    | false, _ -> ()
                | _ -> ()) expr
        scanCalls -1 prog.Main
        for i = 0 to funsArr.Length - 1 do scanCalls i funsArr.[i].Body

        let plans = System.Collections.Generic.Dictionary<Ident, WwFuncPlan>()
        let mutable totalParamsUnboxed = 0L

        for i = 0 to funsArr.Length - 1 do
            let f = funsArr.[i]
            let sites = callSites.[i]
            if sites.Count > 0
               && not badArity.[i]
               && not (dupFunNames.Contains f.Name)
               && not (analysis.FuncEscapes.Contains f.Name)
               && not f.Conv.HasThis && not f.Conv.HasEnv
               && not (Js.IR.CpsOptimize.keepOutOfLine f.Name) then
                match analysis.Functions.TryGetValue f.Name with
                | true, fnAnalysis ->
                    let mutable paramPlans = Map.empty<int, WwParamPlan>
                    let mutable totalNewParams = f.Params.Length
                    f.Params |> List.iteri (fun pIdx p ->
                        match fnAnalysis.Bindings.TryGetValue p with
                        | true, pInfo when pInfo.Escape = EscapeState.LocalNonEscaping && pInfo.IsReadOnly ->
                            match analyzeWorkerWrapperParam p f.Body with
                            | Some slotKinds ->
                                let sortedSlots = slotKinds |> Map.toList |> List.sortBy fst
                                let addedParams = sortedSlots.Length - 1
                                if totalNewParams + addedParams <= 6 then
                                    let specs =
                                        sortedSlots |> List.map (fun (slot, kind) ->
                                            let isRoot = valueKindIsRoot kind
                                            let dummy = if isRoot then LConst Tag.Undefined else LConst 0L
                                            { Slot = slot
                                              Kind = kind
                                              IsRoot = isRoot
                                              ParamIdent = freshWwIdent (sprintf "ww_%s_s%d" (Ident.name p) slot) kind
                                              DummyAtom = dummy })
                                    // Verify EVERY call site passes a compatible fresh ctor (or immediate union tag)
                                    // for this parameter so we can unbox ALL calls cleanly with zero wrapper overhead!
                                    let allSitesUnboxable =
                                        sites |> Seq.forall (fun (struct (callerIdx, args)) ->
                                            let ctorsMap = if callerIdx = -1 then mainCtors else funcCtors.[callerIdx]
                                            match args.[pIdx] with
                                            | LVar v ->
                                                match ctorsMap.TryGetValue v with
                                                | true, ctor ->
                                                    specs |> List.forall (fun sp -> (elemMatchesSlotSpec ctor sp).IsSome)
                                                | false, _ -> false
                                            | LConst c when isNonHeapConst c ->
                                                // Immediate union tag (e.g. None / [])
                                                specs |> List.forall (fun sp ->
                                                    if sp.Slot = 0L then (not sp.IsRoot) || isBoxSafeRootConst c
                                                    else true)
                                            | _ -> false)
                                    if allSitesUnboxable then
                                        let slotMap = specs |> List.map (fun sp -> sp.Slot, sp.ParamIdent) |> Map.ofList
                                        paramPlans <-
                                            Map.add pIdx
                                                { ParamIndex = pIdx
                                                  OrigParam = p
                                                  Slots = specs
                                                  SlotMap = slotMap }
                                                paramPlans
                                        totalNewParams <- totalNewParams + addedParams
                                        totalParamsUnboxed <- totalParamsUnboxed + 1L
                            | None -> ()
                        | _ -> ())
                    if not (Map.isEmpty paramPlans) then
                        let workerParams =
                            f.Params
                            |> List.mapi (fun idx p ->
                                match Map.tryFind idx paramPlans with
                                | Some pp -> pp.Slots |> List.map _.ParamIdent
                                | None -> [ p ])
                            |> List.concat
                        let workerName =
                            Ident.renamed f.Name (sprintf "%s_ww_%d" (Ident.name f.Name) (System.Threading.Interlocked.Increment(&wwCounter))) Ident.Gen
                        let dropOrig = not isBatch && not (Js.IR.CpsOptimize.keepLive f.Name)
                        plans.[f.Name] <-
                            { OrigFunc = f
                              WorkerName = workerName
                              WorkerParams = workerParams
                              ParamPlans = paramPlans
                              DropOriginal = dropOrig }
                | false, _ -> ()

        if plans.Count = 0 then
            lastWorkerWrapperStats <- { WorkersCreated = 0L; CallSitesUnboxed = 0L; ParamsUnboxed = 0L }
            prog
        else
            let mutable callSitesUnboxed = 0L

            let unboxCallArgs (ctorsMap: System.Collections.Generic.Dictionary<Ident, CallerCtorInfo>) (plan: WwFuncPlan) (args: LValue list) : LValue list option =
                let out = ResizeArray<LValue>(plan.WorkerParams.Length)
                let mutable ok = true
                args |> List.iteri (fun idx arg ->
                    if ok then
                        match Map.tryFind idx plan.ParamPlans with
                        | None -> out.Add arg
                        | Some pp ->
                            match arg with
                            | LVar v ->
                                match ctorsMap.TryGetValue v with
                                | true, ctor ->
                                    for sp in pp.Slots do
                                        match elemMatchesSlotSpec ctor sp with
                                        | Some ev -> out.Add ev
                                        | None -> ok <- false
                                | false, _ -> ok <- false
                            | LConst c when isNonHeapConst c ->
                                for sp in pp.Slots do
                                    if sp.Slot = 0L then out.Add (LConst c)
                                    else out.Add sp.DummyAtom
                            | _ -> ok <- false)
                if ok then Some (List.ofSeq out) else None

            // Rewrite calls to planned functions AND rewrite projections inside a worker body (iterative, stack-safe).
            let rewriteExpr (ctorsMap: System.Collections.Generic.Dictionary<Ident, CallerCtorInfo>) (initialParamMap: Map<Ident, WwParamPlan>) (expr: LExpr) : LExpr =
                let work = System.Collections.Generic.Stack<struct (LExpr * Map<Ident, WwParamPlan> * int)>()
                let results = ResizeArray<LExpr>()
                let heads = ResizeArray<LExpr>()
                work.Push(struct (expr, initialParamMap, -1))
                while work.Count > 0 do
                    let struct (node, pMap, first) = work.Pop()
                    if first < 0 then
                        let f0 = results.Count
                        let isAlias id = pMap.ContainsKey id
                        match node with
                        | LLetVal(alias, LVar src, body) when Map.containsKey src pMap ->
                            let pMap' = Map.add alias (Map.find src pMap) pMap
                            work.Push(struct (body, pMap', -1))
                        | LLetPrim(res, prim, args, body) when not (Map.isEmpty pMap) ->
                            match tryFreshAggregateProjectionShapeAndSlot isAlias prim args with
                            | Some(_, agg, slot, None) ->
                                let pp = Map.find agg pMap
                                let slotIdent = Map.find slot pp.SlotMap
                                let head = LLetVal(res, LVar slotIdent, body)
                                heads.Add head
                                work.Push(struct (head, pMap, f0))
                                work.Push(struct (body, Map.remove res pMap, -1))
                            | _ ->
                                heads.Add node
                                work.Push(struct (node, pMap, f0))
                                work.Push(struct (body, Map.remove res pMap, -1))
                        | LCall(res, fn, args, body) ->
                            let head =
                                match plans.TryGetValue fn with
                                | true, plan ->
                                    match unboxCallArgs ctorsMap plan args with
                                    | Some unboxedArgs ->
                                        callSitesUnboxed <- callSitesUnboxed + 1L
                                        LCall(res, plan.WorkerName, unboxedArgs, body)
                                    | None -> node
                                | false, _ -> node
                            heads.Add head
                            work.Push(struct (head, pMap, f0))
                            work.Push(struct (body, Map.remove res pMap, -1))
                        | LLetCont(name, pars, kind, contBody, body) ->
                            let bodyMap = Map.remove name pMap
                            let contMap =
                                match kind with
                                | Escaping _ -> Map.empty
                                | OneShot -> pars |> List.fold (fun m p -> Map.remove p m) bodyMap
                            heads.Add node
                            work.Push(struct (node, pMap, f0))
                            work.Push(struct (body, bodyMap, -1))
                            work.Push(struct (contBody, contMap, -1))
                        | LIfTaggedBool(_, thn, els) | LIfRawBool(_, thn, els) ->
                            heads.Add node
                            work.Push(struct (node, pMap, f0))
                            work.Push(struct (els, pMap, -1))
                            work.Push(struct (thn, pMap, -1))
                        | LTry(tBody, catches, catchAll) ->
                            heads.Add node
                            work.Push(struct (node, pMap, f0))
                            Option.iter (fun h -> work.Push(struct (h, pMap, -1))) catchAll
                            for _, ps, h in List.rev catches do
                                let hMap = ps |> List.fold (fun m p -> Map.remove p m) pMap
                                work.Push(struct (h, hMap, -1))
                            work.Push(struct (tBody, pMap, -1))
                        | LAppCont _ | LThrow _ | LHalt _ ->
                            results.Add node
                        | other ->
                            match tryChainInspect other with
                            | Some(boundOpt, _, body) ->
                                let nextMap = match boundOpt with Some v -> Map.remove v pMap | None -> pMap
                                heads.Add other
                                work.Push(struct (other, pMap, f0))
                                work.Push(struct (body, nextMap, -1))
                            | None -> results.Add other
                    else
                        let headIdx = heads.Count - 1
                        let head = heads.[headIdx]
                        heads.RemoveAt headIdx
                        let mutable i = first
                        let next () = let c = results.[i] in i <- i + 1; c
                        let rebuilt =
                            match head with
                            | LLetCont(name, pars, kind, _, _) -> LLetCont(name, pars, kind, next(), next())
                            | LIfTaggedBool(c, _, _) -> LIfTaggedBool(c, next(), next())
                            | LIfRawBool(c, _, _) -> LIfRawBool(c, next(), next())
                            | LTry(_, cs, ca) ->
                                let b = next()
                                let hs = cs |> List.map (fun (t, ps, _) -> t, ps, next())
                                LTry(b, hs, Option.map (fun _ -> next()) ca)
                            | _ ->
                                let c = next()
                                match tryChainBody head with
                                | Some old when obj.ReferenceEquals(c, old) -> head
                                | _ -> withChainBody head c
                        results.RemoveRange(first, results.Count - first)
                        results.Add rebuilt
                results.[0]

            let outFuns = ResizeArray<LFunDef>(funsArr.Length + plans.Count)
            for i = 0 to funsArr.Length - 1 do
                let f = funsArr.[i]
                match plans.TryGetValue f.Name with
                | true, plan ->
                    let initParamMap =
                        plan.ParamPlans
                        |> Map.toList
                        |> List.map (fun (_, pp) -> pp.OrigParam, pp)
                        |> Map.ofList
                    let workerBody = rewriteExpr funcCtors.[i] initParamMap f.Body
                    outFuns.Add
                        { Name = plan.WorkerName
                          Params = plan.WorkerParams
                          Conv = f.Conv
                          Body = workerBody }
                    if not plan.DropOriginal then
                        outFuns.Add { f with Body = rewriteExpr funcCtors.[i] Map.empty f.Body }
                | false, _ ->
                    outFuns.Add { f with Body = rewriteExpr funcCtors.[i] Map.empty f.Body }
            let newMain = rewriteExpr mainCtors Map.empty prog.Main
            lastWorkerWrapperStats <-
                { WorkersCreated = int64 plans.Count
                  CallSitesUnboxed = callSitesUnboxed
                  ParamsUnboxed = totalParamsUnboxed }
            { Functions = List.ofSeq outFuns; Main = newMain }

let private runFreshAggregateElimination (prog: LProgram) : LProgram =
    let optimized, aggregateStats = optimizeLinearFSharpAggregates prog
    if shouldTraceLinearFSharpAggregateOptimize()
       && (aggregateStats.ConstructorsRemoved <> 0L
           || aggregateStats.ProjectionsForwarded <> 0L
           || aggregateStats.LengthsForwarded <> 0L
           || aggregateStats.JoinContsScalarized <> 0L) then
        eprintfn
            "[linear-fsharp-agg] constructorsRemoved=%d valueOptionCtorsRemoved=%d structTupleCtorsRemoved=%d projectionsForwarded=%d lengthsForwarded=%d joinContsScalarized=%d"
            aggregateStats.ConstructorsRemoved
            aggregateStats.ValueOptionCtorsRemoved
            aggregateStats.StructTupleCtorsRemoved
            aggregateStats.ProjectionsForwarded
            aggregateStats.LengthsForwarded
            aggregateStats.JoinContsScalarized
    optimized

let private fbipInPlaceReuseEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_FBIP") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private fbipTraceEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_FBIP_STATS") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

type private FbipStats = {
    mutable LocalReuses: int64
    mutable ContReuses: int64
    mutable FnReuses: int64
    mutable SetsSkipped: int64
}

let private isFbipCtor (ctor: string) (slotCount: int) : bool =
    slotCount >= 1
    && slotCount <= 8
    && (isRecordOrTupleConstructorName ctor || isUnionConstructorName ctor)
    && Js.IR.LowIR.isHeapRecordConstructorName ctor
    && (let r = Js.IR.LowIR.heapRecord ctor
        r.Kind = Js.IR.BuiltinMetadata.RecordSlots && r.RootMask = Some 0L)

let private tryFbipSlotRead (prim: LPrim) (args: LValue list) : (Ident * int64) option =
    match lprimBuiltinName prim, args with
    | Some name, [LVar agg; LConst slot] when slot >= 0L ->
        match Js.FSharpBackend.BuiltinNames.tryFreshAggregateProjectionShape name with
        | Some Js.FSharpBackend.BuiltinNames.IndexedSlotProjection -> Some(agg, slot)
        | _ ->
            match name with
            | "fsharp_compact_field_get"
            | "fsharp_compact_field_get_smi"
            | "fsharp_private_field_get_smi"
            | "fsharp_private_field_get_smi_unchecked"
            | "fsharp_private_immutable_field_get"
            | "fsharp_private_immutable_field_get_raw"
            | "fsharp_private_immutable_field_get_unchecked"
            | "fsharp_private_immutable_field_get_smi" -> Some(agg, slot)
            | _ -> None
    | Some name, [LVar agg] ->
        match name with
        | "fsharp_union_tag" | "fsharp_private_union_tag" -> Some(agg, 0L)
        | _ -> None
    | _ -> None

let private isFbipReadBuiltin (prim: LPrim) (args: LValue list) : Ident option =
    tryFbipSlotRead prim args |> Option.map fst

let private fbipSetBuiltin : LPrim =
    LSemanticBuiltin { Domain = Js.IR.SemanticDomains.FSharpSemantics; Name = "fsharp_private_field_set_smi_unchecked" }

let private fbipValueMentions (target: Ident) (v: LValue) : bool =
    match v with
    | LVar x -> x = target
    | LConst _ -> false

let private fbipValuesMention (target: Ident) (vs: LValue list) : bool =
    vs |> List.exists (fbipValueMentions target)

/// True iff `target` has any free occurrence in `expr` (respects shadowing).
let private fbipExprMentions (target: Ident) (expr: LExpr) : bool =
    let mutable found = false
    let st = System.Collections.Generic.Stack<LExpr>()
    st.Push expr
    while not found && st.Count > 0 do
        match st.Pop() with
        | LLetVal(v, value, body) ->
            if fbipValueMentions target value then found <- true
            elif v <> target then st.Push body
        | LLetPrim(v, _, args, body) ->
            if fbipValuesMention target args then found <- true
            elif v <> target then st.Push body
        | LLetLoad(v, _, _, ptr, body) ->
            if fbipValueMentions target ptr then found <- true
            elif v <> target then st.Push body
        | LStore(_, ptr, value, body) ->
            if fbipValueMentions target ptr || fbipValueMentions target value then found <- true
            else st.Push body
        | LLetAllocBox(v, init, body) ->
            if fbipValueMentions target init then found <- true
            elif v <> target then st.Push body
        | LLetLoadBox(v, bx, body) ->
            if fbipValueMentions target bx then found <- true
            elif v <> target then st.Push body
        | LStoreBox(bx, value, body) ->
            if fbipValueMentions target bx || fbipValueMentions target value then found <- true
            else st.Push body
        | LLetMakeClosure(v, _, caps, body) ->
            if fbipValuesMention target caps then found <- true
            elif v <> target then st.Push body
        | LLetEnvGet(v, env, _, body) ->
            if env = target then found <- true
            elif v <> target then st.Push body
        | LLetJsPropGet(v, obj, _, body) ->
            if fbipValueMentions target obj then found <- true
            elif v <> target then st.Push body
        | LJsPropSet(obj, _, value, body) ->
            if fbipValueMentions target obj || fbipValueMentions target value then found <- true
            else st.Push body
        | LLetJsPropGetDyn(v, obj, key, body) ->
            if fbipValueMentions target obj || fbipValueMentions target key then found <- true
            elif v <> target then st.Push body
        | LJsPropSetDyn(obj, key, value, body) ->
            if fbipValueMentions target obj || fbipValueMentions target key || fbipValueMentions target value then found <- true
            else st.Push body
        | LLetJsNewArray(v, elems, body) ->
            if fbipValuesMention target elems then found <- true
            elif v <> target then st.Push body
        | LLetFuncAddr(v, _, body) ->
            if v <> target then st.Push body
        | LLetICGet(v, obj, _, _, body) ->
            if fbipValueMentions target obj then found <- true
            elif v <> target then st.Push body
        | LLetCont(_, pars, _, cb, b) ->
            if not (List.contains target pars) then st.Push cb
            st.Push b
        | LAppCont(_, args) ->
            if fbipValuesMention target args then found <- true
        | LIfTaggedBool(c, t, f) | LIfRawBool(c, t, f) ->
            if fbipValueMentions target c then found <- true
            else st.Push f; st.Push t
        | LCall(v, _, args, body) | LJsCall(v, _, args, body) ->
            if fbipValuesMention target args then found <- true
            elif v <> target then st.Push body
        | LCallIndirect(v, addr, args, body) | LJsCallIndirect(v, addr, args, body) ->
            if fbipValueMentions target addr || fbipValuesMention target args then found <- true
            elif v <> target then st.Push body
        | LJsClosureCall(v, cl, args, body) | LInternalClosureCall(v, cl, args, body) ->
            if fbipValueMentions target cl || fbipValuesMention target args then found <- true
            elif v <> target then st.Push body
        | LPushCatch(_, body) | LPopCatch body -> st.Push body
        | LTry(b, catches, catchAll) ->
            st.Push b
            for _, pars, h in catches do
                if not (List.contains target pars) then st.Push h
            catchAll |> Option.iter st.Push
        | LThrow(_, payload) ->
            if fbipValuesMention target payload then found <- true
        | LGuard(c, _, liveArgs, body) ->
            if fbipValueMentions target c || fbipValuesMention target liveArgs then found <- true
            else st.Push body
        | LTransfer(_, liveArgs) ->
            if fbipValuesMention target liveArgs then found <- true
        | LHalt v ->
            if fbipValueMentions target v then found <- true
    found

type private FbipCtorDef = {
    CtorName: string
    SlotCount: int
    ScopeId: int
}

/// Collect non-duplicated fresh `gc=0` RecordSlots constructors, their defining scope ID,
/// and total variable use counts across an expression.
let private analyzeFbipExpr (expr: LExpr) =
    let seenBinders = System.Collections.Generic.HashSet<Ident>()
    let dupBinders = System.Collections.Generic.HashSet<Ident>()
    let useCounts = System.Collections.Generic.Dictionary<Ident, int>()
    let ctorDefs = System.Collections.Generic.Dictionary<Ident, FbipCtorDef>()
    let noteBinder v =
        if not (seenBinders.Add v) then dupBinders.Add v |> ignore
    let noteVal = function
        | LVar v ->
            let cur = match useCounts.TryGetValue v with true, c -> c | false, _ -> 0
            useCounts.[v] <- cur + 1
        | LConst _ -> ()
    let noteVals vs = for a in vs do noteVal a
    let mutable nextScope = 1
    let st = System.Collections.Generic.Stack<struct (LExpr * int)>()
    st.Push(struct (expr, 0))
    while st.Count > 0 do
        let struct (node, scopeId) = st.Pop()
        match node with
        | LLetVal(v, value, body) -> noteBinder v; noteVal value; st.Push(struct (body, scopeId))
        | LLetPrim(v, prim, args, body) ->
            noteBinder v
            noteVals args
            match lprimBuiltinName prim with
            | Some name when isFbipCtor name args.Length ->
                ctorDefs.[v] <- { CtorName = name; SlotCount = args.Length; ScopeId = scopeId }
            | _ -> ()
            st.Push(struct (body, scopeId))
        | LLetLoad(v, _, _, ptr, body) -> noteBinder v; noteVal ptr; st.Push(struct (body, scopeId))
        | LStore(_, ptr, value, body) -> noteVal ptr; noteVal value; st.Push(struct (body, scopeId))
        | LLetAllocBox(v, init, body) -> noteBinder v; noteVal init; st.Push(struct (body, scopeId))
        | LLetLoadBox(v, bx, body) -> noteBinder v; noteVal bx; st.Push(struct (body, scopeId))
        | LStoreBox(bx, value, body) -> noteVal bx; noteVal value; st.Push(struct (body, scopeId))
        | LLetMakeClosure(v, _, caps, body) -> noteBinder v; noteVals caps; st.Push(struct (body, scopeId))
        | LLetEnvGet(v, env, _, body) -> noteBinder v; noteVal (LVar env); st.Push(struct (body, scopeId))
        | LLetJsPropGet(v, obj, _, body) -> noteBinder v; noteVal obj; st.Push(struct (body, scopeId))
        | LJsPropSet(obj, _, value, body) -> noteVal obj; noteVal value; st.Push(struct (body, scopeId))
        | LLetJsPropGetDyn(v, obj, key, body) -> noteBinder v; noteVal obj; noteVal key; st.Push(struct (body, scopeId))
        | LJsPropSetDyn(obj, key, value, body) -> noteVal obj; noteVal key; noteVal value; st.Push(struct (body, scopeId))
        | LLetJsNewArray(v, elems, body) -> noteBinder v; noteVals elems; st.Push(struct (body, scopeId))
        | LLetFuncAddr(v, _, body) -> noteBinder v; st.Push(struct (body, scopeId))
        | LLetICGet(v, obj, _, _, body) -> noteBinder v; noteVal obj; st.Push(struct (body, scopeId))
        | LLetCont(_, pars, _, cb, b) ->
            for p in pars do noteBinder p
            let contScope = nextScope
            nextScope <- nextScope + 1
            st.Push(struct (b, scopeId))
            st.Push(struct (cb, contScope))
        | LAppCont(_, args) -> noteVals args
        | LIfTaggedBool(c, t, f) | LIfRawBool(c, t, f) ->
            noteVal c; st.Push(struct (f, scopeId)); st.Push(struct (t, scopeId))
        | LCall(v, _, args, body) | LJsCall(v, _, args, body) ->
            noteBinder v; noteVals args; st.Push(struct (body, scopeId))
        | LCallIndirect(v, addr, args, body) | LJsCallIndirect(v, addr, args, body) ->
            noteBinder v; noteVal addr; noteVals args; st.Push(struct (body, scopeId))
        | LJsClosureCall(v, cl, args, body) | LInternalClosureCall(v, cl, args, body) ->
            noteBinder v; noteVal cl; noteVals args; st.Push(struct (body, scopeId))
        | LPushCatch(_, body) | LPopCatch body -> st.Push(struct (body, scopeId))
        | LTry(b, catches, catchAll) ->
            catchAll |> Option.iter (fun ca -> st.Push(struct (ca, scopeId)))
            for _, pars, h in catches do
                for p in pars do noteBinder p
                st.Push(struct (h, scopeId))
            st.Push(struct (b, scopeId))
        | LThrow(_, payload) -> noteVals payload
        | LGuard(c, _, liveArgs, body) -> noteVal c; noteVals liveArgs; st.Push(struct (body, scopeId))
        | LTransfer(_, liveArgs) -> noteVals liveArgs
        | LHalt v -> noteVal v
    dupBinders, useCounts, ctorDefs

/// Check whether `expr` uses `param` only in non-escaping slot reads, or passes it unchanged
/// to a non-escaping reuse point (never aliasing it to another binding or escaping on a step).
/// Note: used conservatively for validating loop/function params before rewriting.
let private isFreshUniqueCtorArg (dupBinders: System.Collections.Generic.HashSet<Ident>) (useCounts: System.Collections.Generic.Dictionary<Ident, int>) (ctorDefs: System.Collections.Generic.Dictionary<Ident, FbipCtorDef>) (callScopeId: int) (arg: LValue) : FbipCtorDef option =
    match arg with
    | LVar v when not (dupBinders.Contains v) ->
        match ctorDefs.TryGetValue v, useCounts.TryGetValue v with
        | (true, def), (true, 1) when def.ScopeId = callScopeId -> Some def
        | _ -> None
    | _ -> None

let private rewriteFbipBody
    (stats: FbipStats)
    (dupBinders: System.Collections.Generic.HashSet<Ident>)
    (initialAvail: Map<Ident, string * int * bool>) // var -> (ctor, nSlots, isParam)
    (expr: LExpr)
    : LExpr * Set<Ident> = // rewritten expr, set of newAgg vars that reused a cell
    let reusedVars = System.Collections.Generic.HashSet<Ident>()
    let emitReuseWrites (oldAgg: Ident) (newArgs: LValue list) (reads: Map<Ident * int64, Ident>) (rest: LExpr) (newAgg: Ident) =
        let revReads =
            reads
            |> Map.toSeq
            |> Seq.choose (fun ((a, s), v) -> if a = oldAgg then Some(v, s) else None)
            |> Map.ofSeq
        let mutable body = LLetVal(newAgg, LVar oldAgg, rest)
        let argsArr = List.toArray newArgs
        for slot = argsArr.Length - 1 downto 0 do
            let arg = argsArr.[slot]
            let unchanged =
                match arg with
                | LVar v ->
                    match Map.tryFind v revReads with
                    | Some readSlot -> readSlot = int64 slot && not (dupBinders.Contains v)
                    | None -> false
                | LConst _ -> false
            if unchanged then
                stats.SetsSkipped <- stats.SetsSkipped + 1L
            else
                let ign = Ident.genStated "fbip_set" ValueKind.Value
                body <- LLetPrim(ign, fbipSetBuiltin, [LVar oldAgg; LConst (int64 slot); arg], body)
        body

    let killVars (vs: LValue list) (avail: Map<Ident, string * int * bool>) =
        vs |> List.fold (fun m a -> match a with LVar v -> Map.remove v m | LConst _ -> m) avail

    let rebuildFrames (frames: ResizeArray<LExpr -> LExpr>) (terminal: LExpr) : LExpr =
        let mutable acc = terminal
        for i = frames.Count - 1 downto 0 do
            acc <- frames.[i] acc
        acc

    // Iterative postorder walker: handles arbitrarily deep linear LExpr chains without overflowing.
    let work = System.Collections.Generic.Stack<unit -> unit>()
    let results = System.Collections.Generic.Stack<LExpr>()
    let rec enqueue (avail0: Map<Ident, string * int * bool>) (reads0: Map<Ident * int64, Ident>) (node0: LExpr) =
        work.Push(fun () ->
            let frames = ResizeArray<LExpr -> LExpr>()
            let mutable avail = avail0
            let mutable reads = reads0
            let mutable cur = node0
            let mutable scanning = true
            while scanning do
                match cur with
                | LLetVal(v, value, body) ->
                    avail <-
                        match value with
                        | LVar s -> Map.remove s avail |> Map.remove v
                        | LConst _ -> Map.remove v avail
                    let v, value = v, value
                    frames.Add(fun b -> LLetVal(v, value, b))
                    cur <- body
                | LLetPrim(v, prim, args, body) ->
                    match lprimBuiltinName prim with
                    | Some name when isFbipCtor name args.Length ->
                        let availAfterArgs = killVars args avail
                        let candidate =
                            availAfterArgs
                            |> Map.toSeq
                            |> Seq.tryFind (fun (oldAgg, (oldCtor, oldN, _)) ->
                                oldCtor = name
                                && oldN = args.Length
                                && oldAgg <> v
                                && not (fbipExprMentions oldAgg body))
                        match candidate with
                        | Some(oldAgg, (_, _, isParam)) ->
                            if isParam then stats.ContReuses <- stats.ContReuses + 1L
                            else stats.LocalReuses <- stats.LocalReuses + 1L
                            reusedVars.Add v |> ignore
                            avail <- Map.remove oldAgg availAfterArgs |> Map.remove v
                            let readsSnap = reads
                            let argsSnap = args
                            frames.Add(fun b -> emitReuseWrites oldAgg argsSnap readsSnap b v)
                            cur <- body
                        | None ->
                            avail <-
                                if not (dupBinders.Contains v) then Map.add v (name, args.Length, false) availAfterArgs
                                else Map.remove v availAfterArgs
                            frames.Add(fun b -> LLetPrim(v, prim, args, b))
                            cur <- body
                    | _ ->
                        match tryFbipSlotRead prim args with
                        | Some(agg, slot) when Map.containsKey agg avail ->
                            if not (dupBinders.Contains v) then
                                reads <- Map.add (agg, slot) v reads
                            avail <- Map.remove v avail
                            frames.Add(fun b -> LLetPrim(v, prim, args, b))
                            cur <- body
                        | _ ->
                            avail <- killVars args avail |> Map.remove v
                            frames.Add(fun b -> LLetPrim(v, prim, args, b))
                            cur <- body
                | LLetLoad(v, w, k, ptr, body) ->
                    avail <- killVars [ptr] avail |> Map.remove v
                    frames.Add(fun b -> LLetLoad(v, w, k, ptr, b))
                    cur <- body
                | LStore(w, ptr, value, body) ->
                    avail <- killVars [ptr; value] avail
                    frames.Add(fun b -> LStore(w, ptr, value, b))
                    cur <- body
                | LLetAllocBox(v, init, body) ->
                    avail <- killVars [init] avail |> Map.remove v
                    frames.Add(fun b -> LLetAllocBox(v, init, b))
                    cur <- body
                | LLetLoadBox(v, bx, body) ->
                    avail <- killVars [bx] avail |> Map.remove v
                    frames.Add(fun b -> LLetLoadBox(v, bx, b))
                    cur <- body
                | LStoreBox(bx, value, body) ->
                    avail <- killVars [bx; value] avail
                    frames.Add(fun b -> LStoreBox(bx, value, b))
                    cur <- body
                | LLetMakeClosure(v, fn, caps, body) ->
                    avail <- killVars caps avail |> Map.remove v
                    frames.Add(fun b -> LLetMakeClosure(v, fn, caps, b))
                    cur <- body
                | LLetEnvGet(v, env, slot, body) ->
                    avail <- Map.remove env avail |> Map.remove v
                    frames.Add(fun b -> LLetEnvGet(v, env, slot, b))
                    cur <- body
                | LLetJsPropGet(v, obj, prop, body) ->
                    avail <- killVars [obj] avail |> Map.remove v
                    frames.Add(fun b -> LLetJsPropGet(v, obj, prop, b))
                    cur <- body
                | LJsPropSet(obj, prop, value, body) ->
                    avail <- killVars [obj; value] avail
                    frames.Add(fun b -> LJsPropSet(obj, prop, value, b))
                    cur <- body
                | LLetJsPropGetDyn(v, obj, key, body) ->
                    avail <- killVars [obj; key] avail |> Map.remove v
                    frames.Add(fun b -> LLetJsPropGetDyn(v, obj, key, b))
                    cur <- body
                | LJsPropSetDyn(obj, key, value, body) ->
                    avail <- killVars [obj; key; value] avail
                    frames.Add(fun b -> LJsPropSetDyn(obj, key, value, b))
                    cur <- body
                | LLetJsNewArray(v, elems, body) ->
                    avail <- killVars elems avail |> Map.remove v
                    frames.Add(fun b -> LLetJsNewArray(v, elems, b))
                    cur <- body
                | LLetFuncAddr(v, fn, body) ->
                    avail <- Map.remove v avail
                    frames.Add(fun b -> LLetFuncAddr(v, fn, b))
                    cur <- body
                | LLetICGet(v, obj, h, a, body) ->
                    avail <- killVars [obj] avail |> Map.remove v
                    frames.Add(fun b -> LLetICGet(v, obj, h, a, b))
                    cur <- body
                | LCall(v, fn, args, body) ->
                    avail <- killVars args avail |> Map.remove v
                    frames.Add(fun b -> LCall(v, fn, args, b))
                    cur <- body
                | LCallIndirect(v, addr, args, body) ->
                    avail <- killVars (addr :: args) avail |> Map.remove v
                    frames.Add(fun b -> LCallIndirect(v, addr, args, b))
                    cur <- body
                | LJsCall(v, fn, args, body) ->
                    avail <- killVars args avail |> Map.remove v
                    frames.Add(fun b -> LJsCall(v, fn, args, b))
                    cur <- body
                | LJsCallIndirect(v, addr, args, body) ->
                    avail <- killVars (addr :: args) avail |> Map.remove v
                    frames.Add(fun b -> LJsCallIndirect(v, addr, args, b))
                    cur <- body
                | LJsClosureCall(v, cl, args, body) ->
                    avail <- killVars (cl :: args) avail |> Map.remove v
                    frames.Add(fun b -> LJsClosureCall(v, cl, args, b))
                    cur <- body
                | LInternalClosureCall(v, cl, args, body) ->
                    avail <- killVars (cl :: args) avail |> Map.remove v
                    frames.Add(fun b -> LInternalClosureCall(v, cl, args, b))
                    cur <- body
                | LPushCatch(h, body) ->
                    frames.Add(fun b -> LPushCatch(h, b))
                    cur <- body
                | LPopCatch body ->
                    frames.Add(fun b -> LPopCatch b)
                    cur <- body
                | LGuard(c, site, liveArgs, body) ->
                    avail <- killVars (c :: liveArgs) avail
                    frames.Add(fun b -> LGuard(c, site, liveArgs, b))
                    cur <- body
                | _ ->
                    scanning <- false

            match cur with
            | LLetCont(k, pars, kind, cb, b) ->
                let availForBody =
                    avail |> Map.filter (fun agg _ -> not (fbipExprMentions agg cb))
                work.Push(fun () ->
                    let b' = results.Pop()
                    let cb' = results.Pop()
                    results.Push(rebuildFrames frames (LLetCont(k, pars, kind, cb', b'))))
                enqueue availForBody reads b
                enqueue Map.empty Map.empty cb
            | LIfTaggedBool(c, t, f) ->
                let avail' = killVars [c] avail
                work.Push(fun () ->
                    let f' = results.Pop()
                    let t' = results.Pop()
                    results.Push(rebuildFrames frames (LIfTaggedBool(c, t', f'))))
                enqueue avail' reads f
                enqueue avail' reads t
            | LIfRawBool(c, t, f) ->
                let avail' = killVars [c] avail
                work.Push(fun () ->
                    let f' = results.Pop()
                    let t' = results.Pop()
                    results.Push(rebuildFrames frames (LIfRawBool(c, t', f'))))
                enqueue avail' reads f
                enqueue avail' reads t
            | LTry(b, catches, catchAll) ->
                let hasCa = catchAll.IsSome
                let nCatches = catches.Length
                work.Push(fun () ->
                    let ca' = if hasCa then Some(results.Pop()) else None
                    let mutable cs' = []
                    for i = nCatches - 1 downto 0 do
                        let t, ps, _ = catches.[i]
                        cs' <- (t, ps, results.Pop()) :: cs'
                    let b' = results.Pop()
                    results.Push(rebuildFrames frames (LTry(b', cs', ca'))))
                match catchAll with
                | Some ca -> enqueue Map.empty Map.empty ca
                | None -> ()
                for i = nCatches - 1 downto 0 do
                    let _, _, h = catches.[i]
                    enqueue Map.empty Map.empty h
                enqueue Map.empty Map.empty b
            | terminal ->
                results.Push(rebuildFrames frames terminal))

    enqueue initialAvail Map.empty expr
    while work.Count > 0 do (work.Pop())()
    let rewritten = results.Pop()
    rewritten, (Set.ofSeq reusedVars)

/// Rewrite unique loop-carried `LLetCont` parameters where every non-self incoming edge
/// passes a fresh dead `gc=0` `RecordSlots(N)` of identical ctor & scope, and every self
/// backedge passes either `p` or a rewritten cell that reused `p`.
let private rewriteFbipContParams (stats: FbipStats) (rootExpr: LExpr) : LExpr =
    let hasCont =
        let mutable found = false
        let st = System.Collections.Generic.Stack<LExpr>()
        st.Push rootExpr
        while not found && st.Count > 0 do
            match st.Pop() with
            | LLetCont _ -> found <- true
            | LIfTaggedBool(_, t, f) | LIfRawBool(_, t, f) -> st.Push f; st.Push t
            | LTry(tb, cs, ca) ->
                ca |> Option.iter st.Push
                for _, _, h in cs do st.Push h
                st.Push tb
            | LLetVal(_, _, bb) | LLetPrim(_, _, _, bb) | LLetLoad(_, _, _, _, bb)
            | LStore(_, _, _, bb) | LLetAllocBox(_, _, bb) | LLetLoadBox(_, _, bb)
            | LStoreBox(_, _, bb) | LLetMakeClosure(_, _, _, bb) | LLetEnvGet(_, _, _, bb)
            | LLetJsPropGet(_, _, _, bb) | LJsPropSet(_, _, _, bb)
            | LLetJsPropGetDyn(_, _, _, bb) | LJsPropSetDyn(_, _, _, bb)
            | LLetJsNewArray(_, _, bb) | LLetFuncAddr(_, _, bb) | LLetICGet(_, _, _, _, bb)
            | LCall(_, _, _, bb) | LCallIndirect(_, _, _, bb) | LJsCall(_, _, _, bb)
            | LJsCallIndirect(_, _, _, bb) | LJsClosureCall(_, _, _, bb)
            | LInternalClosureCall(_, _, _, bb) | LPushCatch(_, bb) | LPopCatch bb
            | LGuard(_, _, _, bb) -> st.Push bb
            | LAppCont _ | LThrow _ | LTransfer _ | LHalt _ -> ()
        found
    if not hasCont then rootExpr
    else
    let dupBinders, useCounts, ctorDefs = analyzeFbipExpr rootExpr
    let nextScopeRef = ref 1
    let rebuildFrames (frames: ResizeArray<LExpr -> LExpr>) (terminal: LExpr) : LExpr =
        let mutable acc = terminal
        for i = frames.Count - 1 downto 0 do
            acc <- frames.[i] acc
        acc
    let finalizeLetCont (scopeId: int) (k: Ident) (pars: Ident list) (kind: LambdaKind) (cb1: LExpr) (body1: LExpr) =
        let mutable chosenAvail = Map.empty<Ident, string * int * bool>
        let entryCalls = ResizeArray<LValue list>()
        let backCalls = ResizeArray<LValue list>()
        let mutable badArity = false
        let scanApps (target: ResizeArray<LValue list>) (e: LExpr) =
            let st = System.Collections.Generic.Stack<LExpr>()
            st.Push e
            while st.Count > 0 do
                match st.Pop() with
                | LAppCont(c, args) when c = k ->
                    if args.Length <> pars.Length then badArity <- true
                    else target.Add args
                | LLetCont(_, _, _, ccb, bb) -> st.Push bb; st.Push ccb
                | LIfTaggedBool(_, t, f) | LIfRawBool(_, t, f) -> st.Push f; st.Push t
                | LTry(tb, cs, ca) ->
                    ca |> Option.iter st.Push
                    for _, _, h in cs do st.Push h
                    st.Push tb
                | LLetVal(_, _, bb) | LLetPrim(_, _, _, bb) | LLetLoad(_, _, _, _, bb)
                | LStore(_, _, _, bb) | LLetAllocBox(_, _, bb) | LLetLoadBox(_, _, bb)
                | LStoreBox(_, _, bb) | LLetMakeClosure(_, _, _, bb) | LLetEnvGet(_, _, _, bb)
                | LLetJsPropGet(_, _, _, bb) | LJsPropSet(_, _, _, bb)
                | LLetJsPropGetDyn(_, _, _, bb) | LJsPropSetDyn(_, _, _, bb)
                | LLetJsNewArray(_, _, bb) | LLetFuncAddr(_, _, bb) | LLetICGet(_, _, _, _, bb)
                | LCall(_, _, _, bb) | LCallIndirect(_, _, _, bb) | LJsCall(_, _, _, bb)
                | LJsCallIndirect(_, _, _, bb) | LJsClosureCall(_, _, _, bb)
                | LInternalClosureCall(_, _, _, bb) | LPushCatch(_, bb) | LPopCatch bb
                | LGuard(_, _, _, bb) -> st.Push bb
                | LAppCont _ | LThrow _ | LTransfer _ | LHalt _ -> ()
        scanApps entryCalls body1
        scanApps backCalls cb1
        let mutable kIsCatchHandler = false
        let checkCatch (e: LExpr) =
            let st = System.Collections.Generic.Stack<LExpr>()
            st.Push e
            while not kIsCatchHandler && st.Count > 0 do
                match st.Pop() with
                | LPushCatch(h, bb) ->
                    if h = k then kIsCatchHandler <- true
                    else st.Push bb
                | LLetCont(_, _, _, ccb, bb) -> st.Push bb; st.Push ccb
                | LIfTaggedBool(_, t, f) | LIfRawBool(_, t, f) -> st.Push f; st.Push t
                | LTry(tb, cs, ca) ->
                    ca |> Option.iter st.Push
                    for _, _, h in cs do st.Push h
                    st.Push tb
                | LLetVal(_, _, bb) | LLetPrim(_, _, _, bb) | LLetLoad(_, _, _, _, bb)
                | LStore(_, _, _, bb) | LLetAllocBox(_, _, bb) | LLetLoadBox(_, _, bb)
                | LStoreBox(_, _, bb) | LLetMakeClosure(_, _, _, bb) | LLetEnvGet(_, _, _, bb)
                | LLetJsPropGet(_, _, _, bb) | LJsPropSet(_, _, _, bb)
                | LLetJsPropGetDyn(_, _, _, bb) | LJsPropSetDyn(_, _, _, bb)
                | LLetJsNewArray(_, _, bb) | LLetFuncAddr(_, _, bb) | LLetICGet(_, _, _, _, bb)
                | LCall(_, _, _, bb) | LCallIndirect(_, _, _, bb) | LJsCall(_, _, _, bb)
                | LJsCallIndirect(_, _, _, bb) | LJsClosureCall(_, _, _, bb)
                | LInternalClosureCall(_, _, _, bb) | LPopCatch bb
                | LGuard(_, _, _, bb) -> st.Push bb
                | LAppCont _ | LThrow _ | LTransfer _ | LHalt _ -> ()
        checkCatch body1
        checkCatch cb1
        if not badArity && not kIsCatchHandler && entryCalls.Count > 0 then
            let entryArgsWithScope = ResizeArray<int * LValue list>()
            let scanEntryScopes curScope e =
                let st = System.Collections.Generic.Stack<struct (LExpr * int)>()
                st.Push(struct (e, curScope))
                while st.Count > 0 do
                    let struct (node, sc) = st.Pop()
                    match node with
                    | LAppCont(c, args) when c = k -> entryArgsWithScope.Add(sc, args)
                    | LLetCont(_, _, _, ccb, bb) ->
                        st.Push(struct (bb, sc))
                        st.Push(struct (ccb, -1))
                    | LIfTaggedBool(_, t, f) | LIfRawBool(_, t, f) ->
                        st.Push(struct (f, sc)); st.Push(struct (t, sc))
                    | LTry(tb, cs, ca) ->
                        ca |> Option.iter (fun c -> st.Push(struct (c, sc)))
                        for _, _, h in cs do st.Push(struct (h, sc))
                        st.Push(struct (tb, sc))
                    | LLetVal(_, _, bb) | LLetPrim(_, _, _, bb) | LLetLoad(_, _, _, _, bb)
                    | LStore(_, _, _, bb) | LLetAllocBox(_, _, bb) | LLetLoadBox(_, _, bb)
                    | LStoreBox(_, _, bb) | LLetMakeClosure(_, _, _, bb) | LLetEnvGet(_, _, _, bb)
                    | LLetJsPropGet(_, _, _, bb) | LJsPropSet(_, _, _, bb)
                    | LLetJsPropGetDyn(_, _, _, bb) | LJsPropSetDyn(_, _, _, bb)
                    | LLetJsNewArray(_, _, bb) | LLetFuncAddr(_, _, bb) | LLetICGet(_, _, _, _, bb)
                    | LCall(_, _, _, bb) | LCallIndirect(_, _, _, bb) | LJsCall(_, _, _, bb)
                    | LJsCallIndirect(_, _, _, bb) | LJsClosureCall(_, _, _, bb)
                    | LInternalClosureCall(_, _, _, bb) | LPushCatch(_, bb) | LPopCatch bb
                    | LGuard(_, _, _, bb) -> st.Push(struct (bb, sc))
                    | LAppCont _ | LThrow _ | LTransfer _ | LHalt _ -> ()
            scanEntryScopes scopeId body1
            pars |> List.iteri (fun pIdx p ->
                if not (dupBinders.Contains p) then
                    let mutable commonCtor : (string * int) option = Some("", -1)
                    let mutable ok = true
                    for sc, args in entryArgsWithScope do
                        if sc < 0 then ok <- false
                        else
                            match isFreshUniqueCtorArg dupBinders useCounts ctorDefs sc args.[pIdx] with
                            | Some def ->
                                match commonCtor with
                                | Some("", -1) -> commonCtor <- Some(def.CtorName, def.SlotCount)
                                | Some(c, n) when c = def.CtorName && n = def.SlotCount -> ()
                                | _ -> ok <- false
                            | None -> ok <- false
                    if ok then
                        match commonCtor with
                        | Some(ctor, nSlots) when nSlots >= 1 ->
                            let _, reusedSet = rewriteFbipBody { LocalReuses = 0L; ContReuses = 0L; FnReuses = 0L; SetsSkipped = 0L } dupBinders (Map.ofList [p, (ctor, nSlots, true)]) cb1
                            let backOk =
                                backCalls |> Seq.forall (fun args ->
                                    let selfArgOk =
                                        match args.[pIdx] with
                                        | LVar v -> v = p || reusedSet.Contains v
                                        | LConst _ -> false
                                    let noOtherAlias =
                                        args |> List.mapi (fun j a ->
                                            j = pIdx || match a with LVar v -> v <> p && not (reusedSet.Contains v) | LConst _ -> true)
                                             |> List.forall id
                                    selfArgOk && noOtherAlias)
                            if backOk && not reusedSet.IsEmpty then
                                chosenAvail <- Map.add p (ctor, nSlots, true) chosenAvail
                        | _ -> ())
        let cbFinal =
            if Map.isEmpty chosenAvail then cb1
            else
                let rewritten, _ = rewriteFbipBody stats dupBinders chosenAvail cb1
                rewritten
        LLetCont(k, pars, kind, cbFinal, body1)

    let work = System.Collections.Generic.Stack<unit -> unit>()
    let results = System.Collections.Generic.Stack<LExpr>()
    let rec enqueue (scopeId: int) (node0: LExpr) =
        work.Push(fun () ->
            let frames = ResizeArray<LExpr -> LExpr>()
            let mutable cur = node0
            let mutable scanning = true
            while scanning do
                match cur with
                | LLetVal(v, value, b) -> frames.Add(fun x -> LLetVal(v, value, x)); cur <- b
                | LLetPrim(v, p, args, b) -> frames.Add(fun x -> LLetPrim(v, p, args, x)); cur <- b
                | LLetLoad(v, w, k, ptr, b) -> frames.Add(fun x -> LLetLoad(v, w, k, ptr, x)); cur <- b
                | LStore(w, ptr, v, b) -> frames.Add(fun x -> LStore(w, ptr, v, x)); cur <- b
                | LLetAllocBox(v, init, b) -> frames.Add(fun x -> LLetAllocBox(v, init, x)); cur <- b
                | LLetLoadBox(v, bx, b) -> frames.Add(fun x -> LLetLoadBox(v, bx, x)); cur <- b
                | LStoreBox(bx, v, b) -> frames.Add(fun x -> LStoreBox(bx, v, x)); cur <- b
                | LLetMakeClosure(v, fn, caps, b) -> frames.Add(fun x -> LLetMakeClosure(v, fn, caps, x)); cur <- b
                | LLetEnvGet(v, env, slot, b) -> frames.Add(fun x -> LLetEnvGet(v, env, slot, x)); cur <- b
                | LLetJsPropGet(v, obj, prop, b) -> frames.Add(fun x -> LLetJsPropGet(v, obj, prop, x)); cur <- b
                | LJsPropSet(obj, prop, v, b) -> frames.Add(fun x -> LJsPropSet(obj, prop, v, x)); cur <- b
                | LLetJsPropGetDyn(v, obj, key, b) -> frames.Add(fun x -> LLetJsPropGetDyn(v, obj, key, x)); cur <- b
                | LJsPropSetDyn(obj, key, v, b) -> frames.Add(fun x -> LJsPropSetDyn(obj, key, v, x)); cur <- b
                | LLetJsNewArray(v, elems, b) -> frames.Add(fun x -> LLetJsNewArray(v, elems, x)); cur <- b
                | LLetFuncAddr(v, fn, b) -> frames.Add(fun x -> LLetFuncAddr(v, fn, x)); cur <- b
                | LLetICGet(v, obj, h, a, b) -> frames.Add(fun x -> LLetICGet(v, obj, h, a, x)); cur <- b
                | LCall(v, fn, args, b) -> frames.Add(fun x -> LCall(v, fn, args, x)); cur <- b
                | LCallIndirect(v, addr, args, b) -> frames.Add(fun x -> LCallIndirect(v, addr, args, x)); cur <- b
                | LJsCall(v, fn, args, b) -> frames.Add(fun x -> LJsCall(v, fn, args, x)); cur <- b
                | LJsCallIndirect(v, addr, args, b) -> frames.Add(fun x -> LJsCallIndirect(v, addr, args, x)); cur <- b
                | LJsClosureCall(v, cl, args, b) -> frames.Add(fun x -> LJsClosureCall(v, cl, args, x)); cur <- b
                | LInternalClosureCall(v, cl, args, b) -> frames.Add(fun x -> LInternalClosureCall(v, cl, args, x)); cur <- b
                | LPushCatch(h, b) -> frames.Add(fun x -> LPushCatch(h, x)); cur <- b
                | LPopCatch b -> frames.Add(fun x -> LPopCatch x); cur <- b
                | LGuard(c, site, liveArgs, b) -> frames.Add(fun x -> LGuard(c, site, liveArgs, x)); cur <- b
                | _ -> scanning <- false

            match cur with
            | LLetCont(k, pars, kind, cb, body) ->
                let contScope = nextScopeRef.Value
                nextScopeRef.Value <- contScope + 1
                work.Push(fun () ->
                    let body1 = results.Pop()
                    let cb1 = results.Pop()
                    results.Push(rebuildFrames frames (finalizeLetCont scopeId k pars kind cb1 body1)))
                enqueue scopeId body
                enqueue contScope cb
            | LIfTaggedBool(c, t, f) ->
                work.Push(fun () ->
                    let f' = results.Pop()
                    let t' = results.Pop()
                    results.Push(rebuildFrames frames (LIfTaggedBool(c, t', f'))))
                enqueue scopeId f
                enqueue scopeId t
            | LIfRawBool(c, t, f) ->
                work.Push(fun () ->
                    let f' = results.Pop()
                    let t' = results.Pop()
                    results.Push(rebuildFrames frames (LIfRawBool(c, t', f'))))
                enqueue scopeId f
                enqueue scopeId t
            | LTry(b, catches, catchAll) ->
                let hasCa = catchAll.IsSome
                let nCatches = catches.Length
                work.Push(fun () ->
                    let ca' = if hasCa then Some(results.Pop()) else None
                    let mutable cs' = []
                    for i = nCatches - 1 downto 0 do
                        let t, ps, _ = catches.[i]
                        cs' <- (t, ps, results.Pop()) :: cs'
                    let b' = results.Pop()
                    results.Push(rebuildFrames frames (LTry(b', cs', ca'))))
                match catchAll with
                | Some ca -> enqueue scopeId ca
                | None -> ()
                for i = nCatches - 1 downto 0 do
                    let _, _, h = catches.[i]
                    enqueue scopeId h
                enqueue scopeId b
            | terminal ->
                results.Push(rebuildFrames frames terminal))

    enqueue 0 rootExpr
    while work.Count > 0 do (work.Pop())()
    results.Pop()

let private runFbipInPlaceReuse (prog: LProgram) : LProgram =
    if not (fbipInPlaceReuseEnabled ()) then prog
    else
        let stats = { LocalReuses = 0L; ContReuses = 0L; FnReuses = 0L; SetsSkipped = 0L }
        let analysis = Linearity.analyzeProgram prog
        let funsArr = List.toArray prog.Functions
        let funByName = System.Collections.Generic.Dictionary<Ident, int>(funsArr.Length)
        let dupFunNames = System.Collections.Generic.HashSet<Ident>()
        for i = 0 to funsArr.Length - 1 do
            if not (funByName.TryAdd(funsArr.[i].Name, i)) then
                dupFunNames.Add funsArr.[i].Name |> ignore

        // Collect all direct LCall sites for case (b2): unique closed-world non-escaping fn params.
        let extCallArgs = Array.init funsArr.Length (fun _ -> ResizeArray<int * int * LValue list>()) // (callerIdx, scopeId, args)
        let selfCallArgs = Array.init funsArr.Length (fun _ -> ResizeArray<LValue list * LExpr>()) // (args, afterCall)
        let badArity = Array.create funsArr.Length false
        let scanCalls callerIdx expr =
            let st = System.Collections.Generic.Stack<struct (LExpr * int)>()
            st.Push(struct (expr, 0))
            while st.Count > 0 do
                let struct (node, sc) = st.Pop()
                match node with
                | LCall(_, fn, args, body) ->
                    match funByName.TryGetValue fn with
                    | true, fi ->
                        if args.Length <> funsArr.[fi].Params.Length then badArity.[fi] <- true
                        elif fi = callerIdx then selfCallArgs.[fi].Add(args, body)
                        else extCallArgs.[fi].Add(callerIdx, sc, args)
                    | false, _ -> ()
                    st.Push(struct (body, sc))
                | LLetCont(_, _, _, cb, b) ->
                    st.Push(struct (b, sc))
                    st.Push(struct (cb, -1))
                | LIfTaggedBool(_, t, f) | LIfRawBool(_, t, f) ->
                    st.Push(struct (f, sc)); st.Push(struct (t, sc))
                | LTry(tb, cs, ca) ->
                    ca |> Option.iter (fun c -> st.Push(struct (c, sc)))
                    for _, _, h in cs do st.Push(struct (h, sc))
                    st.Push(struct (tb, sc))
                | LLetVal(_, _, bb) | LLetPrim(_, _, _, bb) | LLetLoad(_, _, _, _, bb)
                | LStore(_, _, _, bb) | LLetAllocBox(_, _, bb) | LLetLoadBox(_, _, bb)
                | LStoreBox(_, _, bb) | LLetMakeClosure(_, _, _, bb) | LLetEnvGet(_, _, _, bb)
                | LLetJsPropGet(_, _, _, bb) | LJsPropSet(_, _, _, bb)
                | LLetJsPropGetDyn(_, _, _, bb) | LJsPropSetDyn(_, _, _, bb)
                | LLetJsNewArray(_, _, bb) | LLetFuncAddr(_, _, bb) | LLetICGet(_, _, _, _, bb)
                | LCallIndirect(_, _, _, bb) | LJsCall(_, _, _, bb)
                | LJsCallIndirect(_, _, _, bb) | LJsClosureCall(_, _, _, bb)
                | LInternalClosureCall(_, _, _, bb) | LPushCatch(_, bb) | LPopCatch bb
                | LGuard(_, _, _, bb) -> st.Push(struct (bb, sc))
                | LAppCont _ | LThrow _ | LTransfer _ | LHalt _ -> ()
        scanCalls -1 prog.Main
        for i = 0 to funsArr.Length - 1 do scanCalls i funsArr.[i].Body

        let mainDup, mainUses, mainCtors = analyzeFbipExpr prog.Main
        let fnAnalyses = Array.init funsArr.Length (fun i -> analyzeFbipExpr funsArr.[i].Body)

        // Rewrite functions: (a) local, (b) LLetCont loop params, (b2) unique closed-world fn params.
        let newFuns =
            funsArr
            |> Array.mapi (fun i f ->
                let dupB, _, _ = fnAnalyses.[i]
                let mutable paramAvail = Map.empty<Ident, string * int * bool>
                if not badArity.[i]
                   && extCallArgs.[i].Count > 0
                   && not (dupFunNames.Contains f.Name)
                   && not (analysis.FuncEscapes.Contains f.Name)
                   && not f.Conv.HasThis && not f.Conv.HasEnv
                   && not (Js.IR.CpsOptimize.keepOutOfLine f.Name) then
                    f.Params |> List.iteri (fun pIdx p ->
                        if not (dupB.Contains p) then
                            let mutable common : (string * int) option = Some("", -1)
                            let mutable ok = true
                            for callerIdx, sc, args in extCallArgs.[i] do
                                if sc < 0 then ok <- false
                                else
                                    let cDup, cUses, cCtors =
                                        if callerIdx = -1 then mainDup, mainUses, mainCtors
                                        else fnAnalyses.[callerIdx]
                                    match isFreshUniqueCtorArg cDup cUses cCtors sc args.[pIdx] with
                                    | Some def ->
                                        match common with
                                        | Some("", -1) -> common <- Some(def.CtorName, def.SlotCount)
                                        | Some(c, n) when c = def.CtorName && n = def.SlotCount -> ()
                                        | _ -> ok <- false
                                    | None -> ok <- false
                            if ok then
                                match common with
                                | Some(ctor, nSlots) when nSlots >= 1 ->
                                    let dummyStats = { LocalReuses = 0L; ContReuses = 0L; FnReuses = 0L; SetsSkipped = 0L }
                                    let _, reusedSet = rewriteFbipBody dummyStats dupB (Map.ofList [p, (ctor, nSlots, true)]) f.Body
                                    let selfOk =
                                        selfCallArgs.[i] |> Seq.forall (fun (args, afterCall) ->
                                            let selfArgOk =
                                                match args.[pIdx] with
                                                | LVar v -> v = p || reusedSet.Contains v
                                                | LConst _ -> false
                                            let noOtherAlias =
                                                args |> List.mapi (fun j a ->
                                                    j = pIdx || match a with LVar v -> v <> p && not (reusedSet.Contains v) | LConst _ -> true)
                                                     |> List.forall id
                                            not (fbipExprMentions p afterCall) && selfArgOk && noOtherAlias)
                                    if selfOk && not reusedSet.IsEmpty then
                                        paramAvail <- Map.add p (ctor, nSlots, true) paramAvail
                                | _ -> ())
                let body1 =
                    let b, _ = rewriteFbipBody stats dupB paramAvail f.Body
                    if not (Map.isEmpty paramAvail) then
                        stats.FnReuses <- stats.FnReuses + int64 (Map.count paramAvail)
                    b
                let body2 = rewriteFbipContParams stats body1
                { f with Body = body2 })
            |> Array.toList

        let main1, _ = rewriteFbipBody stats mainDup Map.empty prog.Main
        let main2 = rewriteFbipContParams stats main1
        if fbipTraceEnabled ()
           && (stats.LocalReuses > 0L || stats.ContReuses > 0L || stats.FnReuses > 0L) then
            eprintfn "[linear-fbip] local=%d cont=%d fn=%d setsSkipped=%d"
                stats.LocalReuses stats.ContReuses stats.FnReuses stats.SetsSkipped
        { Functions = newFuns; Main = main2 }

let programPasses : ProgramPass list =
    [ { Name = "fsharp-worker-wrapper-unboxing"
        Run = runWorkerWrapperUnboxing }
      { Name = "fsharp-fresh-aggregate-elimination"
        Run = runFreshAggregateElimination }
      { Name = "fsharp-fbip-inplace-reuse"
        Run = runFbipInPlaceReuse } ]
