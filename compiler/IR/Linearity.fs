/// Linearity Pass for CPS
/// Transforms CpsExpr to enforce linear use of variables:
/// - Variables used 0 times → insert Drop
/// - Variables used 2+ times → insert LetDup
///
/// After this pass, each variable is used exactly once.
module Js.IR.Linearity

open Js.IR.Ident
open Js.IR.CpsConvert
open Js.IR.FrameState
open Js.IR.Types
open Js.IR.SemanticDomains
open System.Threading

// ============================================================================
// Linear CPS IR (CpsExpr + linearity nodes)
// ============================================================================

/// Lambda/continuation classification (mirrored from CpsConvert)
type LambdaKind =
    | OneShot      // Administrative: join points, loops - stack/inline
    | AwaitResume  // Await continuation: OneShot semantics, but lifted to function for saving
    | Escaping     // User lambdas: stored, returned - needs heap closure

/// Linear CPS values
type LValue =
    | LConst of int64
    | LVar of Ident

/// Linear CPS primitives
type LPrim =
    | LOp of Js.IR.Types.Op
    | LJsOp of Js.IR.Types.JsOp
    | LBuiltin of string
    | LSemanticBuiltin of HighLang.SemanticBuiltinRef
    | LIntrinsic of Js.IR.Types.Intrinsic

let lprimSemanticDomain = function
    | LOp _
    | LIntrinsic _ -> MachineSemantics
    | LJsOp _ -> JavaScriptSemantics
    | LBuiltin _ -> UnknownSemantics
    | LSemanticBuiltin builtin -> builtin.Domain

let lprimBuiltinName = function
    | LBuiltin name -> Some name
    | LSemanticBuiltin builtin -> Some builtin.Name
    | _ -> None

let private semanticBuiltin domain name =
    LSemanticBuiltin(HighLang.semanticBuiltinRef domain name)

let private fsharpBuiltin name =
    semanticBuiltin FSharpSemantics name

let private javaScriptBuiltin name =
    semanticBuiltin JavaScriptSemantics name

let private runtimeBuiltin name =
    semanticBuiltin RuntimeSemantics name

let (|BuiltinName|_|) prim =
    lprimBuiltinName prim

let lprimSemanticDomainMismatches context prim =
    SemanticDomains.semanticDomainMismatchErrors
        HighLang.builtinSemanticDomain
        context
        (Some "Linear")
        (function LBuiltin name -> Some name | _ -> None)
        (function LSemanticBuiltin builtin -> Some builtin | _ -> None)
        prim

let requireLPrimSemanticDomain context prim =
    match lprimSemanticDomainMismatches context prim with
    | [] -> prim
    | errors ->
        failwithf "Linear semantic builtin validation failed for %s:\n%s" context (String.concat "\n" errors)

/// Linear CPS expressions
type LExpr =
    // Bind value
    | LLetVal of var: Ident * value: LValue * body: LExpr

    // Primitive operation
    | LLetPrim of var: Ident * prim: LPrim * args: LValue list * body: LExpr

    // Linearity management
    | LLetDup of var1: Ident * var2: Ident * source: LValue * body: LExpr
    | LDrop of var: Ident * body: LExpr

    // Memory operations
    | LLetLoad of var: Ident * width: Js.IR.Types.Width * ptr: LValue * body: LExpr
    | LStore of width: Js.IR.Types.Width * ptr: LValue * value: LValue * body: LExpr

    // Box operations (will lower to memory)
    | LLetAllocBox of var: Ident * initial: LValue * body: LExpr
    | LLetLoadBox of var: Ident * box: LValue * body: LExpr
    | LStoreBox of box: LValue * value: LValue * body: LExpr

    // Closure operations (will lower to memory)
    | LLetMakeClosure of var: Ident * funcName: Ident * captures: LValue list * body: LExpr
    | LLetEnvGet of var: Ident * env: Ident * slot: int * body: LExpr

    // JS structural
    | LLetJsPropGet of var: Ident * obj: LValue * prop: string * body: LExpr
    | LJsPropSet of obj: LValue * prop: string * value: LValue * body: LExpr
    | LLetJsPropGetDyn of var: Ident * obj: LValue * key: LValue * body: LExpr
    | LJsPropSetDyn of obj: LValue * key: LValue * value: LValue * body: LExpr
    | LLetJsArrayGet of var: Ident * arr: LValue * idx: LValue * body: LExpr
    | LJsArraySet of arr: LValue * idx: LValue * value: LValue * body: LExpr
    | LLetJsNewArray of var: Ident * elems: LValue list * body: LExpr
    | LLetJsNewObject of var: Ident * props: (string * LValue) list * body: LExpr
    | LLetFuncAddr of var: Ident * funcName: Ident * body: LExpr
    | LLetICGet of var: Ident * obj: LValue * propHash: int64 * icDataAddr: int64 * body: LExpr
    | LLetAwait of var: Ident * promise: LValue * asyncPromise: Ident * resumeCont: Ident * resumeBody: LExpr

    // Continuation definition and application
    | LLetCont of name: Ident * params: Ident list * kind: LambdaKind * contBody: LExpr * body: LExpr
    | LAppCont of cont: Ident * args: LValue list

    // Conditional
    | LIfJsBool of cond: LValue * thn: LExpr * els: LExpr
    | LIfRawBool of cond: LValue * thn: LExpr * els: LExpr

    // Calls
    | LCall of var: Ident * func: Ident * args: LValue list * body: LExpr
    | LCallIndirect of var: Ident * addr: LValue * args: LValue list * body: LExpr
    | LJsCall of var: Ident * func: Ident * args: LValue list * body: LExpr
    | LJsCallIndirect of var: Ident * addr: LValue * args: LValue list * body: LExpr
    | LJsClosureCall of var: Ident * closure: LValue * args: LValue list * body: LExpr
    | LInternalClosureCall of var: Ident * closure: LValue * args: LValue list * body: LExpr
    | LFSharpClosureCall of var: Ident * closure: LValue * args: LValue list * body: LExpr

    // Exception handling
    | LPushCatch of handler: Ident * body: LExpr
    | LPopCatch of body: LExpr
    | LTry of body: LExpr
           * catches: (int * Ident list * LExpr) list
           * catchAll: LExpr option
    | LThrow of tag: int * payload: LValue list
    | LRethrow of depth: int

    // Note: LAwait no longer exists - await is expanded at CPS level

    // Halt
    | LHalt of LValue

/// Linear function definition
type LFunDef = {
    Name: Ident
    Params: Ident list
    HasThisParam: bool
    HasEnvParam: bool
    Body: LExpr
}

/// Linear program
type LProgram = {
    Functions: LFunDef list
    Main: LExpr
}

let private rebuildIfLike raw cond thn els =
    if raw then LIfRawBool(cond, thn, els) else LIfJsBool(cond, thn, els)

type AwaitResumeOsrInput = {
    ContName: Ident
    OutcomeTagParam: Ident
    RejectedOutcomeTagBits: int64
    ResumeValueParam: Ident
    ThrowMarkerBits: int64
    RejectedContName: Ident option
}

let private isEnvParam (p: Ident) =
    match FrameState.tryGet p with
    | Some FrameEnv -> true
    | _ ->
        let name = Ident.name p
        name = "env" || name.StartsWith("env_") || name.StartsWith("env$")

let private detectFunParams (ps: Ident list) : bool * bool =
    let isThisParam p =
        let name = Ident.name p
        name = "this"
        || name = "thisArg"
        || name = "_thisArg"
        || name = "thisValue"
        || name = "_thisValue"
        || name.StartsWith("thisArg_")
        || name.StartsWith("_thisArg_")
        || name.StartsWith("arrowThis")
    let hasThis =
        match ps with
        | _ :: second :: _ when isEnvParam second -> true
        | first :: _ ->
            isThisParam first
        | [] -> false
    let hasEnv =
        match ps with
        | _ :: second :: _ when isEnvParam second -> true
        | first :: _ -> isEnvParam first
        | [] -> false
    hasThis, hasEnv

// ============================================================================
// Free variable collection for LExpr (syntactic - no analysis needed)
// ============================================================================

/// Collect free variables in an LExpr
let rec freeVarsL (e: LExpr) : Set<Ident> =
    let freeValue v =
        match v with
        | LVar x -> Set.singleton x
        | LConst _ -> Set.empty

    let freeValues vs = vs |> List.map freeValue |> Set.unionMany

    match e with
    | LLetVal(var, value, body) ->
        Set.union (freeValue value) (Set.remove var (freeVarsL body))

    | LLetPrim(var, _, args, body) ->
        Set.union (freeValues args) (Set.remove var (freeVarsL body))

    | LLetDup(var1, var2, src, body) ->
        let bodyFv = freeVarsL body
        Set.union (freeValue src) (bodyFv |> Set.remove var1 |> Set.remove var2)

    | LDrop(var, body) ->
        Set.add var (freeVarsL body)

    | LLetLoad(var, _, ptr, body) ->
        Set.union (freeValue ptr) (Set.remove var (freeVarsL body))

    | LStore(_, ptr, value, body) ->
        Set.unionMany [freeValue ptr; freeValue value; freeVarsL body]

    | LLetAllocBox(var, initial, body) ->
        Set.union (freeValue initial) (Set.remove var (freeVarsL body))

    | LLetLoadBox(var, box, body) ->
        Set.union (freeValue box) (Set.remove var (freeVarsL body))

    | LStoreBox(box, value, body) ->
        Set.unionMany [freeValue box; freeValue value; freeVarsL body]

    | LLetMakeClosure(var, _, captures, body) ->
        Set.union (freeValues captures) (Set.remove var (freeVarsL body))

    | LLetEnvGet(var, env, _, body) ->
        Set.add env (Set.remove var (freeVarsL body))

    | LLetJsPropGet(var, obj, _, body) ->
        Set.union (freeValue obj) (Set.remove var (freeVarsL body))

    | LJsPropSet(obj, _, value, body) ->
        Set.unionMany [freeValue obj; freeValue value; freeVarsL body]

    | LLetJsPropGetDyn(var, obj, key, body) ->
        Set.unionMany [freeValue obj; freeValue key; Set.remove var (freeVarsL body)]

    | LJsPropSetDyn(obj, key, value, body) ->
        Set.unionMany [freeValue obj; freeValue key; freeValue value; freeVarsL body]

    | LLetJsArrayGet(var, arr, idx, body) ->
        Set.unionMany [freeValue arr; freeValue idx; Set.remove var (freeVarsL body)]

    | LJsArraySet(arr, idx, value, body) ->
        Set.unionMany [freeValue arr; freeValue idx; freeValue value; freeVarsL body]

    | LLetJsNewArray(var, elems, body) ->
        Set.union (freeValues elems) (Set.remove var (freeVarsL body))

    | LLetJsNewObject(var, props, body) ->
        let propFvs = props |> List.map (snd >> freeValue) |> Set.unionMany
        Set.union propFvs (Set.remove var (freeVarsL body))

    | LLetFuncAddr(var, _, body) ->
        Set.remove var (freeVarsL body)

    | LLetICGet(var, obj, _, _, body) ->
        Set.union (freeValue obj) (Set.remove var (freeVarsL body))

    | LLetAwait(var, promise, asyncPromise, resumeCont, resumeBody) ->
        Set.unionMany [
            freeValue promise
            Set.ofList [asyncPromise; resumeCont]
            Set.remove var (freeVarsL resumeBody)
        ]

    | LPushCatch(_, body)
    | LPopCatch body ->
        freeVarsL body

    | LLetCont(name, pars, _, contBody, body) ->
        // Free vars of cont body minus params, union with free vars of body
        let contFv = Set.difference (freeVarsL contBody) (Set.ofList pars)
        Set.union contFv (freeVarsL body)

    | LAppCont(_, args) ->
        freeValues args

    | LIfJsBool(cond, thn, els)
    | LIfRawBool(cond, thn, els) ->
        Set.unionMany [freeValue cond; freeVarsL thn; freeVarsL els]

    | LCall(var, _, args, body) ->
        Set.union (freeValues args) (Set.remove var (freeVarsL body))

    | LCallIndirect(var, addr, args, body) ->
        Set.unionMany [freeValue addr; freeValues args; Set.remove var (freeVarsL body)]

    | LJsCall(var, _, args, body) ->
        Set.union (freeValues args) (Set.remove var (freeVarsL body))

    | LJsCallIndirect(var, addr, args, body) ->
        Set.unionMany [freeValue addr; freeValues args; Set.remove var (freeVarsL body)]

    | LJsClosureCall(var, closure, args, body) ->
        Set.unionMany [freeValue closure; freeValues args; Set.remove var (freeVarsL body)]
    | LInternalClosureCall(var, closure, args, body) ->
        Set.unionMany [freeValue closure; freeValues args; Set.remove var (freeVarsL body)]
    | LFSharpClosureCall(var, closure, args, body) ->
        Set.unionMany [freeValue closure; freeValues args; Set.remove var (freeVarsL body)]

    | LTry(body, catches, catchAll) ->
        let bodyFv = freeVarsL body
        let catchFvs = catches |> List.map (fun (_, pars, h) ->
            Set.difference (freeVarsL h) (Set.ofList pars))
        let catchAllFv = catchAll |> Option.map freeVarsL |> Option.defaultValue Set.empty
        Set.unionMany (bodyFv :: catchAllFv :: catchFvs)

    | LThrow(_, payload) ->
        freeValues payload

    | LRethrow _ ->
        Set.empty

    | LHalt v ->
        freeValue v

type private LinearFSharpAggregateStats = {
    ConstructorsRemoved: int64
    ProjectionsForwarded: int64
    LengthsForwarded: int64
    DropsInserted: int64
}

let private emptyLinearFSharpAggregateStats = {
    ConstructorsRemoved = 0L
    ProjectionsForwarded = 0L
    LengthsForwarded = 0L
    DropsInserted = 0L
}

let private addLinearFSharpAggregateStats a b = {
    ConstructorsRemoved = a.ConstructorsRemoved + b.ConstructorsRemoved
    ProjectionsForwarded = a.ProjectionsForwarded + b.ProjectionsForwarded
    LengthsForwarded = a.LengthsForwarded + b.LengthsForwarded
    DropsInserted = a.DropsInserted + b.DropsInserted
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
        | LLetDup(var1, var2, source, body) ->
            valueUsesAny aliases source
            || exprMentionsAliases (aliases |> Set.remove var1 |> Set.remove var2) body
        | LDrop(var, body) ->
            Set.contains var aliases
            || exprMentionsAliases aliases body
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

let private aggregatePlanIsLinearSafe elems plan =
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

let private aggregatePlanDroppedVarCount elems plan =
    elems
    |> List.mapi (fun i value -> int64 i, value)
    |> List.sumBy (fun (slot, value) ->
        if Map.containsKey slot plan.SlotUses then
            0L
        else
            match value with
            | LVar _ -> 1L
            | LConst _ -> 0L)

let private aggregatePlanIsProfitable elems plan =
    let forwarded = plan.Projections + plan.Lengths
    let droppedVars = aggregatePlanDroppedVarCount elems plan
    forwarded > 0L && forwarded >= droppedVars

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
            | LLetDup(var1, var2, source, body) ->
                let body', stats = optExpr body
                LLetDup(var1, var2, source, body'), stats
            | LDrop(var, body) ->
                let body', stats = optExpr body
                LDrop(var, body'), stats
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
                    let aliases' = aliases |> Set.remove source |> Set.add alias
                    tryAnalyzeFreshAggregate aliases' elems plan body
                | LLetVal(alias, value, body) ->
                    if Set.contains alias aliases || valueUsesAny aliases value then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LLetDup(alias1, alias2, LVar source, body) when Set.contains source aliases ->
                    let aliases' =
                        aliases
                        |> Set.remove source
                        |> Set.add alias1
                        |> Set.add alias2
                    tryAnalyzeFreshAggregate aliases' elems plan body
                | LLetDup(alias1, alias2, source, body) ->
                    if Set.contains alias1 aliases || Set.contains alias2 aliases || valueUsesAny aliases source then None
                    else tryAnalyzeFreshAggregate aliases elems plan body
                | LDrop(alias, body) when Set.contains alias aliases ->
                    tryAnalyzeFreshAggregate (Set.remove alias aliases) elems plan body
                | LDrop(_, body) ->
                    tryAnalyzeFreshAggregate aliases elems plan body
                | LLetPrim(var, prim, args, body) ->
                    match tryFreshAggregateProjectionSlot aliases elems prim args with
                    | Some(aggregate, slot) ->
                        tryAnalyzeFreshAggregate (Set.remove aggregate aliases) elems (addFreshAggregateSlotUse slot plan) body
                    | None ->
                        match tryFreshAggregateLengthRead aliases prim args with
                        | Some aggregate ->
                            tryAnalyzeFreshAggregate (Set.remove aggregate aliases) elems (addFreshAggregateLengthUse plan) body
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
                    let aliases' = aliases |> Set.remove source |> Set.add alias
                    rewriteFreshAggregateUses aliases' elems body
                | LLetVal(var, value, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LLetVal(var, value, body'), stats
                | LLetDup(alias1, alias2, LVar source, body) when Set.contains source aliases ->
                    let aliases' =
                        aliases
                        |> Set.remove source
                        |> Set.add alias1
                        |> Set.add alias2
                    rewriteFreshAggregateUses aliases' elems body
                | LLetDup(var1, var2, source, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LLetDup(var1, var2, source, body'), stats
                | LDrop(alias, body) when Set.contains alias aliases ->
                    rewriteFreshAggregateUses (Set.remove alias aliases) elems body
                | LDrop(var, body) ->
                    let body', stats = rewriteFreshAggregateUses aliases elems body
                    LDrop(var, body'), stats
                | LLetPrim(var, prim, args, body) ->
                    match tryFreshAggregateProjectionSlot aliases elems prim args with
                    | Some(aggregate, slot) ->
                        let body', stats = rewriteFreshAggregateUses (Set.remove aggregate aliases) elems body
                        let value = List.item (int slot) elems
                        LLetVal(var, value, body'),
                            { stats with ProjectionsForwarded = stats.ProjectionsForwarded + 1L }
                    | None ->
                        match tryFreshAggregateLengthRead aliases prim args with
                        | Some aggregate ->
                            let body', stats = rewriteFreshAggregateUses (Set.remove aggregate aliases) elems body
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
            | Some plan when aggregatePlanIsLinearSafe elems plan && aggregatePlanIsProfitable elems plan ->
                let body', stats = rewriteFreshAggregateUses aliases elems body
                let mutable drops = 0L
                let bodyWithDrops =
                    elems
                    |> List.mapi (fun i value -> int64 i, value)
                    |> List.foldBack (fun (slot, value) acc ->
                        if Map.containsKey slot plan.SlotUses then
                            acc
                        else
                            match value with
                            | LVar id ->
                                drops <- drops + 1L
                                LDrop(id, acc)
                            | LConst _ ->
                                acc) <| body'
                Some(bodyWithDrops, { stats with DropsInserted = stats.DropsInserted + drops })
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

type private LinearFunctionInlineStats = {
    Candidates: int64
    CallsInlined: int64
    Iterations: int64
}

let private emptyLinearFunctionInlineStats = {
    Candidates = 0L
    CallsInlined = 0L
    Iterations = 0L
}

let private addLinearFunctionInlineStats a b = {
    Candidates = a.Candidates + b.Candidates
    CallsInlined = a.CallsInlined + b.CallsInlined
    Iterations = a.Iterations + b.Iterations
}

let private linearFunctionInlineEnabled (contract: ProgramOptimizationContract) =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_INLINE_FUNS") with
    | "1" | "true" | "TRUE" -> contract.WholeProgram
    | _ -> false

let private shouldTraceLinearFunctionInline () =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_INLINE_FUNS_TRACE") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let private linearFunctionInlineMaxNodes () =
    match System.Int32.TryParse(System.Environment.GetEnvironmentVariable("JS_LINEAR_INLINE_FUN_MAX_NODES")) with
    | true, n when n > 0 -> n
    | _ -> 44

let private linearEffectfulFunctionInlineEnabled (contract: ProgramOptimizationContract) =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_INLINE_EFFECTFUL_FUNS") with
    | "1" | "true" | "TRUE" -> contract.WholeProgram
    | _ -> false

let private linearEffectfulFunctionInlineMaxNodes () =
    match System.Int32.TryParse(System.Environment.GetEnvironmentVariable("JS_LINEAR_INLINE_EFFECTFUL_FUN_MAX_NODES")) with
    | true, n when n > 0 -> n
    | _ -> 260

let private linearFunctionInlineMaxIterations () =
    match System.Int32.TryParse(System.Environment.GetEnvironmentVariable("JS_LINEAR_INLINE_FUN_MAX_ITERATIONS")) with
    | true, n when n > 0 -> n
    | _ -> 3

let mutable private linearFunctionInlineFreshNamespace = 2000000

let private linearFunctionInlineFreshName name =
    (name, System.Threading.Interlocked.Increment(&linearFunctionInlineFreshNamespace))

let rec private linearInlineNodeCount expr =
    match expr with
    | LLetVal(_, _, body)
    | LLetPrim(_, _, _, body)
    | LLetDup(_, _, _, body)
    | LDrop(_, body)
    | LLetLoad(_, _, _, body)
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
    | LLetJsArrayGet(_, _, _, body)
    | LJsArraySet(_, _, _, body)
    | LLetJsNewArray(_, _, body)
    | LLetJsNewObject(_, _, body)
    | LLetFuncAddr(_, _, body)
    | LLetICGet(_, _, _, _, body)
    | LPushCatch(_, body)
    | LPopCatch body
    | LLetAwait(_, _, _, _, body)
    | LCall(_, _, _, body)
    | LCallIndirect(_, _, _, body)
    | LJsCall(_, _, _, body)
    | LJsCallIndirect(_, _, _, body)
    | LJsClosureCall(_, _, _, body)
    | LInternalClosureCall(_, _, _, body)
    | LFSharpClosureCall(_, _, _, body) ->
        1 + linearInlineNodeCount body
    | LLetCont(_, _, _, contBody, body) ->
        1 + linearInlineNodeCount contBody + linearInlineNodeCount body
    | LIfJsBool(_, thn, els)
    | LIfRawBool(_, thn, els) ->
        1 + linearInlineNodeCount thn + linearInlineNodeCount els
    | LTry(body, catches, catchAll) ->
        1
        + linearInlineNodeCount body
        + (catches |> List.sumBy (fun (_, _, handler) -> linearInlineNodeCount handler))
        + (catchAll |> Option.map linearInlineNodeCount |> Option.defaultValue 0)
    | LAppCont _
    | LThrow _
    | LRethrow _
    | LHalt _ ->
        1

let rec private linearInlineHaltCount expr =
    match expr with
    | LLetVal(_, _, body)
    | LLetPrim(_, _, _, body)
    | LLetDup(_, _, _, body)
    | LDrop(_, body)
    | LLetLoad(_, _, _, body)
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
    | LLetJsArrayGet(_, _, _, body)
    | LJsArraySet(_, _, _, body)
    | LLetJsNewArray(_, _, body)
    | LLetJsNewObject(_, _, body)
    | LLetFuncAddr(_, _, body)
    | LLetICGet(_, _, _, _, body)
    | LPushCatch(_, body)
    | LPopCatch body
    | LLetAwait(_, _, _, _, body)
    | LCall(_, _, _, body)
    | LCallIndirect(_, _, _, body)
    | LJsCall(_, _, _, body)
    | LJsCallIndirect(_, _, _, body)
    | LJsClosureCall(_, _, _, body)
    | LInternalClosureCall(_, _, _, body)
    | LFSharpClosureCall(_, _, _, body) ->
        linearInlineHaltCount body
    | LLetCont(_, _, _, contBody, body) ->
        linearInlineHaltCount contBody + linearInlineHaltCount body
    | LIfJsBool(_, thn, els)
    | LIfRawBool(_, thn, els) ->
        linearInlineHaltCount thn + linearInlineHaltCount els
    | LTry(body, catches, catchAll) ->
        linearInlineHaltCount body
        + (catches |> List.sumBy (fun (_, _, handler) -> linearInlineHaltCount handler))
        + (catchAll |> Option.map linearInlineHaltCount |> Option.defaultValue 0)
    | LHalt _ -> 1
    | LAppCont _
    | LThrow _
    | LRethrow _ ->
        0

let private isLinearInlinePureBuiltin name =
    BuiltinMetadata.isLinearInlinePureBuiltinName name

let private isLinearInlinePurePrim =
    function
    | LOp _
    | LJsOp _
    | LIntrinsic _ -> true
    | BuiltinName name -> isLinearInlinePureBuiltin name
    | _ -> false

let rec private linearInlineHasDisallowed allowEffects self expr =
    match expr with
    | LLetVal(_, _, body)
    | LLetDup(_, _, _, body)
    | LDrop(_, body) ->
        linearInlineHasDisallowed allowEffects self body
    | LLetPrim(_, prim, _, body) ->
        (not allowEffects && not (isLinearInlinePurePrim prim))
        || linearInlineHasDisallowed allowEffects self body
    | LCall(_, func, _, body) ->
        func = self
        || (not allowEffects)
        || linearInlineHasDisallowed allowEffects self body
    | LIfJsBool(_, thn, els)
    | LIfRawBool(_, thn, els) ->
        linearInlineHasDisallowed allowEffects self thn || linearInlineHasDisallowed allowEffects self els
    | LHalt _ ->
        false
    | LLetLoad(_, _, _, body)
    | LStore(_, _, _, body)
    | LLetAllocBox(_, _, body)
    | LLetLoadBox(_, _, body)
    | LStoreBox(_, _, body)
    | LLetJsPropGet(_, _, _, body)
    | LJsPropSet(_, _, _, body)
    | LLetJsPropGetDyn(_, _, _, body)
    | LJsPropSetDyn(_, _, _, body)
    | LLetJsArrayGet(_, _, _, body)
    | LJsArraySet(_, _, _, body)
    | LLetJsNewArray(_, _, body)
    | LLetJsNewObject(_, _, body)
    | LLetICGet(_, _, _, _, body) ->
        not allowEffects || linearInlineHasDisallowed allowEffects self body
    | LPushCatch _
    | LPopCatch _ ->
        true
    | LLetCont(_, _, _, contBody, body) ->
        not allowEffects
        || linearInlineHasDisallowed allowEffects self contBody
        || linearInlineHasDisallowed allowEffects self body
    | LAppCont _ ->
        not allowEffects
    | LLetMakeClosure _
    | LLetEnvGet _
    | LLetFuncAddr _
    | LLetAwait _
    | LCallIndirect _
    | LJsCall _
    | LJsCallIndirect _
    | LJsClosureCall _
    | LInternalClosureCall _
    | LFSharpClosureCall _
    | LTry _
    | LThrow _
    | LRethrow _ ->
        true

type private LinearInlineCandidate = {
    Params: Ident list
    Body: LExpr
    HaltCount: int
}

let private isPinnedLinearFunction (contract: ProgramOptimizationContract) (name: Ident) =
    let label = Ident.toLabel name
    contract.IsPinnedFunction label || contract.IsPinnedRuntimeContract label

let private collectLinearInlineCandidates (contract: ProgramOptimizationContract) maxNodes (prog: LProgram) =
    let allowEffects = linearEffectfulFunctionInlineEnabled contract
    let maxNodes =
        if allowEffects then
            max maxNodes (linearEffectfulFunctionInlineMaxNodes())
        else
            maxNodes
    prog.Functions
    |> List.choose (fun f ->
        let nodeCount = linearInlineNodeCount f.Body
        let haltCount = linearInlineHaltCount f.Body
        if isPinnedLinearFunction contract f.Name
           || f.HasEnvParam
           || f.HasThisParam
           || f.Params.Length > 5
           || nodeCount > maxNodes
           || haltCount = 0
           || (allowEffects && haltCount <> 1)
           || linearInlineHasDisallowed allowEffects f.Name f.Body then
            None
        else
            Some(f.Name, { Params = f.Params; Body = f.Body; HaltCount = haltCount }))
    |> Map.ofList

let private freshenLinearInlineFunction params body =
    let freshLike id =
        let id' = linearFunctionInlineFreshName (Ident.name id)
        FrameState.copy id' id
        id'
    let addId oldId newId env = Map.add oldId newId env
    let addIds oldIds newIds env =
        (env, List.zip oldIds newIds)
        ||> List.fold (fun acc (oldId, newId) -> addId oldId newId acc)
    let substId env id = env |> Map.tryFind id |> Option.defaultValue id
    let substCont contEnv id = contEnv |> Map.tryFind id |> Option.defaultValue id
    let substValue env =
        function
        | LVar id -> LVar(substId env id)
        | LConst _ as c -> c
    let params' = params |> List.map freshLike
    let env0 = addIds params params' Map.empty
    let rec go env contEnv =
        function
        | LLetVal(v, value, body) ->
            let v' = freshLike v
            LLetVal(v', substValue env value, go (addId v v' env) contEnv body)
        | LLetPrim(v, prim, args, body) ->
            let v' = freshLike v
            LLetPrim(v', prim, args |> List.map (substValue env), go (addId v v' env) contEnv body)
        | LLetDup(a, b, source, body) ->
            let a' = freshLike a
            let b' = freshLike b
            LLetDup(a', b', substValue env source, go (addIds [a; b] [a'; b'] env) contEnv body)
        | LDrop(v, body) ->
            LDrop(substId env v, go env contEnv body)
        | LLetLoad(v, width, ptr, body) ->
            let v' = freshLike v
            LLetLoad(v', width, substValue env ptr, go (addId v v' env) contEnv body)
        | LStore(width, ptr, value, body) ->
            LStore(width, substValue env ptr, substValue env value, go env contEnv body)
        | LLetAllocBox(v, initial, body) ->
            let v' = freshLike v
            LLetAllocBox(v', substValue env initial, go (addId v v' env) contEnv body)
        | LLetLoadBox(v, box, body) ->
            let v' = freshLike v
            LLetLoadBox(v', substValue env box, go (addId v v' env) contEnv body)
        | LStoreBox(box, value, body) ->
            LStoreBox(substValue env box, substValue env value, go env contEnv body)
        | LLetMakeClosure(v, funcName, captures, body) ->
            let v' = freshLike v
            LLetMakeClosure(v', substCont contEnv funcName, captures |> List.map (substValue env), go (addId v v' env) contEnv body)
        | LLetEnvGet(v, envId, slot, body) ->
            let v' = freshLike v
            LLetEnvGet(v', substId env envId, slot, go (addId v v' env) contEnv body)
        | LLetJsPropGet(v, obj, prop, body) ->
            let v' = freshLike v
            LLetJsPropGet(v', substValue env obj, prop, go (addId v v' env) contEnv body)
        | LJsPropSet(obj, prop, value, body) ->
            LJsPropSet(substValue env obj, prop, substValue env value, go env contEnv body)
        | LLetJsPropGetDyn(v, obj, key, body) ->
            let v' = freshLike v
            LLetJsPropGetDyn(v', substValue env obj, substValue env key, go (addId v v' env) contEnv body)
        | LJsPropSetDyn(obj, key, value, body) ->
            LJsPropSetDyn(substValue env obj, substValue env key, substValue env value, go env contEnv body)
        | LLetJsArrayGet(v, arr, idx, body) ->
            let v' = freshLike v
            LLetJsArrayGet(v', substValue env arr, substValue env idx, go (addId v v' env) contEnv body)
        | LJsArraySet(arr, idx, value, body) ->
            LJsArraySet(substValue env arr, substValue env idx, substValue env value, go env contEnv body)
        | LLetJsNewArray(v, elems, body) ->
            let v' = freshLike v
            LLetJsNewArray(v', elems |> List.map (substValue env), go (addId v v' env) contEnv body)
        | LLetJsNewObject(v, props, body) ->
            let v' = freshLike v
            LLetJsNewObject(v', props |> List.map (fun (name, value) -> name, substValue env value), go (addId v v' env) contEnv body)
        | LLetFuncAddr(v, funcName, body) ->
            let v' = freshLike v
            LLetFuncAddr(v', substCont contEnv funcName, go (addId v v' env) contEnv body)
        | LLetICGet(v, obj, propHash, icDataAddr, body) ->
            let v' = freshLike v
            LLetICGet(v', substValue env obj, propHash, icDataAddr, go (addId v v' env) contEnv body)
        | LLetAwait(v, promise, asyncPromise, resumeCont, body) ->
            let v' = freshLike v
            LLetAwait(v', substValue env promise, substId env asyncPromise, substId env resumeCont, go (addId v v' env) contEnv body)
        | LPushCatch(handler, body) ->
            LPushCatch(substCont contEnv handler, go env contEnv body)
        | LPopCatch body ->
            LPopCatch(go env contEnv body)
        | LCall(v, func, args, body) ->
            let v' = freshLike v
            LCall(v', substCont contEnv func, args |> List.map (substValue env), go (addId v v' env) contEnv body)
        | LJsCall(v, func, args, body) ->
            let v' = freshLike v
            LJsCall(v', substCont contEnv func, args |> List.map (substValue env), go (addId v v' env) contEnv body)
        | LCallIndirect(v, addr, args, body) ->
            let v' = freshLike v
            LCallIndirect(v', substValue env addr, args |> List.map (substValue env), go (addId v v' env) contEnv body)
        | LJsCallIndirect(v, addr, args, body) ->
            let v' = freshLike v
            LJsCallIndirect(v', substValue env addr, args |> List.map (substValue env), go (addId v v' env) contEnv body)
        | LJsClosureCall(v, closure, args, body) ->
            let v' = freshLike v
            LJsClosureCall(v', substValue env closure, args |> List.map (substValue env), go (addId v v' env) contEnv body)
        | LInternalClosureCall(v, closure, args, body) ->
            let v' = freshLike v
            LInternalClosureCall(v', substValue env closure, args |> List.map (substValue env), go (addId v v' env) contEnv body)
        | LFSharpClosureCall(v, closure, args, body) ->
            let v' = freshLike v
            LFSharpClosureCall(v', substValue env closure, args |> List.map (substValue env), go (addId v v' env) contEnv body)
        | LIfJsBool(cond, thn, els) ->
            LIfJsBool(substValue env cond, go env contEnv thn, go env contEnv els)
        | LIfRawBool(cond, thn, els) ->
            LIfRawBool(substValue env cond, go env contEnv thn, go env contEnv els)
        | LTry(body, catches, catchAll) ->
            let catches' =
                catches
                |> List.map (fun (tag, pars, handler) ->
                    let pars' = pars |> List.map freshLike
                    tag, pars', go (addIds pars pars' env) contEnv handler)
            LTry(go env contEnv body, catches', catchAll |> Option.map (go env contEnv))
        | LLetCont(name, pars, kind, contBody, body) ->
            let name' = freshLike name
            let pars' = pars |> List.map freshLike
            let contEnv' = Map.add name name' contEnv
            LLetCont(name', pars', kind, go (addIds pars pars' env) contEnv' contBody, go env contEnv' body)
        | LAppCont(cont, args) ->
            LAppCont(substCont contEnv cont, args |> List.map (substValue env))
        | LThrow(tag, payload) ->
            LThrow(tag, payload |> List.map (substValue env))
        | LRethrow depth ->
            LRethrow depth
        | LHalt value ->
            LHalt(substValue env value)
    params', go env0 Map.empty body

let private bindLinearInlineArgs (pars: Ident list) (args: LValue list) body =
    (List.zip pars args, body)
    ||> List.foldBack (fun (p, arg) acc -> LLetVal(p, arg, acc))

let private replaceLinearInlineHaltsWithCont cont expr =
    let rec go =
        function
        | LHalt value ->
            LAppCont(cont, [value])
        | LLetVal(v, value, body) -> LLetVal(v, value, go body)
        | LLetPrim(v, prim, args, body) -> LLetPrim(v, prim, args, go body)
        | LLetDup(a, b, source, body) -> LLetDup(a, b, source, go body)
        | LDrop(v, body) -> LDrop(v, go body)
        | LLetLoad(v, width, ptr, body) -> LLetLoad(v, width, ptr, go body)
        | LStore(width, ptr, value, body) -> LStore(width, ptr, value, go body)
        | LLetAllocBox(v, initial, body) -> LLetAllocBox(v, initial, go body)
        | LLetLoadBox(v, box, body) -> LLetLoadBox(v, box, go body)
        | LStoreBox(box, value, body) -> LStoreBox(box, value, go body)
        | LLetMakeClosure(v, funcName, captures, body) -> LLetMakeClosure(v, funcName, captures, go body)
        | LLetEnvGet(v, env, slot, body) -> LLetEnvGet(v, env, slot, go body)
        | LLetJsPropGet(v, obj, prop, body) -> LLetJsPropGet(v, obj, prop, go body)
        | LJsPropSet(obj, prop, value, body) -> LJsPropSet(obj, prop, value, go body)
        | LLetJsPropGetDyn(v, obj, key, body) -> LLetJsPropGetDyn(v, obj, key, go body)
        | LJsPropSetDyn(obj, key, value, body) -> LJsPropSetDyn(obj, key, value, go body)
        | LLetJsArrayGet(v, arr, idx, body) -> LLetJsArrayGet(v, arr, idx, go body)
        | LJsArraySet(arr, idx, value, body) -> LJsArraySet(arr, idx, value, go body)
        | LLetJsNewArray(v, elems, body) -> LLetJsNewArray(v, elems, go body)
        | LLetJsNewObject(v, props, body) -> LLetJsNewObject(v, props, go body)
        | LLetFuncAddr(v, funcName, body) -> LLetFuncAddr(v, funcName, go body)
        | LLetICGet(v, obj, propHash, icDataAddr, body) -> LLetICGet(v, obj, propHash, icDataAddr, go body)
        | LLetAwait(v, promise, asyncPromise, resumeCont, body) -> LLetAwait(v, promise, asyncPromise, resumeCont, go body)
        | LPushCatch(handler, body) -> LPushCatch(handler, go body)
        | LPopCatch body -> LPopCatch(go body)
        | LLetCont(name, pars, kind, contBody, body) -> LLetCont(name, pars, kind, go contBody, go body)
        | LIfJsBool(cond, thn, els) -> LIfJsBool(cond, go thn, go els)
        | LIfRawBool(cond, thn, els) -> LIfRawBool(cond, go thn, go els)
        | LCall(v, func, args, body) -> LCall(v, func, args, go body)
        | LJsCall(v, func, args, body) -> LJsCall(v, func, args, go body)
        | LCallIndirect(v, addr, args, body) -> LCallIndirect(v, addr, args, go body)
        | LJsCallIndirect(v, addr, args, body) -> LJsCallIndirect(v, addr, args, go body)
        | LJsClosureCall(v, closure, args, body) -> LJsClosureCall(v, closure, args, go body)
        | LInternalClosureCall(v, closure, args, body) -> LInternalClosureCall(v, closure, args, go body)
        | LFSharpClosureCall(v, closure, args, body) -> LFSharpClosureCall(v, closure, args, go body)
        | LTry(body, catches, catchAll) ->
            LTry(
                go body,
                catches |> List.map (fun (tag, pars, handler) -> tag, pars, go handler),
                catchAll |> Option.map go)
        | (LAppCont _
        | LThrow _
        | LRethrow _) as expr ->
            expr
    go expr

let private inlineLinearFunctionsOnce (contract: ProgramOptimizationContract) (prog: LProgram) =
    let maxNodes = linearFunctionInlineMaxNodes()
    let candidates = collectLinearInlineCandidates contract maxNodes prog
    if Map.isEmpty candidates then
        prog, { emptyLinearFunctionInlineStats with Candidates = 0L; Iterations = 1L }
    else
        let mutable inlinedCalls = 0L
        let rec rewriteExpr active expr =
            match expr with
            | LCall(var, func, args, body) ->
                let body' = rewriteExpr active body
                match Map.tryFind func candidates with
                | Some candidate when candidate.Params.Length = args.Length && not (Set.contains func active) ->
                    let params', inlinedBody = freshenLinearInlineFunction candidate.Params candidate.Body
                    let inlinedBody = rewriteExpr (Set.add func active) inlinedBody
                    let retCont = linearFunctionInlineFreshName "linInlineRet"
                    let retParam = linearFunctionInlineFreshName (Ident.name var + "Ret")
                    FrameState.copy retParam var
                    let contBody = LLetVal(var, LVar retParam, body')
                    let inlineBody =
                        if candidate.HaltCount = 1 then
                            replaceLinearInlineHaltsWithCont retCont inlinedBody
                        else
                            replaceLinearInlineHaltsWithCont retCont inlinedBody
                    inlinedCalls <- inlinedCalls + 1L
                    bindLinearInlineArgs params' args (LLetCont(retCont, [retParam], OneShot, contBody, inlineBody))
                | _ ->
                    LCall(var, func, args, body')
            | LLetVal(v, value, body) -> LLetVal(v, value, rewriteExpr active body)
            | LLetPrim(v, prim, args, body) -> LLetPrim(v, prim, args, rewriteExpr active body)
            | LLetDup(a, b, source, body) -> LLetDup(a, b, source, rewriteExpr active body)
            | LDrop(v, body) -> LDrop(v, rewriteExpr active body)
            | LLetLoad(v, width, ptr, body) -> LLetLoad(v, width, ptr, rewriteExpr active body)
            | LStore(width, ptr, value, body) -> LStore(width, ptr, value, rewriteExpr active body)
            | LLetAllocBox(v, initial, body) -> LLetAllocBox(v, initial, rewriteExpr active body)
            | LLetLoadBox(v, box, body) -> LLetLoadBox(v, box, rewriteExpr active body)
            | LStoreBox(box, value, body) -> LStoreBox(box, value, rewriteExpr active body)
            | LLetMakeClosure(v, funcName, captures, body) -> LLetMakeClosure(v, funcName, captures, rewriteExpr active body)
            | LLetEnvGet(v, env, slot, body) -> LLetEnvGet(v, env, slot, rewriteExpr active body)
            | LLetJsPropGet(v, obj, prop, body) -> LLetJsPropGet(v, obj, prop, rewriteExpr active body)
            | LJsPropSet(obj, prop, value, body) -> LJsPropSet(obj, prop, value, rewriteExpr active body)
            | LLetJsPropGetDyn(v, obj, key, body) -> LLetJsPropGetDyn(v, obj, key, rewriteExpr active body)
            | LJsPropSetDyn(obj, key, value, body) -> LJsPropSetDyn(obj, key, value, rewriteExpr active body)
            | LLetJsArrayGet(v, arr, idx, body) -> LLetJsArrayGet(v, arr, idx, rewriteExpr active body)
            | LJsArraySet(arr, idx, value, body) -> LJsArraySet(arr, idx, value, rewriteExpr active body)
            | LLetJsNewArray(v, elems, body) -> LLetJsNewArray(v, elems, rewriteExpr active body)
            | LLetJsNewObject(v, props, body) -> LLetJsNewObject(v, props, rewriteExpr active body)
            | LLetFuncAddr(v, funcName, body) -> LLetFuncAddr(v, funcName, rewriteExpr active body)
            | LLetICGet(v, obj, propHash, icDataAddr, body) -> LLetICGet(v, obj, propHash, icDataAddr, rewriteExpr active body)
            | LPushCatch(handler, body) -> LPushCatch(handler, rewriteExpr active body)
            | LPopCatch body -> LPopCatch(rewriteExpr active body)
            | LLetAwait(v, promise, asyncPromise, resumeCont, body) -> LLetAwait(v, promise, asyncPromise, resumeCont, rewriteExpr active body)
            | LLetCont(name, pars, kind, contBody, body) ->
                LLetCont(name, pars, kind, rewriteExpr active contBody, rewriteExpr active body)
            | LIfJsBool(cond, thn, els) ->
                LIfJsBool(cond, rewriteExpr active thn, rewriteExpr active els)
            | LIfRawBool(cond, thn, els) ->
                LIfRawBool(cond, rewriteExpr active thn, rewriteExpr active els)
            | LCallIndirect(v, addr, args, body) -> LCallIndirect(v, addr, args, rewriteExpr active body)
            | LJsCall(v, func, args, body) -> LJsCall(v, func, args, rewriteExpr active body)
            | LJsCallIndirect(v, addr, args, body) -> LJsCallIndirect(v, addr, args, rewriteExpr active body)
            | LJsClosureCall(v, closure, args, body) -> LJsClosureCall(v, closure, args, rewriteExpr active body)
            | LInternalClosureCall(v, closure, args, body) -> LInternalClosureCall(v, closure, args, rewriteExpr active body)
            | LFSharpClosureCall(v, closure, args, body) -> LFSharpClosureCall(v, closure, args, rewriteExpr active body)
            | LTry(body, catches, catchAll) ->
                LTry(
                    rewriteExpr active body,
                    catches |> List.map (fun (tag, pars, handler) -> tag, pars, rewriteExpr active handler),
                    catchAll |> Option.map (rewriteExpr active))
            | LAppCont _
            | LThrow _
            | LRethrow _
            | LHalt _ ->
                expr

        let functions =
            prog.Functions
            |> List.map (fun f -> { f with Body = rewriteExpr (Set.singleton f.Name) f.Body })
        let main = rewriteExpr Set.empty prog.Main
        { Functions = functions; Main = main },
            { Candidates = int64 candidates.Count; CallsInlined = inlinedCalls; Iterations = 1L }

let private inlineLinearFunctions (contract: ProgramOptimizationContract) (prog: LProgram) =
    if not (linearFunctionInlineEnabled contract) then
        prog, emptyLinearFunctionInlineStats
    else
        let maxIterations = linearFunctionInlineMaxIterations()
        let rec loop remaining current stats =
            if remaining <= 0 then
                current, stats
            else
                let next, iterStats = inlineLinearFunctionsOnce contract current
                let stats' = addLinearFunctionInlineStats stats iterStats
                if iterStats.CallsInlined = 0L then
                    next, stats'
                else
                    loop (remaining - 1) next stats'
        loop maxIterations prog emptyLinearFunctionInlineStats

type private LinearCompactFieldForwardStats = {
    GetsForwarded: int64
    GetsCached: int64
    ValueDupsInserted: int64
}

let private emptyLinearCompactFieldForwardStats = {
    GetsForwarded = 0L
    GetsCached = 0L
    ValueDupsInserted = 0L
}

let private linearCompactFieldForwardEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_FIELD_FORWARD") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let private shouldTraceLinearCompactFieldForward () =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_FIELD_FORWARD_TRACE") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let mutable private linearFieldForwardFreshNamespace = 3000000

let private linearFieldForwardFreshName name =
    (name, System.Threading.Interlocked.Increment(&linearFieldForwardFreshNamespace))

type private CompactFieldForwardState = {
    Roots: Map<Ident, Ident>
    Fields: Map<Ident * int64 * string, LValue>
}

let private emptyCompactFieldForwardState = {
    Roots = Map.empty
    Fields = Map.empty
}

let private compactFieldRoot state id =
    let rec loop seen current =
        match Map.tryFind current state.Roots with
        | Some next when next <> current && not (Set.contains next seen) ->
            loop (Set.add current seen) next
        | _ ->
            current
    loop Set.empty id

let private bindCompactAlias source alias state =
    let root = compactFieldRoot state source
    { state with Roots = Map.add alias root state.Roots }

let private bindCompactAliases source aliases state =
    aliases |> List.fold (fun acc alias -> bindCompactAlias source alias acc) state

let private clearCompactFieldFacts state =
    { state with Fields = Map.empty }

let private isImmutableCompactFieldFactLabel label =
    let immutableRef = BuiltinMetadata.fSharpCompactFieldFactKindLabel BuiltinMetadata.CompactImmutableFieldRef
    let immutableSmi = BuiltinMetadata.fSharpCompactFieldFactKindLabel BuiltinMetadata.CompactImmutableFieldSmi
    label = immutableRef || label = immutableSmi

let private clearVolatileCompactFieldFacts state =
    { state with
        Fields =
            state.Fields
            |> Map.filter (fun (_, _, kind) _ -> isImmutableCompactFieldFactLabel kind) }

let private compactFieldForwardPreservesFacts prim =
    match prim with
    | LOp _
    | LJsOp _
    | LIntrinsic _ -> true
    | BuiltinName name ->
        BuiltinMetadata.preservesCompactFieldFactsBuiltinName name
    | _ -> false

let private compactFieldFactKind =
    BuiltinMetadata.tryFSharpCompactFieldFactKind
    >> Option.map BuiltinMetadata.fSharpCompactFieldFactKindLabel

let private compactFieldGetBuiltin =
    BuiltinMetadata.isFSharpCompactFieldGetBuiltinName

let private compactFieldSetBuiltin =
    BuiltinMetadata.isFSharpCompactFieldSetBuiltinName

let private compactFieldFactKindIsImmutable kind =
    isImmutableCompactFieldFactLabel kind

let private optimizeLinearCompactFieldForwarding (prog: LProgram) =
    if not (linearCompactFieldForwardEnabled()) then
        prog, emptyLinearCompactFieldForwardStats
    else
        let mutable stats = emptyLinearCompactFieldForwardStats
        let bumpForwarded () =
            stats <- { stats with GetsForwarded = stats.GetsForwarded + 1L }
        let bumpCached () =
            stats <- { stats with GetsCached = stats.GetsCached + 1L }
        let bumpDup () =
            stats <- { stats with ValueDupsInserted = stats.ValueDupsInserted + 1L }
        let freshCopy prefix id =
            let id' = linearFieldForwardFreshName (prefix + Ident.name id)
            FrameState.copy id' id
            id'

        let rec willReadCompactFieldBeforeKill state root slot kind expr =
            match expr with
            | LLetVal(alias, LVar source, body) ->
                willReadCompactFieldBeforeKill (bindCompactAlias source alias state) root slot kind body
            | LLetVal(_, _, body) ->
                willReadCompactFieldBeforeKill state root slot kind body
            | LLetDup(alias1, alias2, LVar source, body) ->
                let state' = bindCompactAliases source [alias1; alias2] state
                willReadCompactFieldBeforeKill state' root slot kind body
            | LLetDup(_, _, _, body)
            | LDrop(_, body) ->
                willReadCompactFieldBeforeKill state root slot kind body
            | LLetPrim(_, BuiltinName name, [LVar obj; LConst slot'], _) when compactFieldGetBuiltin name ->
                slot' = slot
                && compactFieldRoot state obj = root
                && (compactFieldFactKind name |> Option.defaultValue "ref") = kind
            | LLetPrim(_, BuiltinName setBuiltin, [LVar obj; LConst slot'; _], body) when compactFieldSetBuiltin setBuiltin ->
                if slot' = slot && compactFieldRoot state obj = root then
                    false
                else
                    willReadCompactFieldBeforeKill state root slot kind body
            | LLetPrim(_, prim, _, body) when compactFieldForwardPreservesFacts prim || compactFieldFactKindIsImmutable kind ->
                willReadCompactFieldBeforeKill state root slot kind body
            | LCall(_, _, _, body)
            | LCallIndirect(_, _, _, body)
            | LJsCall(_, _, _, body)
            | LJsCallIndirect(_, _, _, body)
            | LJsClosureCall(_, _, _, body)
            | LInternalClosureCall(_, _, _, body)
            | LFSharpClosureCall(_, _, _, body) when compactFieldFactKindIsImmutable kind ->
                willReadCompactFieldBeforeKill state root slot kind body
            | LIfJsBool(_, thn, els)
            | LIfRawBool(_, thn, els) when compactFieldFactKindIsImmutable kind ->
                willReadCompactFieldBeforeKill state root slot kind thn
                || willReadCompactFieldBeforeKill state root slot kind els
            | LCall _
            | LCallIndirect _
            | LJsCall _
            | LJsCallIndirect _
            | LJsClosureCall _
            | LInternalClosureCall _
            | LFSharpClosureCall _
            | LIfJsBool _
            | LIfRawBool _ ->
                false
            | LLetPrim _
            | LLetLoad _
            | LStore _
            | LLetAllocBox _
            | LLetLoadBox _
            | LStoreBox _
            | LLetMakeClosure _
            | LLetEnvGet _
            | LLetJsPropGet _
            | LJsPropSet _
            | LLetJsPropGetDyn _
            | LJsPropSetDyn _
            | LLetJsArrayGet _
            | LJsArraySet _
            | LLetJsNewArray _
            | LLetJsNewObject _
            | LLetFuncAddr _
            | LLetICGet _
            | LPushCatch _
            | LPopCatch _
            | LLetAwait _
            | LLetCont _
            | LTry _
            | LAppCont _
            | LThrow _
            | LRethrow _
            | LHalt _ ->
                false

        let rec rewrite state expr =
            match expr with
            | LLetVal(alias, LVar source, body) ->
                LLetVal(alias, LVar source, rewrite (bindCompactAlias source alias state) body)
            | LLetVal(var, value, body) ->
                LLetVal(var, value, rewrite state body)
            | LLetDup(alias1, alias2, LVar source, body) ->
                let state' = bindCompactAliases source [alias1; alias2] state
                LLetDup(alias1, alias2, LVar source, rewrite state' body)
            | LLetDup(var1, var2, source, body) ->
                LLetDup(var1, var2, source, rewrite state body)
            | LLetPrim(var, (BuiltinName setBuiltin as prim), [LVar obj; LConst slot; value], body) when compactFieldSetBuiltin setBuiltin ->
                let root = compactFieldRoot state obj
                let kind = compactFieldFactKind setBuiltin |> Option.defaultValue "smi"
                let key = (root, slot, kind)
                match value with
                | LConst _ ->
                    let fields = Map.add key value state.Fields
                    LLetPrim(var, prim, [LVar obj; LConst slot; value], rewrite { state with Fields = fields } body)
                | LVar valueId when willReadCompactFieldBeforeKill state root slot kind body ->
                    let storeId = freshCopy "fieldStore_" valueId
                    let forwardId = freshCopy "fieldForward_" valueId
                    let fields = Map.add key (LVar forwardId) state.Fields
                    bumpDup()
                    LLetDup(
                        storeId,
                        forwardId,
                        LVar valueId,
                        LLetPrim(
                            var,
                            prim,
                            [LVar obj; LConst slot; LVar storeId],
                            rewrite { state with Fields = fields } body))
                | LVar _ ->
                    let fields = Map.remove key state.Fields
                    LLetPrim(var, prim, [LVar obj; LConst slot; value], rewrite { state with Fields = fields } body)
            | LLetPrim(var, BuiltinName getBuiltin, [LVar obj; LConst slot], body) when compactFieldGetBuiltin getBuiltin ->
                let root = compactFieldRoot state obj
                let kind = compactFieldFactKind getBuiltin |> Option.defaultValue "ref"
                let key = (root, slot, kind)
                match Map.tryFind key state.Fields with
                | Some (LConst _ as value) ->
                    bumpForwarded()
                    LDrop(obj, LLetVal(var, value, rewrite state body))
                | Some (LVar valueId) ->
                    bumpForwarded()
                    if willReadCompactFieldBeforeKill state root slot kind body then
                        let useId = freshCopy "fieldUse_" valueId
                        let nextId = freshCopy "fieldNext_" valueId
                        let fields = Map.add key (LVar nextId) state.Fields
                        bumpDup()
                        LLetDup(
                            useId,
                            nextId,
                            LVar valueId,
                            LDrop(obj, LLetVal(var, LVar useId, rewrite { state with Fields = fields } body)))
                    else
                        let fields = Map.remove key state.Fields
                        LDrop(obj, LLetVal(var, LVar valueId, rewrite { state with Fields = fields } body))
                | None ->
                    if willReadCompactFieldBeforeKill state root slot kind body then
                        let loadId = freshCopy "fieldLoad_" var
                        let cacheId = freshCopy "fieldCache_" var
                        let fields = Map.add key (LVar cacheId) state.Fields
                        bumpCached()
                        bumpDup()
                        LLetPrim(
                            loadId,
                            fsharpBuiltin getBuiltin,
                            [LVar obj; LConst slot],
                            LLetDup(var, cacheId, LVar loadId, rewrite { state with Fields = fields } body))
                    else
                        LLetPrim(var, fsharpBuiltin getBuiltin, [LVar obj; LConst slot], rewrite state body)
            | LLetPrim(var, prim, args, body) ->
                let state' =
                    if compactFieldForwardPreservesFacts prim then state
                    else clearVolatileCompactFieldFacts state
                LLetPrim(var, prim, args, rewrite state' body)
            | LDrop(var, body) ->
                LDrop(var, rewrite state body)
            | LLetLoad(var, width, ptr, body) ->
                LLetLoad(var, width, ptr, rewrite (clearCompactFieldFacts state) body)
            | LStore(width, ptr, value, body) ->
                LStore(width, ptr, value, rewrite (clearCompactFieldFacts state) body)
            | LLetAllocBox(var, initial, body) ->
                LLetAllocBox(var, initial, rewrite (clearCompactFieldFacts state) body)
            | LLetLoadBox(var, box, body) ->
                LLetLoadBox(var, box, rewrite (clearCompactFieldFacts state) body)
            | LStoreBox(box, value, body) ->
                LStoreBox(box, value, rewrite (clearCompactFieldFacts state) body)
            | LLetMakeClosure(var, funcName, captures, body) ->
                LLetMakeClosure(var, funcName, captures, rewrite (clearCompactFieldFacts state) body)
            | LLetEnvGet(var, env, slot, body) ->
                LLetEnvGet(var, env, slot, rewrite (clearCompactFieldFacts state) body)
            | LLetJsPropGet(var, obj, prop, body) ->
                LLetJsPropGet(var, obj, prop, rewrite (clearCompactFieldFacts state) body)
            | LJsPropSet(obj, prop, value, body) ->
                LJsPropSet(obj, prop, value, rewrite (clearCompactFieldFacts state) body)
            | LLetJsPropGetDyn(var, obj, key, body) ->
                LLetJsPropGetDyn(var, obj, key, rewrite (clearCompactFieldFacts state) body)
            | LJsPropSetDyn(obj, key, value, body) ->
                LJsPropSetDyn(obj, key, value, rewrite (clearCompactFieldFacts state) body)
            | LLetJsArrayGet(var, arr, idx, body) ->
                LLetJsArrayGet(var, arr, idx, rewrite (clearCompactFieldFacts state) body)
            | LJsArraySet(arr, idx, value, body) ->
                LJsArraySet(arr, idx, value, rewrite (clearCompactFieldFacts state) body)
            | LLetJsNewArray(var, elems, body) ->
                LLetJsNewArray(var, elems, rewrite (clearCompactFieldFacts state) body)
            | LLetJsNewObject(var, props, body) ->
                LLetJsNewObject(var, props, rewrite (clearCompactFieldFacts state) body)
            | LLetFuncAddr(var, funcName, body) ->
                LLetFuncAddr(var, funcName, rewrite (clearCompactFieldFacts state) body)
            | LLetICGet(var, obj, propHash, icDataAddr, body) ->
                LLetICGet(var, obj, propHash, icDataAddr, rewrite (clearCompactFieldFacts state) body)
            | LPushCatch(handler, body) ->
                LPushCatch(handler, rewrite (clearCompactFieldFacts state) body)
            | LPopCatch body ->
                LPopCatch(rewrite (clearCompactFieldFacts state) body)
            | LLetAwait(var, promise, asyncPromise, resumeCont, resumeBody) ->
                LLetAwait(var, promise, asyncPromise, resumeCont, rewrite emptyCompactFieldForwardState resumeBody)
            | LJsCall(var, func, args, body) ->
                LJsCall(var, func, args, rewrite (clearCompactFieldFacts state) body)
            | LJsCallIndirect(var, addr, args, body) ->
                LJsCallIndirect(var, addr, args, rewrite (clearCompactFieldFacts state) body)
            | LJsClosureCall(var, closure, args, body) ->
                LJsClosureCall(var, closure, args, rewrite (clearVolatileCompactFieldFacts state) body)
            | LLetCont(name, pars, kind, contBody, body) ->
                LLetCont(name, pars, kind, rewrite emptyCompactFieldForwardState contBody, rewrite (clearCompactFieldFacts state) body)
            | LIfJsBool(cond, thn, els)
            | LIfRawBool(cond, thn, els) ->
                let raw = match expr with LIfRawBool _ -> true | _ -> false
                let state' = clearVolatileCompactFieldFacts state
                let branchExpr =
                    if Map.isEmpty state'.Fields then
                        rebuildIfLike raw cond (rewrite state' thn) (rewrite state' els)
                    else
                        let folder (thnFields, elsFields, wrappers) (key, value) =
                            let root, slot, kind = key
                            match value with
                            | LConst _ ->
                                thnFields, elsFields, wrappers
                            | LVar valueId ->
                                let thnNeeds = willReadCompactFieldBeforeKill state' root slot kind thn
                                let elsNeeds = willReadCompactFieldBeforeKill state' root slot kind els
                                match thnNeeds, elsNeeds with
                                | true, true ->
                                    let thnId = freshCopy "fieldThen_" valueId
                                    let elsId = freshCopy "fieldElse_" valueId
                                    bumpDup()
                                    Map.add key (LVar thnId) thnFields,
                                    Map.add key (LVar elsId) elsFields,
                                    ((fun body -> LLetDup(thnId, elsId, LVar valueId, body)) :: wrappers)
                                | true, false ->
                                    Map.add key (LVar valueId) thnFields,
                                    Map.remove key elsFields,
                                    wrappers
                                | false, true ->
                                    Map.remove key thnFields,
                                    Map.add key (LVar valueId) elsFields,
                                    wrappers
                                | false, false ->
                                    Map.remove key thnFields,
                                    Map.remove key elsFields,
                                    ((fun body -> LDrop(valueId, body)) :: wrappers)

                        let thnFields, elsFields, wrappers =
                            state'.Fields
                            |> Map.toList
                            |> List.fold folder (state'.Fields, state'.Fields, [])

                        let thnState = { state' with Fields = thnFields }
                        let elsState = { state' with Fields = elsFields }
                        let inner = rebuildIfLike raw cond (rewrite thnState thn) (rewrite elsState els)
                        wrappers |> List.fold (fun acc wrapper -> wrapper acc) inner
                branchExpr
            | LCall(var, func, args, body) ->
                LCall(var, func, args, rewrite (clearVolatileCompactFieldFacts state) body)
            | LCallIndirect(var, addr, args, body) ->
                LCallIndirect(var, addr, args, rewrite (clearVolatileCompactFieldFacts state) body)
            | LJsClosureCall(var, closure, args, body) ->
                LJsClosureCall(var, closure, args, rewrite (clearVolatileCompactFieldFacts state) body)
            | LInternalClosureCall(var, closure, args, body) ->
                LInternalClosureCall(var, closure, args, rewrite (clearVolatileCompactFieldFacts state) body)
            | LFSharpClosureCall(var, closure, args, body) ->
                LFSharpClosureCall(var, closure, args, rewrite (clearVolatileCompactFieldFacts state) body)
            | LTry(body, catches, catchAll) ->
                LTry(
                    rewrite emptyCompactFieldForwardState body,
                    catches |> List.map (fun (tag, pars, handler) -> tag, pars, rewrite emptyCompactFieldForwardState handler),
                    catchAll |> Option.map (rewrite emptyCompactFieldForwardState))
            | LAppCont _
            | LThrow _
            | LRethrow _
            | LHalt _ ->
                expr

        let functions =
            prog.Functions
            |> List.map (fun f -> { f with Body = rewrite emptyCompactFieldForwardState f.Body })
        let main = rewrite emptyCompactFieldForwardState prog.Main
        { Functions = functions; Main = main }, stats

type AwaitResumeInfo = {
    EnclosingFunction: Ident option
    ContName: Ident
    ContParams: Ident list
    CanonicalSiteId: int option
    CanonicalSiteOrdinal: int option
    AwaitResultVar: Ident option
    AwaitResultUsed: bool
    AwaitPromiseVar: Ident option
    AwaitPendingOrigin: FrameSlotOrigin option
    AwaitResumeOrigin: FrameSlotOrigin option
    AwaitEvalStack: FrameSlotOrigin list
    AwaitControlStack: FrameSlotOrigin list
    RejectedContName: Ident option
    RejectedControlOrigin: FrameSlotOrigin option
    AsyncPromise: Ident option
    ResumeCont: Ident option
    FreeVars: Ident list
    ResumeBodyFreeVars: Ident list
    ResumeEnvSlots: int list
    EnvBindings: (Ident * int) list
    ClosureCaptures: Ident list
    ClosureCaptureValues: LValue list
    // Placeholder for the OSR frame-state migration. These origins are still
    // mostly unknown until B3 safepoints export their abstract frame slots, but
    // the metadata shape is now present so callers stop treating source names as
    // the OSR contract.
    ClosureCaptureOrigins: FrameSlotOrigin list
    ClosureCaptureDescriptors: FrameState.ContinuationCaptureDescriptor list
    HasEnvParam: bool
}

let private valueVars = function
    | LVar id -> Set.singleton id
    | LConst _ -> Set.empty

let private originOfLValue = function
    | LConst bits -> FrameConst bits
    | LVar id -> FrameState.getOrUnknown id

let private bindIfMissing (id: Ident) (origin: FrameSlotOrigin) =
    match FrameState.tryGet id, origin with
    | Some (FrameUnknown _), FrameUnknown _ -> ()
    | Some (FrameUnknown _), _ -> FrameState.set id origin
    | Some _ , _ -> ()
    | None, _ -> FrameState.set id origin

let private bindJsResultIfMissing (id: Ident) (kind: FrameResultKind) =
    match FrameState.tryGet id with
    | Some (FrameUnknown _) ->
        match FrameState.tryTakeJsResultOriginKind kind with
        | Some origin -> FrameState.set id origin
        | None -> ()
    | Some _ -> ()
    | None ->
        match FrameState.tryTakeJsResultOriginKind kind with
        | Some origin -> FrameState.set id origin
        | None -> FrameState.set id (FrameUnknown(Ident.toLabel id))

let private valuesVars values = values |> List.map valueVars |> Set.unionMany

let private collectContLiveParamSets (prog: LProgram) =
    let live = System.Collections.Generic.Dictionary<Ident, Ident list * Set<Ident>>()
    let rec walk = function
        | LLetCont(name, pars, _, contBody, body) ->
            live.[name] <- (pars, Set.intersect (Set.ofList pars) (freeVarsL contBody))
            walk contBody; walk body
        | LLetVal(_, _, body)
        | LLetPrim(_, _, _, body)
        | LLetDup(_, _, _, body)
        | LDrop(_, body)
        | LLetLoad(_, _, _, body)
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
        | LLetJsArrayGet(_, _, _, body)
        | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body)
        | LLetICGet(_, _, _, _, body)
        | LPushCatch(_, body)
        | LPopCatch body
        | LLetAwait(_, _, _, _, body)
        | LCall(_, _, _, body)
        | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body)
        | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body)
        | LFSharpClosureCall(_, _, _, body) -> walk body
        | LIfJsBool(_, thn, els)
        | LIfRawBool(_, thn, els) -> walk thn; walk els
        | LTry(body, catches, catchAll) -> walk body; for (_, _, h) in catches do walk h; catchAll |> Option.iter walk
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> ()
    for f in prog.Functions do walk f.Body
    walk prog.Main
    live |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq

let private meaningfulValueUses (liveParams: Map<Ident, Ident list * Set<Ident>>) (expr: LExpr) =
    let rec loop e =
        match e with
        | LLetVal(var, value, body) -> Set.union (valueVars value) (Set.remove var (loop body))
        | LLetPrim(var, _, args, body) -> Set.union (valuesVars args) (Set.remove var (loop body))
        | LLetDup(var1, var2, _, body) -> loop body |> Set.remove var1 |> Set.remove var2
        | LDrop(_, body) -> loop body
        | LLetLoad(var, _, ptr, body) -> Set.union (valueVars ptr) (Set.remove var (loop body))
        | LStore(_, ptr, value, body) -> Set.unionMany [valueVars ptr; valueVars value; loop body]
        | LLetAllocBox(var, initial, body) -> Set.union (valueVars initial) (Set.remove var (loop body))
        | LLetLoadBox(var, box, body) -> Set.union (valueVars box) (Set.remove var (loop body))
        | LStoreBox(box, value, body) -> Set.unionMany [valueVars box; valueVars value; loop body]
        | LLetMakeClosure(var, _, captures, body) -> Set.union (valuesVars captures) (Set.remove var (loop body))
        | LLetEnvGet(var, env, _, body) -> Set.add env (Set.remove var (loop body))
        | LLetJsPropGet(var, obj, _, body) -> Set.union (valueVars obj) (Set.remove var (loop body))
        | LJsPropSet(obj, _, value, body) -> Set.unionMany [valueVars obj; valueVars value; loop body]
        | LLetJsPropGetDyn(var, obj, key, body) -> Set.unionMany [valueVars obj; valueVars key; Set.remove var (loop body)]
        | LJsPropSetDyn(obj, key, value, body) -> Set.unionMany [valueVars obj; valueVars key; valueVars value; loop body]
        | LLetJsArrayGet(var, arr, idx, body) -> Set.unionMany [valueVars arr; valueVars idx; Set.remove var (loop body)]
        | LJsArraySet(arr, idx, value, body) -> Set.unionMany [valueVars arr; valueVars idx; valueVars value; loop body]
        | LLetJsNewArray(var, elems, body) -> Set.union (valuesVars elems) (Set.remove var (loop body))
        | LLetJsNewObject(var, props, body) -> Set.union (props |> List.map snd |> valuesVars) (Set.remove var (loop body))
        | LLetFuncAddr(var, _, body) -> Set.remove var (loop body)
        | LLetICGet(var, obj, _, _, body) -> Set.union (valueVars obj) (Set.remove var (loop body))
        | LLetAwait(var, promise, asyncPromise, resumeCont, resumeBody) -> Set.unionMany [valueVars promise; Set.ofList [asyncPromise; resumeCont]; Set.remove var (loop resumeBody)]
        | LPushCatch(handler, body) -> Set.add handler (loop body)
        | LPopCatch body -> loop body
        | LLetCont(name, pars, _, contBody, body) ->
            let contUses = pars |> List.fold (fun s p -> Set.remove p s) (loop contBody) |> Set.remove name
            Set.union contUses (loop body)
        | LAppCont(cont, args) ->
            match Map.tryFind cont liveParams with
            | Some (pars, live) ->
                args
                |> List.mapi (fun i a -> i, a)
                |> List.choose (fun (i, a) ->
                    match List.tryItem i pars with
                    | Some p when not (Set.contains p live) -> None
                    | _ -> Some a)
                |> valuesVars
            | None -> valuesVars args
        | LIfJsBool(cond, thn, els)
        | LIfRawBool(cond, thn, els) -> Set.unionMany [valueVars cond; loop thn; loop els]
        | LCall(var, _, args, body) -> Set.union (valuesVars args) (Set.remove var (loop body))
        | LJsCall(var, _, args, body) -> Set.union (valuesVars args) (Set.remove var (loop body))
        | LCallIndirect(var, addr, args, body) -> Set.unionMany [valueVars addr; valuesVars args; Set.remove var (loop body)]
        | LJsCallIndirect(var, addr, args, body) -> Set.unionMany [valueVars addr; valuesVars args; Set.remove var (loop body)]
        | LJsClosureCall(var, closure, args, body) ->
            Set.unionMany [valueVars closure; valuesVars args; Set.remove var (loop body)]
        | LInternalClosureCall(var, closure, args, body) ->
            let argUses =
                match closure with
                | LVar cont ->
                    match Map.tryFind cont liveParams with
                    | Some (pars, live) ->
                        // Internal closure calls carry user args only. Escaping/lifted
                        // continuations may have an implicit env param supplied by the
                        // closure object, so args[0] maps to params[1] when params[0] is env.
                        let callPars =
                            match pars with
                            | p :: rest when isEnvParam p -> rest
                            | _ -> pars
                        args
                        |> List.mapi (fun i a -> i, a)
                        |> List.choose (fun (i, a) ->
                            match List.tryItem i callPars with
                            | Some p when not (Set.contains p live) -> None
                            | _ -> Some a)
                        |> valuesVars
                    | None -> valuesVars args
                | _ -> valuesVars args
            Set.unionMany [valueVars closure; argUses; Set.remove var (loop body)]
        | LFSharpClosureCall(var, closure, args, body) ->
            Set.unionMany [valueVars closure; valuesVars args; Set.remove var (loop body)]
        | LTry(body, catches, catchAll) ->
            Set.unionMany ([loop body] @ (catches |> List.map (fun (_, _, h) -> loop h)) @ [catchAll |> Option.map loop |> Option.defaultValue Set.empty])
        | LThrow(_, payload) -> valuesVars payload
        | LRethrow _ -> Set.empty
        | LHalt v -> valueVars v
    loop expr

let private tryFindClosureCaptureValuesInExpr (name: Ident) (e: LExpr) : LValue list option =
    let rec loop = function
        | LLetMakeClosure(var, funcName, captures, _) when var = name && funcName = name ->
            Some captures
        | LLetVal(_, _, body)
        | LLetPrim(_, _, _, body)
        | LLetDup(_, _, _, body)
        | LDrop(_, body)
        | LLetLoad(_, _, _, body)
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
        | LLetJsArrayGet(_, _, _, body)
        | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body)
        | LLetICGet(_, _, _, _, body)
        | LPushCatch(_, body)
        | LPopCatch body
        | LLetAwait(_, _, _, _, body)
        | LCall(_, _, _, body)
        | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body)
        | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body)
        | LFSharpClosureCall(_, _, _, body) -> loop body
        | LIfJsBool(_, thn, els)
        | LIfRawBool(_, thn, els) -> match loop thn with Some x -> Some x | None -> loop els
        | LTry(body, catches, catchAll) ->
            match loop body with
            | Some x -> Some x
            | None -> catches |> List.tryPick (fun (_, _, h) -> loop h) |> Option.orElseWith (fun () -> catchAll |> Option.bind loop)
        | LLetCont(_, _, _, contBody, body) -> match loop contBody with Some x -> Some x | None -> loop body
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> None
    loop e

let tryFindClosureCaptureValues (name: Ident) (prog: LProgram) : LValue list option =
    prog.Functions
    |> List.tryPick (fun f -> tryFindClosureCaptureValuesInExpr name f.Body)
    |> Option.orElseWith (fun () -> tryFindClosureCaptureValuesInExpr name prog.Main)

let tryFindFunctionClosureCaptureValues (funcName: Ident) (prog: LProgram) : LValue list option =
    let rec loop = function
        | LLetMakeClosure(_, targetFuncName, captures, _) when targetFuncName = funcName ->
            Some captures
        | LLetVal(_, _, body)
        | LLetPrim(_, _, _, body)
        | LLetDup(_, _, _, body)
        | LDrop(_, body)
        | LLetLoad(_, _, _, body)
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
        | LLetJsArrayGet(_, _, _, body)
        | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body)
        | LLetICGet(_, _, _, _, body)
        | LPushCatch(_, body)
        | LPopCatch body
        | LLetAwait(_, _, _, _, body)
        | LCall(_, _, _, body)
        | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body)
        | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body)
        | LFSharpClosureCall(_, _, _, body) -> loop body
        | LIfJsBool(_, thn, els)
        | LIfRawBool(_, thn, els) -> match loop thn with Some x -> Some x | None -> loop els
        | LTry(body, catches, catchAll) ->
            match loop body with
            | Some x -> Some x
            | None -> catches |> List.tryPick (fun (_, _, h) -> loop h) |> Option.orElseWith (fun () -> catchAll |> Option.bind loop)
        | LLetCont(_, _, _, contBody, body) -> match loop contBody with Some x -> Some x | None -> loop body
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> None
    prog.Functions
    |> List.tryPick (fun f -> loop f.Body)
    |> Option.orElseWith (fun () -> loop prog.Main)

type ContinuationCaptureInfo = {
    Values: LValue list
    Labels: string list
    Descriptors: FrameState.ContinuationCaptureDescriptor list
}

let propagateLinearFrameOrigins (prog: LProgram) =
    let originOfValue = function
        | LConst bits -> FrameConst bits
        | LVar id -> FrameState.getOrUnknown id
    let bindJsResult id kind =
        match FrameState.tryGet id with
        | Some (FrameUnknown _) | None ->
            match FrameState.tryTakeJsResultOriginKind kind with
            | Some origin -> FrameState.set id origin
            | None -> ()
        | Some _ -> ()
    let bindIfUnknown id origin =
        match FrameState.tryGet id, origin with
        | Some (FrameUnknown _), FrameUnknown _ -> ()
        | Some (FrameUnknown _), _ -> FrameState.set id origin
        | Some _, _ -> ()
        | None, FrameUnknown _ -> ()
        | None, _ -> FrameState.set id origin
    let rec walk contParams expr =
        match expr with
        | LLetVal(var, value, body) ->
            bindIfUnknown var (originOfValue value)
            walk contParams body
        | LLetDup(_, copy, value, body) ->
            bindIfUnknown copy (originOfValue value)
            walk contParams body
        | LLetAllocBox(var, initial, body) ->
            bindIfUnknown var (FrameBox(Ident.toLabel var, originOfValue initial))
            walk contParams body
        | LLetFuncAddr(var, funcName, body) ->
            bindIfUnknown var (FrameLocal(Ident.name funcName))
            walk contParams body
        | LLetJsPropGet(var, obj, prop, body) ->
            let origin =
                match originOfValue obj with
                | FrameGlobalThis
                | FrameEnvSlot 1 -> FrameLocal prop
                | baseOrigin -> FrameProperty(baseOrigin, prop)
            bindIfUnknown var origin
            walk contParams body
        | LLetJsPropGetDyn(var, _, _, body) ->
            bindJsResult var ResultPropGetDyn
            walk contParams body
        | LLetJsArrayGet(var, _, _, body) ->
            bindJsResult var ResultArrayGet
            walk contParams body
        | LLetJsNewArray(var, _, body) ->
            bindJsResult var ResultNewArray
            walk contParams body
        | LLetJsNewObject(var, _, body) ->
            bindJsResult var ResultNewObject
            walk contParams body
        | LLetCont(name, pars, _, contBody, body) ->
            let contParamsForBody = Map.add name pars contParams
            walk contParamsForBody body
            walk contParamsForBody contBody
        | LAppCont(k, args) ->
            match Map.tryFind k contParams with
            | Some pars -> (pars, args) ||> List.iter2 (fun p a -> bindIfUnknown p (originOfValue a))
            | None -> ()
        | LLetMakeClosure(var, funcName, captures, body) ->
            bindIfUnknown var (FrameClosure(Ident.toLabel funcName, captures |> List.map originOfValue))
            walk contParams body
        | LLetPrim(_, _, _, body)
        | LDrop(_, body)
        | LLetLoad(_, _, _, body)
        | LStore(_, _, _, body)
        | LLetLoadBox(_, _, body)
        | LStoreBox(_, _, body)
        | LLetEnvGet(_, _, _, body)
        | LJsPropSet(_, _, _, body)
        | LJsPropSetDyn(_, _, _, body)
        | LJsArraySet(_, _, _, body)
        | LLetICGet(_, _, _, _, body)
        | LPushCatch(_, body)
        | LPopCatch body
        | LLetAwait(_, _, _, _, body) -> walk contParams body
        | LCall(var, _, _, body)
        | LCallIndirect(var, _, _, body)
        | LJsCall(var, _, _, body)
        | LJsCallIndirect(var, _, _, body)
        | LJsClosureCall(var, _, _, body)
        | LInternalClosureCall(var, _, _, body)
        | LFSharpClosureCall(var, _, _, body) ->
            bindJsResult var ResultCall
            walk contParams body
        | LIfJsBool(_, thn, els)
        | LIfRawBool(_, thn, els) -> walk contParams thn; walk contParams els
        | LTry(body, catches, catchAll) ->
            walk contParams body
            catches |> List.iter (fun (_, _, h) -> walk contParams h)
            catchAll |> Option.iter (walk contParams)
        | LThrow _ | LRethrow _ | LHalt _ -> ()
    prog.Functions |> List.iter (fun f -> walk Map.empty f.Body)
    walk Map.empty prog.Main

let private collectLinearityEnvParams (prog: LProgram) =
    let rec walk acc = function
        | LLetEnvGet(_, env, _, body) -> walk (Set.add env acc) body
        | LLetVal(_, _, body)
        | LLetPrim(_, _, _, body)
        | LLetDup(_, _, _, body)
        | LDrop(_, body)
        | LLetLoad(_, _, _, body)
        | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body)
        | LLetLoadBox(_, _, body)
        | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body)
        | LLetJsPropGet(_, _, _, body)
        | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body)
        | LJsPropSetDyn(_, _, _, body)
        | LLetJsArrayGet(_, _, _, body)
        | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body)
        | LLetICGet(_, _, _, _, body)
        | LLetAwait(_, _, _, _, body)
        | LCall(_, _, _, body)
        | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body)
        | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body)
        | LFSharpClosureCall(_, _, _, body) -> walk acc body
        | LPushCatch(_, body)
        | LPopCatch body -> walk acc body
        | LLetCont(_, _, _, contBody, body) -> walk (walk acc body) contBody
        | LIfJsBool(_, thn, els)
        | LIfRawBool(_, thn, els) -> walk (walk acc thn) els
        | LTry(body, catches, catchAll) ->
            let acc = walk acc body
            let acc = catches |> List.fold (fun a (_, _, h) -> walk a h) acc
            catchAll |> Option.map (walk acc) |> Option.defaultValue acc
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> acc
    let acc = prog.Functions |> List.fold (fun a f -> walk a f.Body) Set.empty
    walk acc prog.Main

let describeCaptureValuesWithOrigins (values: LValue list) (priorOrigins: Map<string, FrameSlotOrigin>) : ContinuationCaptureInfo =
    let originOfValue = function
        | LConst bits -> FrameConst bits
        | LVar id ->
            let label = Ident.toLabel id
            let origin = FrameState.getOrUnknown id
            priorOrigins
            |> Map.tryFind label
            |> Option.defaultValue origin
    let labels = values |> List.map (function LVar id -> Ident.toLabel id | LConst bits -> sprintf "#const:0x%X" (uint64 bits))
    let descriptors = values |> List.mapi (fun i value -> { FrameState.Index = i; FrameState.Origin = originOfValue value })
    { Values = values; Labels = labels; Descriptors = descriptors }

let describeContinuationCapturesWithOrigins (name: Ident) (priorOrigins: Map<string, FrameSlotOrigin>) (prog: LProgram) : ContinuationCaptureInfo option =
    let envParams = collectLinearityEnvParams prog
    let priorOrigins =
        envParams
        |> Set.fold (fun acc id -> Map.add (Ident.toLabel id) FrameEnv acc) priorOrigins
    tryFindClosureCaptureValues name prog
    |> Option.map (fun values -> describeCaptureValuesWithOrigins values priorOrigins)

let describeContinuationCaptures (name: Ident) (prog: LProgram) : ContinuationCaptureInfo option =
    describeContinuationCapturesWithOrigins name Map.empty prog

let private leadingEnvBindings (e: LExpr) : (Ident * int) list =
    let rec loop acc = function
        | LLetEnvGet(var, env, slot, body) -> loop ((var, slot) :: acc) body
        | other -> List.rev acc
    loop [] e

let private envSlotsReadFrom (envIds: Set<Ident>) (e: LExpr) : int list =
    let rec loop acc expr =
        match expr with
        | LLetVal(_, _, body)
        | LLetPrim(_, _, _, body)
        | LLetDup(_, _, _, body)
        | LDrop(_, body)
        | LLetLoad(_, _, _, body)
        | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body)
        | LLetLoadBox(_, _, body)
        | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body)
        | LLetJsPropGet(_, _, _, body)
        | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body)
        | LJsPropSetDyn(_, _, _, body)
        | LLetJsArrayGet(_, _, _, body)
        | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body)
        | LLetICGet(_, _, _, _, body)
        | LCall(_, _, _, body)
        | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body)
        | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body)
        | LFSharpClosureCall(_, _, _, body) ->
            loop acc body
        | LPushCatch(_, body)
        | LPopCatch body ->
            loop acc body
        | LLetEnvGet(_, env, slot, body) ->
            let acc = if Set.contains env envIds then Set.add slot acc else acc
            loop acc body
        | LLetAwait(_, _, _, _, body) ->
            loop acc body
        | LLetCont(_, _, _, contBody, body) ->
            loop (loop acc contBody) body
        | LIfJsBool(_, thn, els)
        | LIfRawBool(_, thn, els) ->
            loop (loop acc thn) els
        | LTry(body, catches, catchAll) ->
            let acc = loop acc body
            let acc = catches |> List.fold (fun a (_, _, h) -> loop a h) acc
            match catchAll with
            | Some h -> loop acc h
            | None -> acc
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ ->
            acc
    loop Set.empty e |> Set.toList |> List.sort

let rec private containsEnvGet (e: LExpr) : bool =
    match e with
    | LLetEnvGet _ -> true
    | LLetVal(_, _, body)
    | LLetPrim(_, _, _, body)
    | LLetDup(_, _, _, body)
    | LDrop(_, body)
    | LLetLoad(_, _, _, body)
    | LStore(_, _, _, body)
    | LLetAllocBox(_, _, body)
    | LLetLoadBox(_, _, body)
    | LStoreBox(_, _, body)
    | LLetMakeClosure(_, _, _, body)
    | LLetJsPropGet(_, _, _, body)
    | LJsPropSet(_, _, _, body)
    | LLetJsPropGetDyn(_, _, _, body)
    | LJsPropSetDyn(_, _, _, body)
    | LLetJsArrayGet(_, _, _, body)
    | LJsArraySet(_, _, _, body)
    | LLetJsNewArray(_, _, body)
    | LLetJsNewObject(_, _, body)
    | LLetFuncAddr(_, _, body)
    | LLetICGet(_, _, _, _, body)
    | LCall(_, _, _, body)
    | LCallIndirect(_, _, _, body)
    | LJsCall(_, _, _, body)
    | LJsCallIndirect(_, _, _, body)
    | LJsClosureCall(_, _, _, body)
    | LInternalClosureCall(_, _, _, body)
    | LFSharpClosureCall(_, _, _, body)
    | LPushCatch(_, body)
    | LPopCatch body
    | LLetCont(_, _, _, _, body) -> containsEnvGet body
    | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> false
    | LLetAwait(_, _, _, _, resumeBody) -> containsEnvGet resumeBody
    | LIfJsBool(_, thn, els)
    | LIfRawBool(_, thn, els) -> containsEnvGet thn || containsEnvGet els
    | LTry(body, catches, catchAll) ->
        containsEnvGet body
        || (catches |> List.exists (fun (_, _, h) -> containsEnvGet h))
        || (catchAll |> Option.exists containsEnvGet)

let private tryFindEnvId (expr: LExpr) : Ident option =
    let work = System.Collections.Generic.Stack<LExpr>()
    work.Push(expr)
    let mutable found = None
    while Option.isNone found && work.Count > 0 do
        match work.Pop() with
        | LLetEnvGet(_, env, _, body) ->
            found <- Some env
            work.Push(body)
        | LLetVal(_, _, body)
        | LLetPrim(_, _, _, body)
        | LLetDup(_, _, _, body)
        | LDrop(_, body)
        | LLetLoad(_, _, _, body)
        | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body)
        | LLetLoadBox(_, _, body)
        | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body)
        | LLetJsPropGet(_, _, _, body)
        | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body)
        | LJsPropSetDyn(_, _, _, body)
        | LLetJsArrayGet(_, _, _, body)
        | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body)
        | LLetICGet(_, _, _, _, body)
        | LLetAwait(_, _, _, _, body)
        | LCall(_, _, _, body)
        | LCallIndirect(_, _, _, body)
        | LJsCall(_, _, _, body)
        | LJsCallIndirect(_, _, _, body)
        | LJsClosureCall(_, _, _, body)
        | LInternalClosureCall(_, _, _, body)
        | LFSharpClosureCall(_, _, _, body) ->
            work.Push(body)
        | LPushCatch(_, body)
        | LPopCatch body ->
            work.Push(body)
        | LLetCont(_, _, _, contBody, body) ->
            work.Push(body)
            work.Push(contBody)
        | LIfJsBool(_, thn, els)
        | LIfRawBool(_, thn, els) ->
            work.Push(els)
            work.Push(thn)
        | LTry(body, catches, catchAll) ->
            work.Push(body)
            for (_, _, handler) in catches do work.Push(handler)
            catchAll |> Option.iter work.Push
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> ()
    found

let private repairEnvParamFromBody (pars: Ident list) (body: LExpr) =
    let hasThisParam, hasEnvParam = detectFunParams pars
    if hasEnvParam then
        pars, hasThisParam, hasEnvParam
    else
        match tryFindEnvId body with
        | None -> pars, hasThisParam, hasEnvParam
        | Some envParam ->
            FrameState.set envParam FrameEnv
            let pars' =
                if List.contains envParam pars then pars
                else
                    match pars with
                    | first :: rest when hasThisParam -> first :: envParam :: rest
                    | _ -> envParam :: pars
            let hasThisParam', hasEnvParam' = detectFunParams pars'
            pars', hasThisParam', hasEnvParam'

let rec private valueUses names = function
    | LVar v -> Set.contains v names
    | LConst _ -> false

let rec private exprUses names = function
    | LLetVal(_, x, body) -> valueUses names x || exprUses names body
    | LLetPrim(_, _, args, body) -> List.exists (valueUses names) args || exprUses names body
    | LLetDup(_, _, v, body) -> valueUses names v || exprUses names body
    | LDrop(v, body) -> Set.contains v names || exprUses names body
    | LLetLoad(_, _, p, body) -> valueUses names p || exprUses names body
    | LStore(_, p, v, body) -> valueUses names p || valueUses names v || exprUses names body
    | LLetAllocBox(_, init, body) -> valueUses names init || exprUses names body
    | LLetLoadBox(_, bx, body) -> valueUses names bx || exprUses names body
    | LStoreBox(bx, v, body) -> valueUses names bx || valueUses names v || exprUses names body
    | LLetMakeClosure(_, _, caps, body) -> List.exists (valueUses names) caps || exprUses names body
    | LLetEnvGet(_, env, _, body) -> Set.contains env names || exprUses names body
    | LLetJsPropGet(_, o, _, body) -> valueUses names o || exprUses names body
    | LJsPropSet(o, _, v, body) -> valueUses names o || valueUses names v || exprUses names body
    | LLetJsPropGetDyn(_, o, k, body) -> valueUses names o || valueUses names k || exprUses names body
    | LJsPropSetDyn(o, k, v, body) -> valueUses names o || valueUses names k || valueUses names v || exprUses names body
    | LLetJsArrayGet(_, a, i, body) -> valueUses names a || valueUses names i || exprUses names body
    | LJsArraySet(a, i, v, body) -> valueUses names a || valueUses names i || valueUses names v || exprUses names body
    | LLetJsNewArray(_, elems, body) -> List.exists (valueUses names) elems || exprUses names body
    | LLetJsNewObject(_, props, body) -> props |> List.exists (fun (_, v) -> valueUses names v) || exprUses names body
    | LLetFuncAddr(_, _, body) -> exprUses names body
    | LLetICGet(_, o, _, _, body) -> valueUses names o || exprUses names body
    | LLetAwait(_, p, ap, k, body) -> valueUses names p || Set.contains ap names || Set.contains k names || exprUses names body
    | LPushCatch(handler, body) -> Set.contains handler names || exprUses names body
    | LPopCatch body -> exprUses names body
    | LCall(_, f, args, body) -> Set.contains f names || List.exists (valueUses names) args || exprUses names body
    | LJsCall(_, f, args, body) -> Set.contains f names || List.exists (valueUses names) args || exprUses names body
    | LCallIndirect(_, f, args, body) -> valueUses names f || List.exists (valueUses names) args || exprUses names body
    | LJsCallIndirect(_, f, args, body) -> valueUses names f || List.exists (valueUses names) args || exprUses names body
    | LJsClosureCall(_, f, args, body)
    | LInternalClosureCall(_, f, args, body)
    | LFSharpClosureCall(_, f, args, body) -> valueUses names f || List.exists (valueUses names) args || exprUses names body
    | LIfJsBool(c, t, e)
    | LIfRawBool(c, t, e) -> valueUses names c || exprUses names t || exprUses names e
    | LTry(body, catches, catchAll) -> exprUses names body || (catches |> List.exists (fun (_, _, h) -> exprUses names h)) || (catchAll |> Option.exists (exprUses names))
    | LLetCont(_, ps, _, cb, body) -> exprUses (ps |> List.fold (fun acc p -> Set.remove p acc) names) cb || exprUses names body
    | LAppCont(_, args) -> List.exists (valueUses names) args
    | LThrow(_, args) -> List.exists (valueUses names) args
    | LRethrow _ -> false
    | LHalt v -> valueUses names v

let private tryPickOsrSearchChild visit = function
    | LLetVal(_, _, body)
    | LLetPrim(_, _, _, body)
    | LLetDup(_, _, _, body)
    | LDrop(_, body)
    | LLetLoad(_, _, _, body)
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
    | LLetJsArrayGet(_, _, _, body)
    | LJsArraySet(_, _, _, body)
    | LLetJsNewArray(_, _, body)
    | LLetJsNewObject(_, _, body)
    | LLetFuncAddr(_, _, body)
    | LLetICGet(_, _, _, _, body)
    | LPushCatch(_, body)
    | LPopCatch body
    | LLetAwait(_, _, _, _, body)
    | LCall(_, _, _, body)
    | LCallIndirect(_, _, _, body)
    | LJsCall(_, _, _, body)
    | LJsCallIndirect(_, _, _, body)
    | LJsClosureCall(_, _, _, body)
    | LInternalClosureCall(_, _, _, body)
    | LFSharpClosureCall(_, _, _, body) -> visit body
    | LIfJsBool(_, t, e)
    | LIfRawBool(_, t, e) -> visit t |> Option.orElseWith (fun () -> visit e)
    | LTry(body, catches, catchAll) ->
        visit body
        |> Option.orElseWith (fun () -> catches |> List.tryPick (fun (_, _, h) -> visit h))
        |> Option.orElseWith (fun () -> catchAll |> Option.bind visit)
    | LLetCont(_, _, _, contBody, body) -> visit body |> Option.orElseWith (fun () -> visit contBody)
    | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> None

let private tryMapOsrSearchChild visit = function
    | LLetVal(v, x, body) -> visit body |> Option.map (fun body' -> LLetVal(v, x, body'))
    | LLetPrim(v, p, args, body) -> visit body |> Option.map (fun body' -> LLetPrim(v, p, args, body'))
    | LLetDup(a, b, x, body) -> visit body |> Option.map (fun body' -> LLetDup(a, b, x, body'))
    | LDrop(v, body) -> visit body |> Option.map (fun body' -> LDrop(v, body'))
    | LLetLoad(v, w, p, body) -> visit body |> Option.map (fun body' -> LLetLoad(v, w, p, body'))
    | LStore(w, p, v, body) -> visit body |> Option.map (fun body' -> LStore(w, p, v, body'))
    | LLetAllocBox(v, init, body) -> visit body |> Option.map (fun body' -> LLetAllocBox(v, init, body'))
    | LLetLoadBox(v, bx, body) -> visit body |> Option.map (fun body' -> LLetLoadBox(v, bx, body'))
    | LStoreBox(bx, v, body) -> visit body |> Option.map (fun body' -> LStoreBox(bx, v, body'))
    | LLetMakeClosure(v, f, caps, body) -> visit body |> Option.map (fun body' -> LLetMakeClosure(v, f, caps, body'))
    | LLetEnvGet(v, env, slot, body) -> visit body |> Option.map (fun body' -> LLetEnvGet(v, env, slot, body'))
    | LLetJsPropGet(v, o, p, body) -> visit body |> Option.map (fun body' -> LLetJsPropGet(v, o, p, body'))
    | LJsPropSet(o, p, v, body) -> visit body |> Option.map (fun body' -> LJsPropSet(o, p, v, body'))
    | LLetJsPropGetDyn(v, o, k, body) -> visit body |> Option.map (fun body' -> LLetJsPropGetDyn(v, o, k, body'))
    | LJsPropSetDyn(o, k, v, body) -> visit body |> Option.map (fun body' -> LJsPropSetDyn(o, k, v, body'))
    | LLetJsArrayGet(v, a, i, body) -> visit body |> Option.map (fun body' -> LLetJsArrayGet(v, a, i, body'))
    | LJsArraySet(a, i, v, body) -> visit body |> Option.map (fun body' -> LJsArraySet(a, i, v, body'))
    | LLetJsNewArray(v, elems, body) -> visit body |> Option.map (fun body' -> LLetJsNewArray(v, elems, body'))
    | LLetJsNewObject(v, props, body) -> visit body |> Option.map (fun body' -> LLetJsNewObject(v, props, body'))
    | LLetFuncAddr(v, f, body) -> visit body |> Option.map (fun body' -> LLetFuncAddr(v, f, body'))
    | LLetICGet(v, o, h, ic, body) -> visit body |> Option.map (fun body' -> LLetICGet(v, o, h, ic, body'))
    | LPushCatch(handler, body) -> visit body |> Option.map (fun body' -> LPushCatch(handler, body'))
    | LPopCatch body -> visit body |> Option.map LPopCatch
    | LLetAwait(v, p, ap, k, body) -> visit body |> Option.map (fun body' -> LLetAwait(v, p, ap, k, body'))
    | LCall(v, f, args, body) -> visit body |> Option.map (fun body' -> LCall(v, f, args, body'))
    | LCallIndirect(v, f, args, body) -> visit body |> Option.map (fun body' -> LCallIndirect(v, f, args, body'))
    | LJsCall(v, f, args, body) -> visit body |> Option.map (fun body' -> LJsCall(v, f, args, body'))
    | LJsCallIndirect(v, f, args, body) -> visit body |> Option.map (fun body' -> LJsCallIndirect(v, f, args, body'))
    | LJsClosureCall(v, f, args, body) -> visit body |> Option.map (fun body' -> LJsClosureCall(v, f, args, body'))
    | LInternalClosureCall(v, f, args, body) -> visit body |> Option.map (fun body' -> LInternalClosureCall(v, f, args, body'))
    | LFSharpClosureCall(v, f, args, body) -> visit body |> Option.map (fun body' -> LFSharpClosureCall(v, f, args, body'))
    | LIfJsBool(c, t, e) ->
        match visit t with
        | Some t' -> Some(LIfJsBool(c, t', e))
        | None -> visit e |> Option.map (fun e' -> LIfJsBool(c, t, e'))
    | LIfRawBool(c, t, e) ->
        match visit t with
        | Some t' -> Some(LIfRawBool(c, t', e))
        | None -> visit e |> Option.map (fun e' -> LIfRawBool(c, t, e'))
    | LTry(body, catches, catchAll) ->
        match visit body with
        | Some body' -> Some(LTry(body', catches, catchAll))
        | None ->
            let mutable found = false
            let catches' =
                catches
                |> List.map (fun (tag, ps, h) ->
                    if found then tag, ps, h
                    else
                        match visit h with
                        | Some h' -> found <- true; tag, ps, h'
                        | None -> tag, ps, h)
            if found then Some(LTry(body, catches', catchAll))
            else catchAll |> Option.bind visit |> Option.map (fun h' -> LTry(body, catches, Some h'))
    | LLetCont(name, pars, kind, contBody, body) ->
        match visit body with
        | Some body' -> Some(LLetCont(name, pars, kind, contBody, body'))
        | None -> visit contBody |> Option.map (fun contBody' -> LLetCont(name, pars, kind, contBody', body))
    | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> None

let private mapOsrChildrenWithDepth visit depth = function
    | LLetVal(v, x, body) -> LLetVal(v, x, visit depth body)
    | LLetPrim(v, p, args, body) -> LLetPrim(v, p, args, visit depth body)
    | LLetDup(a, b, x, body) -> LLetDup(a, b, x, visit depth body)
    | LDrop(v, body) -> LDrop(v, visit depth body)
    | LLetLoad(v, w, p, body) -> LLetLoad(v, w, p, visit depth body)
    | LStore(w, p, v, body) -> LStore(w, p, v, visit depth body)
    | LLetAllocBox(v, init, body) -> LLetAllocBox(v, init, visit depth body)
    | LLetLoadBox(v, bx, body) -> LLetLoadBox(v, bx, visit depth body)
    | LStoreBox(bx, v, body) -> LStoreBox(bx, v, visit depth body)
    | LLetMakeClosure(v, f, caps, body) -> LLetMakeClosure(v, f, caps, visit depth body)
    | LLetEnvGet(v, env, slot, body) -> LLetEnvGet(v, env, slot, visit depth body)
    | LLetJsPropGet(v, o, p, body) -> LLetJsPropGet(v, o, p, visit depth body)
    | LJsPropSet(o, p, v, body) -> LJsPropSet(o, p, v, visit depth body)
    | LLetJsPropGetDyn(v, o, k, body) -> LLetJsPropGetDyn(v, o, k, visit depth body)
    | LJsPropSetDyn(o, k, v, body) -> LJsPropSetDyn(o, k, v, visit depth body)
    | LLetJsArrayGet(v, a, i, body) -> LLetJsArrayGet(v, a, i, visit depth body)
    | LJsArraySet(a, i, v, body) -> LJsArraySet(a, i, v, visit depth body)
    | LLetJsNewArray(v, elems, body) -> LLetJsNewArray(v, elems, visit depth body)
    | LLetJsNewObject(v, props, body) -> LLetJsNewObject(v, props, visit depth body)
    | LLetFuncAddr(v, f, body) -> LLetFuncAddr(v, f, visit depth body)
    | LLetICGet(v, o, h, ic, body) -> LLetICGet(v, o, h, ic, visit depth body)
    | LPushCatch(handler, body) -> LPushCatch(handler, visit depth body)
    | LPopCatch body -> LPopCatch(visit depth body)
    | LLetAwait(v, p, ap, k, body) -> LLetAwait(v, p, ap, k, visit depth body)
    | LCall(v, f, args, body) -> LCall(v, f, args, visit depth body)
    | LCallIndirect(v, f, args, body) -> LCallIndirect(v, f, args, visit depth body)
    | LJsCall(v, f, args, body) -> LJsCall(v, f, args, visit depth body)
    | LJsCallIndirect(v, f, args, body) -> LJsCallIndirect(v, f, args, visit depth body)
    | LJsClosureCall(v, f, args, body) -> LJsClosureCall(v, f, args, visit depth body)
    | LInternalClosureCall(v, f, args, body) -> LInternalClosureCall(v, f, args, visit depth body)
    | LFSharpClosureCall(v, f, args, body) -> LFSharpClosureCall(v, f, args, visit depth body)
    | LIfJsBool(c, t, e) -> LIfJsBool(c, visit depth t, visit depth e)
    | LIfRawBool(c, t, e) -> LIfRawBool(c, visit depth t, visit depth e)
    | LTry(body, catches, catchAll) ->
        LTry(visit depth body, catches |> List.map (fun (tag, ps, h) -> tag, ps, visit depth h), catchAll |> Option.map (visit depth))
    | LLetCont(n, ps, k, cb, body) -> LLetCont(n, ps, k, visit depth cb, visit depth body)
    | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ as expr -> expr

let private mapOsrChildren visit expr =
    mapOsrChildrenWithDepth (fun _ child -> visit child) 0 expr

let mutable private osrFreshNamespace = 1000000

let private osrFreshName name =
    (name, System.Threading.Interlocked.Increment(&osrFreshNamespace))

let private tryDeadParamContBody target expr =
    let rec go = function
        | LLetCont(name, pars, _, contBody, body) when name = target && not (exprUses (Set.ofList pars) contBody) -> Some contBody
        | expr -> tryPickOsrSearchChild go expr
    go expr

let private freshenBinders expr =
    let freshLike id = osrFreshName (Ident.name id)
    let substId env id = env |> Map.tryFind id |> Option.defaultValue id
    let substCont contEnv id = contEnv |> Map.tryFind id |> Option.defaultValue id
    let substValue env = function
        | LVar id -> LVar(substId env id)
        | LConst _ as c -> c
    let addMany pairs env =
        pairs |> List.fold (fun acc (oldId, newId) -> Map.add oldId newId acc) env
    let rec go env contEnv = function
        | LLetVal(v, value, body) ->
            let v' = freshLike v
            LLetVal(v', substValue env value, go (Map.add v v' env) contEnv body)
        | LLetPrim(v, prim, args, body) ->
            let v' = freshLike v
            LLetPrim(v', prim, args |> List.map (substValue env), go (Map.add v v' env) contEnv body)
        | LLetDup(a, b, source, body) ->
            let a' = freshLike a
            let b' = freshLike b
            LLetDup(a', b', substValue env source, go (addMany [a, a'; b, b'] env) contEnv body)
        | LDrop(v, body) ->
            LDrop(substId env v, go env contEnv body)
        | LLetLoad(v, width, ptr, body) ->
            let v' = freshLike v
            LLetLoad(v', width, substValue env ptr, go (Map.add v v' env) contEnv body)
        | LStore(width, ptr, value, body) ->
            LStore(width, substValue env ptr, substValue env value, go env contEnv body)
        | LLetAllocBox(v, initial, body) ->
            let v' = freshLike v
            LLetAllocBox(v', substValue env initial, go (Map.add v v' env) contEnv body)
        | LLetLoadBox(v, box, body) ->
            let v' = freshLike v
            LLetLoadBox(v', substValue env box, go (Map.add v v' env) contEnv body)
        | LStoreBox(box, value, body) ->
            LStoreBox(substValue env box, substValue env value, go env contEnv body)
        | LLetMakeClosure(v, funcName, captures, body) ->
            let v' = freshLike v
            LLetMakeClosure(v', substCont contEnv funcName, captures |> List.map (substValue env), go (Map.add v v' env) contEnv body)
        | LLetEnvGet(v, envId, slot, body) ->
            let v' = freshLike v
            LLetEnvGet(v', substId env envId, slot, go (Map.add v v' env) contEnv body)
        | LLetJsPropGet(v, obj, prop, body) ->
            let v' = freshLike v
            LLetJsPropGet(v', substValue env obj, prop, go (Map.add v v' env) contEnv body)
        | LJsPropSet(obj, prop, value, body) ->
            LJsPropSet(substValue env obj, prop, substValue env value, go env contEnv body)
        | LLetJsPropGetDyn(v, obj, key, body) ->
            let v' = freshLike v
            LLetJsPropGetDyn(v', substValue env obj, substValue env key, go (Map.add v v' env) contEnv body)
        | LJsPropSetDyn(obj, key, value, body) ->
            LJsPropSetDyn(substValue env obj, substValue env key, substValue env value, go env contEnv body)
        | LLetJsArrayGet(v, arr, idx, body) ->
            let v' = freshLike v
            LLetJsArrayGet(v', substValue env arr, substValue env idx, go (Map.add v v' env) contEnv body)
        | LJsArraySet(arr, idx, value, body) ->
            LJsArraySet(substValue env arr, substValue env idx, substValue env value, go env contEnv body)
        | LLetJsNewArray(v, elems, body) ->
            let v' = freshLike v
            LLetJsNewArray(v', elems |> List.map (substValue env), go (Map.add v v' env) contEnv body)
        | LLetJsNewObject(v, props, body) ->
            let v' = freshLike v
            LLetJsNewObject(v', props |> List.map (fun (name, value) -> name, substValue env value), go (Map.add v v' env) contEnv body)
        | LLetFuncAddr(v, funcName, body) ->
            let v' = freshLike v
            LLetFuncAddr(v', substCont contEnv funcName, go (Map.add v v' env) contEnv body)
        | LLetICGet(v, obj, propHash, icDataAddr, body) ->
            let v' = freshLike v
            LLetICGet(v', substValue env obj, propHash, icDataAddr, go (Map.add v v' env) contEnv body)
        | LLetAwait(v, promise, asyncPromise, resumeCont, body) ->
            let v' = freshLike v
            LLetAwait(v', substValue env promise, substId env asyncPromise, substId env resumeCont, go (Map.add v v' env) contEnv body)
        | LPushCatch(handler, body) ->
            LPushCatch(substCont contEnv handler, go env contEnv body)
        | LPopCatch body ->
            LPopCatch(go env contEnv body)
        | LCall(v, func, args, body) ->
            let v' = freshLike v
            LCall(v', substCont contEnv func, args |> List.map (substValue env), go (Map.add v v' env) contEnv body)
        | LJsCall(v, func, args, body) ->
            let v' = freshLike v
            LJsCall(v', substCont contEnv func, args |> List.map (substValue env), go (Map.add v v' env) contEnv body)
        | LCallIndirect(v, addr, args, body) ->
            let v' = freshLike v
            LCallIndirect(v', substValue env addr, args |> List.map (substValue env), go (Map.add v v' env) contEnv body)
        | LJsCallIndirect(v, addr, args, body) ->
            let v' = freshLike v
            LJsCallIndirect(v', substValue env addr, args |> List.map (substValue env), go (Map.add v v' env) contEnv body)
        | LJsClosureCall(v, closure, args, body) ->
            let v' = freshLike v
            LJsClosureCall(v', substValue env closure, args |> List.map (substValue env), go (Map.add v v' env) contEnv body)
        | LInternalClosureCall(v, closure, args, body) ->
            let v' = freshLike v
            LInternalClosureCall(v', substValue env closure, args |> List.map (substValue env), go (Map.add v v' env) contEnv body)
        | LFSharpClosureCall(v, closure, args, body) ->
            let v' = freshLike v
            LFSharpClosureCall(v', substValue env closure, args |> List.map (substValue env), go (Map.add v v' env) contEnv body)
        | LIfJsBool(cond, thn, els) ->
            LIfJsBool(substValue env cond, go env contEnv thn, go env contEnv els)
        | LIfRawBool(cond, thn, els) ->
            LIfRawBool(substValue env cond, go env contEnv thn, go env contEnv els)
        | LTry(body, catches, catchAll) ->
            let freshCatch (tag, pars, handler) =
                let pars' = pars |> List.map freshLike
                let env' = addMany (List.zip pars pars') env
                tag, pars', go env' contEnv handler
            LTry(go env contEnv body, catches |> List.map freshCatch, catchAll |> Option.map (go env contEnv))
        | LLetCont(name, pars, kind, contBody, body) ->
            let name' = freshLike name
            let contEnv' = Map.add name name' contEnv
            let pars' = pars |> List.map freshLike
            let contBodyEnv = addMany (List.zip pars pars') env
            LLetCont(name', pars', kind, go contBodyEnv contEnv' contBody, go env contEnv' body)
        | LAppCont(cont, args) ->
            LAppCont(substCont contEnv cont, args |> List.map (substValue env))
        | LThrow(tag, payload) ->
            LThrow(tag, payload |> List.map (substValue env))
        | LRethrow depth -> LRethrow depth
        | LHalt value -> LHalt(substValue env value)
    go Map.empty Map.empty expr

let private tryFindIdentWithOrigin targetOrigin expr =
    let matches id =
        match FrameState.tryGet id with
        | Some origin when origin = targetOrigin -> Some id
        | _ -> None
    let rec go = function
        | LLetVal(v, _, body)
        | LLetPrim(v, _, _, body)
        | LLetLoad(v, _, _, body)
        | LLetAllocBox(v, _, body)
        | LLetLoadBox(v, _, body)
        | LLetJsPropGet(v, _, _, body)
        | LLetJsPropGetDyn(v, _, _, body)
        | LLetJsArrayGet(v, _, _, body)
        | LLetJsNewArray(v, _, body)
        | LLetJsNewObject(v, _, body)
        | LLetFuncAddr(v, _, body)
        | LLetICGet(v, _, _, _, body)
        | LLetAwait(v, _, _, _, body)
        | LCall(v, _, _, body)
        | LCallIndirect(v, _, _, body)
        | LJsCall(v, _, _, body)
        | LJsCallIndirect(v, _, _, body)
        | LJsClosureCall(v, _, _, body)
        | LInternalClosureCall(v, _, _, body)
        | LFSharpClosureCall(v, _, _, body) ->
            matches v |> Option.orElseWith (fun () -> go body)
        | LLetDup(a, b, _, body) ->
            matches a |> Option.orElseWith (fun () -> matches b) |> Option.orElseWith (fun () -> go body)
        | LDrop(_, body)
        | LStore(_, _, _, body)
        | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body)
        | LLetEnvGet(_, _, _, body)
        | LJsPropSet(_, _, _, body)
        | LJsPropSetDyn(_, _, _, body)
        | LJsArraySet(_, _, _, body)
        | LPushCatch(_, body)
        | LPopCatch body ->
            go body
        | LIfJsBool(_, thn, els)
        | LIfRawBool(_, thn, els) ->
            go thn |> Option.orElseWith (fun () -> go els)
        | LTry(body, catches, catchAll) ->
            go body
            |> Option.orElseWith (fun () ->
                catches
                |> List.tryPick (fun (_, pars, handler) ->
                    pars |> List.tryPick matches |> Option.orElseWith (fun () -> go handler)))
            |> Option.orElseWith (fun () -> catchAll |> Option.bind go)
        | LLetCont(name, pars, _, contBody, body) ->
            matches name
            |> Option.orElseWith (fun () -> pars |> List.tryPick matches)
            |> Option.orElseWith (fun () -> go contBody)
            |> Option.orElseWith (fun () -> go body)
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> None
    go expr

let private addVisibleFrameOrigin (visible: Map<FrameSlotOrigin, Ident>) (id: Ident) =
    match FrameState.tryGet id with
    | Some (FrameUnknown _) | None -> visible
    | Some origin -> Map.add origin id visible

let private addVisibleFrameOrigins ids visible =
    ids |> List.fold addVisibleFrameOrigin visible

let private tryFindVisibleFrameOrigin origin (visible: Map<FrameSlotOrigin, Ident>) =
    Map.tryFind origin visible

let private captureHasIdent id captures =
    captures
    |> List.exists (function
        | LVar captured -> captured = id
        | LConst _ -> false)

let private captureHasOrigin origin captures =
    captures |> List.exists (fun value -> originOfLValue value = origin)

let private captureSlotForIdentOrOrigin id captures =
    let origin = FrameState.getOrUnknown id
    captures
    |> List.tryFindIndex (function
        | LVar captured when captured = id -> true
        | value -> originOfLValue value = origin)

let private appendMissingIdentCaptures visible ids captures =
    (captures, ids)
    ||> List.fold (fun captures id ->
        if captureHasIdent id captures then
            captures
        else
            let origin = FrameState.getOrUnknown id
            if captureHasOrigin origin captures then
                captures
            else
                let capture =
                    match tryFindVisibleFrameOrigin origin visible with
                    | Some visibleId -> LVar visibleId
                    | None -> LVar id
                captures @ [capture])

let private substituteContParams (resumeValueParam: Ident) target expr =
    let substValue subst = function
        | LVar v -> subst |> Map.tryFind v |> Option.defaultValue (LVar v)
        | LConst _ as c -> c
    let removeAll ids subst = ids |> List.fold (fun acc id -> Map.remove id acc) subst
    let rec substExpr subst = function
        | LLetVal(v, x, body) -> LLetVal(v, substValue subst x, substExpr (Map.remove v subst) body)
        | LLetPrim(v, p, args, body) -> LLetPrim(v, p, args |> List.map (substValue subst), substExpr (Map.remove v subst) body)
        | LLetDup(a, b, x, body) -> LLetDup(a, b, substValue subst x, substExpr (subst |> Map.remove a |> Map.remove b) body)
        | LDrop(v, body) ->
            match Map.tryFind v subst with
            | Some (LVar replacement) -> LDrop(replacement, substExpr subst body)
            | Some (LConst _) -> substExpr subst body
            | None -> LDrop(v, substExpr subst body)
        | LLetLoad(v, w, p, body) -> LLetLoad(v, w, substValue subst p, substExpr (Map.remove v subst) body)
        | LStore(w, p, v, body) -> LStore(w, substValue subst p, substValue subst v, substExpr subst body)
        | LLetAllocBox(v, init, body) -> LLetAllocBox(v, substValue subst init, substExpr (Map.remove v subst) body)
        | LLetLoadBox(v, bx, body) -> LLetLoadBox(v, substValue subst bx, substExpr (Map.remove v subst) body)
        | LStoreBox(bx, v, body) -> LStoreBox(substValue subst bx, substValue subst v, substExpr subst body)
        | LLetMakeClosure(v, f, caps, body) -> LLetMakeClosure(v, f, caps |> List.map (substValue subst), substExpr (Map.remove v subst) body)
        | LLetEnvGet(v, env, slot, body) -> LLetEnvGet(v, env, slot, substExpr (subst |> Map.remove v |> Map.remove env) body)
        | LLetJsPropGet(v, o, p, body) -> LLetJsPropGet(v, substValue subst o, p, substExpr (Map.remove v subst) body)
        | LJsPropSet(o, p, v, body) -> LJsPropSet(substValue subst o, p, substValue subst v, substExpr subst body)
        | LLetJsPropGetDyn(v, o, k, body) -> LLetJsPropGetDyn(v, substValue subst o, substValue subst k, substExpr (Map.remove v subst) body)
        | LJsPropSetDyn(o, k, v, body) -> LJsPropSetDyn(substValue subst o, substValue subst k, substValue subst v, substExpr subst body)
        | LLetJsArrayGet(v, a, i, body) -> LLetJsArrayGet(v, substValue subst a, substValue subst i, substExpr (Map.remove v subst) body)
        | LJsArraySet(a, i, v, body) -> LJsArraySet(substValue subst a, substValue subst i, substValue subst v, substExpr subst body)
        | LLetJsNewArray(v, elems, body) -> LLetJsNewArray(v, elems |> List.map (substValue subst), substExpr (Map.remove v subst) body)
        | LLetJsNewObject(v, props, body) -> LLetJsNewObject(v, props |> List.map (fun (k, v) -> k, substValue subst v), substExpr (Map.remove v subst) body)
        | LLetFuncAddr(v, f, body) -> LLetFuncAddr(v, f, substExpr (Map.remove v subst) body)
        | LLetICGet(v, o, h, ic, body) -> LLetICGet(v, substValue subst o, h, ic, substExpr (Map.remove v subst) body)
        | LPushCatch(handler, body) -> LPushCatch(handler, substExpr subst body)
        | LPopCatch body -> LPopCatch(substExpr subst body)
        | LLetAwait(v, p, ap, k, body) -> LLetAwait(v, substValue subst p, ap, k, substExpr (Map.remove v subst) body)
        | LCall(v, f, args, body) -> LCall(v, f, args |> List.map (substValue subst), substExpr (Map.remove v subst) body)
        | LCallIndirect(v, f, args, body) -> LCallIndirect(v, substValue subst f, args |> List.map (substValue subst), substExpr (Map.remove v subst) body)
        | LJsCall(v, f, args, body) -> LJsCall(v, f, args |> List.map (substValue subst), substExpr (Map.remove v subst) body)
        | LJsCallIndirect(v, f, args, body) -> LJsCallIndirect(v, substValue subst f, args |> List.map (substValue subst), substExpr (Map.remove v subst) body)
        | LJsClosureCall(v, f, args, body) -> LJsClosureCall(v, substValue subst f, args |> List.map (substValue subst), substExpr (Map.remove v subst) body)
        | LInternalClosureCall(v, f, args, body) -> LInternalClosureCall(v, substValue subst f, args |> List.map (substValue subst), substExpr (Map.remove v subst) body)
        | LFSharpClosureCall(v, f, args, body) -> LFSharpClosureCall(v, substValue subst f, args |> List.map (substValue subst), substExpr (Map.remove v subst) body)
        | LIfJsBool(c, t, e) -> LIfJsBool(substValue subst c, substExpr subst t, substExpr subst e)
        | LIfRawBool(c, t, e) -> LIfRawBool(substValue subst c, substExpr subst t, substExpr subst e)
        | LTry(body, catches, catchAll) ->
            LTry(substExpr subst body,
                 catches |> List.map (fun (tag, ps, h) -> tag, ps, substExpr (removeAll ps subst) h),
                 catchAll |> Option.map (substExpr subst))
        | LLetCont(name, pars, kind, contBody, body) ->
            LLetCont(name, pars, kind, substExpr (removeAll pars subst) contBody, substExpr subst body)
        | LAppCont(k, args) -> LAppCont(k, args |> List.map (substValue subst))
        | LThrow(tag, args) -> LThrow(tag, args |> List.map (substValue subst))
        | LRethrow tag -> LRethrow tag
        | LHalt v -> LHalt(substValue subst v)

    let rec go = function
        | LLetCont(name, pars, _, contBody, _) when name = target ->
            let replacements =
                pars
                |> List.mapi (fun i p -> p, if i = 0 then LVar resumeValueParam else LConst 3L)
                |> Map.ofList
            Some(substExpr replacements contBody)
        | expr -> tryPickOsrSearchChild go expr
    go expr

let private findRejectedContinuationBody resumeValueParam rejectedContName prog =
    prog.Functions
    |> List.tryPick (fun f -> tryDeadParamContBody rejectedContName f.Body)
    |> Option.orElseWith (fun () -> tryDeadParamContBody rejectedContName prog.Main)
    |> Option.orElseWith (fun () -> prog.Functions |> List.tryPick (fun f -> substituteContParams resumeValueParam rejectedContName f.Body))
    |> Option.orElseWith (fun () -> substituteContParams resumeValueParam rejectedContName prog.Main)
    |> Option.map freshenBinders

let private rewriteRejectedExceptionLoads resumeValueParam expr =
    let rec go = function
        | LLetPrim(v, BuiltinName "load_exn_value", [], body) ->
            LLetVal(v, LVar resumeValueParam, go body)
        | expr -> mapOsrChildren go expr
    go expr

let private tryAwaitRejectedTarget awaitResult =
    FrameState.tryGetAwaitRejectedControlTarget awaitResult
    |> Option.map (fun (controlOrigin, contName) -> Some controlOrigin, contName)
    |> Option.orElseWith (fun () ->
        FrameState.tryGetAwaitRejectedContinuation awaitResult
        |> Option.map (fun contName -> None, contName))

let private enterRejectedContinuation resumeValueParam rejectedContName resumeBody =
    let storeExnThenJump argCount =
        let storeTmp = osrFreshName "osrStoreExn"
        let args = List.init argCount (fun _ -> LConst 3L)
        LLetPrim(storeTmp, runtimeBuiltin "store_exn_value", [LVar resumeValueParam], LAppCont(rejectedContName, args))

    let rec go = function
        | LLetCont(name, pars, kind, contBody, body) when name = rejectedContName && not (exprUses (Set.ofList pars) contBody) ->
            Some(LLetCont(name, pars, kind, contBody, storeExnThenJump pars.Length))
        | expr -> tryMapOsrSearchChild go expr
    go resumeBody

let private dropStaleCatchPops expr =
    let rec go catchDepth = function
        | LPushCatch(handler, body) ->
            LPushCatch(handler, go (catchDepth + 1) body)
        | LPopCatch body when catchDepth = 0 ->
            go catchDepth body
        | LPopCatch body ->
            LPopCatch(go (catchDepth - 1) body)
        | expr -> mapOsrChildrenWithDepth go catchDepth expr
    go 0 expr

let private continuationRefs expr =
    let refs = System.Collections.Generic.HashSet<Ident>()
    let rec walk expr =
        match expr with
        | LLetMakeClosure(_, f, _, _) -> refs.Add f |> ignore
        | LLetFuncAddr(_, f, _) -> refs.Add f |> ignore
        | LLetAwait(_, _, _, resumeCont, _) -> refs.Add resumeCont |> ignore
        | LCall(_, f, _, _) -> refs.Add f |> ignore
        | LJsClosureCall(_, LVar f, _, _)
        | LInternalClosureCall(_, LVar f, _, _)
        | LFSharpClosureCall(_, LVar f, _, _) -> refs.Add f |> ignore
        | LAppCont(cont, _) -> refs.Add cont |> ignore
        | LPushCatch(handler, _) -> refs.Add handler |> ignore
        | _ -> ()
        mapOsrChildren (fun child -> walk child; child) expr |> ignore
    walk expr
    refs |> Seq.toList |> Set.ofList

let private dropUnusedContinuations expr =
    let rec go = function
        | LLetCont(name, pars, kind, contBody, body) ->
            let body' = go body
            if Set.contains name (continuationRefs body') then
                LLetCont(name, pars, kind, go contBody, body')
            else
                body'
        | expr -> mapOsrChildren go expr
    go expr

type LinearContinuationOptimizeStats = {
    Iterations: int
    ContinuationsForwarded: int64
    ContinuationAppsRetargeted: int64
    ContinuationsRemoved: int64
    ContinuationParamsRemoved: int64
    ContinuationArgsRemoved: int64
    ContinuationParamDropsRemoved: int64
    ContinuationArgDropsInserted: int64
}

let private emptyLinearContinuationOptimizeStats = {
    Iterations = 0
    ContinuationsForwarded = 0L
    ContinuationAppsRetargeted = 0L
    ContinuationsRemoved = 0L
    ContinuationParamsRemoved = 0L
    ContinuationArgsRemoved = 0L
    ContinuationParamDropsRemoved = 0L
    ContinuationArgDropsInserted = 0L
}

let private addLinearContinuationOptimizeStats a b = {
    Iterations = a.Iterations + b.Iterations
    ContinuationsForwarded = a.ContinuationsForwarded + b.ContinuationsForwarded
    ContinuationAppsRetargeted = a.ContinuationAppsRetargeted + b.ContinuationAppsRetargeted
    ContinuationsRemoved = a.ContinuationsRemoved + b.ContinuationsRemoved
    ContinuationParamsRemoved = a.ContinuationParamsRemoved + b.ContinuationParamsRemoved
    ContinuationArgsRemoved = a.ContinuationArgsRemoved + b.ContinuationArgsRemoved
    ContinuationParamDropsRemoved = a.ContinuationParamDropsRemoved + b.ContinuationParamDropsRemoved
    ContinuationArgDropsInserted = a.ContinuationArgDropsInserted + b.ContinuationArgDropsInserted
}

let private linearContinuationShrinkEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LINEAR_CONT_SHRINK") <> "0"

let private linearContinuationParamPruneEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_CONT_PRUNE_PARAMS") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let private shouldTraceLinearContinuationShrink () =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_CONT_SHRINK_TRACE") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let private substituteLinearValue subst =
    function
    | LVar id ->
        subst
        |> Map.tryFind id
        |> Option.defaultValue (LVar id)
    | LConst _ as c -> c

let private tryForwardingContinuationBody self contBody =
    let rec go subst =
        function
        | LLetVal(alias, value, body) ->
            let value' = substituteLinearValue subst value
            go (Map.add alias value' subst) body
        | LDrop(_, body) ->
            go subst body
        | LAppCont(target, targetArgs) when target <> self ->
            Some(target, targetArgs |> List.map (substituteLinearValue subst))
        | _ ->
            None
    go Map.empty contBody

let private collectLinearPushCatchHandlers expr =
    let handlers = System.Collections.Generic.HashSet<string>()
    let rec walk expr =
        match expr with
        | LPushCatch(handler, _) ->
            handlers.Add(Ident.toLabel handler) |> ignore
        | _ ->
            ()
        mapOsrChildren (fun child -> walk child; child) expr |> ignore
    walk expr
    handlers

type private LinearContinuationParamPruneInfo = {
    Params: Ident list
    Keep: bool list
}

type private LinearContinuationRefFacts = {
    DirectAppArities: System.Collections.Generic.Dictionary<Ident, ResizeArray<int>>
    UnsafeRefs: System.Collections.Generic.HashSet<Ident>
}

type private LinearContinuationParamPruneStats = {
    ParamsRemoved: int64
    ArgsRemoved: int64
    ParamDropsRemoved: int64
    ArgDropsInserted: int64
}

let private emptyLinearContinuationParamPruneStats = {
    ParamsRemoved = 0L
    ArgsRemoved = 0L
    ParamDropsRemoved = 0L
    ArgDropsInserted = 0L
}

let private collectLinearContinuationRefFacts expr =
    let facts = {
        DirectAppArities = System.Collections.Generic.Dictionary<Ident, ResizeArray<int>>()
        UnsafeRefs = System.Collections.Generic.HashSet<Ident>()
    }
    let addDirectApp cont arity =
        match facts.DirectAppArities.TryGetValue cont with
        | true, arities -> arities.Add arity
        | false, _ ->
            let arities = ResizeArray<int>()
            arities.Add arity
            facts.DirectAppArities.[cont] <- arities
    let markIdent id =
        facts.UnsafeRefs.Add id |> ignore
    let markValue = function
        | LVar id -> markIdent id
        | LConst _ -> ()
    let markValues values =
        values |> List.iter markValue
    let rec walk expr =
        match expr with
        | LLetVal(_, value, body) ->
            markValue value
            walk body
        | LLetPrim(_, _, args, body) ->
            markValues args
            walk body
        | LLetDup(_, _, source, body) ->
            markValue source
            walk body
        | LDrop(_, body) ->
            walk body
        | LLetLoad(_, _, ptr, body) ->
            markValue ptr
            walk body
        | LStore(_, ptr, value, body) ->
            markValue ptr
            markValue value
            walk body
        | LLetAllocBox(_, initial, body) ->
            markValue initial
            walk body
        | LLetLoadBox(_, box, body) ->
            markValue box
            walk body
        | LStoreBox(box, value, body) ->
            markValue box
            markValue value
            walk body
        | LLetMakeClosure(_, funcName, captures, body) ->
            markIdent funcName
            markValues captures
            walk body
        | LLetEnvGet(_, env, _, body) ->
            markIdent env
            walk body
        | LLetJsPropGet(_, obj, _, body) ->
            markValue obj
            walk body
        | LJsPropSet(obj, _, value, body) ->
            markValue obj
            markValue value
            walk body
        | LLetJsPropGetDyn(_, obj, key, body)
        | LLetJsArrayGet(_, obj, key, body) ->
            markValue obj
            markValue key
            walk body
        | LJsPropSetDyn(obj, key, value, body)
        | LJsArraySet(obj, key, value, body) ->
            markValue obj
            markValue key
            markValue value
            walk body
        | LLetJsNewArray(_, elems, body) ->
            markValues elems
            walk body
        | LLetJsNewObject(_, props, body) ->
            props |> List.iter (snd >> markValue)
            walk body
        | LLetFuncAddr(_, funcName, body) ->
            markIdent funcName
            walk body
        | LLetICGet(_, obj, _, _, body) ->
            markValue obj
            walk body
        | LPushCatch(handler, body) ->
            markIdent handler
            walk body
        | LPopCatch body ->
            walk body
        | LLetAwait(_, promise, asyncPromise, resumeCont, resumeBody) ->
            markValue promise
            markIdent asyncPromise
            markIdent resumeCont
            walk resumeBody
        | LLetCont(_, _, _, contBody, body) ->
            walk contBody
            walk body
        | LAppCont(cont, args) ->
            addDirectApp cont args.Length
            markValues args
        | LIfJsBool(cond, thn, els)
        | LIfRawBool(cond, thn, els) ->
            markValue cond
            walk thn
            walk els
        | LCall(_, func, args, body) ->
            markIdent func
            markValues args
            walk body
        | LJsCall(_, func, args, body) ->
            markIdent func
            markValues args
            walk body
        | LCallIndirect(_, addr, args, body) ->
            markValue addr
            markValues args
            walk body
        | LJsCallIndirect(_, addr, args, body) ->
            markValue addr
            markValues args
            walk body
        | LJsClosureCall(_, closure, args, body) ->
            markValue closure
            markValues args
            walk body
        | LInternalClosureCall(_, closure, args, body) ->
            markValue closure
            markValues args
            walk body
        | LFSharpClosureCall(_, closure, args, body) ->
            markValue closure
            markValues args
            walk body
        | LTry(body, catches, catchAll) ->
            walk body
            catches |> List.iter (fun (_, _, handler) -> walk handler)
            catchAll |> Option.iter walk
        | LThrow(_, payload) ->
            markValues payload
        | LRethrow _
        | LHalt _ ->
            ()
    walk expr
    facts

let rec private linearExprHasMeaningfulUse names expr =
    if Set.isEmpty names then
        false
    else
        match expr with
        | LLetVal(var, value, body) ->
            valueUsesAny names value
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LLetPrim(var, _, args, body) ->
            valuesUseAny names args
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LLetDup(var1, var2, source, body) ->
            valueUsesAny names source
            || linearExprHasMeaningfulUse (names |> Set.remove var1 |> Set.remove var2) body
        | LDrop(_, body) ->
            linearExprHasMeaningfulUse names body
        | LLetLoad(var, _, ptr, body) ->
            valueUsesAny names ptr
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LStore(_, ptr, value, body) ->
            valueUsesAny names ptr
            || valueUsesAny names value
            || linearExprHasMeaningfulUse names body
        | LLetAllocBox(var, initial, body) ->
            valueUsesAny names initial
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LLetLoadBox(var, box, body) ->
            valueUsesAny names box
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LStoreBox(box, value, body) ->
            valueUsesAny names box
            || valueUsesAny names value
            || linearExprHasMeaningfulUse names body
        | LLetMakeClosure(var, funcName, captures, body) ->
            Set.contains funcName names
            || valuesUseAny names captures
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LLetEnvGet(var, env, _, body) ->
            Set.contains env names
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LLetJsPropGet(var, obj, _, body) ->
            valueUsesAny names obj
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LJsPropSet(obj, _, value, body) ->
            valueUsesAny names obj
            || valueUsesAny names value
            || linearExprHasMeaningfulUse names body
        | LLetJsPropGetDyn(var, obj, key, body)
        | LLetJsArrayGet(var, obj, key, body) ->
            valueUsesAny names obj
            || valueUsesAny names key
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LJsPropSetDyn(obj, key, value, body)
        | LJsArraySet(obj, key, value, body) ->
            valueUsesAny names obj
            || valueUsesAny names key
            || valueUsesAny names value
            || linearExprHasMeaningfulUse names body
        | LLetJsNewArray(var, elems, body) ->
            valuesUseAny names elems
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LLetJsNewObject(var, props, body) ->
            propsUseAny names props
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LLetFuncAddr(var, funcName, body) ->
            Set.contains funcName names
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LLetICGet(var, obj, _, _, body) ->
            valueUsesAny names obj
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LPushCatch(handler, body) ->
            Set.contains handler names
            || linearExprHasMeaningfulUse names body
        | LPopCatch body ->
            linearExprHasMeaningfulUse names body
        | LLetAwait(var, promise, asyncPromise, resumeCont, resumeBody) ->
            valueUsesAny names promise
            || Set.contains asyncPromise names
            || Set.contains resumeCont names
            || linearExprHasMeaningfulUse (Set.remove var names) resumeBody
        | LLetCont(name, pars, _, contBody, body) ->
            let contNames =
                pars |> List.fold (fun acc p -> Set.remove p acc) names
            Set.contains name names
            || linearExprHasMeaningfulUse contNames contBody
            || linearExprHasMeaningfulUse names body
        | LAppCont(cont, args) ->
            Set.contains cont names || valuesUseAny names args
        | LIfJsBool(cond, thn, els)
        | LIfRawBool(cond, thn, els) ->
            valueUsesAny names cond
            || linearExprHasMeaningfulUse names thn
            || linearExprHasMeaningfulUse names els
        | LCall(var, func, args, body) ->
            Set.contains func names
            || valuesUseAny names args
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LJsCall(var, func, args, body) ->
            Set.contains func names
            || valuesUseAny names args
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LCallIndirect(var, addr, args, body) ->
            valueUsesAny names addr
            || valuesUseAny names args
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LJsCallIndirect(var, addr, args, body) ->
            valueUsesAny names addr
            || valuesUseAny names args
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LJsClosureCall(var, closure, args, body) ->
            valueUsesAny names closure
            || valuesUseAny names args
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LInternalClosureCall(var, closure, args, body) ->
            valueUsesAny names closure
            || valuesUseAny names args
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LFSharpClosureCall(var, closure, args, body) ->
            valueUsesAny names closure
            || valuesUseAny names args
            || linearExprHasMeaningfulUse (Set.remove var names) body
        | LTry(body, catches, catchAll) ->
            linearExprHasMeaningfulUse names body
            || (catches |> List.exists (fun (_, pars, handler) ->
                let handlerNames = pars |> List.fold (fun acc p -> Set.remove p acc) names
                linearExprHasMeaningfulUse handlerNames handler))
            || (catchAll |> Option.exists (linearExprHasMeaningfulUse names))
        | LThrow(_, payload) ->
            valuesUseAny names payload
        | LRethrow _ ->
            false
        | LHalt value ->
            valueUsesAny names value

let private collectLinearContinuationParamPruneInfo (catchHandlers: System.Collections.Generic.HashSet<string>) expr =
    let refFacts = collectLinearContinuationRefFacts expr
    let info = System.Collections.Generic.Dictionary<Ident, LinearContinuationParamPruneInfo>()
    let hasExactDirectApps name paramCount =
        match refFacts.DirectAppArities.TryGetValue name with
        | true, arities when arities.Count > 0 ->
            arities |> Seq.forall (fun arity -> arity = paramCount)
        | _ ->
            false
    let rec walk expr =
        match expr with
        | LLetCont(name, pars, OneShot, contBody, body) ->
            let label = Ident.toLabel name
            if pars.Length > 0
               && not (catchHandlers.Contains label)
               && not (refFacts.UnsafeRefs.Contains name)
               && hasExactDirectApps name pars.Length then
                let keep =
                    pars
                    |> List.map (fun param -> linearExprHasMeaningfulUse (Set.singleton param) contBody)
                if keep.Length = pars.Length && List.exists not keep then
                    info.[name] <- { Params = pars; Keep = keep }
            walk contBody
            walk body
        | LLetCont(_, _, _, contBody, body) ->
            walk contBody
            walk body
        | expr ->
            mapOsrChildren (fun child -> walk child; child) expr |> ignore
    walk expr
    info

let private removeLinearParamDrops removed expr =
    let mutable dropsRemoved = 0L
    let removeBound id names = Set.remove id names
    let removeBounds ids names = ids |> List.fold (fun acc id -> Set.remove id acc) names
    let rec go names expr =
        if Set.isEmpty names then
            expr
        else
            match expr with
            | LDrop(var, body) when Set.contains var names ->
                dropsRemoved <- dropsRemoved + 1L
                go names body
            | LLetVal(var, value, body) ->
                LLetVal(var, value, go (removeBound var names) body)
            | LLetPrim(var, prim, args, body) ->
                LLetPrim(var, prim, args, go (removeBound var names) body)
            | LLetDup(var1, var2, source, body) ->
                LLetDup(var1, var2, source, go (names |> removeBound var1 |> removeBound var2) body)
            | LDrop(var, body) ->
                LDrop(var, go names body)
            | LLetLoad(var, width, ptr, body) ->
                LLetLoad(var, width, ptr, go (removeBound var names) body)
            | LStore(width, ptr, value, body) ->
                LStore(width, ptr, value, go names body)
            | LLetAllocBox(var, initial, body) ->
                LLetAllocBox(var, initial, go (removeBound var names) body)
            | LLetLoadBox(var, box, body) ->
                LLetLoadBox(var, box, go (removeBound var names) body)
            | LStoreBox(box, value, body) ->
                LStoreBox(box, value, go names body)
            | LLetMakeClosure(var, funcName, captures, body) ->
                LLetMakeClosure(var, funcName, captures, go (removeBound var names) body)
            | LLetEnvGet(var, env, slot, body) ->
                LLetEnvGet(var, env, slot, go (removeBound var names) body)
            | LLetJsPropGet(var, obj, prop, body) ->
                LLetJsPropGet(var, obj, prop, go (removeBound var names) body)
            | LJsPropSet(obj, prop, value, body) ->
                LJsPropSet(obj, prop, value, go names body)
            | LLetJsPropGetDyn(var, obj, key, body) ->
                LLetJsPropGetDyn(var, obj, key, go (removeBound var names) body)
            | LJsPropSetDyn(obj, key, value, body) ->
                LJsPropSetDyn(obj, key, value, go names body)
            | LLetJsArrayGet(var, arr, idx, body) ->
                LLetJsArrayGet(var, arr, idx, go (removeBound var names) body)
            | LJsArraySet(arr, idx, value, body) ->
                LJsArraySet(arr, idx, value, go names body)
            | LLetJsNewArray(var, elems, body) ->
                LLetJsNewArray(var, elems, go (removeBound var names) body)
            | LLetJsNewObject(var, props, body) ->
                LLetJsNewObject(var, props, go (removeBound var names) body)
            | LLetFuncAddr(var, funcName, body) ->
                LLetFuncAddr(var, funcName, go (removeBound var names) body)
            | LLetICGet(var, obj, propHash, icDataAddr, body) ->
                LLetICGet(var, obj, propHash, icDataAddr, go (removeBound var names) body)
            | LPushCatch(handler, body) ->
                LPushCatch(handler, go names body)
            | LPopCatch body ->
                LPopCatch(go names body)
            | LLetAwait(var, promise, asyncPromise, resumeCont, resumeBody) ->
                LLetAwait(var, promise, asyncPromise, resumeCont, go (removeBound var names) resumeBody)
            | LLetCont(name, pars, kind, contBody, body) ->
                LLetCont(name, pars, kind, go (removeBounds pars names) contBody, go names body)
            | LIfJsBool(cond, thn, els) ->
                LIfJsBool(cond, go names thn, go names els)
            | LIfRawBool(cond, thn, els) ->
                LIfRawBool(cond, go names thn, go names els)
            | LCall(var, func, args, body) ->
                LCall(var, func, args, go (removeBound var names) body)
            | LCallIndirect(var, addr, args, body) ->
                LCallIndirect(var, addr, args, go (removeBound var names) body)
            | LJsCall(var, func, args, body) ->
                LJsCall(var, func, args, go (removeBound var names) body)
            | LJsCallIndirect(var, addr, args, body) ->
                LJsCallIndirect(var, addr, args, go (removeBound var names) body)
            | LJsClosureCall(var, closure, args, body) ->
                LJsClosureCall(var, closure, args, go (removeBound var names) body)
            | LInternalClosureCall(var, closure, args, body) ->
                LInternalClosureCall(var, closure, args, go (removeBound var names) body)
            | LFSharpClosureCall(var, closure, args, body) ->
                LFSharpClosureCall(var, closure, args, go (removeBound var names) body)
            | LTry(body, catches, catchAll) ->
                LTry(
                    go names body,
                    catches |> List.map (fun (tag, pars, handler) -> tag, pars, go (removeBounds pars names) handler),
                    catchAll |> Option.map (go names))
            | LAppCont _
            | LThrow _
            | LRethrow _
            | LHalt _ ->
                expr
    go removed expr, dropsRemoved

let private rewriteLinearContinuationParamPruning
    (info: System.Collections.Generic.Dictionary<Ident, LinearContinuationParamPruneInfo>)
    expr =
    if info.Count = 0 then
        expr, emptyLinearContinuationParamPruneStats
    else
        let mutable stats = emptyLinearContinuationParamPruneStats
        let bumpParams n = stats <- { stats with ParamsRemoved = stats.ParamsRemoved + int64 n }
        let bumpArgs n = stats <- { stats with ArgsRemoved = stats.ArgsRemoved + int64 n }
        let bumpParamDrops n = stats <- { stats with ParamDropsRemoved = stats.ParamDropsRemoved + n }
        let bumpArgDrops n = stats <- { stats with ArgDropsInserted = stats.ArgDropsInserted + int64 n }
        let dropRemovedArgs removedArgs body =
            let varDrops =
                removedArgs
                |> List.choose (function LVar id -> Some id | LConst _ -> None)
            bumpArgDrops varDrops.Length
            varDrops |> List.foldBack (fun id acc -> LDrop(id, acc)) <| body
        let rec go expr =
            match expr with
            | LLetCont(name, pars, kind, contBody, body) ->
                match info.TryGetValue name with
                | true, pinfo when pinfo.Params.Length = pars.Length ->
                    let keptPars, removedPars =
                        (List.zip pinfo.Keep pars, ([], []))
                        ||> List.foldBack (fun (keep, param) (kept, removed) ->
                            if keep then param :: kept, removed else kept, param :: removed)
                    let contBodyWithoutParamDrops, paramDropsRemoved =
                        removeLinearParamDrops (Set.ofList removedPars) contBody
                    bumpParams removedPars.Length
                    bumpParamDrops paramDropsRemoved
                    LLetCont(name, keptPars, kind, go contBodyWithoutParamDrops, go body)
                | _ ->
                    LLetCont(name, pars, kind, go contBody, go body)
            | LAppCont(cont, args) ->
                match info.TryGetValue cont with
                | true, pinfo when pinfo.Keep.Length = args.Length ->
                    let keptArgs, removedArgs =
                        (List.zip pinfo.Keep args, ([], []))
                        ||> List.foldBack (fun (keep, arg) (kept, removed) ->
                            if keep then arg :: kept, removed else kept, arg :: removed)
                    bumpArgs removedArgs.Length
                    dropRemovedArgs removedArgs (LAppCont(cont, keptArgs))
                | _ ->
                    expr
            | expr ->
                mapOsrChildren go expr
        go expr, stats

let private retargetLinearContinuationApps name pars target targetArgs expr =
    let mutable retargeted = 0L
    let mutable failed = false

    let buildSubst args =
        if List.length pars = List.length args then
            Some(List.zip pars args |> Map.ofList)
        else
            failed <- true
            None

    let rec go =
        function
        | LAppCont(cont, args) when cont = name ->
            match buildSubst args with
            | Some subst ->
                retargeted <- retargeted + 1L
                LAppCont(target, targetArgs |> List.map (substituteLinearValue subst))
            | None ->
                LAppCont(cont, args)
        | LLetVal(v, value, body) -> LLetVal(v, value, go body)
        | LLetPrim(v, prim, args, body) -> LLetPrim(v, prim, args, go body)
        | LLetDup(a, b, source, body) -> LLetDup(a, b, source, go body)
        | LDrop(v, body) -> LDrop(v, go body)
        | LLetLoad(v, width, ptr, body) -> LLetLoad(v, width, ptr, go body)
        | LStore(width, ptr, value, body) -> LStore(width, ptr, value, go body)
        | LLetAllocBox(v, initial, body) -> LLetAllocBox(v, initial, go body)
        | LLetLoadBox(v, box, body) -> LLetLoadBox(v, box, go body)
        | LStoreBox(box, value, body) -> LStoreBox(box, value, go body)
        | LLetMakeClosure(v, funcName, captures, body) -> LLetMakeClosure(v, funcName, captures, go body)
        | LLetEnvGet(v, env, slot, body) -> LLetEnvGet(v, env, slot, go body)
        | LLetJsPropGet(v, obj, prop, body) -> LLetJsPropGet(v, obj, prop, go body)
        | LJsPropSet(obj, prop, value, body) -> LJsPropSet(obj, prop, value, go body)
        | LLetJsPropGetDyn(v, obj, key, body) -> LLetJsPropGetDyn(v, obj, key, go body)
        | LJsPropSetDyn(obj, key, value, body) -> LJsPropSetDyn(obj, key, value, go body)
        | LLetJsArrayGet(v, arr, idx, body) -> LLetJsArrayGet(v, arr, idx, go body)
        | LJsArraySet(arr, idx, value, body) -> LJsArraySet(arr, idx, value, go body)
        | LLetJsNewArray(v, elems, body) -> LLetJsNewArray(v, elems, go body)
        | LLetJsNewObject(v, props, body) -> LLetJsNewObject(v, props, go body)
        | LLetFuncAddr(v, funcName, body) -> LLetFuncAddr(v, funcName, go body)
        | LLetICGet(v, obj, propHash, icDataAddr, body) -> LLetICGet(v, obj, propHash, icDataAddr, go body)
        | LPushCatch(handler, body) -> LPushCatch(handler, go body)
        | LPopCatch body -> LPopCatch(go body)
        | LLetAwait(v, promise, asyncPromise, resumeCont, body) -> LLetAwait(v, promise, asyncPromise, resumeCont, go body)
        | LCall(v, func, args, body) -> LCall(v, func, args, go body)
        | LCallIndirect(v, addr, args, body) -> LCallIndirect(v, addr, args, go body)
        | LJsCall(v, func, args, body) -> LJsCall(v, func, args, go body)
        | LJsCallIndirect(v, addr, args, body) -> LJsCallIndirect(v, addr, args, go body)
        | LJsClosureCall(v, closure, args, body) -> LJsClosureCall(v, closure, args, go body)
        | LInternalClosureCall(v, closure, args, body) -> LInternalClosureCall(v, closure, args, go body)
        | LFSharpClosureCall(v, closure, args, body) -> LFSharpClosureCall(v, closure, args, go body)
        | LLetCont(n, ps, kind, contBody, body) ->
            LLetCont(n, ps, kind, go contBody, go body)
        | LIfJsBool(cond, thn, els) ->
            LIfJsBool(cond, go thn, go els)
        | LIfRawBool(cond, thn, els) ->
            LIfRawBool(cond, go thn, go els)
        | LTry(body, catches, catchAll) ->
            LTry(
                go body,
                catches |> List.map (fun (tag, ps, handler) -> tag, ps, go handler),
                catchAll |> Option.map go)
        | LAppCont _
        | LThrow _
        | LRethrow _
        | LHalt _ as expr ->
            expr

    let result = go expr
    result, retargeted, failed

let private optimizeLinearContinuationsExpr expr =
    let catchHandlers = collectLinearPushCatchHandlers expr
    let mutable stats = emptyLinearContinuationOptimizeStats
    let expr =
        if linearContinuationParamPruneEnabled() then
            let pruneInfo = collectLinearContinuationParamPruneInfo catchHandlers expr
            let pruned, pruneStats = rewriteLinearContinuationParamPruning pruneInfo expr
            stats <-
                { stats with
                    ContinuationParamsRemoved = stats.ContinuationParamsRemoved + pruneStats.ParamsRemoved
                    ContinuationArgsRemoved = stats.ContinuationArgsRemoved + pruneStats.ArgsRemoved
                    ContinuationParamDropsRemoved = stats.ContinuationParamDropsRemoved + pruneStats.ParamDropsRemoved
                    ContinuationArgDropsInserted = stats.ContinuationArgDropsInserted + pruneStats.ArgDropsInserted }
            pruned
        else
            expr

    let rec go =
        function
        | LLetCont(name, pars, kind, contBody, body) ->
            let contBody' = go contBody
            let body' = go body
            let nameLabel = Ident.toLabel name
            let refs = lazy (continuationRefs body')
            let isDead () = not (Set.contains name refs.Value)
            if kind = OneShot && not (catchHandlers.Contains nameLabel) then
                match tryForwardingContinuationBody name contBody' with
                | Some(target, targetArgs) ->
                    let body'', retargeted, failed =
                        retargetLinearContinuationApps name pars target targetArgs body'
                    if not failed && retargeted > 0L then
                        stats <-
                            { stats with
                                ContinuationsForwarded = stats.ContinuationsForwarded + 1L
                                ContinuationAppsRetargeted = stats.ContinuationAppsRetargeted + retargeted
                                ContinuationsRemoved = stats.ContinuationsRemoved + 1L }
                        body''
                    elif isDead() then
                        stats <- { stats with ContinuationsRemoved = stats.ContinuationsRemoved + 1L }
                        body'
                    else
                        LLetCont(name, pars, kind, contBody', body')
                | None ->
                    if isDead() then
                        stats <- { stats with ContinuationsRemoved = stats.ContinuationsRemoved + 1L }
                        body'
                    else
                        LLetCont(name, pars, kind, contBody', body')
            else
                LLetCont(name, pars, kind, contBody', body')
        | expr ->
            mapOsrChildren go expr

    go expr, stats

let optimizeLinearContinuationsWithStats (prog: LProgram) : LProgram * LinearContinuationOptimizeStats =
    if not (linearContinuationShrinkEnabled()) then
        prog, emptyLinearContinuationOptimizeStats
    else
        let optimizeOne program =
            let functions, fnStats =
                (([], emptyLinearContinuationOptimizeStats), program.Functions)
                ||> List.fold (fun (acc, stats) f ->
                    let body, bodyStats = optimizeLinearContinuationsExpr f.Body
                    ({ f with Body = body } :: acc, addLinearContinuationOptimizeStats stats bodyStats))
            let main, mainStats = optimizeLinearContinuationsExpr program.Main
            { Functions = List.rev functions; Main = main },
            addLinearContinuationOptimizeStats fnStats mainStats

        let maxIterations = 6
        let rec loop remaining current totalStats =
            if remaining <= 0 then
                current, totalStats
            else
                let next, iterStats = optimizeOne current
                let totalStats' =
                    addLinearContinuationOptimizeStats
                        totalStats
                        { iterStats with Iterations = 1 }
                if iterStats.ContinuationsForwarded = 0L
                   && iterStats.ContinuationAppsRetargeted = 0L
                   && iterStats.ContinuationsRemoved = 0L
                   && iterStats.ContinuationParamsRemoved = 0L
                   && iterStats.ContinuationArgsRemoved = 0L
                   && iterStats.ContinuationParamDropsRemoved = 0L
                   && iterStats.ContinuationArgDropsInserted = 0L then
                    next, totalStats'
                else
                    loop (remaining - 1) next totalStats'
        loop maxIterations prog emptyLinearContinuationOptimizeStats

let optimizeLinearContinuations prog =
    optimizeLinearContinuationsWithStats prog |> fst

type LinearPredicateBranchStats = {
    CompareBranchesSunk: int64
}

let private emptyLinearPredicateBranchStats = {
    CompareBranchesSunk = 0L
}

let private linearPredicateBranchEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_PRED_BRANCH") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let private shouldTraceLinearPredicateBranch () =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_PRED_BRANCH_TRACE") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let private isLinearDirectBranchComparePrim =
    function
    | LOp(ICmp(W64, _))
    | LOp(ICmpU(W64, _)) -> true
    | _ -> false

let private trySinkCompareToBranch var prim args body =
    let varSet = Set.singleton var
    let argVars = valuesVars args
    let bindsOrConsumesCompareInput ids =
        ids |> List.exists (fun id -> Set.contains id argVars || id = var)
    let rec sink expr =
        match expr with
        | LIfRawBool(LVar cond, thn, els) when cond = var && not (exprUses varSet thn) && not (exprUses varSet els) ->
            Some(LLetPrim(var, prim, args, LIfRawBool(LVar var, thn, els)))
        | LLetCont(name, pars, kind, contBody, contBodyExpr) when not (exprUses varSet contBody) ->
            sink contBodyExpr
            |> Option.map (fun body' -> LLetCont(name, pars, kind, contBody, body'))
        | LLetVal(bound, value, next)
            when not (valueUses varSet value)
                 && not (bindsOrConsumesCompareInput [bound]) ->
            sink next
            |> Option.map (fun next' -> LLetVal(bound, value, next'))
        | LLetDup(a, b, source, next)
            when not (valueUses varSet source)
                 && not (valuesUseAny argVars [source])
                 && not (bindsOrConsumesCompareInput [a; b]) ->
            sink next
            |> Option.map (fun next' -> LLetDup(a, b, source, next'))
        | LDrop(dropped, next)
            when dropped <> var && not (Set.contains dropped argVars) ->
            sink next
            |> Option.map (fun next' -> LDrop(dropped, next'))
        | _ ->
            None
    sink body

let optimizeLinearPredicateBranchesWithStats (prog: LProgram) : LProgram * LinearPredicateBranchStats =
    if not (linearPredicateBranchEnabled()) then
        prog, emptyLinearPredicateBranchStats
    else
        let mutable stats = emptyLinearPredicateBranchStats
        let bump () =
            stats <- { stats with CompareBranchesSunk = stats.CompareBranchesSunk + 1L }

        let rec go =
            function
            | LLetPrim(var, prim, args, body) when isLinearDirectBranchComparePrim prim ->
                let body' = go body
                match trySinkCompareToBranch var prim args body' with
                | Some sunk ->
                    bump()
                    sunk
                | None ->
                    LLetPrim(var, prim, args, body')
            | LLetVal(var, value, body) -> LLetVal(var, value, go body)
            | LLetPrim(var, prim, args, body) -> LLetPrim(var, prim, args, go body)
            | LLetDup(var1, var2, source, body) -> LLetDup(var1, var2, source, go body)
            | LDrop(var, body) -> LDrop(var, go body)
            | LLetLoad(var, width, ptr, body) -> LLetLoad(var, width, ptr, go body)
            | LStore(width, ptr, value, body) -> LStore(width, ptr, value, go body)
            | LLetAllocBox(var, initial, body) -> LLetAllocBox(var, initial, go body)
            | LLetLoadBox(var, box, body) -> LLetLoadBox(var, box, go body)
            | LStoreBox(box, value, body) -> LStoreBox(box, value, go body)
            | LLetMakeClosure(var, funcName, captures, body) -> LLetMakeClosure(var, funcName, captures, go body)
            | LLetEnvGet(var, env, slot, body) -> LLetEnvGet(var, env, slot, go body)
            | LLetJsPropGet(var, obj, prop, body) -> LLetJsPropGet(var, obj, prop, go body)
            | LJsPropSet(obj, prop, value, body) -> LJsPropSet(obj, prop, value, go body)
            | LLetJsPropGetDyn(var, obj, key, body) -> LLetJsPropGetDyn(var, obj, key, go body)
            | LJsPropSetDyn(obj, key, value, body) -> LJsPropSetDyn(obj, key, value, go body)
            | LLetJsArrayGet(var, arr, idx, body) -> LLetJsArrayGet(var, arr, idx, go body)
            | LJsArraySet(arr, idx, value, body) -> LJsArraySet(arr, idx, value, go body)
            | LLetJsNewArray(var, elems, body) -> LLetJsNewArray(var, elems, go body)
            | LLetJsNewObject(var, props, body) -> LLetJsNewObject(var, props, go body)
            | LLetFuncAddr(var, funcName, body) -> LLetFuncAddr(var, funcName, go body)
            | LLetICGet(var, obj, propHash, icDataAddr, body) -> LLetICGet(var, obj, propHash, icDataAddr, go body)
            | LPushCatch(handler, body) -> LPushCatch(handler, go body)
            | LPopCatch body -> LPopCatch(go body)
            | LLetAwait(var, promise, asyncPromise, resumeCont, body) -> LLetAwait(var, promise, asyncPromise, resumeCont, go body)
            | LCall(var, func, args, body) -> LCall(var, func, args, go body)
            | LCallIndirect(var, addr, args, body) -> LCallIndirect(var, addr, args, go body)
            | LJsCall(var, func, args, body) -> LJsCall(var, func, args, go body)
            | LJsCallIndirect(var, addr, args, body) -> LJsCallIndirect(var, addr, args, go body)
            | LJsClosureCall(var, closure, args, body) -> LJsClosureCall(var, closure, args, go body)
            | LInternalClosureCall(var, closure, args, body) -> LInternalClosureCall(var, closure, args, go body)
            | LFSharpClosureCall(var, closure, args, body) -> LFSharpClosureCall(var, closure, args, go body)
            | LLetCont(name, pars, kind, contBody, body) ->
                LLetCont(name, pars, kind, go contBody, go body)
            | LIfJsBool(cond, thn, els) ->
                LIfJsBool(cond, go thn, go els)
            | LIfRawBool(cond, thn, els) ->
                LIfRawBool(cond, go thn, go els)
            | LTry(body, catches, catchAll) ->
                LTry(
                    go body,
                    catches |> List.map (fun (tag, pars, handler) -> tag, pars, go handler),
                    catchAll |> Option.map go)
            | LAppCont _
            | LThrow _
            | LRethrow _
            | LHalt _ as expr ->
                expr

        let functions = prog.Functions |> List.map (fun f -> { f with Body = go f.Body })
        let main = go prog.Main
        { Functions = functions; Main = main }, stats

let optimizeLinearPredicateBranches prog =
    optimizeLinearPredicateBranchesWithStats prog |> fst

type LinearLoopInvariantHoistStats = {
    StringLengthsHoisted: int64
}

let private emptyLinearLoopInvariantHoistStats = {
    StringLengthsHoisted = 0L
}

let private linearLoopInvariantHoistEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_LOOP_INVARIANT_HOIST") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let private shouldTraceLinearLoopInvariantHoist () =
    match System.Environment.GetEnvironmentVariable("JS_LINEAR_LOOP_INVARIANT_HOIST_TRACE") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let private isHoistableLoopInvariantPrim =
    function
    | BuiltinName name ->
        match BuiltinMetadata.tryFSharpStringScalarAccessBuiltinName name,
              BuiltinMetadata.tryJavaScriptStringScalarAccessBuiltinName name with
        | Some(BuiltinMetadata.StringLengthValue _), _
        | _, Some BuiltinMetadata.JsStringLengthValue -> true
        | _ -> false
    | _ -> false

let private lvalueMentionsAny (blocked: Set<Ident>) =
    function
    | LVar id -> Set.contains id blocked
    | LConst _ -> false

let private loopInvariantArgs params_ args =
    let blocked = Set.ofList params_
    args |> List.forall (fun arg -> not (lvalueMentionsAny blocked arg))

let private unconditionallyEntersContinuation target expr =
    let rec go =
        function
        | LLetVal(_, _, body)
        | LLetDup(_, _, _, body)
        | LDrop(_, body) ->
            go body
        | LAppCont(name, _) ->
            name = target
        | _ ->
            false
    go expr

let optimizeLinearLoopInvariantHoistsWithStats (prog: LProgram) : LProgram * LinearLoopInvariantHoistStats =
    if not (linearLoopInvariantHoistEnabled()) then
        prog, emptyLinearLoopInvariantHoistStats
    else
        let mutable stats = emptyLinearLoopInvariantHoistStats
        let bumpStringLength () =
            stats <- { stats with StringLengthsHoisted = stats.StringLengthsHoisted + 1L }

        let rec go =
            function
            | LLetCont(name, pars, OneShot, contBody, body) ->
                let contBody' = go contBody
                let body' = go body
                match contBody' with
                | LLetPrim(var, prim, args, rest)
                    when isHoistableLoopInvariantPrim prim
                         && loopInvariantArgs pars args
                         && unconditionallyEntersContinuation name body' ->
                    bumpStringLength()
                    LLetPrim(var, prim, args, LLetCont(name, pars, OneShot, rest, body'))
                | _ ->
                    LLetCont(name, pars, OneShot, contBody', body')
            | LLetCont(name, pars, kind, contBody, body) ->
                LLetCont(name, pars, kind, go contBody, go body)
            | LLetVal(var, value, body) -> LLetVal(var, value, go body)
            | LLetPrim(var, prim, args, body) -> LLetPrim(var, prim, args, go body)
            | LLetDup(var1, var2, source, body) -> LLetDup(var1, var2, source, go body)
            | LDrop(var, body) -> LDrop(var, go body)
            | LLetLoad(var, width, ptr, body) -> LLetLoad(var, width, ptr, go body)
            | LStore(width, ptr, value, body) -> LStore(width, ptr, value, go body)
            | LLetAllocBox(var, initial, body) -> LLetAllocBox(var, initial, go body)
            | LLetLoadBox(var, box, body) -> LLetLoadBox(var, box, go body)
            | LStoreBox(box, value, body) -> LStoreBox(box, value, go body)
            | LLetMakeClosure(var, funcName, captures, body) -> LLetMakeClosure(var, funcName, captures, go body)
            | LLetEnvGet(var, env, slot, body) -> LLetEnvGet(var, env, slot, go body)
            | LLetJsPropGet(var, obj, prop, body) -> LLetJsPropGet(var, obj, prop, go body)
            | LJsPropSet(obj, prop, value, body) -> LJsPropSet(obj, prop, value, go body)
            | LLetJsPropGetDyn(var, obj, key, body) -> LLetJsPropGetDyn(var, obj, key, go body)
            | LJsPropSetDyn(obj, key, value, body) -> LJsPropSetDyn(obj, key, value, go body)
            | LLetJsArrayGet(var, arr, idx, body) -> LLetJsArrayGet(var, arr, idx, go body)
            | LJsArraySet(arr, idx, value, body) -> LJsArraySet(arr, idx, value, go body)
            | LLetJsNewArray(var, elems, body) -> LLetJsNewArray(var, elems, go body)
            | LLetJsNewObject(var, props, body) -> LLetJsNewObject(var, props, go body)
            | LLetFuncAddr(var, funcName, body) -> LLetFuncAddr(var, funcName, go body)
            | LLetICGet(var, obj, propHash, icDataAddr, body) -> LLetICGet(var, obj, propHash, icDataAddr, go body)
            | LPushCatch(handler, body) -> LPushCatch(handler, go body)
            | LPopCatch body -> LPopCatch(go body)
            | LLetAwait(var, promise, asyncPromise, resumeCont, body) -> LLetAwait(var, promise, asyncPromise, resumeCont, go body)
            | LCall(var, func, args, body) -> LCall(var, func, args, go body)
            | LCallIndirect(var, addr, args, body) -> LCallIndirect(var, addr, args, go body)
            | LJsCall(var, func, args, body) -> LJsCall(var, func, args, go body)
            | LJsCallIndirect(var, addr, args, body) -> LJsCallIndirect(var, addr, args, go body)
            | LJsClosureCall(var, closure, args, body) -> LJsClosureCall(var, closure, args, go body)
            | LInternalClosureCall(var, closure, args, body) -> LInternalClosureCall(var, closure, args, go body)
            | LFSharpClosureCall(var, closure, args, body) -> LFSharpClosureCall(var, closure, args, go body)
            | LIfJsBool(cond, thn, els) ->
                LIfJsBool(cond, go thn, go els)
            | LIfRawBool(cond, thn, els) ->
                LIfRawBool(cond, go thn, go els)
            | LTry(body, catches, catchAll) ->
                LTry(
                    go body,
                    catches |> List.map (fun (tag, pars, handler) -> tag, pars, go handler),
                    catchAll |> Option.map go)
            | LAppCont _
            | LThrow _
            | LRethrow _
            | LHalt _ as expr ->
                expr

        let functions = prog.Functions |> List.map (fun f -> { f with Body = go f.Body })
        let main = go prog.Main
        { Functions = functions; Main = main }, stats

let optimizeLinearLoopInvariantHoists prog =
    optimizeLinearLoopInvariantHoistsWithStats prog |> fst

let private collectOneShotContinuationDefs (prog: LProgram) =
    let defs = System.Collections.Generic.Dictionary<Ident, Ident list * LExpr>()
    let rec walk = function
        | LLetCont(name, pars, OneShot, contBody, body) ->
            defs.[name] <- (pars, contBody)
            walk contBody
            walk body
        | expr ->
            mapOsrChildren (fun child -> walk child; child) expr |> ignore
    prog.Functions |> List.iter (fun f -> walk f.Body)
    walk prog.Main
    defs |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq

let private continuationDefsInExpr expr =
    let defs = System.Collections.Generic.HashSet<Ident>()
    let rec walk = function
        | LLetCont(name, _, _, contBody, body) ->
            defs.Add name |> ignore
            walk contBody
            walk body
        | expr ->
            mapOsrChildren (fun child -> walk child; child) expr |> ignore
    walk expr
    defs |> Seq.toList |> Set.ofList

let private inlineExternalOneShotContinuationApps (oneShotDefs: Map<Ident, Ident list * LExpr>) expr =
    let localDefs = continuationDefsInExpr expr
    let freshContinuation name pars contBody =
        match freshenBinders (LLetCont(name, pars, OneShot, contBody, LHalt(LConst Js.IR.Types.Tag.Undefined))) with
        | LLetCont(_, pars', _, contBody', _) -> pars', contBody'
        | other -> pars, other
    let bindArgs pars args body =
        let argAt i =
            args
            |> List.tryItem i
            |> Option.defaultValue (LConst Js.IR.Types.Tag.Undefined)
        ((pars |> List.mapi (fun i p -> p, argAt i)), body)
        ||> List.foldBack (fun (p, arg) acc -> LLetVal(p, arg, acc))
    let rec go active = function
        | LAppCont(cont, args) as expr when not (Set.contains cont localDefs) ->
            match Map.tryFind cont oneShotDefs with
            | Some(pars, contBody)
                when not (Set.contains cont active)
                     && not (Set.contains cont (continuationRefs contBody)) ->
                let pars', contBody' = freshContinuation cont pars contBody
                bindArgs pars' args contBody'
                |> go (Set.add cont active)
            | _ -> expr
        | expr -> mapOsrChildren (go active) expr
    go Set.empty expr

let private rewriteClosureCallsThroughFnApply expr =
    let rec go = function
        | LJsClosureCall(var, closure, args, body) ->
            let thisArg, callArgs =
                match args with
                | thisArg :: callArgs -> thisArg, callArgs
                | [] -> LConst Js.IR.Types.Tag.Undefined, []
            let argsArray = osrFreshName "osrCallArgs"
            LLetJsNewArray(
                argsArray,
                callArgs,
                LLetPrim(var, javaScriptBuiltin "fn_apply", [closure; thisArg; LVar argsArray], go body))
        | expr -> mapOsrChildren go expr
    go expr

let private substituteFreeValue target replacement expr =
    let substValue = function
        | LVar id when id = target -> replacement
        | LConst _ as c -> c
        | LVar _ as v -> v
    let shadows ids = ids |> List.exists ((=) target)
    let rec go = function
        | LLetVal(v, value, body) ->
            LLetVal(v, substValue value, if v = target then body else go body)
        | LLetPrim(v, prim, args, body) ->
            LLetPrim(v, prim, args |> List.map substValue, if v = target then body else go body)
        | LLetDup(a, b, source, body) ->
            LLetDup(a, b, substValue source, if a = target || b = target then body else go body)
        | LDrop(v, body) ->
            match substValue (LVar v) with
            | LVar v' -> LDrop(v', go body)
            | LConst _ -> go body
        | LLetLoad(v, width, ptr, body) ->
            LLetLoad(v, width, substValue ptr, if v = target then body else go body)
        | LStore(width, ptr, value, body) ->
            LStore(width, substValue ptr, substValue value, go body)
        | LLetAllocBox(v, initial, body) ->
            LLetAllocBox(v, substValue initial, if v = target then body else go body)
        | LLetLoadBox(v, box, body) ->
            LLetLoadBox(v, substValue box, if v = target then body else go body)
        | LStoreBox(box, value, body) ->
            LStoreBox(substValue box, substValue value, go body)
        | LLetMakeClosure(v, f, captures, body) ->
            LLetMakeClosure(v, f, captures |> List.map substValue, if v = target then body else go body)
        | LLetEnvGet(v, env, slot, body) ->
            LLetEnvGet(v, env, slot, if v = target then body else go body)
        | LLetJsPropGet(v, obj, prop, body) ->
            LLetJsPropGet(v, substValue obj, prop, if v = target then body else go body)
        | LJsPropSet(obj, prop, value, body) ->
            LJsPropSet(substValue obj, prop, substValue value, go body)
        | LLetJsPropGetDyn(v, obj, key, body) ->
            LLetJsPropGetDyn(v, substValue obj, substValue key, if v = target then body else go body)
        | LJsPropSetDyn(obj, key, value, body) ->
            LJsPropSetDyn(substValue obj, substValue key, substValue value, go body)
        | LLetJsArrayGet(v, arr, idx, body) ->
            LLetJsArrayGet(v, substValue arr, substValue idx, if v = target then body else go body)
        | LJsArraySet(arr, idx, value, body) ->
            LJsArraySet(substValue arr, substValue idx, substValue value, go body)
        | LLetJsNewArray(v, elems, body) ->
            LLetJsNewArray(v, elems |> List.map substValue, if v = target then body else go body)
        | LLetJsNewObject(v, props, body) ->
            LLetJsNewObject(v, props |> List.map (fun (name, value) -> name, substValue value), if v = target then body else go body)
        | LLetFuncAddr(v, f, body) ->
            LLetFuncAddr(v, f, if v = target then body else go body)
        | LLetICGet(v, obj, propHash, icDataAddr, body) ->
            LLetICGet(v, substValue obj, propHash, icDataAddr, if v = target then body else go body)
        | LPushCatch(handler, body) ->
            LPushCatch(handler, go body)
        | LPopCatch body ->
            LPopCatch(go body)
        | LLetAwait(v, promise, asyncPromise, resumeCont, body) ->
            LLetAwait(v, substValue promise, asyncPromise, resumeCont, if v = target then body else go body)
        | LCall(v, f, args, body) ->
            LCall(v, f, args |> List.map substValue, if v = target then body else go body)
        | LCallIndirect(v, f, args, body) ->
            LCallIndirect(v, substValue f, args |> List.map substValue, if v = target then body else go body)
        | LJsCall(v, f, args, body) ->
            LJsCall(v, f, args |> List.map substValue, if v = target then body else go body)
        | LJsCallIndirect(v, f, args, body) ->
            LJsCallIndirect(v, substValue f, args |> List.map substValue, if v = target then body else go body)
        | LJsClosureCall(v, closure, args, body) ->
            LJsClosureCall(v, substValue closure, args |> List.map substValue, if v = target then body else go body)
        | LInternalClosureCall(v, closure, args, body) ->
            LInternalClosureCall(v, substValue closure, args |> List.map substValue, if v = target then body else go body)
        | LFSharpClosureCall(v, closure, args, body) ->
            LFSharpClosureCall(v, substValue closure, args |> List.map substValue, if v = target then body else go body)
        | LIfJsBool(cond, thn, els) ->
            LIfJsBool(substValue cond, go thn, go els)
        | LIfRawBool(cond, thn, els) ->
            LIfRawBool(substValue cond, go thn, go els)
        | LTry(body, catches, catchAll) ->
            LTry(
                go body,
                catches |> List.map (fun (tag, pars, handler) -> tag, pars, if shadows pars then handler else go handler),
                catchAll |> Option.map go)
        | LLetCont(name, pars, kind, contBody, body) ->
            let contBody' = if shadows pars then contBody else go contBody
            LLetCont(name, pars, kind, contBody', go body)
        | LAppCont(cont, args) ->
            LAppCont(cont, args |> List.map substValue)
        | LThrow(tag, payload) ->
            LThrow(tag, payload |> List.map substValue)
        | LRethrow depth -> LRethrow depth
        | LHalt value -> LHalt(substValue value)
    go expr

let makeAwaitResumeOsrProgram (input: AwaitResumeOsrInput) (prog: LProgram) : LProgram =
    let contName = input.ContName
    let outcomeTagParam = input.OutcomeTagParam
    let rejectedOutcomeTagBits = input.RejectedOutcomeTagBits
    let resumeValueParam = input.ResumeValueParam
    let throwMarkerBits = input.ThrowMarkerBits
    let rejectedContName = input.RejectedContName
    let oneShotContinuationDefs = collectOneShotContinuationDefs prog
    let existingTargetCaptures = tryFindClosureCaptureValues contName prog |> Option.defaultValue []
    let existingTargetCaptureIds =
        existingTargetCaptures
        |> List.choose (function LVar id -> Some id | LConst _ -> None)
        |> Set.ofList
    let mutable targetExtraCaptures : Ident list = []

    let rememberTargetExtraCaptures (pars: Ident list) (contBody: LExpr) =
        let bound = Set.ofList (contName :: pars)
        let existing = Set.union existingTargetCaptureIds (Set.ofList targetExtraCaptures)
        let extras =
            Set.difference (freeVarsL contBody) bound
            |> Set.filter (fun id -> id <> resumeValueParam && not (Set.contains id existing))
            |> Set.toList
        targetExtraCaptures <- targetExtraCaptures @ extras
        extras

    let prependExtraCaptureLoads (pars: Ident list) (extras: Ident list) (contBody: LExpr) =
        match pars with
        | envParam :: _ ->
            extras
            |> List.mapi (fun i id -> id, existingTargetCaptures.Length + i)
            |> List.foldBack (fun (id, slot) body -> LLetEnvGet(id, envParam, slot, body)) <| contBody
        | [] -> contBody

    let extendTargetClosureCaptures captures =
        if targetExtraCaptures.IsEmpty then captures
        else captures @ (targetExtraCaptures |> List.map LVar)

    let rejectedContDeadBody =
        rejectedContName
        |> Option.bind (fun rejected -> findRejectedContinuationBody resumeValueParam rejected prog)

    let rec replaceAwait = function
        | LLetAwait(var, _, _, _, resumeBody) ->
            let fulfilledReplacement = LLetVal(var, LVar resumeValueParam, resumeBody)
            let replacement =
                match rejectedContName with
                | Some rejected ->
                    let rejectedReplacement =
                        match rejectedContDeadBody with
                        | Some body -> rewriteRejectedExceptionLoads resumeValueParam body |> rewriteAsyncResolve
                        | None ->
                            enterRejectedContinuation resumeValueParam rejected resumeBody
                            |> Option.defaultValue (LThrow(0, [LVar resumeValueParam]))
                    let isRejected = Ident.gen "osrIsRejectedOutcome"
                    LLetPrim(
                        isRejected,
                        LOp(Js.IR.Types.ICmp(Js.IR.Types.W64, Js.IR.Types.Eq)),
                        [LVar outcomeTagParam; LConst rejectedOutcomeTagBits],
                        LIfRawBool(LVar isRejected, rejectedReplacement, fulfilledReplacement))
                | None -> fulfilledReplacement
            dropStaleCatchPops (rewriteAsyncResolve replacement), true
        | expr ->
            let tryReplace child =
                let child', ok = replaceAwait child
                if ok then Some child' else None
            match tryMapOsrSearchChild tryReplace expr with
            | Some expr' -> expr', true
            | None -> expr, false

    and rewriteAsyncResolve = function
        | LLetPrim(_, BuiltinName "promise_resolve_any", [_asyncPromise; value], LHalt _) -> LHalt value
        | LLetPrim(tmp, BuiltinName "promise_resolve_any", [_asyncPromise; value], LDrop(dropVar, LHalt _)) when tmp = dropVar -> LHalt value
        | LThrow(_, value :: _) ->
            let arr = osrFreshName "osrThrow"
            LLetJsNewArray(arr, [LConst throwMarkerBits; value], LHalt(LVar arr))
        | LThrow _ ->
            let arr = osrFreshName "osrThrow"
            LLetJsNewArray(arr, [LConst throwMarkerBits; LConst 3L], LHalt(LVar arr))
        | expr -> mapOsrChildren rewriteAsyncResolve expr

    let rec mapExpr = function
        | LLetCont(n, pars, AwaitResume, contBody, body) when n = contName ->
            let contBody', _ = replaceAwait contBody
            let contBody' = inlineExternalOneShotContinuationApps oneShotContinuationDefs contBody'
            let contBody' = rewriteClosureCallsThroughFnApply contBody'
            let pars' = pars @ [outcomeTagParam; resumeValueParam]
            let contBody' =
                match rejectedContDeadBody with
                | Some _ ->
                    let extras = rememberTargetExtraCaptures pars' contBody'
                    prependExtraCaptureLoads pars' extras contBody'
                | None -> contBody'
            LLetCont(n, pars', AwaitResume, contBody', mapExpr body)
        | LLetMakeClosure(v, f, caps, body) ->
            let caps = if f = contName then extendTargetClosureCaptures caps else caps
            LLetMakeClosure(v, f, caps, mapExpr body)
        | LLetCont(n, ps, k, cb, body) -> LLetCont(n, ps, k, rewriteAsyncResolve (mapExpr cb), mapExpr body)
        | expr -> mapOsrChildren mapExpr expr
    { prog with Functions = prog.Functions |> List.map (fun f -> { f with Body = mapExpr f.Body }); Main = mapExpr prog.Main }

let makeAwaitResumeMicrotaskProgram (prog: LProgram) : LProgram =
    let pendingStateBits = 1L
    let rejectedStateBits = 2L
    let undefinedBits = Js.IR.Types.Tag.Undefined
    let traceResumeArgs = System.Environment.GetEnvironmentVariable("JS_BASELINE_AWAIT_OSR_DEBUG_ARGS") = "1"
    let requiredCaptures = System.Collections.Generic.Dictionary<Ident, FrameSlotOrigin list>()
    let oneShotContinuationDefs = collectOneShotContinuationDefs prog

    let rememberRequiredCaptureOrigin cont origin =
        match requiredCaptures.TryGetValue cont with
        | true, origins when origins |> List.exists ((=) origin) -> ()
        | true, origins -> requiredCaptures.[cont] <- origins @ [origin]
        | false, _ -> requiredCaptures.[cont] <- [origin]

    let requiredCapturesFor cont =
        match requiredCaptures.TryGetValue cont with
        | true, origins -> origins
        | false, _ -> []

    let captureHasOrigin origin captures =
        captures |> List.exists (fun value -> originOfLValue value = origin)

    let captureSlotForOrigin origin preferred captures =
        captures
        |> List.tryFindIndex (fun value ->
            match preferred, value with
            | Some id, LVar captured when captured = id -> true
            | _ -> originOfLValue value = origin)

    let appendRequiredCaptures visible cont captures =
        (captures, requiredCapturesFor cont)
        ||> List.fold (fun captures origin ->
            if captureHasOrigin origin captures then
                captures
            else
                match tryFindVisibleFrameOrigin origin visible with
                | Some id -> captures @ [LVar id]
                | None -> captures)

    let rec replaceClosureCaptures target captures = function
        | LLetMakeClosure(v, f, _, body) when v = target && f = target ->
            LLetMakeClosure(v, f, captures, replaceClosureCaptures target captures body)
        | expr ->
            mapOsrChildren (replaceClosureCaptures target captures) expr

    let traceAwaitResumeArgs reactionStateParam reactionValueParam body =
        if not traceResumeArgs then
            body
        else
            let globalObj = osrFreshName "osrAwaitDebugGlobal"
            LLetPrim(
                globalObj,
                javaScriptBuiltin "load_global_this",
                [],
                LJsPropSet(
                    LVar globalObj,
                    "__promiseDebugCalleeState",
                    LVar reactionStateParam,
                    LJsPropSet(
                        LVar globalObj,
                        "__promiseDebugCalleeValue",
                        LVar reactionValueParam,
                        body)))

    let rejectOuterAsync asyncReject asyncPromise value =
        match asyncReject with
        | Some rejectFn ->
            let argsArray = osrFreshName "osrRejectArgs"
            let rejectTmp = osrFreshName "osrAwaitReject"
            LLetJsNewArray(
                argsArray,
                [LVar value],
                LLetPrim(
                    rejectTmp,
                    javaScriptBuiltin "fn_apply",
                        [LVar rejectFn; LConst Js.IR.Types.Tag.Undefined; LVar argsArray],
                        LHalt(LVar asyncPromise)))
        | None ->
            LThrow(0, [LVar value])

    let resolveOuterAsync result asyncPromise value body =
        LLetPrim(result, javaScriptBuiltin "promise_resolve_any", [LVar asyncPromise; value], body)

    let rewriteFulfilledAsyncResolveCalls asyncResolve asyncPromise expr =
        match asyncResolve with
        | None -> expr
        | Some resolveFn ->
            let rec go = function
                | LInternalClosureCall(v, LVar fn, args, body) when fn = resolveFn ->
                    match args with
                    | [_; value] ->
                        resolveOuterAsync v asyncPromise value (go body)
                    | [value] ->
                        resolveOuterAsync v asyncPromise value (go body)
                    | _ ->
                        LInternalClosureCall(v, LVar fn, args, go body)
                | expr -> mapOsrChildren go expr
            go expr

    let rewriteRejectedAbruptCompletions asyncReject asyncPromise originalValue expr =
        let rec go = function
            | LRethrow _ ->
                rejectOuterAsync asyncReject asyncPromise originalValue
            | LThrow(tag, [LConst _]) when tag < 0 ->
                rejectOuterAsync asyncReject asyncPromise originalValue
            | LThrow(_, [LConst bits]) when bits = Js.IR.Types.Tag.Undefined ->
                rejectOuterAsync asyncReject asyncPromise originalValue
            | LThrow(_, value :: _) ->
                match value with
                | LVar id -> rejectOuterAsync asyncReject asyncPromise id
                | LConst bits ->
                    let thrown = osrFreshName "osrThrownConst"
                    LLetVal(thrown, LConst bits, rejectOuterAsync asyncReject asyncPromise thrown)
            | LThrow _ ->
                rejectOuterAsync asyncReject asyncPromise originalValue
            | expr -> mapOsrChildren go expr
        go expr

    let rec replaceFirstAwait asyncResolve asyncReject reactionStateParam reactionValueParam = function
        | LLetAwait(var, promise, asyncPromise, _, resumeBody) ->
            let hasReactionOutcome = osrFreshName "osrAwaitHasReactionOutcome"
            let makeFulfilledBody awaitResult =
                resumeBody
                |> freshenBinders
                |> substituteFreeValue var (LVar awaitResult)
                |> rewriteFulfilledAsyncResolveCalls asyncResolve asyncPromise
            let makeRejectedBody value =
                match tryAwaitRejectedTarget var with
                | Some (_, rejected) ->
                    match findRejectedContinuationBody value rejected prog with
                    | Some body ->
                        rewriteRejectedExceptionLoads value body
                        |> rewriteRejectedAbruptCompletions asyncReject asyncPromise value
                    | None ->
                        enterRejectedContinuation value rejected resumeBody
                        |> Option.map (rewriteRejectedAbruptCompletions asyncReject asyncPromise value)
                        |> Option.defaultValue (rejectOuterAsync asyncReject asyncPromise value)
                | None ->
                    rejectOuterAsync asyncReject asyncPromise value
            let bindValueAndResume stateValue valueValue =
                let state = osrFreshName "osrAwaitState"
                let value = osrFreshName "osrAwaitValue"
                let awaitResult = osrFreshName (Ident.name var)
                let isPending = osrFreshName "osrAwaitIsPending"
                let isRejected = osrFreshName "osrAwaitIsRejected"
                LLetVal(
                    state,
                    stateValue,
                    LLetVal(
                        value,
                        valueValue,
                        LLetVal(
                            awaitResult,
                            LVar value,
                            LLetPrim(
                                isPending,
                                LOp(Js.IR.Types.ICmp(Js.IR.Types.W64, Js.IR.Types.Eq)),
                                [LVar state; LConst pendingStateBits],
                                LIfRawBool(
                                    LVar isPending,
                                    LHalt(LConst undefinedBits),
                                    LLetPrim(
                                        isRejected,
                                        LOp(Js.IR.Types.ICmp(Js.IR.Types.W64, Js.IR.Types.Eq)),
                                        [LVar state; LConst rejectedStateBits],
                                        LIfRawBool(LVar isRejected, makeRejectedBody value, makeFulfilledBody awaitResult)))))))
            let pollPromise =
                let state = osrFreshName "osrAwaitState"
                let value = osrFreshName "osrAwaitValue"
                LLetPrim(
                    state,
                    javaScriptBuiltin "promise_get_state_any",
                    [promise],
                    LLetPrim(
                        value,
                        javaScriptBuiltin "promise_get_value_any",
                        [promise],
                        bindValueAndResume (LVar state) (LVar value)))
            let reactionOutcome =
                let decodedReactionState = osrFreshName "osrAwaitReactionState"
                LLetPrim(
                    decodedReactionState,
                    LOp(Js.IR.Types.IShr Js.IR.Types.W64),
                    [LVar reactionStateParam; LConst 3L],
                    bindValueAndResume (LVar decodedReactionState) (LVar reactionValueParam))
            let replacement =
                LLetPrim(
                    hasReactionOutcome,
                    LOp(Js.IR.Types.ICmp(Js.IR.Types.W64, Js.IR.Types.Ne)),
                    [LVar reactionStateParam; LConst undefinedBits],
                    LIfRawBool(LVar hasReactionOutcome, reactionOutcome, pollPromise))
            replacement |> dropStaleCatchPops |> dropUnusedContinuations, true
        | expr ->
            let tryReplace child =
                let child', ok = replaceFirstAwait asyncResolve asyncReject reactionStateParam reactionValueParam child
                if ok then Some child' else None
            match tryMapOsrSearchChild tryReplace expr with
            | Some expr' -> expr', true
            | None -> expr, false

    let requiredAsyncResolve visible =
        tryFindVisibleFrameOrigin FrameAsyncResolve visible

    let requiredAsyncReject visible =
        tryFindVisibleFrameOrigin FrameAsyncReject visible

    let requiredOriginsForContinuation visible kind =
        match kind with
        | AwaitResume ->
            [ match requiredAsyncResolve visible with
              | Some _ -> yield FrameAsyncResolve
              | None -> ()
              match requiredAsyncReject visible with
              | Some _ -> yield FrameAsyncReject
              | None -> () ]
        | _ -> []

    let rec collectRequiredOriginsForNestedContinuations visible expr =
        let mutable origins = []
        let remember origin =
            if not (origins |> List.exists ((=) origin)) then
                origins <- origins @ [origin]
        match expr with
        | LLetCont(_, _, kind, _, _) ->
            requiredOriginsForContinuation visible kind |> List.iter remember
        | _ -> ()
        mapOsrChildren (fun child ->
            collectRequiredOriginsForNestedContinuations visible child |> List.iter remember
            child) expr
        |> ignore
        origins

    let rec mapExpr visible = function
        | LLetCont(n, pars, AwaitResume, contBody, body) ->
            let reactionStateParam = osrFreshName "osrReactionState"
            let reactionValueParam = osrFreshName "osrReactionValue"
            let contVisible = addVisibleFrameOrigins pars visible
            let asyncResolve = requiredAsyncResolve visible
            let asyncReject = requiredAsyncReject visible
            requiredOriginsForContinuation visible AwaitResume |> List.iter (rememberRequiredCaptureOrigin n)
            let contBodyForReplace = mapExpr contVisible contBody
            let contBody', _ = replaceFirstAwait asyncResolve asyncReject reactionStateParam reactionValueParam contBodyForReplace
            let contBody' = dropUnusedContinuations contBody'
            let contBody' = inlineExternalOneShotContinuationApps oneShotContinuationDefs contBody'
            let contBody' = dropUnusedContinuations contBody'
            let contBody' = rewriteClosureCallsThroughFnApply contBody'
            let contBody' = traceAwaitResumeArgs reactionStateParam reactionValueParam contBody'
            let captures0 = tryFindClosureCaptureValuesInExpr n body |> Option.defaultValue [] |> appendRequiredCaptures visible n
            let existingEnvParam =
                match pars with
                | envParam :: _ when isEnvParam envParam -> Some envParam
                | _ -> None
            let compactPars =
                match existingEnvParam with
                | Some envParam -> [envParam; reactionStateParam; reactionValueParam]
                | None -> [reactionStateParam; reactionValueParam]
            let freeCaptureIds =
                Set.difference (freeVarsL contBody') (Set.ofList (n :: compactPars))
                |> Set.toList
            let captures = captures0 |> appendMissingIdentCaptures visible freeCaptureIds
            let envLoads =
                freeCaptureIds
                |> List.choose (fun id ->
                    captureSlotForIdentOrOrigin id captures
                    |> Option.map (fun slot -> id, slot))
            let envParamOpt, pars' =
                match existingEnvParam with
                | Some envParam ->
                    Some envParam, [envParam; reactionStateParam; reactionValueParam]
                | None ->
                    match envLoads with
                    | _ :: _ ->
                        let envParam = osrFreshName "env"
                        FrameState.set envParam FrameEnv
                        Some envParam, [envParam; reactionStateParam; reactionValueParam]
                    | [] ->
                        None, [reactionStateParam; reactionValueParam]
            let contBody' =
                match envParamOpt with
                | Some envParam ->
                    (envLoads, contBody')
                    ||> List.foldBack (fun (id, slot) body -> LLetEnvGet(id, envParam, slot, body))
                | None -> contBody'
            let body' =
                mapExpr visible body
                |> replaceClosureCaptures n captures
            LLetCont(n, pars', AwaitResume, contBody', body')
        | LLetCont(n, pars, Escaping, contBody, body) ->
            let requiredOrigins = collectRequiredOriginsForNestedContinuations visible contBody
            requiredOrigins |> List.iter (rememberRequiredCaptureOrigin n)
            let captures = tryFindClosureCaptureValuesInExpr n body |> Option.defaultValue [] |> appendRequiredCaptures visible n
            let requiredLoads =
                requiredOrigins
                |> List.choose (fun origin ->
                    tryFindVisibleFrameOrigin origin visible
                    |> Option.bind (fun source ->
                        captureSlotForOrigin origin (Some source) captures
                        |> Option.map (fun slot -> origin, source, slot)))
            let envParamOpt, pars' =
                match pars with
                | envParam :: _ when isEnvParam envParam -> Some envParam, pars
                | _ ->
                    match requiredLoads with
                    | _ :: _ ->
                        let envParam = osrFreshName "env"
                        FrameState.set envParam FrameEnv
                        Some envParam, envParam :: pars
                    | [] -> None, pars
            let contVisible =
                let baseVisible = addVisibleFrameOrigins pars' Map.empty
                (baseVisible, requiredLoads)
                ||> List.fold (fun visible (origin, source, _) -> Map.add origin source visible)
            let contBody' = mapExpr contVisible contBody
            let contBody' =
                match envParamOpt with
                | Some envParam ->
                    List.foldBack (fun (_, source, slot) body -> LLetEnvGet(source, envParam, slot, body)) requiredLoads contBody'
                | None -> contBody'
            LLetCont(n, pars', Escaping, contBody', mapExpr visible body)
        | LLetVal(v, x, body) ->
            LLetVal(v, x, mapExpr (addVisibleFrameOrigin visible v) body)
        | LLetPrim(v, p, args, body) ->
            LLetPrim(v, p, args, mapExpr (addVisibleFrameOrigin visible v) body)
        | LLetDup(a, b, x, body) ->
            let visible' = addVisibleFrameOrigin (addVisibleFrameOrigin visible a) b
            LLetDup(a, b, x, mapExpr visible' body)
        | LDrop(v, body) ->
            LDrop(v, mapExpr visible body)
        | LLetLoad(v, width, ptr, body) ->
            LLetLoad(v, width, ptr, mapExpr (addVisibleFrameOrigin visible v) body)
        | LStore(width, ptr, value, body) ->
            LStore(width, ptr, value, mapExpr visible body)
        | LLetAllocBox(v, initial, body) ->
            LLetAllocBox(v, initial, mapExpr (addVisibleFrameOrigin visible v) body)
        | LLetLoadBox(v, box, body) ->
            LLetLoadBox(v, box, mapExpr (addVisibleFrameOrigin visible v) body)
        | LStoreBox(box, value, body) ->
            LStoreBox(box, value, mapExpr visible body)
        | LLetMakeClosure(v, f, caps, body) ->
            let caps = appendRequiredCaptures visible f caps
            LLetMakeClosure(v, f, caps, mapExpr (addVisibleFrameOrigin visible v) body)
        | LLetEnvGet(v, env, slot, body) ->
            LLetEnvGet(v, env, slot, mapExpr (addVisibleFrameOrigin visible v) body)
        | LLetJsPropGet(v, obj, prop, body) ->
            LLetJsPropGet(v, obj, prop, mapExpr (addVisibleFrameOrigin visible v) body)
        | LLetJsPropGetDyn(v, obj, key, body) ->
            LLetJsPropGetDyn(v, obj, key, mapExpr (addVisibleFrameOrigin visible v) body)
        | LLetJsArrayGet(v, arr, idx, body) ->
            LLetJsArrayGet(v, arr, idx, mapExpr (addVisibleFrameOrigin visible v) body)
        | LLetJsNewArray(v, elems, body) ->
            LLetJsNewArray(v, elems, mapExpr (addVisibleFrameOrigin visible v) body)
        | LLetJsNewObject(v, props, body) ->
            LLetJsNewObject(v, props, mapExpr (addVisibleFrameOrigin visible v) body)
        | LLetFuncAddr(v, f, body) ->
            LLetFuncAddr(v, f, mapExpr (addVisibleFrameOrigin visible v) body)
        | LLetICGet(v, obj, propHash, icDataAddr, body) ->
            LLetICGet(v, obj, propHash, icDataAddr, mapExpr (addVisibleFrameOrigin visible v) body)
        | LPushCatch(handler, body) ->
            LPushCatch(handler, mapExpr visible body)
        | LPopCatch body ->
            LPopCatch(mapExpr visible body)
        | LLetAwait(v, promise, asyncPromise, resumeCont, body) ->
            LLetAwait(v, promise, asyncPromise, resumeCont, mapExpr (addVisibleFrameOrigin visible v) body)
        | LCall(v, f, args, body) ->
            LCall(v, f, args, mapExpr (addVisibleFrameOrigin visible v) body)
        | LCallIndirect(v, addr, args, body) ->
            LCallIndirect(v, addr, args, mapExpr (addVisibleFrameOrigin visible v) body)
        | LJsCall(v, f, args, body) ->
            LJsCall(v, f, args, mapExpr (addVisibleFrameOrigin visible v) body)
        | LJsCallIndirect(v, addr, args, body) ->
            LJsCallIndirect(v, addr, args, mapExpr (addVisibleFrameOrigin visible v) body)
        | LJsClosureCall(v, closure, args, body) ->
            LJsClosureCall(v, closure, args, mapExpr (addVisibleFrameOrigin visible v) body)
        | LInternalClosureCall(v, closure, args, body) ->
            LInternalClosureCall(v, closure, args, mapExpr (addVisibleFrameOrigin visible v) body)
        | LFSharpClosureCall(v, closure, args, body) ->
            LFSharpClosureCall(v, closure, args, mapExpr (addVisibleFrameOrigin visible v) body)
        | LLetCont(n, ps, k, cb, body) ->
            LLetCont(n, ps, k, mapExpr (addVisibleFrameOrigins ps visible) cb, mapExpr visible body)
        | LJsPropSet(o, p, v, body) ->
            LJsPropSet(o, p, v, mapExpr visible body)
        | LJsPropSetDyn(o, k, v, body) ->
            LJsPropSetDyn(o, k, v, mapExpr visible body)
        | LJsArraySet(a, i, v, body) ->
            LJsArraySet(a, i, v, mapExpr visible body)
        | LIfJsBool(c, thn, els) ->
            LIfJsBool(c, mapExpr visible thn, mapExpr visible els)
        | LIfRawBool(c, thn, els) ->
            LIfRawBool(c, mapExpr visible thn, mapExpr visible els)
        | LTry(body, catches, catchAll) ->
            LTry(
                mapExpr visible body,
                catches |> List.map (fun (tag, ps, handler) -> tag, ps, mapExpr (addVisibleFrameOrigins ps visible) handler),
                catchAll |> Option.map (mapExpr visible))
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ as expr ->
            expr

    {
        prog with
            Functions =
                prog.Functions
                |> List.map (fun f -> { f with Body = mapExpr (addVisibleFrameOrigins f.Params Map.empty) f.Body })
            Main = mapExpr Map.empty prog.Main
    }

let rewriteAwaitResumeBoxCaptures (prog: LProgram) : LProgram =
    let awaitResumeConts = System.Collections.Generic.HashSet<Ident>()
    let rec collect = function
        | LLetCont(name, _, AwaitResume, contBody, body) ->
            awaitResumeConts.Add(name) |> ignore
            collect contBody
            collect body
        | expr ->
            mapOsrChildren (fun child -> collect child; child) expr |> ignore
    prog.Functions |> List.iter (fun f -> collect f.Body)
    collect prog.Main

    let boxedCaptureSlots = System.Collections.Generic.Dictionary<Ident, Map<int, Ident>>()
    let rememberBoxedCapture cont slot valueId =
        let existing =
            match boxedCaptureSlots.TryGetValue cont with
            | true, slots -> slots
            | _ -> Map.empty
        boxedCaptureSlots.[cont] <- Map.add slot valueId existing

    let rewriteEnvLoads cont expr =
        let slots =
            match boxedCaptureSlots.TryGetValue cont with
            | true, slots -> slots
            | _ -> Map.empty
        if Map.isEmpty slots then
            expr
        else
            let boxedVars = System.Collections.Generic.Dictionary<Ident, Ident>()
            let rec replaceEnvLoads = function
                | LLetEnvGet(v, env, slot, body) ->
                    match Map.tryFind slot slots with
                    | Some valueId when v = valueId ->
                        let boxId = osrFreshName (Ident.name valueId + "Box")
                        FrameState.set boxId (FrameBox(Ident.toLabel boxId, FrameState.getOrUnknown valueId))
                        boxedVars.[valueId] <- boxId
                        LLetEnvGet(boxId, env, slot, replaceEnvLoads body)
                    | _ ->
                        LLetEnvGet(v, env, slot, replaceEnvLoads body)
                | expr -> mapOsrChildren replaceEnvLoads expr

            let expr = replaceEnvLoads expr
            let boxedVarMap = boxedVars |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq
            let boxedUses values =
                values
                |> List.choose (function
                    | LVar id ->
                        boxedVarMap
                        |> Map.tryFind id
                        |> Option.map (fun boxId -> id, boxId)
                    | LConst _ -> None)
                |> List.distinctBy fst
            let wrapReloads values body =
                (boxedUses values, body)
                ||> List.foldBack (fun (valueId, boxId) acc -> LLetLoadBox(valueId, LVar boxId, acc))
            let rec reload = function
                | LLetVal(v, value, body) ->
                    wrapReloads [value] (LLetVal(v, value, reload body))
                | LLetPrim(v, prim, args, body) ->
                    wrapReloads args (LLetPrim(v, prim, args, reload body))
                | LLetDup(a, b, source, body) ->
                    wrapReloads [source] (LLetDup(a, b, source, reload body))
                | LDrop(v, body) ->
                    wrapReloads [LVar v] (LDrop(v, reload body))
                | LLetLoad(v, width, ptr, body) ->
                    wrapReloads [ptr] (LLetLoad(v, width, ptr, reload body))
                | LStore(width, ptr, value, body) ->
                    wrapReloads [ptr; value] (LStore(width, ptr, value, reload body))
                | LLetAllocBox(v, initial, body) ->
                    wrapReloads [initial] (LLetAllocBox(v, initial, reload body))
                | LLetLoadBox(v, box, body) ->
                    wrapReloads [box] (LLetLoadBox(v, box, reload body))
                | LStoreBox(box, value, body) ->
                    wrapReloads [box; value] (LStoreBox(box, value, reload body))
                | LLetMakeClosure(v, f, captures, body) ->
                    wrapReloads captures (LLetMakeClosure(v, f, captures, reload body))
                | LLetEnvGet(v, env, slot, body) ->
                    LLetEnvGet(v, env, slot, reload body)
                | LLetJsPropGet(v, obj, prop, body) ->
                    wrapReloads [obj] (LLetJsPropGet(v, obj, prop, reload body))
                | LJsPropSet(obj, prop, value, body) ->
                    wrapReloads [obj; value] (LJsPropSet(obj, prop, value, reload body))
                | LLetJsPropGetDyn(v, obj, key, body) ->
                    wrapReloads [obj; key] (LLetJsPropGetDyn(v, obj, key, reload body))
                | LJsPropSetDyn(obj, key, value, body) ->
                    wrapReloads [obj; key; value] (LJsPropSetDyn(obj, key, value, reload body))
                | LLetJsArrayGet(v, arr, idx, body) ->
                    wrapReloads [arr; idx] (LLetJsArrayGet(v, arr, idx, reload body))
                | LJsArraySet(arr, idx, value, body) ->
                    wrapReloads [arr; idx; value] (LJsArraySet(arr, idx, value, reload body))
                | LLetJsNewArray(v, elems, body) ->
                    wrapReloads elems (LLetJsNewArray(v, elems, reload body))
                | LLetJsNewObject(v, props, body) ->
                    wrapReloads (props |> List.map snd) (LLetJsNewObject(v, props, reload body))
                | LLetFuncAddr(v, f, body) ->
                    LLetFuncAddr(v, f, reload body)
                | LLetICGet(v, obj, propHash, icDataAddr, body) ->
                    wrapReloads [obj] (LLetICGet(v, obj, propHash, icDataAddr, reload body))
                | LPushCatch(handler, body) ->
                    LPushCatch(handler, reload body)
                | LPopCatch body ->
                    LPopCatch(reload body)
                | LLetAwait(v, promise, asyncPromise, resumeCont, body) ->
                    wrapReloads [promise] (LLetAwait(v, promise, asyncPromise, resumeCont, reload body))
                | LCall(v, f, args, body) ->
                    wrapReloads args (LCall(v, f, args, reload body))
                | LCallIndirect(v, f, args, body) ->
                    wrapReloads (f :: args) (LCallIndirect(v, f, args, reload body))
                | LJsCall(v, f, args, body) ->
                    wrapReloads args (LJsCall(v, f, args, reload body))
                | LJsCallIndirect(v, f, args, body) ->
                    wrapReloads (f :: args) (LJsCallIndirect(v, f, args, reload body))
                | LJsClosureCall(v, closure, args, body) ->
                    wrapReloads (closure :: args) (LJsClosureCall(v, closure, args, reload body))
                | LInternalClosureCall(v, closure, args, body) ->
                    wrapReloads (closure :: args) (LInternalClosureCall(v, closure, args, reload body))
                | LFSharpClosureCall(v, closure, args, body) ->
                    wrapReloads (closure :: args) (LFSharpClosureCall(v, closure, args, reload body))
                | LIfJsBool(cond, thn, els) ->
                    wrapReloads [cond] (LIfJsBool(cond, reload thn, reload els))
                | LIfRawBool(cond, thn, els) ->
                    wrapReloads [cond] (LIfRawBool(cond, reload thn, reload els))
                | LTry(body, catches, catchAll) ->
                    LTry(
                        reload body,
                        catches |> List.map (fun (tag, pars, handler) -> tag, pars, reload handler),
                        catchAll |> Option.map reload)
                | LLetCont(name, pars, kind, contBody, body) ->
                    LLetCont(name, pars, kind, reload contBody, reload body)
                | LAppCont(k, args) ->
                    wrapReloads args (LAppCont(k, args))
                | LThrow(tag, payload) ->
                    wrapReloads payload (LThrow(tag, payload))
                | LRethrow _ as expr -> expr
                | LHalt value ->
                    wrapReloads [value] (LHalt value)
            reload expr

    let collectLocalBoxes expr =
        let boxes = System.Collections.Generic.Dictionary<string, Ident>()
        let rec walk = function
            | LLetAllocBox(v, _, body) ->
                match FrameState.getOrUnknown v with
                | FrameBox(_, FrameLocal name) when not (boxes.ContainsKey name) ->
                    boxes.[name] <- v
                | _ -> ()
                walk body
            | expr ->
                mapOsrChildren (fun child -> walk child; child) expr |> ignore
        walk expr
        boxes |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq

    let rec go (fallbackBoxes: Map<string, Ident>) (visibleBoxes: Map<string, Ident>) expr =
        match expr with
        | LLetAllocBox(v, initial, body) ->
            let visibleBoxes' =
                match FrameState.getOrUnknown v with
                | FrameBox(_, FrameLocal name) -> Map.add name v visibleBoxes
                | _ -> visibleBoxes
            LLetAllocBox(v, initial, go fallbackBoxes visibleBoxes' body)
        | LLetMakeClosure(v, f, captures, body) when awaitResumeConts.Contains f ->
            let captures' =
                captures
                |> List.mapi (fun slot capture ->
                    match capture with
                    | LVar id ->
                        match FrameState.getOrUnknown id with
                        | FrameLocal name ->
                            match Map.tryFind name visibleBoxes |> Option.orElseWith (fun () -> Map.tryFind name fallbackBoxes) with
                            | Some boxId ->
                                rememberBoxedCapture f slot id
                                LVar boxId
                            | None -> capture
                        | _ -> capture
                    | _ -> capture)
            LLetMakeClosure(v, f, captures', go fallbackBoxes visibleBoxes body)
        | LLetCont(name, pars, kind, contBody, body) ->
            let body' = go fallbackBoxes visibleBoxes body
            let contBody' = go fallbackBoxes visibleBoxes contBody
            let contBody'' =
                match kind with
                | AwaitResume -> rewriteEnvLoads name contBody'
                | _ -> contBody'
            LLetCont(name, pars, kind, contBody'', body')
        | expr ->
            mapOsrChildren (go fallbackBoxes visibleBoxes) expr

    {
        prog with
            Functions =
                prog.Functions
                |> List.map (fun f ->
                    let boxes = collectLocalBoxes f.Body
                    { f with Body = go boxes Map.empty f.Body })
            Main =
                let boxes = collectLocalBoxes prog.Main
                go boxes Map.empty prog.Main
    }

// ============================================================================
// Await-resume continuation extraction (baseline OSR resume materialization)
//
// The resume continuation for a canonical await site is the AwaitResume
// continuation the CPS tier emitted for that site. Materializing it means:
// take the microtask-form program, keep ONLY that continuation plus the nested
// resumes reachable from it, lift them to top-level functions, and reserve
// func-table slots for them.
//
// Every traversal below goes through the shared OSR child combinators
// (`iterOsrChildren` / `existsOsrChild`). There is no per-walker copy of the
// LExpr case list, and no correlation by cursor or walk order.
// ============================================================================

/// Visit every child of `expr` (continuation bodies included).
let private iterOsrChildren (visit: LExpr -> unit) (expr: LExpr) : unit =
    mapOsrChildren (fun child -> visit child; child) expr |> ignore

/// Does any child of `expr` satisfy `pred`?
let private existsOsrChild (pred: LExpr -> bool) (expr: LExpr) : bool =
    tryPickOsrSearchChild (fun child -> if pred child then Some() else None) expr
    |> Option.isSome

/// A parameter the CPS tier tagged as the closure environment. Strictly by
/// frame origin: a parameter is never classified by its name.
let private isFrameEnvParam (p: Ident) =
    match FrameState.tryGet p with
    | Some FrameEnv -> true
    | _ -> false

let private iterProgram (visit: LExpr -> unit) (prog: LProgram) =
    for f in prog.Functions do
        visit f.Body
    visit prog.Main

/// The lifted continuation takes an env parameter if its first parameter is the
/// frame env, or if the body dereferences that parameter as an environment.
let private contHasEnvParam (pars: Ident list) (contBody: LExpr) =
    match pars with
    | [] -> false
    | envParam :: _ ->
        if isFrameEnvParam envParam then
            true
        else
            let rec usesAsEnv expr =
                match expr with
                | LLetEnvGet(_, env, _, _) when env = envParam -> true
                | _ -> existsOsrChild usesAsEnv expr
            usesAsEnv contBody

/// Labels of the AwaitResume continuations whose ident satisfies `pick`.
let private awaitResumeContLabelsWhere (pick: Ident -> bool) (prog: LProgram) =
    let labels = System.Collections.Generic.HashSet<string>()
    let rec walk expr =
        match expr with
        | LLetCont(name, _, AwaitResume, _, _) when pick name ->
            labels.Add(Ident.toLabel name) |> ignore
        | _ -> ()
        iterOsrChildren walk expr
    iterProgram walk prog
    labels |> Set.ofSeq

/// Labels of every AwaitResume continuation declared inside the bodies of the
/// continuations named by `roots` — the resumes a resume can itself reach.
let private nestedAwaitResumeContLabels (roots: Set<string>) (prog: LProgram) =
    if Set.isEmpty roots then
        Set.empty
    else
        let labels = System.Collections.Generic.HashSet<string>()
        let rec collectAll expr =
            match expr with
            | LLetCont(name, _, AwaitResume, _, _) -> labels.Add(Ident.toLabel name) |> ignore
            | _ -> ()
            iterOsrChildren collectAll expr
        let rec walk expr =
            match expr with
            | LLetCont(name, _, AwaitResume, contBody, _) when Set.contains (Ident.toLabel name) roots ->
                collectAll contBody
            | _ -> ()
            iterOsrChildren walk expr
        iterProgram walk prog
        labels |> Set.ofSeq

let private containsAwaitResumeCont (targets: Set<string>) (expr: LExpr) =
    let rec loop expr =
        match expr with
        | LLetCont(name, _, AwaitResume, _, _) when Set.contains (Ident.toLabel name) targets -> true
        | _ -> existsOsrChild loop expr
    loop expr

/// Lift the target AwaitResume continuations to top-level functions so they can
/// be given func-table entries and entered directly from baseline.
let private liftAwaitResumeConts (targets: Set<string>) (prog: LProgram) =
    if Set.isEmpty targets then
        prog
    else
        let seen =
            System.Collections.Generic.HashSet<string>(prog.Functions |> List.map (fun f -> Ident.toLabel f.Name))
        let lifted = ResizeArray<LFunDef>()
        let rec walk expr =
            match expr with
            | LLetCont(name, pars, AwaitResume, contBody, _) ->
                let label = Ident.toLabel name
                if Set.contains label targets && seen.Add label then
                    lifted.Add {
                        Name = name
                        Params = pars
                        HasThisParam = false
                        HasEnvParam = contHasEnvParam pars contBody
                        Body = contBody
                    }
            | _ -> ()
            iterOsrChildren walk expr
        iterProgram walk prog
        if lifted.Count = 0 then prog
        else { prog with Functions = prog.Functions @ (lifted |> List.ofSeq) }

/// Drop everything that cannot reach a target resume continuation: descriptor
/// materialization must not lower unrelated code.
let private filterAwaitResumeProgram (targets: Set<string>) (prog: LProgram) =
    if Set.isEmpty targets then
        prog
    else
        let functions =
            prog.Functions
            |> List.filter (fun f ->
                Set.contains (Ident.toLabel f.Name) targets || containsAwaitResumeCont targets f.Body)
        let main =
            if containsAwaitResumeCont targets prog.Main then prog.Main
            else LHalt(LConst Tag.Undefined)
        { prog with Functions = functions; Main = main }

/// Force a func-table slot for every target continuation by touching it from
/// Main; the lowering only registers functions it sees referenced.
let private reserveAwaitResumeFuncTableSlots (targets: Set<string>) (prog: LProgram) =
    let targetFunctions =
        prog.Functions
        |> List.filter (fun f -> Set.contains (Ident.toLabel f.Name) targets)
    if targetFunctions.IsEmpty then
        prog
    else
        let main =
            List.foldBack
                (fun (f: LFunDef) body ->
                    let tmp = Ident.gen "osrReserveClosure"
                    LLetMakeClosure(tmp, f.Name, [], LDrop(tmp, body)))
                targetFunctions
                prog.Main
        { prog with Main = main }

/// Parameter shape of each AwaitResume continuation *after* the microtask
/// transform: the transform can add captures, so the pre-transform CPS info is
/// not authoritative about the lowered signature.
let private awaitResumeContParamShapes (prog: LProgram) =
    let counts = System.Collections.Generic.Dictionary<string, int>()
    let hasEnvParam = System.Collections.Generic.Dictionary<string, bool>()
    let rec walk expr =
        match expr with
        | LLetCont(name, pars, AwaitResume, _, _) ->
            let label = Ident.toLabel name
            counts.[label] <- pars.Length
            hasEnvParam.[label] <- pars |> List.exists isFrameEnvParam
        | _ -> ()
        iterOsrChildren walk expr
    iterProgram walk prog
    counts |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq,
    hasEnvParam |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq

type AwaitResumeProgram = {
    /// Microtask-form program containing only the requested resume
    /// continuations (and their nested resumes), lifted to top-level functions.
    Program: LProgram
    /// Continuation label -> lowered parameter count.
    ParamCounts: Map<string, int>
    /// Continuation label -> whether the lowered continuation takes an env param.
    HasEnvParam: Map<string, bool>
}

/// The resume continuations named by `contNames`, materialized as lowerable
/// top-level functions. `contNames` are the continuation idents the CPS tier
/// emitted for the requested canonical await site: identity in, identity out.
let buildAwaitResumeProgram (contNames: Ident list) (prog: LProgram) : AwaitResumeProgram =
    let rootLabels = contNames |> List.map Ident.toLabel |> Set.ofList
    // The microtask transform freshens binders, so a root continuation reappears
    // under a new ident sharing the original base name.
    let rootBases = contNames |> List.map Ident.name |> Set.ofList
    let microtaskProg = makeAwaitResumeMicrotaskProgram prog
    let transformed =
        awaitResumeContLabelsWhere (fun name -> Set.contains (Ident.name name) rootBases) microtaskProg
    let descendants = nestedAwaitResumeContLabels transformed microtaskProg
    let targets = Set.unionMany [ rootLabels; transformed; descendants ]
    let program =
        microtaskProg
        |> liftAwaitResumeConts targets
        |> filterAwaitResumeProgram targets
        |> reserveAwaitResumeFuncTableSlots targets
    let paramCounts, hasEnvParam = awaitResumeContParamShapes program
    { Program = program; ParamCounts = paramCounts; HasEnvParam = hasEnvParam }

let collectAwaitResumeInfos (prog: LProgram) : AwaitResumeInfo list =
    propagateLinearFrameOrigins prog
    let infos = ResizeArray<AwaitResumeInfo>()
    let liveParams = lazy (collectContLiveParamSets prog)
    let envParams = collectLinearityEnvParams prog

    let rec tryFindAwait = function
        | LLetAwait(var, promise, asyncPromise, resumeCont, resumeBody) ->
            Some(var, promise, asyncPromise, resumeCont, resumeBody)
        | expr -> tryPickOsrSearchChild tryFindAwait expr

    let rec walk enclosing visible e =
        match e with
        | LLetCont(name, pars, AwaitResume, contBody, body) ->
            let contVisible = addVisibleFrameOrigins pars visible
            let awaitInfo = tryFindAwait contBody
            let contFree = Set.difference (freeVarsL contBody) (Set.ofList (name :: pars)) |> Set.toList
            let resumeFree =
                match awaitInfo with
                | Some(v, _, _, _, resumeBody) -> Set.difference (freeVarsL resumeBody) (Set.ofList (name :: v :: pars)) |> Set.toList
                | None -> []
            let envBindings = leadingEnvBindings contBody
            let envUses = meaningfulValueUses liveParams.Value contBody
            let asyncRejectId =
                tryFindVisibleFrameOrigin FrameAsyncReject visible
            let captureValues0 = defaultArg (tryFindClosureCaptureValuesInExpr name body) []
            let captureValues1 =
                match asyncRejectId with
                | Some id when not (captureValues0 |> List.exists (fun value -> originOfLValue value = FrameAsyncReject)) ->
                    captureValues0 @ [LVar id]
                | _ -> captureValues0
            let requiredFreeCaptures =
                (contFree @ resumeFree)
                |> List.distinct
            let captureValues =
                captureValues1 |> appendMissingIdentCaptures visible requiredFreeCaptures
            let resumeUses =
                match awaitInfo with
                | Some(_, _, _, _, resumeBody) -> meaningfulValueUses liveParams.Value resumeBody
                | None -> Set.empty
            let resumeEnvSlots =
                match awaitInfo with
                | Some(_, _, _, _, resumeBody) ->
                    let resumeEnvIds =
                        resumeFree
                        |> List.filter (fun id -> Set.contains id envParams)
                        |> Set.ofList
                    envSlotsReadFrom resumeEnvIds resumeBody
                | None -> []
            let awaitEvalStack = awaitInfo |> Option.bind (fun (v, _, _, _, _) -> FrameState.tryGetAwaitEvalStack v) |> Option.defaultValue []
            let makeAwaitEvalSlotResolver (stack: FrameSlotOrigin list) =
                // JSIR owns the canonical operand stack. Resolve CPS capture
                // origins by consuming those stack slots left-to-right, so the
                // descriptor names eval slots by position rather than by a
                // generated temporary or expression-context shape.
                let mutable remaining =
                    stack
                    |> List.mapi (fun slot origin -> origin, FrameEval slot)

                let takeSlot predicate =
                    let rec loop prefix rest =
                        match rest with
                        | [] -> None
                        | (stackOrigin, slotOrigin) :: tail when predicate stackOrigin slotOrigin ->
                            remaining <- (List.rev prefix) @ tail
                            Some slotOrigin
                        | item :: tail ->
                            loop (item :: prefix) tail
                    loop [] remaining

                let isResumeSelfSlot stackOrigin slotOrigin =
                    match stackOrigin, slotOrigin with
                    | FrameEval a, FrameEval b when a = b -> true
                    | _ -> false

                let rec resolve origin =
                    match takeSlot (fun stackOrigin _ -> stackOrigin = origin) with
                    | Some slot -> slot
                    | None ->
                        match origin with
                        | FrameCompletionValue value -> FrameCompletionValue(resolve value)
                        | FrameClosure(name, captures) -> FrameClosure(name, captures |> List.map resolve)
                        | FrameBox _ -> origin
                        | FrameProperty(baseOrigin, name) -> FrameProperty(resolve baseOrigin, name)
                        | _ -> origin

                let fillUnknown origin =
                    match origin with
                    | FrameUnknown _ as unknown ->
                        match takeSlot (fun stackOrigin slotOrigin -> not (isResumeSelfSlot stackOrigin slotOrigin)) with
                        | Some slot -> slot
                        | None -> unknown
                    | resolved -> resolved

                resolve, fillUnknown

            let resolveOriginViaAwaitEvalStack, fillUnknownEvalSlot = makeAwaitEvalSlotResolver awaitEvalStack
            let captureOrigin slot value =
                match value with
                | LConst bits -> FrameConst bits
                | LVar id ->
                    let isRequiredRuntimeCapture =
                        match awaitInfo with
                        | Some(_, promise, asyncPromise, resumeCont, _) ->
                            id = asyncPromise || id = resumeCont || (asyncRejectId = Some id) || (match promise with LVar p -> id = p | _ -> false)
                        | None -> false
                    let origin = FrameState.getOrUnknown id
                    let origin =
                        if Set.contains id envParams then FrameEnv
                        elif isRequiredRuntimeCapture then
                            match awaitInfo with
                            | Some(_, _, asyncPromise, _, _) when id = asyncPromise -> FrameAsyncPromise
                            | _ when asyncRejectId = Some id -> FrameAsyncReject
                            | _ -> origin
                        else origin
                    let origin =
                        match origin with
                        | FrameUnknown _ when not isRequiredRuntimeCapture ->
                            match envBindings |> List.tryFind (fun (_, s) -> s = slot) with
                            | Some (envVar, _) when not (Set.contains envVar envUses) -> FrameConst Js.IR.Types.Tag.Undefined
                            | _ when not (Set.contains id resumeUses) -> FrameConst Js.IR.Types.Tag.Undefined
                            | _ -> origin
                        | _ -> origin
                    resolveOriginViaAwaitEvalStack origin
            let closureCaptureOrigins =
                captureValues
                |> List.mapi captureOrigin
                |> List.map fillUnknownEvalSlot
            infos.Add({
                EnclosingFunction = enclosing
                ContName = name
                ContParams = pars
                CanonicalSiteId = awaitInfo |> Option.bind (fun (v, _, _, _, _) -> FrameState.tryGetAwaitSite v |> Option.bind fst)
                CanonicalSiteOrdinal = awaitInfo |> Option.bind (fun (v, _, _, _, _) -> FrameState.tryGetAwaitSite v |> Option.bind snd)
                AwaitResultVar = awaitInfo |> Option.map (fun (v, _, _, _, _) -> v)
                AwaitResultUsed = awaitInfo |> Option.exists (fun (v, _, _, _, resumeBody) -> Set.contains v (freeVarsL resumeBody))
                AwaitPromiseVar = awaitInfo |> Option.bind (fun (_, p, _, _, _) -> match p with LVar id -> Some id | _ -> None)
                AwaitPendingOrigin = awaitInfo |> Option.map (fun (_, p, _, _, _) -> originOfLValue p)
                AwaitResumeOrigin = awaitInfo |> Option.map (fun (v, _, _, _, _) -> FrameState.getOrUnknown v)
                AwaitEvalStack = awaitEvalStack
                AwaitControlStack = awaitInfo |> Option.bind (fun (v, _, _, _, _) -> FrameState.tryGetAwaitControlStack v) |> Option.defaultValue []
                RejectedContName = awaitInfo |> Option.bind (fun (v, _, _, _, _) -> tryAwaitRejectedTarget v |> Option.map snd)
                RejectedControlOrigin = awaitInfo |> Option.bind (fun (v, _, _, _, _) -> tryAwaitRejectedTarget v |> Option.bind fst)
                AsyncPromise = awaitInfo |> Option.map (fun (_, _, p, _, _) -> p)
                ResumeCont = awaitInfo |> Option.map (fun (_, _, _, k, _) -> k)
                FreeVars = contFree
                ResumeBodyFreeVars = resumeFree
                ResumeEnvSlots = resumeEnvSlots
                EnvBindings = envBindings
                ClosureCaptureValues = captureValues
                ClosureCaptures = captureValues |> List.choose (function LVar id -> Some id | _ -> None)
                ClosureCaptureOrigins = closureCaptureOrigins
                ClosureCaptureDescriptors = closureCaptureOrigins |> List.mapi (fun i origin -> { FrameState.Index = i; FrameState.Origin = origin })
                HasEnvParam = (pars |> List.exists (fun p -> Set.contains p envParams)) || not (List.isEmpty requiredFreeCaptures)
            })
            walk enclosing contVisible contBody
            walk enclosing visible body
        | LLetCont(_, pars, _, contBody, body) ->
            walk enclosing (addVisibleFrameOrigins pars visible) contBody
            walk enclosing visible body
        | LLetVal(v, _, body)
        | LLetPrim(v, _, _, body)
        | LLetLoad(v, _, _, body)
        | LLetAllocBox(v, _, body)
        | LLetLoadBox(v, _, body)
        | LLetMakeClosure(v, _, _, body)
        | LLetEnvGet(v, _, _, body)
        | LLetJsPropGet(v, _, _, body)
        | LLetJsPropGetDyn(v, _, _, body)
        | LLetJsArrayGet(v, _, _, body)
        | LLetJsNewArray(v, _, body)
        | LLetJsNewObject(v, _, body)
        | LLetFuncAddr(v, _, body)
        | LLetICGet(v, _, _, _, body)
        | LLetAwait(v, _, _, _, body)
        | LCall(v, _, _, body)
        | LCallIndirect(v, _, _, body)
        | LJsCall(v, _, _, body)
        | LJsCallIndirect(v, _, _, body)
        | LJsClosureCall(v, _, _, body)
        | LInternalClosureCall(v, _, _, body)
        | LFSharpClosureCall(v, _, _, body) ->
            walk enclosing (addVisibleFrameOrigin visible v) body
        | LPushCatch(_, body)
        | LPopCatch body ->
            walk enclosing visible body
        | LLetDup(a, b, _, body) ->
            walk enclosing (addVisibleFrameOrigin (addVisibleFrameOrigin visible a) b) body
        | LDrop(_, body)
        | LStore(_, _, _, body)
        | LStoreBox(_, _, body)
        | LJsPropSet(_, _, _, body)
        | LJsPropSetDyn(_, _, _, body)
        | LJsArraySet(_, _, _, body) ->
            walk enclosing visible body
        | LIfJsBool(_, thn, els)
        | LIfRawBool(_, thn, els) -> walk enclosing visible thn; walk enclosing visible els
        | LTry(body, catches, catchAll) ->
            walk enclosing visible body
            for (_, pars, h) in catches do walk enclosing (addVisibleFrameOrigins pars visible) h
            catchAll |> Option.iter (walk enclosing visible)
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> ()

    for f in prog.Functions do walk (Some f.Name) (addVisibleFrameOrigins f.Params Map.empty) f.Body
    walk None Map.empty prog.Main
    infos |> Seq.toList

// ============================================================================
// Use counting
// ============================================================================

/// Count uses of each variable in an expression using a single mutable dictionary.
/// Iterative walk to avoid stack overflows on long cons-shaped CPS terms.
let countUses (e: CpsExpr) : System.Collections.Generic.Dictionary<Ident, int> =
    let counts = System.Collections.Generic.Dictionary<Ident, int>()
    let inline addUse (var: Ident) =
        match counts.TryGetValue(var) with
        | true, n -> counts.[var] <- n + 1
        | _ -> counts.[var] <- 1
    let countValue = function CpsVar x -> addUse x | CpsConst _ -> ()
    let countValues vs = List.iter countValue vs
    let work = System.Collections.Generic.Stack<CpsExpr>()
    work.Push(e)
    while work.Count > 0 do
        match work.Pop() with
        | CpsLetVal(_, v, body) ->
            countValue v
            work.Push(body)
        | CpsLetPrim(_, _, args, body) ->
            countValues args
            work.Push(body)
        | CpsLetLoad(_, _, ptr, body) ->
            countValue ptr
            work.Push(body)
        | CpsStore(_, ptr, value, body) ->
            countValue ptr
            countValue value
            work.Push(body)
        | CpsLetAllocBox(_, initial, body) ->
            countValue initial
            work.Push(body)
        | CpsLetLoadBox(_, box, body) ->
            countValue box
            work.Push(body)
        | CpsStoreBox(box, value, body) ->
            countValue box
            countValue value
            work.Push(body)
        | CpsLetMakeClosure(_, _, captures, body) ->
            countValues captures
            work.Push(body)
        | CpsLetEnvGet(_, _, body) ->
            work.Push(body)
        | CpsLetJsPropGet(_, obj, _, body) ->
            countValue obj
            work.Push(body)
        | CpsJsPropSet(obj, _, value, body) ->
            countValue obj
            countValue value
            work.Push(body)
        | CpsLetJsPropGetDyn(_, obj, key, body) ->
            countValue obj
            countValue key
            work.Push(body)
        | CpsJsPropSetDyn(obj, key, value, body) ->
            countValue obj
            countValue key
            countValue value
            work.Push(body)
        | CpsLetJsArrayGet(_, arr, idx, body) ->
            countValue arr
            countValue idx
            work.Push(body)
        | CpsJsArraySet(arr, idx, value, body) ->
            countValue arr
            countValue idx
            countValue value
            work.Push(body)
        | CpsLetJsNewArray(_, elems, body) ->
            countValues elems
            work.Push(body)
        | CpsLetJsNewObject(_, props, body) ->
            List.iter (snd >> countValue) props
            work.Push(body)
        | CpsLetFuncAddr(_, _, body) ->
            work.Push(body)
        | CpsLetICGet(_, obj, _, _, body) ->
            countValue obj
            work.Push(body)
        | CpsPushCatch(_, body)
        | CpsPopCatch body ->
            work.Push(body)
        | CpsAppFun(_, args, _) ->
            countValues args
        | CpsAppFunIndirect(addr, args, _) ->
            countValue addr
            countValues args
        | CpsAppJsFun(_, args, _) ->
            countValues args
        | CpsAppJsFunIndirect(addr, args, _) ->
            countValue addr
            countValues args
        | CpsAppJsClosure(closure, args, _) ->
            countValue closure
            countValues args
        | CpsAppInternalClosure(closure, args, _) ->
            countValue closure
            countValues args
        | CpsAppFSharpClosure(closure, args, _) ->
            countValue closure
            countValues args
        | CpsLetCont(_, _, _, contBody, body) ->
            work.Push(body)
            work.Push(contBody)
        | CpsIfJsBool(cond, thn, els)
        | CpsIfRawBool(cond, thn, els) ->
            countValue cond
            work.Push(els)
            work.Push(thn)
        | CpsLetRec(funs, body) ->
            work.Push(body)
            for f in funs do work.Push(f.Body)
        | CpsTry(body, catches, catchAll) ->
            work.Push(body)
            for (_, _, h) in catches do work.Push(h)
            match catchAll with
            | Some h -> work.Push(h)
            | None -> ()
        | CpsAppCont(_, args) ->
            countValues args
        | CpsThrow(_, payload) ->
            countValues payload
        | CpsRethrow _ -> ()
        | CpsHalt v ->
            countValue v

    counts

// ============================================================================
// Linearization transformation
// ============================================================================

type FreshGen() =
    let mutable counter = 0
    member _.Fresh(prefix: string) : Ident =
        counter <- counter + 1
        Ident.gen (prefix + "_" + string counter)

/// Context for linearization
type LinearCtx = {
    Fresh: FreshGen
    /// Mutable map from original var to list of available copies
    /// Consuming a copy shortens the list; empty means consumed
    Copies: System.Collections.Generic.Dictionary<Ident, Ident list>
    /// Functions hoisted out of CpsLetRec during linearization.
    HoistedFuns: ResizeArray<LFunDef>
}

type private LinearizeWorkItem = {
    Ctx: LinearCtx
    Expr: CpsExpr
    Stack: (LExpr -> LExpr) list
    Cont: LExpr -> unit
}

/// Get a copy of a variable (consumes one copy, mutates ctx.Copies)
let getCopy (ctx: LinearCtx) (var: Ident) : Ident =
    match System.Environment.GetEnvironmentVariable("JS_LINEARITY_TRACE_CONSUME") with
    | null | "" -> ()
    | prefix when (Ident.toLabel var).StartsWith(prefix) ->
        eprintfn "[consume] %s remaining=%d\n%s" (Ident.toLabel var)
            (match ctx.Copies.TryGetValue(var) with true, l -> l.Length | _ -> -1)
            (System.Diagnostics.StackTrace(1, true).ToString().Split('\n') |> Array.truncate 6 |> String.concat "\n")
    | _ -> ()
    match ctx.Copies.TryGetValue(var) with
    | true, (copy :: rest) ->
        ctx.Copies.[var] <- rest
        copy
    | true, [] ->
        failwithf "Variable %s already consumed (no copies left)" (Ident.toLabel var)
    | false, _ ->
        // Not tracked, use as-is (external variable)
        var

/// Convert CpsValue to LValue, consuming a copy if needed (mutates ctx.Copies)
let linearizeValue (ctx: LinearCtx) (v: CpsValue) : LValue =
    match v with
    | CpsConst n -> LConst n
    | CpsVar x -> LVar (getCopy ctx x)

/// Convert list of values (mutates ctx.Copies)
let linearizeValues (ctx: LinearCtx) (vs: CpsValue list) : LValue list =
    vs |> List.map (linearizeValue ctx)

/// Convert CpsPrim to LPrim
let linearizePrim (p: CpsPrim) : LPrim =
    let p = CpsConvert.requirePrimSemanticDomain "linearizePrim" p
    match p with
    | CpsOp op -> LOp op
    | CpsJsOp op -> LJsOp op
    | CpsBuiltin name ->
        failwithf "Linearization requires explicit CpsSemanticBuiltin nodes; found legacy builtin '%s'" name
    | CpsSemanticBuiltin builtin -> LSemanticBuiltin builtin
    | CpsIntrinsic intr -> LIntrinsic intr

/// Linearize an expression (iterative for sequential cases, stack-safe)
/// For each binding, we look up pre-computed use counts and insert LetDup as needed
let rec linearize (ctx: LinearCtx) (e: CpsExpr) : LExpr =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let counts = countUses e
    let tCount = sw.ElapsedMilliseconds
    sw.Restart()
    let result = linearizeWithCounts ctx counts e
    let tLinear = sw.ElapsedMilliseconds
    if tCount > 100L || tLinear > 100L then
        eprintfn "[linearity-detail] countUses=%dms linearizeWithCounts=%dms entries=%d" tCount tLinear counts.Count
    result

and linearizeWithCounts (ctx: LinearCtx) (useCounts: System.Collections.Generic.Dictionary<Ident, int>) (e: CpsExpr) : LExpr =
    let inline getUseCount (var: Ident) =
        match useCounts.TryGetValue(var) with
        | true, n -> n
        | _ -> 0

    let applyStack (result: LExpr) (stack: (LExpr -> LExpr) list) : LExpr =
        let mutable res = result
        let mutable remaining = stack
        while not (List.isEmpty remaining) do
            match remaining with
            | [] -> ()
            | frame :: rest ->
                res <- frame res
                remaining <- rest
        res

    let work = System.Collections.Generic.Stack<LinearizeWorkItem>()
    let mutable result : LExpr option = None

    let push ctx expr stack cont =
        work.Push({ Ctx = ctx; Expr = expr; Stack = stack; Cont = cont })

    let rec addEnvGets (envParam: Ident) (slot: int) (fvs: Ident list) (innerBody: LExpr) : LExpr =
        match fvs with
        | [] -> innerBody
        | fv :: rest -> LLetEnvGet(fv, envParam, slot, addEnvGets envParam (slot + 1) rest innerBody)

    let rec scheduleCatchHandlers (curCtx: LinearCtx) (catches: (int * Ident list * CpsExpr) list)
                                 (acc: (int * Ident list * LExpr) list)
                                 (finish: (int * Ident list * LExpr) list -> unit) =
        match catches with
        | [] -> finish (List.rev acc)
        | (tag, pars, h) :: rest ->
            push curCtx h [] (fun lh ->
                scheduleCatchHandlers curCtx rest ((tag, pars, lh) :: acc) finish)

    push ctx e [] (fun l -> result <- Some l)

    while work.Count > 0 do
        let item = work.Pop()
        let mutable curCtx = item.Ctx
        let mutable curExpr = item.Expr
        let mutable curStack = item.Stack
        let mutable continuePeeling = true

        while continuePeeling do
            match curExpr with
            | CpsLetVal(var, value, body) ->
                let lv = linearizeValue curCtx value
                bindIfMissing var (originOfLValue lv)
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetVal(var, lv, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetPrim(var, prim, args, body) ->
                let largs = linearizeValues curCtx args
                bindJsResultIfMissing var ResultEval
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetPrim(var, linearizePrim prim, largs, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetLoad(var, width, ptr, body) ->
                let lptr = linearizeValue curCtx ptr
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetLoad(var, width, lptr, wrapper result)) :: curStack
                curExpr <- body
            | CpsStore(width, ptr, value, body) ->
                let lptr = linearizeValue curCtx ptr
                let lvalue = linearizeValue curCtx value
                curStack <- (fun result -> LStore(width, lptr, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetAllocBox(var, initial, body) ->
                let linitial = linearizeValue curCtx initial
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetAllocBox(var, linitial, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetLoadBox(var, box, body) ->
                let lbox = linearizeValue curCtx box
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetLoadBox(var, lbox, wrapper result)) :: curStack
                curExpr <- body
            | CpsStoreBox(box, value, body) ->
                let lbox = linearizeValue curCtx box
                let lvalue = linearizeValue curCtx value
                curStack <- (fun result -> LStoreBox(lbox, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetMakeClosure(var, funcName, captures, body) ->
                let lcaptures = linearizeValues curCtx captures
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetMakeClosure(var, funcName, lcaptures, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetEnvGet(var, slot, body) ->
                bindIfMissing var (FrameEnvSlot slot)
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetEnvGet(var, Ident.gen "env", slot, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetJsPropGet(var, obj, prop, body) ->
                let lobj = linearizeValue curCtx obj
                match originOfLValue lobj with
                | FrameGlobalThis
                | FrameEnvSlot 1 -> bindIfMissing var (FrameLocal prop)
                | baseOrigin -> bindIfMissing var (FrameProperty(baseOrigin, prop))
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetJsPropGet(var, lobj, prop, wrapper result)) :: curStack
                curExpr <- body
            | CpsJsPropSet(obj, prop, value, body) ->
                let lobj = linearizeValue curCtx obj
                let lvalue = linearizeValue curCtx value
                curStack <- (fun result -> LJsPropSet(lobj, prop, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetJsPropGetDyn(var, obj, key, body) ->
                let lobj = linearizeValue curCtx obj
                let lkey = linearizeValue curCtx key
                bindJsResultIfMissing var ResultPropGetDyn
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetJsPropGetDyn(var, lobj, lkey, wrapper result)) :: curStack
                curExpr <- body
            | CpsJsPropSetDyn(obj, key, value, body) ->
                let lobj = linearizeValue curCtx obj
                let lkey = linearizeValue curCtx key
                let lvalue = linearizeValue curCtx value
                curStack <- (fun result -> LJsPropSetDyn(lobj, lkey, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetJsArrayGet(var, arr, idx, body) ->
                let larr = linearizeValue curCtx arr
                let lidx = linearizeValue curCtx idx
                bindJsResultIfMissing var ResultArrayGet
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetJsArrayGet(var, larr, lidx, wrapper result)) :: curStack
                curExpr <- body
            | CpsJsArraySet(arr, idx, value, body) ->
                let larr = linearizeValue curCtx arr
                let lidx = linearizeValue curCtx idx
                let lvalue = linearizeValue curCtx value
                curStack <- (fun result -> LJsArraySet(larr, lidx, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetJsNewArray(var, elems, body) ->
                let lelems = linearizeValues curCtx elems
                bindJsResultIfMissing var ResultNewArray
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetJsNewArray(var, lelems, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetJsNewObject(var, props, body) ->
                let lprops = props |> List.map (fun (name, v) -> (name, linearizeValue curCtx v))
                bindJsResultIfMissing var ResultNewObject
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetJsNewObject(var, lprops, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetFuncAddr(var, funcName, body) ->
                bindIfMissing var (FrameLocal(Ident.name funcName))
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetFuncAddr(var, funcName, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetICGet(var, obj, propHash, icDataAddr, body) ->
                let lobj = linearizeValue curCtx obj
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetICGet(var, lobj, propHash, icDataAddr, wrapper result)) :: curStack
                curExpr <- body
            | CpsPushCatch(handler, body) ->
                curStack <- (fun result -> LPushCatch(handler, result)) :: curStack
                curExpr <- body
            | CpsPopCatch body ->
                curStack <- (fun result -> LPopCatch result) :: curStack
                curExpr <- body
            | _ ->
                continuePeeling <- false

        match curExpr with
        | CpsAppFun(func, args, cont) ->
            let largs = linearizeValues curCtx args
            let tmp = curCtx.Fresh.Fresh "call"
            item.Cont (applyStack (LCall(tmp, func, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppFunIndirect(addr, args, cont) ->
            let laddr = linearizeValue curCtx addr
            let largs = linearizeValues curCtx args
            let tmp = curCtx.Fresh.Fresh "calli"
            item.Cont (applyStack (LCallIndirect(tmp, laddr, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppJsFun(func, args, cont) ->
            let largs = linearizeValues curCtx args
            let tmp = curCtx.Fresh.Fresh "js_call"
            item.Cont (applyStack (LJsCall(tmp, func, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppJsFunIndirect(addr, args, cont) ->
            let laddr = linearizeValue curCtx addr
            let largs = linearizeValues curCtx args
            let tmp = curCtx.Fresh.Fresh "js_calli"
            item.Cont (applyStack (LJsCallIndirect(tmp, laddr, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppJsClosure(closure, args, cont) ->
            let lclosure = linearizeValue curCtx closure
            let largs = linearizeValues curCtx args
            let tmp = curCtx.Fresh.Fresh "js_clo"
            item.Cont (applyStack (LJsClosureCall(tmp, lclosure, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppInternalClosure(closure, args, cont) ->
            let lclosure = linearizeValue curCtx closure
            let largs = linearizeValues curCtx args
            let tmp = curCtx.Fresh.Fresh "clo"
            item.Cont (applyStack (LInternalClosureCall(tmp, lclosure, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppFSharpClosure(closure, args, cont) ->
            let lclosure = linearizeValue curCtx closure
            let largs = linearizeValues curCtx args
            let tmp = curCtx.Fresh.Fresh "fsharp_clo"
            item.Cont (applyStack (LFSharpClosureCall(tmp, lclosure, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsIfJsBool(cond, thn, els) ->
            let lcond = linearizeValue curCtx cond
            push curCtx thn [] (fun lthn ->
                push curCtx els [] (fun lels ->
                    item.Cont (applyStack (LIfJsBool(lcond, lthn, lels)) curStack)))
        | CpsIfRawBool(cond, thn, els) ->
            let lcond = linearizeValue curCtx cond
            push curCtx thn [] (fun lthn ->
                push curCtx els [] (fun lels ->
                    item.Cont (applyStack (LIfRawBool(lcond, lthn, lels)) curStack)))
        | CpsTry(body, catches, catchAll) ->
            push curCtx body [] (fun lbody ->
                scheduleCatchHandlers curCtx catches [] (fun lcatches ->
                    match catchAll with
                    | Some h ->
                        push curCtx h [] (fun lcatchAll ->
                            item.Cont (applyStack (LTry(lbody, lcatches, Some lcatchAll)) curStack))
                    | None ->
                        item.Cont (applyStack (LTry(lbody, lcatches, None)) curStack)))
        | CpsAppCont(cont, args) ->
            let largs = linearizeValues curCtx args
            item.Cont (applyStack (LAppCont(cont, largs)) curStack)
        | CpsThrow(tag, payload) ->
            let lpayload = linearizeValues curCtx payload
            item.Cont (applyStack (LThrow(tag, lpayload)) curStack)
        | CpsRethrow depth ->
            item.Cont (applyStack (LRethrow depth) curStack)
        | CpsHalt v ->
            let lv = linearizeValue curCtx v
            item.Cont (applyStack (LHalt lv) curStack)
        | CpsLetCont(name, pars, kind, contBody, body) ->
            let contCtx = { curCtx with Copies = System.Collections.Generic.Dictionary<Ident, Ident list>() }
            push contCtx contBody [] (fun lcontBody ->
                let lkind =
                    match kind with
                    | CpsConvert.OneShot -> OneShot
                    | CpsConvert.AwaitResume -> AwaitResume
                    | CpsConvert.Escaping -> Escaping

                match lkind with
                | OneShot ->
                    push curCtx body ((fun result -> LLetCont(name, pars, OneShot, lcontBody, result)) :: curStack) item.Cont
                | AwaitResume
                | Escaping ->
                    match lkind, pars, body with
                    | AwaitResume, [resumeParam], CpsLetPrim(v, prim, [promise; CpsVar asyncPromise], CpsAppCont(kname, [CpsVar arg]))
                        when kname = name && v = arg && CpsConvert.cpsPrimBuiltinName prim = Some "await" ->
                        let promiseValue = linearizeValue curCtx promise
                        let awaitBody = LLetAwait(resumeParam, promiseValue, asyncPromise, name, lcontBody)
                        let freeVars = freeVarsL awaitBody |> Set.toList
                        let isSelfRef = List.contains name freeVars
                        let captureVars = if isSelfRef then List.filter (fun v -> v <> name) freeVars else freeVars
                        let needsEnvParam = containsEnvGet awaitBody

                        if List.isEmpty captureVars && not isSelfRef && not needsEnvParam then
                            item.Cont (applyStack (LLetCont(name, [], AwaitResume, awaitBody,
                                LLetMakeClosure(name, name, [], awaitBody))) curStack)
                        else
                            let envParam = Ident.gen ("env_" + Ident.toLabel name)
                            let envParams = [envParam]
                            let awaitBodyWithEnv = addEnvGets envParam 0 captureVars awaitBody
                            let awaitBodyFinal =
                                if isSelfRef then LLetVal(name, LVar envParam, awaitBodyWithEnv)
                                else awaitBodyWithEnv
                            // The awaited operand appears in captureVars because it is
                            // free in awaitBody (embedded as promiseValue). Its copy was
                            // already consumed at the LLetAwait above and countUses only
                            // saw that single syntactic use — consuming again throws
                            // "already consumed" (single-use operands) or silently steals
                            // a later consumer's copy NAME (multi-use operands; the
                            // await-OSR frame machinery matches locals by name). Reuse
                            // the consumed copy for that capture slot instead.
                            let captureVals =
                                captureVars |> List.map (fun fv ->
                                    match promiseValue with
                                    | LVar consumedCopy when fv = consumedCopy -> promiseValue
                                    | _ -> linearizeValue curCtx (CpsVar fv))
                            item.Cont (applyStack (LLetCont(name, envParams, AwaitResume, awaitBodyFinal,
                                LLetMakeClosure(name, name, captureVals, awaitBody))) curStack)
                    | _ ->
                    let bodyFreeVars = freeVarsL lcontBody
                    let freeVars = Set.difference bodyFreeVars (Set.ofList pars) |> Set.toList
                    let isSelfRef = List.contains name freeVars
                    let captureVars = if isSelfRef then List.filter (fun v -> v <> name) freeVars else freeVars
                    let needsEnvParam = containsEnvGet lcontBody

                    if List.isEmpty captureVars && not isSelfRef && not needsEnvParam then
                        let frame =
                            fun result ->
                                LLetCont(name, pars, lkind, lcontBody,
                                    LLetMakeClosure(name, name, [], result))
                        push curCtx body (frame :: curStack) item.Cont
                    else
                        let envParam = Ident.gen ("env_" + Ident.toLabel name)
                        let envParams = envParam :: pars
                        let lcontBodyWithEnv = addEnvGets envParam 0 captureVars lcontBody
                        let lcontBodyFinal =
                            if isSelfRef then LLetVal(name, LVar envParam, lcontBodyWithEnv)
                            else lcontBodyWithEnv
                        let captureVals = captureVars |> List.map (fun fv -> linearizeValue curCtx (CpsVar fv))
                        let frame =
                            fun result ->
                                LLetCont(name, envParams, lkind, lcontBodyFinal,
                                    LLetMakeClosure(name, name, captureVals, result))
                        push curCtx body (frame :: curStack) item.Cont)
        | CpsLetRec(funs, body) ->
            let rec scheduleFuns (remaining: CpsFunDef list) : unit =
                match remaining with
                | [] -> push curCtx body curStack item.Cont
                | f :: rest ->
                    let funCtx = { curCtx with Copies = System.Collections.Generic.Dictionary<Ident, Ident list>() }
                    push funCtx f.Body [] (fun lfunBody ->
                        let pars, hasThisParam, hasEnvParam = repairEnvParamFromBody f.Params lfunBody
                        curCtx.HoistedFuns.Add(({ Name = f.Name; Params = pars; HasThisParam = hasThisParam; HasEnvParam = hasEnvParam; Body = lfunBody } : LFunDef))
                        scheduleFuns rest)
            scheduleFuns funs
        | _ ->
            failwith "internal linearizeWithCounts: unhandled sequential form after peeling"

    match result with
    | Some l -> l
    | None -> failwith "linearizeWithCounts produced no result"

/// Create copies for a variable based on use count
/// Returns: list of copy names, wrapper function
and createCopies (fresh: FreshGen) (var: Ident) (uses: int) : Ident list * (LExpr -> LExpr) =
    match uses with
    | 0 ->
        // Not used - will need Drop
        [], fun body -> LDrop(var, body)
    | 1 ->
        // Used exactly once - no duplication needed
        [var], id
    | n ->
        // Used multiple times - create n-1 dups
        // Chain of dups: var -> (var, copy1) -> (copy1, copy2) -> ...
        let rec makeDups prev remaining acc wrappers =
            if remaining <= 1 then
                prev :: acc, wrappers
            else
                let copy = fresh.Fresh "dup"
                FrameState.copy copy prev
                let wrapper body = LLetDup(prev, copy, LVar prev, body)
                makeDups copy (remaining - 1) (prev :: acc) (wrapper :: wrappers)
        let copies, wrappers = makeDups var n [] []
        // Compose wrappers so that the first dup (var -> copy1) is outermost
        // (acc >> w)(x) = w(acc(x)), so wrappers are applied in list order
        let wrapper = wrappers |> List.fold (fun acc w -> acc >> w) id
        copies, wrapper

// ============================================================================
// Entry points
// ============================================================================

let private propagateContParamOrigins (prog: CpsProgram) =
    let originOfCpsValue = function
        | CpsConst bits -> FrameConst bits
        | CpsVar id -> FrameState.getOrUnknown id
    let bindParamOrigin param arg =
        match FrameState.tryGet param with
        | Some (FrameUnknown _) -> FrameState.set param (originOfCpsValue arg)
        | Some _ -> ()
        | None -> FrameState.set param (originOfCpsValue arg)
    let rec walk contParams expr =
        match expr with
        | CpsLetCont(name, pars, _, contBody, body) ->
            walk (Map.add name pars contParams) contBody
            walk contParams body
        | CpsAppCont(k, args) ->
            match Map.tryFind k contParams with
            | Some pars -> (pars, args) ||> List.iter2 bindParamOrigin
            | None -> ()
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
        | CpsPopCatch body -> walk contParams body
        | CpsIfJsBool(_, thn, els)
        | CpsIfRawBool(_, thn, els) -> walk contParams thn; walk contParams els
        | CpsAppFun(_, _, _)
        | CpsAppFunIndirect(_, _, _)
        | CpsAppJsFun(_, _, _)
        | CpsAppJsFunIndirect(_, _, _)
        | CpsAppJsClosure(_, _, _)
        | CpsAppInternalClosure(_, _, _)
        | CpsAppFSharpClosure(_, _, _) -> ()
        | CpsTry(body, catches, catchAll) ->
            walk contParams body
            catches |> List.iter (fun (_, _, h) -> walk contParams h)
            catchAll |> Option.iter (walk contParams)
        | CpsLetRec(funs, body) ->
            funs |> List.iter (fun f -> walk contParams f.Body)
            walk contParams body
        | CpsThrow _ | CpsRethrow _ | CpsHalt _ -> ()
    for f in prog.Functions do walk Map.empty f.Body
    walk Map.empty prog.Main

/// Linearize a CPS program
let private linearizeProgramDirect (optimizationContract: ProgramOptimizationContract) (prog: CpsProgram) : LProgram =
    propagateContParamOrigins prog
    let fresh = FreshGen()
    let hoisted = ResizeArray<LFunDef>()

    let linearizeFun (f: CpsFunDef) : LFunDef =
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let ctx = { Fresh = fresh; Copies = System.Collections.Generic.Dictionary<Ident, Ident list>(); HoistedFuns = hoisted }
        let body = linearize ctx f.Body
        let t = sw.ElapsedMilliseconds
        if t > 200L then
            eprintfn "[linearity-func] '%s' linearized in %dms" (Ident.toLabel f.Name) t
        let pars, hasThisParam, hasEnvParam = repairEnvParamFromBody f.Params body
        { Name = f.Name
          Params = pars
          HasThisParam = hasThisParam
          HasEnvParam = hasEnvParam
          Body = body }

    let linearProgram =
        { Functions = (prog.Functions |> List.map linearizeFun) @ (hoisted |> Seq.toList)
          Main = linearize { Fresh = fresh; Copies = System.Collections.Generic.Dictionary<Ident, Ident list>(); HoistedFuns = hoisted } prog.Main }
    let inlined, inlineStats = inlineLinearFunctions optimizationContract linearProgram
    if shouldTraceLinearFunctionInline()
       && (inlineStats.Candidates <> 0L || inlineStats.CallsInlined <> 0L) then
        eprintfn
            "[linear-inline-funs] iterations=%d candidates=%d callsInlined=%d"
            inlineStats.Iterations
            inlineStats.Candidates
            inlineStats.CallsInlined
    let continuationShrunk, continuationStats = optimizeLinearContinuationsWithStats inlined
    if shouldTraceLinearContinuationShrink()
       && (continuationStats.ContinuationsForwarded <> 0L
           || continuationStats.ContinuationAppsRetargeted <> 0L
           || continuationStats.ContinuationsRemoved <> 0L
           || continuationStats.ContinuationParamsRemoved <> 0L
           || continuationStats.ContinuationArgsRemoved <> 0L
           || continuationStats.ContinuationParamDropsRemoved <> 0L
           || continuationStats.ContinuationArgDropsInserted <> 0L) then
        eprintfn
            "[linear-cont-shrink] iterations=%d forwarded=%d retargeted=%d removed=%d paramsRemoved=%d argsRemoved=%d paramDropsRemoved=%d argDropsInserted=%d"
            continuationStats.Iterations
            continuationStats.ContinuationsForwarded
            continuationStats.ContinuationAppsRetargeted
            continuationStats.ContinuationsRemoved
            continuationStats.ContinuationParamsRemoved
            continuationStats.ContinuationArgsRemoved
            continuationStats.ContinuationParamDropsRemoved
            continuationStats.ContinuationArgDropsInserted
    let predicateBranched, predicateBranchStats = optimizeLinearPredicateBranchesWithStats continuationShrunk
    if shouldTraceLinearPredicateBranch()
       && predicateBranchStats.CompareBranchesSunk <> 0L then
        eprintfn
            "[linear-pred-branch] compareBranchesSunk=%d"
            predicateBranchStats.CompareBranchesSunk
    let loopInvariantHoisted, loopInvariantHoistStats = optimizeLinearLoopInvariantHoistsWithStats predicateBranched
    if shouldTraceLinearLoopInvariantHoist()
       && loopInvariantHoistStats.StringLengthsHoisted <> 0L then
        eprintfn
            "[linear-loop-hoist] stringLengthsHoisted=%d"
            loopInvariantHoistStats.StringLengthsHoisted
    let fieldForwarded, fieldForwardStats = optimizeLinearCompactFieldForwarding loopInvariantHoisted
    if shouldTraceLinearCompactFieldForward()
       && (fieldForwardStats.GetsForwarded <> 0L
           || fieldForwardStats.GetsCached <> 0L
           || fieldForwardStats.ValueDupsInserted <> 0L) then
        eprintfn
            "[linear-field-forward] getsForwarded=%d getsCached=%d valueDupsInserted=%d"
            fieldForwardStats.GetsForwarded
            fieldForwardStats.GetsCached
            fieldForwardStats.ValueDupsInserted
    let optimized, aggregateStats = optimizeLinearFSharpAggregates fieldForwarded
    if shouldTraceLinearFSharpAggregateOptimize()
       && (aggregateStats.ConstructorsRemoved <> 0L
           || aggregateStats.ProjectionsForwarded <> 0L
           || aggregateStats.LengthsForwarded <> 0L
           || aggregateStats.DropsInserted <> 0L) then
        eprintfn
            "[linear-fsharp-agg] constructorsRemoved=%d projectionsForwarded=%d lengthsForwarded=%d dropsInserted=%d"
            aggregateStats.ConstructorsRemoved
            aggregateStats.ProjectionsForwarded
            aggregateStats.LengthsForwarded
            aggregateStats.DropsInserted
    optimized

let linearizeProgramWithOptimizationContract (optimizationContract: ProgramOptimizationContract) (prog: CpsProgram) : LProgram =
    let mutable result = Unchecked.defaultof<LProgram>
    let mutable error: exn option = None
    let worker =
        Thread(ThreadStart(fun () ->
            try
                result <- linearizeProgramDirect optimizationContract prog
            with ex ->
                error <- Some ex
        ), 1024 * 1024 * 1024)
    worker.Start()
    worker.Join()
    match error with
    | Some ex -> raise ex
    | None -> result

let linearizeProgram (prog: CpsProgram) : LProgram =
    linearizeProgramWithOptimizationContract ProgramOptimizationContract.openWorld prog

// ============================================================================
// Pretty printer
// ============================================================================

let rec prettyValue (v: LValue) : string =
    match v with
    | LConst n -> string n
    | LVar x -> Ident.toLabel x

let rec prettyExpr (indent: string) (e: LExpr) : string =
    let i = indent + "  "
    match e with
    | LLetVal(x, v, body) ->
        sprintf "%slet %s = %s\n%s" indent (Ident.toLabel x) (prettyValue v) (prettyExpr indent body)
    | LLetPrim(x, prim, args, body) ->
        let primStr =
            match prim with
            | LOp op -> sprintf "%A" op
            | LJsOp op -> sprintf "%A" op
            | LBuiltin name -> name
            | LSemanticBuiltin builtin -> sprintf "%s:%s" (HighLang.semanticDomainName builtin.Domain) builtin.Name
            | LIntrinsic intr -> sprintf "%A" intr
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = %s(%s)\n%s" indent (Ident.toLabel x) primStr argsStr (prettyExpr indent body)
    | LLetDup(x1, x2, src, body) ->
        sprintf "%slet (%s, %s) = dup(%s)\n%s" indent (Ident.toLabel x1) (Ident.toLabel x2) (prettyValue src) (prettyExpr indent body)
    | LDrop(x, body) ->
        sprintf "%sdrop %s\n%s" indent (Ident.toLabel x) (prettyExpr indent body)
    | LLetCont(name, pars, kind, contBody, body) ->
        let kindStr = match kind with OneShot -> "oneshot" | AwaitResume -> "await-resume" | Escaping -> "escaping"
        sprintf "%sletcont[%s] %s(%s) =\n%s%sin\n%s" indent kindStr (Ident.toLabel name) (pars |> List.map Ident.toLabel |> String.concat ", ") (prettyExpr i contBody) indent (prettyExpr indent body)
    | LAppCont(cont, args) ->
        sprintf "%s%s(%s)" indent (Ident.toLabel cont) (args |> List.map prettyValue |> String.concat ", ")
    | LIfJsBool(c, t, e) ->
        sprintf "%sif[js-bool] %s then\n%s%selse\n%s" indent (prettyValue c) (prettyExpr i t) indent (prettyExpr i e)
    | LIfRawBool(c, t, e) ->
        sprintf "%sif[raw-bool] %s then\n%s%selse\n%s" indent (prettyValue c) (prettyExpr i t) indent (prettyExpr i e)
    | LHalt v ->
        sprintf "%shalt %s" indent (prettyValue v)
    | LStore(width, ptr, value, body) ->
        sprintf "%sstore[%A] %s <- %s\n%s" indent width (prettyValue ptr) (prettyValue value) (prettyExpr indent body)
    | LLetLoad(x, width, ptr, body) ->
        sprintf "%slet %s = load[%A] %s\n%s" indent (Ident.toLabel x) width (prettyValue ptr) (prettyExpr indent body)
    | LLetAllocBox(x, init, body) ->
        sprintf "%slet %s = allocbox(%s)\n%s" indent (Ident.toLabel x) (prettyValue init) (prettyExpr indent body)
    | LLetLoadBox(x, box, body) ->
        sprintf "%slet %s = loadbox(%s)\n%s" indent (Ident.toLabel x) (prettyValue box) (prettyExpr indent body)
    | LStoreBox(box, value, body) ->
        sprintf "%sstorebox %s <- %s\n%s" indent (prettyValue box) (prettyValue value) (prettyExpr indent body)
    | LCall(x, func, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = call %s(%s)\n%s" indent (Ident.toLabel x) (Ident.toLabel func) argsStr (prettyExpr indent body)
    | LCallIndirect(x, addr, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = call_indirect %s(%s)\n%s" indent (Ident.toLabel x) (prettyValue addr) argsStr (prettyExpr indent body)
    | LJsCall(x, func, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = js_call %s(%s)\n%s" indent (Ident.toLabel x) (Ident.toLabel func) argsStr (prettyExpr indent body)
    | LJsCallIndirect(x, addr, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = js_call_indirect %s(%s)\n%s" indent (Ident.toLabel x) (prettyValue addr) argsStr (prettyExpr indent body)
    | LJsClosureCall(x, closure, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = js_closure_call %s(%s)\n%s" indent (Ident.toLabel x) (prettyValue closure) argsStr (prettyExpr indent body)
    | LLetAwait(x, promise, asyncPromise, resumeCont, resumeBody) ->
        sprintf "%slet %s = await %s (asyncPromise=%s, resume=%s) in\n%s"
            indent
            (Ident.toLabel x)
            (prettyValue promise)
            (Ident.toLabel asyncPromise)
            (Ident.toLabel resumeCont)
            (prettyExpr i resumeBody)
    | LLetFuncAddr(x, funcName, body) ->
        sprintf "%slet %s = &%s\n%s" indent (Ident.toLabel x) (Ident.toLabel funcName) (prettyExpr indent body)
    | LLetMakeClosure(x, funcName, caps, body) ->
        sprintf "%slet %s = closure(%s, [%s])\n%s" indent (Ident.toLabel x) (Ident.toLabel funcName) (caps |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | LLetJsNewObject(x, props, body) ->
        let propsStr = props |> List.map (fun (k, v) -> sprintf "%s: %s" k (prettyValue v)) |> String.concat ", "
        sprintf "%slet %s = { %s }\n%s" indent (Ident.toLabel x) propsStr (prettyExpr indent body)
    | LLetJsPropGet(x, obj, prop, body) ->
        sprintf "%slet %s = %s.%s\n%s" indent (Ident.toLabel x) (prettyValue obj) prop (prettyExpr indent body)
    | LLetJsPropGetDyn(x, obj, key, body) ->
        sprintf "%slet %s = %s[%s]\n%s" indent (Ident.toLabel x) (prettyValue obj) (prettyValue key) (prettyExpr indent body)
    | LJsPropSet(obj, prop, v, body) ->
        sprintf "%s%s.%s = %s\n%s" indent (prettyValue obj) prop (prettyValue v) (prettyExpr indent body)
    | LJsPropSetDyn(obj, key, v, body) ->
        sprintf "%s%s[%s] = %s\n%s" indent (prettyValue obj) (prettyValue key) (prettyValue v) (prettyExpr indent body)
    | LLetJsArrayGet(x, arr, idx, body) ->
        sprintf "%slet %s = %s[%s]\n%s" indent (Ident.toLabel x) (prettyValue arr) (prettyValue idx) (prettyExpr indent body)
    | LJsArraySet(arr, idx, v, body) ->
        sprintf "%s%s[%s] = %s\n%s" indent (prettyValue arr) (prettyValue idx) (prettyValue v) (prettyExpr indent body)
    | LLetJsNewArray(x, elems, body) ->
        sprintf "%slet %s = [%s]\n%s" indent (Ident.toLabel x) (elems |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | LLetICGet(x, obj, propHash, _, body) ->
        sprintf "%slet %s = ic_get(%s, 0x%X)\n%s" indent (Ident.toLabel x) (prettyValue obj) propHash (prettyExpr indent body)
    | LTry(body, catches, catchAll) ->
        let catchesStr =
            catches
            |> List.map (fun (tag, pars, h) ->
                sprintf "%scatch #%d (%s) =\n%s" indent tag (pars |> List.map Ident.toLabel |> String.concat ", ") (prettyExpr i h))
            |> String.concat "\n"
        let catchAllStr =
            match catchAll with
            | Some h -> sprintf "\n%scatch_all =\n%s" indent (prettyExpr i h)
            | None -> ""
        sprintf "%stry =\n%s\n%s%s" indent (prettyExpr i body) catchesStr catchAllStr
    | LInternalClosureCall(x, clo, args, body) ->
        sprintf "%slet %s = internal_closure_call %s(%s)\n%s" indent (Ident.toLabel x) (prettyValue clo) (args |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | LFSharpClosureCall(x, clo, args, body) ->
        sprintf "%slet %s = fsharp_closure_call %s(%s)\n%s" indent (Ident.toLabel x) (prettyValue clo) (args |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | LLetEnvGet(x, env, slot, body) ->
        sprintf "%slet %s = %s[%d]\n%s" indent (Ident.toLabel x) (Ident.toLabel env) slot (prettyExpr indent body)
    | _ -> sprintf "%s<unhandled>" indent
