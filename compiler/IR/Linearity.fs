/// CpsExpr -> LExpr, plus the await-resume/OSR program rewrites that run on L.
///
/// Despite the name, this module no longer enforces linearity: variable names
/// carry over from CPS unchanged and may be referenced at any number of use
/// sites. The dup/drop nodes that made every variable single-use were erased
/// again by LowerToLowIR (LetDup aliased both names to one vreg; Drop lowered
/// to nothing) and fed nothing else -- GC stack maps are built in LowCodeGen
/// from per-vreg root classification and liveness -- so they were removed.
/// The module name is kept only to avoid churning every call site.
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
    /// True when the function is entered from JavaScript through the generic
    /// call path (`fn_apply`) rather than from lowered code through the compact
    /// internal direct-call ABI. Await-resume continuations are the case that
    /// matters: the promise reaction drain invokes them as ordinary JS
    /// functions, so they must read their parameters from the JsCall stack
    /// slots ([RBP+16]=this, [RBP+24]=argCount, [RBP+32...]=env,args). Lowering
    /// such a function with the direct-call ABI reads every parameter from the
    /// wrong slot.
    IsJsEntry: bool
    Body: LExpr
}

/// Linear program
type LProgram = {
    Functions: LFunDef list
    Main: LExpr
}

let private rebuildIfLike raw cond thn els =
    if raw then LIfRawBool(cond, thn, els) else LIfJsBool(cond, thn, els)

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

/// Map each `let X = <op over values>` binding to the idents that flow into its
/// definition. Used to trace a post-await temp (the running value of a JS variable,
/// e.g. the result of `sum += await …`) back to the frame variable it accumulates.
let private collectValueDefOperands (expr: LExpr) : System.Collections.Generic.Dictionary<Ident, Ident list> =
    let m = System.Collections.Generic.Dictionary<Ident, Ident list>()
    let idOf = function LVar x -> [x] | LConst _ -> []
    let idsOf vs = vs |> List.collect idOf
    let rec go e =
        (match e with
         | LLetVal(v, x, _) -> if not (m.ContainsKey v) then m.[v] <- idOf x
         | LLetPrim(v, _, args, _) -> if not (m.ContainsKey v) then m.[v] <- idsOf args
         | LLetJsPropGet(v, o, _, _) -> if not (m.ContainsKey v) then m.[v] <- idOf o
         | LLetICGet(v, o, _, _, _) -> if not (m.ContainsKey v) then m.[v] <- idOf o
         | LLetLoadBox(v, b, _) -> if not (m.ContainsKey v) then m.[v] <- idOf b
         | _ -> ())
        mapOsrChildren (fun c -> go c; c) e |> ignore
    go expr
    m

/// Resolve a post-await temp to the visible frame variable it accumulates. A catch
/// or finally handler that lexically precedes an await inside its protected region
/// reads the *current* value of a JS variable; the compiler names that value with a
/// post-await SSA temp that does not dominate the handler. On the await-reject
/// reconstruction the temp is unavailable, but the variable still holds its
/// await-point (frame) value — which is exactly the `isVisible` operand this walks to.
let private revertLeakedToVisible
        (defOps: System.Collections.Generic.Dictionary<Ident, Ident list>)
        (isVisible: Ident -> bool)
        (start: Ident) : Ident option =
    let rec go seen id =
        if isVisible id then Some id
        elif Set.contains id seen then None
        else
            match defOps.TryGetValue id with
            | true, ops -> ops |> List.tryPick (go (Set.add id seen))
            | _ -> None
    go Set.empty start

let private substituteContParams (resumeValueParam: Ident) target expr =
    let substValue subst = function
        | LVar v -> subst |> Map.tryFind v |> Option.defaultValue (LVar v)
        | LConst _ as c -> c
    let removeAll ids subst = ids |> List.fold (fun acc id -> Map.remove id acc) subst
    let rec substExpr subst = function
        | LLetVal(v, x, body) -> LLetVal(v, substValue subst x, substExpr (Map.remove v subst) body)
        | LLetPrim(v, p, args, body) -> LLetPrim(v, p, args |> List.map (substValue subst), substExpr (Map.remove v subst) body)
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


/// `LPushCatch`'s handler is a *function-wide* label reference, not a lexical one.
/// `LowerToLowIR.preRegisterHandlerConts` scans a whole function up front precisely
/// because the CPS emitter parks a handler's `LLetCont` *below* the `push_catch` that
/// names it: a handler block is entered by unwinding, never by a lexical jump, so
/// nothing forces its definition to dominate the push.
///
/// Every rewrite in the await-resume slicer, by contrast, is lexically scoped.
/// `freshenBinders` renames a continuation only within its own scope, and
/// `dropUnusedContinuations` keeps a continuation only while its lexical body still
/// refers to it. A push sitting *above* its handler's definition is invisible to both:
/// slicing a resume body that enters a `try` renames the handler out from under the
/// push and then deletes it as unused, and lowering fails with
/// "push_catch references unknown handler continuation".
///
/// Normalize the shape once rather than teaching every rewrite about the back-reference:
/// move each catch-handler definition so that it dominates its push. That is always
/// sound — the handler is entered by unwinding from an arbitrary point of the protected
/// region, so every value it reads already dominates the push.
let private hoistCatchHandlerDefs (expr: LExpr) : LExpr =
    let pushed = System.Collections.Generic.HashSet<Ident>()
    let rec collectPushes e =
        match e with
        | LPushCatch(handler, _) -> pushed.Add handler |> ignore
        | _ -> ()
        mapOsrChildren (fun child -> collectPushes child; child) e |> ignore
    collectPushes expr
    if pushed.Count = 0 then expr
    else

    // Wherever the emitter parked it.
    let defs = System.Collections.Generic.Dictionary<Ident, Ident list * LambdaKind * LExpr>()
    let rec collectDefs e =
        match e with
        | LLetCont(name, pars, kind, contBody, _) when pushed.Contains name && not (defs.ContainsKey name) ->
            defs.[name] <- (pars, kind, contBody)
        | _ -> ()
        mapOsrChildren (fun child -> collectDefs child; child) e |> ignore
    collectDefs expr
    if defs.Count = 0 then expr
    else

    // Drop the parked definitions and re-introduce one directly above each push that
    // names them. `active` guards the case where a handler's own body re-enters the
    // `try` it guards (a `try` in a loop): that push is already lexically inside the
    // definition we are building, so it needs no second one.
    let rec rewrite (active: Set<Ident>) e =
        match e with
        | LLetCont(name, _, _, _, body) when defs.ContainsKey name -> rewrite active body
        | LPushCatch(handler, body) when defs.ContainsKey handler && not (Set.contains handler active) ->
            let pars, kind, contBody = defs.[handler]
            LLetCont(
                handler,
                pars,
                kind,
                rewrite (Set.add handler active) contBody,
                LPushCatch(handler, rewrite active body))
        | e -> mapOsrChildren (rewrite active) e
    rewrite Set.empty expr

let private hoistCatchHandlerDefsInProgram (prog: LProgram) : LProgram =
    { prog with
        Functions = prog.Functions |> List.map (fun f -> { f with Body = hoistCatchHandlerDefs f.Body })
        Main = hoistCatchHandlerDefs prog.Main }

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

/// Every binder introduced within a subtree.
let private allBindersIn (root: LExpr) : System.Collections.Generic.HashSet<Ident> =
    let s = System.Collections.Generic.HashSet<Ident>()
    let rec go e =
        (match e with
         | LLetVal(v,_,_) | LLetPrim(v,_,_,_) | LLetLoad(v,_,_,_) | LLetAllocBox(v,_,_)
         | LLetLoadBox(v,_,_) | LLetMakeClosure(v,_,_,_) | LLetEnvGet(v,_,_,_)
         | LLetJsPropGet(v,_,_,_) | LLetJsPropGetDyn(v,_,_,_) | LLetJsArrayGet(v,_,_,_)
         | LLetJsNewArray(v,_,_) | LLetJsNewObject(v,_,_) | LLetFuncAddr(v,_,_) | LLetICGet(v,_,_,_,_)
         | LLetAwait(v,_,_,_,_) | LCall(v,_,_,_) | LCallIndirect(v,_,_,_) | LJsCall(v,_,_,_)
         | LJsCallIndirect(v,_,_,_) | LJsClosureCall(v,_,_,_) | LInternalClosureCall(v,_,_,_)
         | LFSharpClosureCall(v,_,_,_) -> s.Add v |> ignore
         | LLetCont(n, ps, _, _, _) -> s.Add n |> ignore; ps |> List.iter (fun p -> s.Add p |> ignore)
         | _ -> ())
        mapOsrChildren (fun c -> go c; c) e |> ignore
    go root
    s

/// Replace every await-resume region (an `LLetAwait` resumeBody, discarded at
/// lowering, and an `AwaitResume` continuation body, sliced into its own function)
/// with a leaf, so `freeVarsL` of the result yields only references made OUTSIDE those
/// regions.
let rec private blankResumeRegions (e: LExpr) : LExpr =
    match e with
    | LLetAwait(v, p, ap, k, _) -> LLetAwait(v, p, ap, k, LHalt(LConst Js.IR.Types.Tag.Undefined))
    | LLetCont(n, ps, AwaitResume, _, body) -> LLetCont(n, ps, AwaitResume, LHalt(LConst Js.IR.Types.Tag.Undefined), blankResumeRegions body)
    | _ -> mapOsrChildren blankResumeRegions e

/// A catch/finally handler continuation that lexically precedes an await inside its
/// protected region reads the running value of a JS variable via an SSA temp defined
/// only in the await's resumeBody. `LLetAwait` discards that resumeBody at lowering
/// (the resume is a separately-compiled function), so the handler's reference is never
/// bound ("used but not defined in func …"). Rewrite each such reference — a binder
/// defined inside a resume region yet used outside every region — to the dominating
/// value it accumulates (its await-point value): on any throw the handler catches, the
/// variable still holds that value, so the substitution is sound as well as compilable.
let private repairDiscardedAwaitLocalLeaks (body: LExpr) : LExpr =
    let regionBinders =
        let s = System.Collections.Generic.HashSet<Ident>()
        let rec findRegions e =
            (match e with
             | LLetAwait(v, _, _, _, rb) -> s.Add v |> ignore; for b in allBindersIn rb do s.Add b |> ignore
             | LLetCont(_, _, AwaitResume, cb, _) -> for b in allBindersIn cb do s.Add b |> ignore
             | _ -> ())
            mapOsrChildren (fun c -> findRegions c; c) e |> ignore
        findRegions body
        s
    if regionBinders.Count = 0 then body
    else
    let blanked = blankResumeRegions body
    let outsideRefs = freeVarsL blanked
    // A binder can be introduced BOTH outside a region (its dominating definition, e.g.
    // a loop-continuation parameter) and inside one (an env-load of the same ident in a
    // resume slice). Such an ident is available at the leak site, so it is neither
    // leaked nor a valid revert target's obstacle: key the dominating test on "bound
    // outside every region", not on "never bound inside one".
    let outsideBinders = allBindersIn blanked
    let leaked =
        outsideRefs
        |> Set.filter (fun id -> regionBinders.Contains id && not (outsideBinders.Contains id))
    if Set.isEmpty leaked then body
    else
    let defOps = collectValueDefOperands body
    let dominates id = outsideBinders.Contains id
    (body, leaked |> Set.toList)
    ||> List.fold (fun body id ->
        match revertLeakedToVisible defOps dominates id with
        | Some v when v <> id -> substituteFreeValue id (LVar v) body
        | _ -> body)

let makeAwaitResumeMicrotaskProgram (prog0: LProgram) : LProgram =
    // Slicing is a lexical rewrite; a catch handler defined below its push is not.
    // Normalize first, then everything downstream (the resume-body copies, the
    // rejected-path lookup, the one-shot def table) reads the same normalized tree.
    let prog = hoistCatchHandlerDefsInProgram prog0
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
            // The fulfilled resume path settles the outer async promise by calling
            // the capability's resolve closure. Depending on how the callee lowered,
            // that call may be any closure-call form (LowerToLowIR emits the resolve
            // capability call as LJsClosureCall; internal/fsharp forms are handled for
            // symmetry). All of them carry the resolve value as the LAST argument
            // ([thisArg; value] or [value]). Rewrite the direct settle into the native
            // promise_resolve_any low-settle path so the context reaction drain runs;
            // otherwise the promise settles correctly but bypasses that native path.
            let rec go = function
                | (LInternalClosureCall(v, LVar fn, args, body)
                  | LJsClosureCall(v, LVar fn, args, body)
                  | LFSharpClosureCall(v, LVar fn, args, body))
                        when fn = resolveFn && (List.length args = 1 || List.length args = 2) ->
                    let value = List.last args
                    resolveOuterAsync v asyncPromise value (go body)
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
            // Inline external one-shot continuations (a catch/finally handler whose
            // LLetCont sits in an enclosing scope) into the resume cont body BEFORE
            // replaceFirstAwait. replaceFirstAwait duplicates the await's resumeBody per
            // reaction/poll path and `freshenBinders` renames every binder defined in it
            // (e.g. the post-await `sum += await` result). If the handler that reads that
            // post-await value is inlined only afterwards (from the un-freshened external
            // def) its reference no longer matches the freshened definition, so on the
            // fulfilled+throw path the inlined catch reads the stale pre-await value.
            // Inlining first makes the handler's use part of resumeBody so it is
            // freshened consistently with the value's definition.
            let contBodyForReplace = inlineExternalOneShotContinuationApps oneShotContinuationDefs contBodyForReplace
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
                |> List.map (fun f -> { f with Body = repairDiscardedAwaitLocalLeaks (mapExpr (addVisibleFrameOrigins f.Params Map.empty) f.Body) })
            Main = repairDiscardedAwaitLocalLeaks (mapExpr Map.empty prog.Main)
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
                        // An await-resume continuation is entered by the promise
                        // reaction drain calling it as a JS function.
                        IsJsEntry = true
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
                    // The closure exists only so that lowering registers a func-table
                    // slot for f; nothing reads tmp.
                    let tmp = Ident.gen "osrReserveClosure"
                    LLetMakeClosure(tmp, f.Name, [], body))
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
                CanonicalSiteId = awaitInfo |> Option.bind (fun (v, _, _, _, _) -> FrameState.tryGetAwaitSite v |> Option.map fst)
                CanonicalSiteOrdinal = awaitInfo |> Option.bind (fun (v, _, _, _, _) -> FrameState.tryGetAwaitSite v |> Option.map snd)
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
// Linearization transformation
// ============================================================================

type FreshGen() =
    let mutable counter = 0
    member _.Fresh(prefix: string) : Ident =
        counter <- counter + 1
        Ident.gen (prefix + "_" + string counter)

/// Context for the CPS -> L translation
type LinearCtx = {
    Fresh: FreshGen
    /// Functions hoisted out of CpsLetRec during translation.
    HoistedFuns: ResizeArray<LFunDef>
}

type private LinearizeWorkItem = {
    Ctx: LinearCtx
    Expr: CpsExpr
    Stack: (LExpr -> LExpr) list
    Cont: LExpr -> unit
}

/// Convert CpsValue to LValue. Names carry over unchanged: a variable may be
/// referenced at any number of use sites.
let linearizeValue (v: CpsValue) : LValue =
    match v with
    | CpsConst n -> LConst n
    | CpsVar x -> LVar x

let linearizeValues (vs: CpsValue list) : LValue list =
    vs |> List.map linearizeValue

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

/// Translate a CPS expression to L (iterative for sequential cases, stack-safe).
let linearize (ctx: LinearCtx) (e: CpsExpr) : LExpr =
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
                let lv = linearizeValue value
                bindIfMissing var (originOfLValue lv)
                curStack <- (fun result -> LLetVal(var, lv, result)) :: curStack
                curExpr <- body
            | CpsLetPrim(var, prim, args, body) ->
                let largs = linearizeValues args
                bindJsResultIfMissing var ResultEval
                curStack <- (fun result -> LLetPrim(var, linearizePrim prim, largs, result)) :: curStack
                curExpr <- body
            | CpsLetLoad(var, width, ptr, body) ->
                let lptr = linearizeValue ptr
                curStack <- (fun result -> LLetLoad(var, width, lptr, result)) :: curStack
                curExpr <- body
            | CpsStore(width, ptr, value, body) ->
                let lptr = linearizeValue ptr
                let lvalue = linearizeValue value
                curStack <- (fun result -> LStore(width, lptr, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetAllocBox(var, initial, body) ->
                let linitial = linearizeValue initial
                curStack <- (fun result -> LLetAllocBox(var, linitial, result)) :: curStack
                curExpr <- body
            | CpsLetLoadBox(var, box, body) ->
                let lbox = linearizeValue box
                curStack <- (fun result -> LLetLoadBox(var, lbox, result)) :: curStack
                curExpr <- body
            | CpsStoreBox(box, value, body) ->
                let lbox = linearizeValue box
                let lvalue = linearizeValue value
                curStack <- (fun result -> LStoreBox(lbox, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetMakeClosure(var, funcName, captures, body) ->
                let lcaptures = linearizeValues captures
                curStack <- (fun result -> LLetMakeClosure(var, funcName, lcaptures, result)) :: curStack
                curExpr <- body
            | CpsLetEnvGet(var, slot, body) ->
                bindIfMissing var (FrameEnvSlot slot)
                curStack <- (fun result -> LLetEnvGet(var, Ident.gen "env", slot, result)) :: curStack
                curExpr <- body
            | CpsLetJsPropGet(var, obj, prop, body) ->
                let lobj = linearizeValue obj
                match originOfLValue lobj with
                | FrameGlobalThis
                | FrameEnvSlot 1 -> bindIfMissing var (FrameLocal prop)
                | baseOrigin -> bindIfMissing var (FrameProperty(baseOrigin, prop))
                curStack <- (fun result -> LLetJsPropGet(var, lobj, prop, result)) :: curStack
                curExpr <- body
            | CpsJsPropSet(obj, prop, value, body) ->
                let lobj = linearizeValue obj
                let lvalue = linearizeValue value
                curStack <- (fun result -> LJsPropSet(lobj, prop, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetJsPropGetDyn(var, obj, key, body) ->
                let lobj = linearizeValue obj
                let lkey = linearizeValue key
                bindJsResultIfMissing var ResultPropGetDyn
                curStack <- (fun result -> LLetJsPropGetDyn(var, lobj, lkey, result)) :: curStack
                curExpr <- body
            | CpsJsPropSetDyn(obj, key, value, body) ->
                let lobj = linearizeValue obj
                let lkey = linearizeValue key
                let lvalue = linearizeValue value
                curStack <- (fun result -> LJsPropSetDyn(lobj, lkey, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetJsArrayGet(var, arr, idx, body) ->
                let larr = linearizeValue arr
                let lidx = linearizeValue idx
                bindJsResultIfMissing var ResultArrayGet
                curStack <- (fun result -> LLetJsArrayGet(var, larr, lidx, result)) :: curStack
                curExpr <- body
            | CpsJsArraySet(arr, idx, value, body) ->
                let larr = linearizeValue arr
                let lidx = linearizeValue idx
                let lvalue = linearizeValue value
                curStack <- (fun result -> LJsArraySet(larr, lidx, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetJsNewArray(var, elems, body) ->
                let lelems = linearizeValues elems
                bindJsResultIfMissing var ResultNewArray
                curStack <- (fun result -> LLetJsNewArray(var, lelems, result)) :: curStack
                curExpr <- body
            | CpsLetJsNewObject(var, props, body) ->
                let lprops = props |> List.map (fun (name, v) -> (name, linearizeValue v))
                bindJsResultIfMissing var ResultNewObject
                curStack <- (fun result -> LLetJsNewObject(var, lprops, result)) :: curStack
                curExpr <- body
            | CpsLetFuncAddr(var, funcName, body) ->
                bindIfMissing var (FrameLocal(Ident.name funcName))
                curStack <- (fun result -> LLetFuncAddr(var, funcName, result)) :: curStack
                curExpr <- body
            | CpsLetICGet(var, obj, propHash, icDataAddr, body) ->
                let lobj = linearizeValue obj
                curStack <- (fun result -> LLetICGet(var, lobj, propHash, icDataAddr, result)) :: curStack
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
            let largs = linearizeValues args
            let tmp = curCtx.Fresh.Fresh "call"
            item.Cont (applyStack (LCall(tmp, func, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppFunIndirect(addr, args, cont) ->
            let laddr = linearizeValue addr
            let largs = linearizeValues args
            let tmp = curCtx.Fresh.Fresh "calli"
            item.Cont (applyStack (LCallIndirect(tmp, laddr, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppJsFun(func, args, cont) ->
            let largs = linearizeValues args
            let tmp = curCtx.Fresh.Fresh "js_call"
            item.Cont (applyStack (LJsCall(tmp, func, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppJsFunIndirect(addr, args, cont) ->
            let laddr = linearizeValue addr
            let largs = linearizeValues args
            let tmp = curCtx.Fresh.Fresh "js_calli"
            item.Cont (applyStack (LJsCallIndirect(tmp, laddr, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppJsClosure(closure, args, cont) ->
            let lclosure = linearizeValue closure
            let largs = linearizeValues args
            let tmp = curCtx.Fresh.Fresh "js_clo"
            item.Cont (applyStack (LJsClosureCall(tmp, lclosure, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppInternalClosure(closure, args, cont) ->
            let lclosure = linearizeValue closure
            let largs = linearizeValues args
            let tmp = curCtx.Fresh.Fresh "clo"
            item.Cont (applyStack (LInternalClosureCall(tmp, lclosure, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppFSharpClosure(closure, args, cont) ->
            let lclosure = linearizeValue closure
            let largs = linearizeValues args
            let tmp = curCtx.Fresh.Fresh "fsharp_clo"
            item.Cont (applyStack (LFSharpClosureCall(tmp, lclosure, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsIfJsBool(cond, thn, els) ->
            let lcond = linearizeValue cond
            push curCtx thn [] (fun lthn ->
                push curCtx els [] (fun lels ->
                    item.Cont (applyStack (LIfJsBool(lcond, lthn, lels)) curStack)))
        | CpsIfRawBool(cond, thn, els) ->
            let lcond = linearizeValue cond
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
            let largs = linearizeValues args
            item.Cont (applyStack (LAppCont(cont, largs)) curStack)
        | CpsThrow(tag, payload) ->
            let lpayload = linearizeValues payload
            item.Cont (applyStack (LThrow(tag, lpayload)) curStack)
        | CpsRethrow depth ->
            item.Cont (applyStack (LRethrow depth) curStack)
        | CpsHalt v ->
            let lv = linearizeValue v
            item.Cont (applyStack (LHalt lv) curStack)
        | CpsLetCont(name, pars, kind, contBody, body) ->
            push curCtx contBody [] (fun lcontBody ->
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
                        let promiseValue = linearizeValue promise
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
                            let captureVals = captureVars |> List.map LVar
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
                        let captureVals = captureVars |> List.map LVar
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
                    push curCtx f.Body [] (fun lfunBody ->
                        let pars, hasThisParam, hasEnvParam = repairEnvParamFromBody f.Params lfunBody
                        curCtx.HoistedFuns.Add(({ Name = f.Name; Params = pars; HasThisParam = hasThisParam; HasEnvParam = hasEnvParam; IsJsEntry = false; Body = lfunBody } : LFunDef))
                        scheduleFuns rest)
            scheduleFuns funs
        | _ ->
            failwith "internal linearize: unhandled sequential form after peeling"

    match result with
    | Some l -> l
    | None -> failwith "linearize produced no result"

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
        let ctx = { Fresh = fresh; HoistedFuns = hoisted }
        let body = linearize ctx f.Body
        let t = sw.ElapsedMilliseconds
        if t > 200L then
            eprintfn "[linearity-func] '%s' linearized in %dms" (Ident.toLabel f.Name) t
        let pars, hasThisParam, hasEnvParam = repairEnvParamFromBody f.Params body
        { Name = f.Name
          Params = pars
          HasThisParam = hasThisParam
          HasEnvParam = hasEnvParam
          IsJsEntry = false
          Body = body }

    let linearProgram =
        { Functions = (prog.Functions |> List.map linearizeFun) @ (hoisted |> Seq.toList)
          Main = linearize { Fresh = fresh; HoistedFuns = hoisted } prog.Main }
    let optimized, aggregateStats = optimizeLinearFSharpAggregates linearProgram
    if shouldTraceLinearFSharpAggregateOptimize()
       && (aggregateStats.ConstructorsRemoved <> 0L
           || aggregateStats.ProjectionsForwarded <> 0L
           || aggregateStats.LengthsForwarded <> 0L) then
        eprintfn
            "[linear-fsharp-agg] constructorsRemoved=%d projectionsForwarded=%d lengthsForwarded=%d"
            aggregateStats.ConstructorsRemoved
            aggregateStats.ProjectionsForwarded
            aggregateStats.LengthsForwarded
    // Repair catch/finally handlers that read a value defined only inside an await's
    // resumeBody (discarded at lowering); rewrite the leaked reference to the
    // dominating await-point value it accumulates. See repairDiscardedAwaitLocalLeaks.
    { optimized with
        Functions = optimized.Functions |> List.map (fun f -> { f with Body = repairDiscardedAwaitLocalLeaks f.Body })
        Main = repairDiscardedAwaitLocalLeaks optimized.Main }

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
    | LPushCatch(handler, body) ->
        sprintf "%spush_catch %s\n%s" indent (Ident.toLabel handler) (prettyExpr indent body)
    | LPopCatch body ->
        sprintf "%spop_catch\n%s" indent (prettyExpr indent body)
    | LThrow(tag, payload) ->
        sprintf "%sthrow #%d(%s)" indent tag (payload |> List.map prettyValue |> String.concat ", ")
    | LRethrow depth ->
        sprintf "%srethrow %d" indent depth
    | _ -> sprintf "%s<unhandled>" indent
