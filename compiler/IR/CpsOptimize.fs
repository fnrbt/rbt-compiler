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
    FunctionsContified: int64
    FunctionsInlined: int64
    CommutingConversions: int64
    ConstructorsFolded: int64
    GvnConstantsFolded: int64
    GvnExprsSimplified: int64
    GvnHits: int64
    GvnMemHits: int64
    GvnMemForwarded: int64
    BceFolded: int64
    GvnBranchesFolded: int64
    LicmHoisted: int64
    LsrReduced: int64
    DseStoresRemoved: int64
    BindingsSunk: int64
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
    ContifyFunctions: bool
    InlineFunctions: bool
    DropDeadFunctions: bool
    CommuteContinuations: bool
    FoldConstructors: bool
    GvnSccp: bool
    Licm: bool
    Lsr: bool
    Dse: bool
    Sink: bool
    WholeProgram: bool
    VerifyAfterEveryPass: bool
    MaxIterations: int
    MaxInlineNodes: int64
    MaxMultiInlineNodes: int64
    MaxMultiInlineTotalNodes: int64
    MaxMultiInlineUses: int
}

/// Functions a front-end requires kept out of line (e.g. `[<NoAlloc>]`, `[<NoPreempt>]`, shared exports).
let mutable keepOutOfLine : Ident -> bool = fun _ -> false

/// Functions a front-end requires kept alive even when all internal calls are contified/inlined.
let mutable keepLive : Ident -> bool = fun _ -> false

/// Wave 31F: Active when `--whole-program` / `JS_CPS_WHOLE_PROGRAM=1` is enabled.
let mutable wholeProgramActive : bool = false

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
    FunctionsContified: int64
    FunctionsInlined: int64
    CommutingConversions: int64
    ConstructorsFolded: int64
    GvnConstantsFolded: int64
    GvnExprsSimplified: int64
    GvnHits: int64
    GvnMemHits: int64
    GvnMemForwarded: int64
    BceFolded: int64
    GvnBranchesFolded: int64
    LicmHoisted: int64
    LsrReduced: int64
    DseStoresRemoved: int64
    BindingsSunk: int64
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
    FunctionsContified = 0L
    FunctionsInlined = 0L
    CommutingConversions = 0L
    ConstructorsFolded = 0L
    GvnConstantsFolded = 0L
    GvnExprsSimplified = 0L
    GvnHits = 0L
    GvnMemHits = 0L
    GvnMemForwarded = 0L
    BceFolded = 0L
    GvnBranchesFolded = 0L
    LicmHoisted = 0L
    LsrReduced = 0L
    DseStoresRemoved = 0L
    BindingsSunk = 0L
}

let private tryRawBoolLiteral =
    function
    | 0L -> Some false
    | 1L -> Some true
    | _ -> None

let private tryTaggedBoolLiteral =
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
    FunctionsContified = a.FunctionsContified + b.FunctionsContified
    FunctionsInlined = a.FunctionsInlined + b.FunctionsInlined
    CommutingConversions = a.CommutingConversions + b.CommutingConversions
    ConstructorsFolded = a.ConstructorsFolded + b.ConstructorsFolded
    GvnConstantsFolded = a.GvnConstantsFolded + b.GvnConstantsFolded
    GvnExprsSimplified = a.GvnExprsSimplified + b.GvnExprsSimplified
    GvnHits = a.GvnHits + b.GvnHits
    GvnMemHits = a.GvnMemHits + b.GvnMemHits
    GvnMemForwarded = a.GvnMemForwarded + b.GvnMemForwarded
    BceFolded = a.BceFolded + b.BceFolded
    GvnBranchesFolded = a.GvnBranchesFolded + b.GvnBranchesFolded
    LicmHoisted = a.LicmHoisted + b.LicmHoisted
    LsrReduced = a.LsrReduced + b.LsrReduced
    DseStoresRemoved = a.DseStoresRemoved + b.DseStoresRemoved
    BindingsSunk = a.BindingsSunk + b.BindingsSunk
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
    || s.FunctionsContified <> 0L
    || s.FunctionsInlined <> 0L
    || s.CommutingConversions <> 0L
    || s.ConstructorsFolded <> 0L
    || s.GvnConstantsFolded <> 0L
    || s.GvnExprsSimplified <> 0L
    || s.GvnHits <> 0L
    || s.GvnMemHits <> 0L
    || s.BceFolded <> 0L
    || s.GvnMemForwarded <> 0L
    || s.GvnBranchesFolded <> 0L
    || s.LicmHoisted <> 0L
    || s.LsrReduced <> 0L
    || s.DseStoresRemoved <> 0L

let private continuationTopologyChanged s =
    s.AdminContinuationsRemoved <> 0L
    || s.ContinuationsForwarded <> 0L
    || s.ContinuationAppsRetargeted <> 0L
    || s.ContinuationsInlined <> 0L
    || s.ContinuationBetaSubstitutions <> 0L
    || s.ContinuationsMultiInlined <> 0L
    || s.ContinuationMultiBetaSubstitutions <> 0L
    || s.ContinuationsRemoved <> 0L
    || s.FunctionsContified <> 0L
    || s.FunctionsInlined <> 0L
    || s.CommutingConversions <> 0L
    || s.ConstructorsFolded <> 0L
    || s.GvnMemForwarded <> 0L
    || s.GvnBranchesFolded <> 0L
    || s.LicmHoisted <> 0L
    || s.LsrReduced <> 0L
    || s.DseStoresRemoved <> 0L

let private residualCleanupProgress s =
    s.ContinuationParamsRemoved
    + s.ContinuationArgsRemoved
    + s.LetBindingsRemoved
    + s.PrimitiveBindingsRemoved
    + s.BranchesFolded

let private minResidualIterationProgress () = 32L

let private shouldContinueIteration minResidualProgress iterationStats =
    passStatsChanged iterationStats
    && (continuationTopologyChanged iterationStats
        || residualCleanupProgress iterationStats >= minResidualProgress)

/// A CPS term in an array element. CpsExpr is the base class of its cases, so a
/// store into a CpsExpr[] (Stack<CpsExpr>, ResizeArray<CpsExpr>) checks the
/// element's type against the array's at every write; a struct element is not checked.
[<Struct>]
type private ExprSlot =
    val Expr: CpsExpr
    new(e) = { Expr = e }

/// A stack and indexed list of CPS terms for the walks below, kept per thread
/// between walks (ExprStack.Rent / Return): a walk of a large function needs
/// a deep work list, and growing a fresh one every walk allocated large-object
/// arrays several times per optimizer pass.
[<Sealed; AllowNullLiteral>]
type private ExprStack() =
    let mutable items : ExprSlot[] = Array.zeroCreate 64
    let mutable count = 0
    let mutable highWater = 0
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private free: ExprStack
    member _.Count = count
    member _.Push(e: CpsExpr) =
        if count = items.Length then
            let bigger = Array.zeroCreate (items.Length * 2)
            System.Array.Copy(items, bigger, count)
            items <- bigger
        items.[count] <- ExprSlot e
        count <- count + 1
        if count > highWater then highWater <- count
    member _.Pop() =
        count <- count - 1
        items.[count].Expr
    member _.Item with get (i: int) = items.[i].Expr
    /// Drop the entries from `n` on.
    member _.Truncate(n: int) = count <- n
    /// Forget every entry, so the pooled array keeps no term alive.
    member _.Reset() =
        System.Array.Clear(items, 0, highWater)
        count <- 0
        highWater <- 0
    static member Rent() =
        let s = ExprStack.free
        if isNull s then ExprStack()
        else
            ExprStack.free <- null
            s
    static member Return(s: ExprStack) =
        s.Reset()
        ExprStack.free <- s

/// A stack of struct elements kept per thread between walks, as ExprStack.
[<Sealed; AllowNullLiteral>]
type private Pooled<'T>() =
    let mutable items : 'T[] = Array.zeroCreate 64
    let mutable count = 0
    let mutable highWater = 0
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private free: Pooled<'T>
    member _.Count = count
    member _.Push(item: 'T) =
        if count = items.Length then
            let bigger = Array.zeroCreate (items.Length * 2)
            System.Array.Copy(items, bigger, count)
            items <- bigger
        items.[count] <- item
        count <- count + 1
        if count > highWater then highWater <- count
    member _.Pop() =
        count <- count - 1
        items.[count]
    member _.Item with get (i: int) = items.[i]
    member _.Reset() =
        System.Array.Clear(items, 0, highWater)
        count <- 0
        highWater <- 0
    static member Rent() =
        let s = Pooled<'T>.free
        if isNull s then Pooled<'T>()
        else
            Pooled<'T>.free <- null
            s
    static member Return(s: Pooled<'T>) =
        s.Reset()
        Pooled<'T>.free <- s

let private valueUses name =
    function
    | CpsConst _ -> false
    | CpsVar v -> v = name

// A loop rather than List.exists over a partial application: no closure per call.
let rec private valuesUse (name: Ident) (values: CpsValue list) =
    match values with
    | [] -> false
    | value :: rest -> valueUses name value || valuesUse name rest

let private recExprUsesContOrValue (name: Ident) (expr: CpsExpr) =
    let pending = ExprStack.Rent()
    let rec go e =
        match e with
        | CpsLetVal(v, value, body) ->
            valueUses name value || (v <> name && go body)
        | CpsLetPrim(v, _, args, body) ->
            valuesUse name args || (v <> name && go body)
        | CpsLetLoad(v, _, _, ptr, body) ->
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
        | CpsLetJsNewArray(v, elems, body) ->
            valuesUse name elems || (v <> name && go body)
        | CpsLetFuncAddr(v, funcName, body) ->
            funcName = name || (v <> name && go body)
        | CpsLetICGet(v, obj, _, _, body) ->
            valueUses name obj || (v <> name && go body)
        | CpsPushCatch(handler, body) ->
            handler = name || go body
        | CpsPopCatch body ->
            go body
        | CpsGuard(cond, _, liveArgs, body) ->
            valueUses name cond || valuesUse name liveArgs || go body
        | CpsTransfer(_, liveArgs) ->
            valuesUse name liveArgs
        | CpsLetCont(k, pars, _, contBody, body) ->
            if k = name then false
            else
                if not (List.contains name pars) then pending.Push contBody
                go body
        | CpsAppCont(k, args) ->
            k = name || valuesUse name args
        | CpsIfTaggedBool(cond, thn, els)
        | CpsIfRawBool(cond, thn, els) ->
            if valueUses name cond then true
            else
                pending.Push els
                go thn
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
        | CpsTry(body, catches, catchAll) ->
            catchAll |> Option.iter pending.Push
            for _, pars, h in catches do
                if not (List.contains name pars) then pending.Push h
            go body
        | CpsThrow(_, payload) ->
            valuesUse name payload
        | CpsLetRec(funs, body) ->
            for f in funs do
                if f.Name <> name && not (List.contains name f.Params) then pending.Push f.Body
            not (funs |> List.exists (fun f -> f.Name = name)) && go body
        | CpsHalt v ->
            valueUses name v
    pending.Push expr
    let mutable found = false
    while not found && pending.Count <> 0 do found <- go (pending.Pop())
    ExprStack.Return pending
    found

// Push siblings in reverse field order so the next pop visits the first.
let inline private pushChildren ([<InlineIfLambda>] push: CpsExpr -> unit) expr =
    match expr with
    | CpsLetCont(_, _, _, contBody, body) ->
        push body
        push contBody
    | CpsLetVal(_, _, body)
    | CpsLetPrim(_, _, _, body)
    | CpsLetLoad(_, _, _, _, body)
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
    | CpsLetJsNewArray(_, _, body)
    | CpsLetFuncAddr(_, _, body)
    | CpsLetICGet(_, _, _, _, body)
    | CpsPushCatch(_, body)
    | CpsPopCatch body
    | CpsGuard(_, _, _, body) -> push body
    | CpsIfTaggedBool(_, thn, els)
    | CpsIfRawBool(_, thn, els) ->
        push els
        push thn
    | CpsTry(body, catches, catchAll) ->
        catchAll |> Option.iter push
        (catches, ()) ||> List.foldBack (fun (_, _, h) () -> push h)
        push body
    | CpsLetRec(funs, body) ->
        push body
        (funs, ()) ||> List.foldBack (fun f () -> push f.Body)
    | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _ | CpsAppJsFunIndirect _
    | CpsAppJsClosure _ | CpsAppInternalClosure _ | CpsAppCont _ | CpsThrow _ | CpsTransfer _ | CpsHalt _ -> ()

// Stop at the first match. Inlining uses this to reject an oversized
// continuation after its budget, not to recount every nested subtree.
let private existsNode predicate expr =
    let work = ExprStack.Rent()
    work.Push expr
    let mutable found = false
    while not found && work.Count <> 0 do
        let node = work.Pop()
        found <- predicate node
        if not found then pushChildren work.Push node
    ExprStack.Return work
    found

let private withinNodeBudget budget expr =
    let mutable nodes = 0L
    not (existsNode (fun _ -> nodes <- nodes + 1L; nodes > budget) expr)

let inline private iterProgram ([<InlineIfLambda>] visit: CpsExpr -> unit) (program: CpsProgram) =
    let work = ExprStack.Rent()
    let walk expr =
        work.Push expr
        while work.Count > 0 do
            let node = work.Pop()
            visit node
            pushChildren work.Push node
    for f in program.Functions do walk f.Body
    walk program.Main
    ExprStack.Return work

let measureExpr (expr: CpsExpr) : ProgramMetrics =
    let mutable nodes = 0L
    let mutable continuations = 0L
    let work = ExprStack.Rent()
    work.Push expr
    while work.Count > 0 do
        let node = work.Pop()
        nodes <- nodes + 1L
        match node with
        | CpsLetCont _ -> continuations <- continuations + 1L
        | _ -> ()
        pushChildren work.Push node
    ExprStack.Return work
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

let private collectContinuationSelfUses (expr: CpsExpr) =
    // Keep lexical scope with each deferred subtree. Ordinary statement
    // chains are tail calls; neither a long chain nor deep nesting consumes
    // the managed stack. Only continuation bodies introduce active names.
    let pending = System.Collections.Generic.Stack<struct (CpsExpr * Set<Ident>)>()
    let mutable active : Set<Ident> = Set.empty
    let selfUses = System.Collections.Generic.HashSet<Ident>()

    let markIdent name =
        if active.Contains name then
            selfUses.Add name |> ignore

    let markValue = function
        | CpsConst _ -> ()
        | CpsVar v -> markIdent v

    let markValues values =
        values |> List.iter markValue

    let shadow name scope =
        if Set.contains name scope then Set.remove name scope else scope
    let shadowMany names scope = List.fold (fun s name -> shadow name s) scope names
    let defer tree scope = pending.Push(struct (tree, scope))

    let rec go e =
        match e with
        | CpsLetVal(v, value, body) ->
            markValue value
            active <- shadow v active
            go body
        | CpsLetPrim(v, _, args, body) ->
            markValues args
            active <- shadow v active
            go body
        | CpsLetLoad(v, _, _, ptr, body) ->
            markValue ptr
            active <- shadow v active
            go body
        | CpsStore(_, ptr, value, body) ->
            markValue ptr
            markValue value
            go body
        | CpsLetAllocBox(v, initial, body) ->
            markValue initial
            active <- shadow v active
            go body
        | CpsLetLoadBox(v, box, body) ->
            markValue box
            active <- shadow v active
            go body
        | CpsStoreBox(box, value, body) ->
            markValue box
            markValue value
            go body
        | CpsLetMakeClosure(v, funcName, captures, body) ->
            markIdent funcName
            markValues captures
            active <- shadow v active
            go body
        | CpsLetEnvGet(v, _, body) ->
            active <- shadow v active
            go body
        | CpsLetJsPropGet(v, obj, _, body) ->
            markValue obj
            active <- shadow v active
            go body
        | CpsJsPropSet(obj, _, value, body) ->
            markValue obj
            markValue value
            go body
        | CpsLetJsPropGetDyn(v, obj, key, body) ->
            markValue obj
            markValue key
            active <- shadow v active
            go body
        | CpsJsPropSetDyn(obj, key, value, body) ->
            markValue obj
            markValue key
            markValue value
            go body
        | CpsLetJsNewArray(v, elems, body) ->
            markValues elems
            active <- shadow v active
            go body
        | CpsLetFuncAddr(v, funcName, body) ->
            markIdent funcName
            active <- shadow v active
            go body
        | CpsLetICGet(v, obj, _, _, body) ->
            markValue obj
            active <- shadow v active
            go body
        | CpsPushCatch(handler, body) ->
            markIdent handler
            go body
        | CpsPopCatch body ->
            go body
        | CpsGuard(cond, _, liveArgs, body) ->
            markValue cond
            markValues liveArgs
            go body
        | CpsTransfer(_, liveArgs) ->
            markValues liveArgs
        | CpsLetCont(name, pars, _, contBody, body) ->
            defer body active
            active <- shadowMany pars (Set.add name active)
            go contBody
        | CpsAppCont(k, args) ->
            markIdent k
            markValues args
        | CpsIfTaggedBool(cond, thn, els)
        | CpsIfRawBool(cond, thn, els) ->
            markValue cond
            defer els active
            go thn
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
        | CpsTry(body, catches, catchAll) ->
            catchAll |> Option.iter (fun h -> defer h active)
            for _, pars, h in catches do defer h (shadowMany pars active)
            go body
        | CpsThrow(_, payload) ->
            markValues payload
        | CpsLetRec(funs, body) ->
            let funNames = funs |> List.map _.Name
            for f in funs do defer f.Body (shadowMany f.Params (shadow f.Name active))
            active <- shadowMany funNames active
            go body
        | CpsHalt v ->
            markValue v

    defer expr Set.empty
    while pending.Count <> 0 do
        let struct (tree, scope) = pending.Pop()
        active <- scope
        go tree
    selfUses

let private isAdminEntry name pars body =
    match pars, body with
    | [p], CpsLetVal(v, _, CpsAppCont(k, [CpsVar a]))
    | [p], CpsLetPrim(v, _, _, CpsAppCont(k, [CpsVar a]))
    | [p], CpsLetLoad(v, _, _, _, CpsAppCont(k, [CpsVar a]))
    | [p], CpsLetAllocBox(v, _, CpsAppCont(k, [CpsVar a]))
    | [p], CpsLetLoadBox(v, _, CpsAppCont(k, [CpsVar a]))
    | [p], CpsLetMakeClosure(v, _, _, CpsAppCont(k, [CpsVar a]))
    | [p], CpsLetEnvGet(v, _, CpsAppCont(k, [CpsVar a]))
    | [p], CpsLetJsPropGet(v, _, _, CpsAppCont(k, [CpsVar a]))
    | [p], CpsLetJsPropGetDyn(v, _, _, CpsAppCont(k, [CpsVar a]))
    | [p], CpsLetJsNewArray(v, _, CpsAppCont(k, [CpsVar a]))
    | [p], CpsLetFuncAddr(v, _, CpsAppCont(k, [CpsVar a]))
    | [p], CpsLetICGet(v, _, _, _, CpsAppCont(k, [CpsVar a])) ->
        k = name && v = p && a = p
    | [], CpsStore(_, _, _, CpsAppCont(k, []))
    | [], CpsStoreBox(_, _, CpsAppCont(k, []))
    | [], CpsJsPropSet(_, _, _, CpsAppCont(k, []))
    | [], CpsJsPropSetDyn(_, _, _, CpsAppCont(k, [])) -> k = name
    | _ -> false

/// Consume child results in field order (see pushChildren).
let private rebuildChildren pop expr =
    match expr with
    | CpsLetVal(v, value, _) -> CpsLetVal(v, value, pop ())
    | CpsLetPrim(v, prim, args, _) -> CpsLetPrim(v, prim, args, pop ())
    | CpsLetLoad(v, width, kind, ptr, _) -> CpsLetLoad(v, width, kind, ptr, pop ())
    | CpsStore(width, ptr, value, _) -> CpsStore(width, ptr, value, pop ())
    | CpsLetAllocBox(v, initial, _) -> CpsLetAllocBox(v, initial, pop ())
    | CpsLetLoadBox(v, box, _) -> CpsLetLoadBox(v, box, pop ())
    | CpsStoreBox(box, value, _) -> CpsStoreBox(box, value, pop ())
    | CpsLetMakeClosure(v, fn, captures, _) -> CpsLetMakeClosure(v, fn, captures, pop ())
    | CpsLetEnvGet(v, slot, _) -> CpsLetEnvGet(v, slot, pop ())
    | CpsLetJsPropGet(v, obj, prop, _) -> CpsLetJsPropGet(v, obj, prop, pop ())
    | CpsJsPropSet(obj, prop, value, _) -> CpsJsPropSet(obj, prop, value, pop ())
    | CpsLetJsPropGetDyn(v, obj, key, _) -> CpsLetJsPropGetDyn(v, obj, key, pop ())
    | CpsJsPropSetDyn(obj, key, value, _) -> CpsJsPropSetDyn(obj, key, value, pop ())
    | CpsLetJsNewArray(v, elems, _) -> CpsLetJsNewArray(v, elems, pop ())
    | CpsLetFuncAddr(v, fn, _) -> CpsLetFuncAddr(v, fn, pop ())
    | CpsLetICGet(v, obj, propHash, ic, _) -> CpsLetICGet(v, obj, propHash, ic, pop ())
    | CpsPushCatch(handler, _) -> CpsPushCatch(handler, pop ())
    | CpsPopCatch _ -> CpsPopCatch(pop ())
    | CpsGuard(cond, siteId, liveArgs, _) -> CpsGuard(cond, siteId, liveArgs, pop ())
    | CpsLetCont(name, pars, kind, _, _) -> CpsLetCont(name, pars, kind, pop (), pop ())
    | CpsIfTaggedBool(cond, _, _) -> CpsIfTaggedBool(cond, pop (), pop ())
    | CpsIfRawBool(cond, _, _) -> CpsIfRawBool(cond, pop (), pop ())
    | CpsTry(_, catches, catchAll) ->
        CpsTry(pop (), catches |> List.map (fun (tag, pars, _) -> tag, pars, pop ()), catchAll |> Option.map (fun _ -> pop ()))
    | CpsLetRec(funs, _) ->
        CpsLetRec(funs |> List.map (fun f -> { f with Body = pop () }), pop ())
    | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _ | CpsAppJsFunIndirect _
    | CpsAppJsClosure _ | CpsAppInternalClosure _ | CpsAppCont _ | CpsThrow _ | CpsTransfer _ | CpsHalt _ -> expr

// Frames and child results live on two flat stacks. A frame saves the
// rewrite count at entry: when it hasn't changed the original node already
// has all the right children, even if it has thousands of local functions.
let private rewriteTree enter rewrite expr =
    let work = Pooled<struct (CpsExpr * int * int64)>.Rent()
    let results = ExprStack.Rent()
    let mutable changes = 0L
    let push e = work.Push(struct (e, -1, 0L))
    let mutable cursor = 0
    let nextChild () =
        let child = results.[cursor]
        cursor <- cursor + 1
        child
    let finish (e: CpsExpr) =
        let result = rewrite e
        if not (obj.ReferenceEquals(e, result)) then changes <- changes + 1L
        results.Push result
    push expr
    while work.Count <> 0 do
        let struct (e, first, before) = work.Pop()
        if first < 0 then
            let struct (node, descend) = enter e
            if not (obj.ReferenceEquals(node, e)) then changes <- changes + 1L
            if descend then
                work.Push(struct (node, results.Count, changes))
                pushChildren push node
            else
                results.Push node
        else
            let node =
                if changes = before then e
                else
                    cursor <- first
                    rebuildChildren nextChild e
            results.Truncate first
            finish node
    let result = results.[0]
    ExprStack.Return results
    Pooled<_>.Return work
    result, changes

let private descendAll (node: CpsExpr) = struct (node, true)

let optimizeExpr (expr: CpsExpr) : CpsExpr * int64 =
    let candidate = function
        | CpsLetCont(name, pars, OneShot, _, body) -> isAdminEntry name pars body
        | _ -> false
    // Without a first redex no child rewrite can expose a parent redex.
    if not (existsNode candidate expr) then expr, 0L
    else
        let selfUses = collectContinuationSelfUses expr
        let rewrite e =
            match e with
            | CpsLetCont(name, pars, OneShot, contBody, body)
                when isAdminEntry name pars body && not (selfUses.Contains name) ->
                rebuildChildren (fun () -> contBody) body
            | _ -> e
        rewriteTree descendAll rewrite expr

// Allocate an output list only at the first changed body.
let private mapProgramBodies transform (program: CpsProgram) =
    let mutable output : ResizeArray<CpsFunDef> = null
    let rec loop (remaining: CpsFunDef list) =
        match remaining with
        | [] -> ()
        | fn :: rest ->
            let body = transform fn.Body
            if not (obj.ReferenceEquals(body, fn.Body)) then
                if isNull output then
                    output <- ResizeArray()
                    let mutable prefix = program.Functions
                    while not (obj.ReferenceEquals(prefix, remaining)) do
                        output.Add prefix.Head
                        prefix <- prefix.Tail
                output.Add { fn with Body = body }
            elif not (isNull output) then output.Add fn
            loop rest
    loop program.Functions
    let main = transform program.Main
    if isNull output && obj.ReferenceEquals(main, program.Main) then program
    else { Functions = if isNull output then program.Functions else List.ofSeq output
           Main = main }

// Plain operands and names used in non-jump positions. The latter matter
// to escaping continuations, not to value-binding DCE.
let inline private visitOperands ([<InlineIfLambda>] value: CpsValue -> unit) ([<InlineIfLambda>] name: Ident -> unit) e =
    // Inlined into each walk: no closure call per operand.
    let inline values (xs: CpsValue list) =
        let mutable rest = xs
        while not rest.IsEmpty do
            value rest.Head
            rest <- rest.Tail
    match e with
    | CpsLetVal(_, v, _) | CpsLetLoad(_, _, _, v, _)
    | CpsLetAllocBox(_, v, _) | CpsLetLoadBox(_, v, _)
    | CpsLetJsPropGet(_, v, _, _) | CpsLetICGet(_, v, _, _, _)
    | CpsIfRawBool(v, _, _) | CpsIfTaggedBool(v, _, _) | CpsHalt v -> value v
    | CpsStore(_, a, b, _) | CpsStoreBox(a, b, _)
    | CpsJsPropSet(a, _, b, _) | CpsLetJsPropGetDyn(_, a, b, _) -> value a; value b
    | CpsJsPropSetDyn(a, b, c, _) -> value a; value b; value c
    | CpsLetPrim(_, _, args, _) | CpsLetJsNewArray(_, args, _)
    | CpsAppCont(_, args) | CpsThrow(_, args) | CpsTransfer(_, args) -> values args
    | CpsGuard(cond, _, args, _) -> value cond; values args
    | CpsLetMakeClosure(_, fn, args, _) -> name fn; values args
    | CpsLetFuncAddr(_, fn, _) | CpsPushCatch(fn, _) -> name fn
    | CpsAppFun(fn, args, k) | CpsAppJsFun(fn, args, k) -> name fn; values args; name k
    | CpsAppFunIndirect(fn, args, k) | CpsAppJsFunIndirect(fn, args, k)
    | CpsAppJsClosure(fn, args, k) | CpsAppInternalClosure(fn, args, k) ->
        value fn; values args; name k
    | CpsLetCont _ | CpsLetRec _ | CpsTry _ | CpsLetEnvGet _ | CpsPopCatch _ -> ()

type private ContinuationDef = {
    Kind: LambdaKind
    Params: Ident list
    Body: CpsExpr
    Entry: CpsExpr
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

    let addDef name kind pars contBody entry =
        if not (defs.TryAdd(name, { Kind = kind; Params = pars; Body = contBody; Entry = entry })) then
            unsafe.Add name |> ignore
        match kind with
        | OneShot -> ()
        | Escaping -> unsafe.Add name |> ignore

    let addDirectCall name =
        let mutable exists = false
        let count = &System.Runtime.InteropServices.CollectionsMarshal.GetValueRefOrAddDefault(directCalls, name, &exists)
        count <- count + 1

    // One walk: the names in operand positions are kept and checked against the
    // definitions once all are known (a use may come before its definition).
    let operandNames = Pooled<Ident>.Rent()
    iterProgram (fun node ->
        match node with
        | CpsLetCont(name, pars, kind, contBody, entry) -> addDef name kind pars contBody entry
        | CpsAppCont(name, _) -> addDirectCall name
        | _ -> ()
        visitOperands (function CpsVar v -> operandNames.Push v | CpsConst _ -> ()) operandNames.Push node) program
    if defs.Count <> 0 then
        for i = 0 to operandNames.Count - 1 do
            let v = operandNames.[i]
            if defs.ContainsKey v then unsafe.Add v |> ignore
    Pooled<_>.Return operandNames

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
    Constants: Map<Ident, CpsValue>
}

/// In k(p) = ... k(p), forwarding p to its own slot is not a demand.
/// For a single entry k(literal), it also preserves the entry fact. Every
/// recursive edge must agree, including edges below shadowing binders.
let private parameterFacts facts name (def: ContinuationDef) =
    let names = List.toArray def.Params
    let mutable invariant = 0UL
    let initial =
        match def.Entry with
        | CpsAppCont(k, args) when k = name && directCallCount facts name > 1 && args.Length = names.Length ->
            let mutable i = 0
            for arg in args do
                match arg with
                | CpsConst _ -> invariant <- invariant ||| (1UL <<< i)
                | _ -> ()
                i <- i + 1
            args
        | _ -> []
    let all = (1UL <<< names.Length) - 1UL
    let mutable found = 0UL
    let pending = System.Collections.Generic.Stack<struct (CpsExpr * uint64)>()
    let inline bitOf (v: Ident) =
        let mutable bits = 0UL
        for i = 0 to names.Length - 1 do
            if names.[i].Ns = v.Ns && System.String.Equals(names.[i].Name, v.Name) then bits <- bits ||| (1UL <<< i)
        bits
    let mutable active = 0UL
    let inline useIdent v =
        // Direct callees and labels cannot be replaced by a value literal.
        let bits = bitOf v &&& active
        found <- found ||| bits
        invariant <- invariant &&& ~~~bits
    let inline useValue value =
        match value with
        | CpsVar v -> found <- found ||| (bitOf v &&& active)
        | CpsConst _ -> ()
    let rec useValues values =
        match values with
        | [] -> ()
        | v :: rest ->
            useValue v
            useValues rest
    let shadowMany (vs: Ident list) mask = vs |> List.fold (fun m v -> m &&& ~~~(bitOf v)) mask
    let defer tree mask =
        if invariant <> 0UL || mask &&& ~~~found <> 0UL then pending.Push(struct (tree, mask))
    pending.Push(struct (def.Body, all))
    while (invariant <> 0UL || found <> all) && pending.Count <> 0 do
        let struct (tree, mask) = pending.Pop()
        let mutable current = tree
        active <- mask
        let mutable running = true
        while running do
            if invariant = 0UL && active &&& ~~~found = 0UL then running <- false
            else
            match current with
            | CpsLetVal(v, value, body) ->
                useValue value
                active <- active &&& ~~~(bitOf v)
                current <- body
            | CpsLetPrim(v, _, args, body) ->
                useValues args
                active <- active &&& ~~~(bitOf v)
                current <- body
            | CpsLetLoad(v, _, _, ptr, body) ->
                useValue ptr
                active <- active &&& ~~~(bitOf v)
                current <- body
            | CpsStore(_, ptr, value, body) ->
                useValue ptr
                useValue value
                current <- body
            | CpsLetAllocBox(v, initial, body) ->
                useValue initial
                active <- active &&& ~~~(bitOf v)
                current <- body
            | CpsLetLoadBox(v, box, body) ->
                useValue box
                active <- active &&& ~~~(bitOf v)
                current <- body
            | CpsStoreBox(box, value, body) ->
                useValue box
                useValue value
                current <- body
            | CpsLetMakeClosure(v, funcName, captures, body) ->
                useIdent funcName
                useValues captures
                active <- active &&& ~~~(bitOf v)
                current <- body
            | CpsLetEnvGet(v, _, body) ->
                active <- active &&& ~~~(bitOf v)
                current <- body
            | CpsLetJsPropGet(v, obj, _, body) ->
                useValue obj
                active <- active &&& ~~~(bitOf v)
                current <- body
            | CpsJsPropSet(obj, _, value, body) ->
                useValue obj
                useValue value
                current <- body
            | CpsLetJsPropGetDyn(v, obj, key, body) ->
                useValue obj
                useValue key
                active <- active &&& ~~~(bitOf v)
                current <- body
            | CpsJsPropSetDyn(obj, key, value, body) ->
                useValue obj
                useValue key
                useValue value
                current <- body
            | CpsLetJsNewArray(v, elems, body) ->
                useValues elems
                active <- active &&& ~~~(bitOf v)
                current <- body
            | CpsLetFuncAddr(v, funcName, body) ->
                useIdent funcName
                active <- active &&& ~~~(bitOf v)
                current <- body
            | CpsLetICGet(v, obj, _, _, body) ->
                useValue obj
                active <- active &&& ~~~(bitOf v)
                current <- body
            | CpsPushCatch(handler, body) ->
                useIdent handler
                current <- body
            | CpsPopCatch body ->
                current <- body
            | CpsGuard(cond, _, liveArgs, body) ->
                useValue cond
                useValues liveArgs
                current <- body
            | CpsTransfer(_, liveArgs) ->
                useValues liveArgs
                running <- false
            | CpsLetCont(k, contPars, _, contBody, body) ->
                // k is bound over both, the parameters over the continuation's body.
                active <- active &&& ~~~(bitOf k)
                defer contBody (shadowMany contPars active)
                current <- body
            | CpsAppCont(k, args) when k = name && args.Length = names.Length ->
                let mutable i = 0
                for arg in args do
                    let bit = 1UL <<< i
                    match arg with
                    | CpsVar p when active &&& bit <> 0UL && p = names.[i] -> ()
                    | CpsConst _ when invariant &&& bit <> 0UL && arg = initial.[i] -> ()
                    | _ ->
                        useValue arg
                        invariant <- invariant &&& ~~~bit
                    i <- i + 1
                running <- false
            | CpsAppCont(k, args) ->
                useIdent k
                useValues args
                running <- false
            | CpsIfTaggedBool(cond, thn, els)
            | CpsIfRawBool(cond, thn, els) ->
                useValue cond
                defer els active
                current <- thn
            | CpsAppFun(func, args, cont)
            | CpsAppJsFun(func, args, cont) ->
                useIdent func
                useIdent cont
                useValues args
                running <- false
            | CpsAppFunIndirect(addr, args, cont)
            | CpsAppJsFunIndirect(addr, args, cont)
            | CpsAppJsClosure(addr, args, cont)
            | CpsAppInternalClosure(addr, args, cont) ->
                useValue addr
                useIdent cont
                useValues args
                running <- false
            | CpsTry(body, catches, catchAll) ->
                catchAll |> Option.iter (fun h -> defer h active)
                for _, catchPars, h in catches do defer h (shadowMany catchPars active)
                current <- body
            | CpsThrow(_, payload) ->
                useValues payload
                running <- false
            | CpsLetRec(funs, body) ->
                // As recExprUsesContOrValue: a local function's body sees its own
                // name and parameters bound, the LetRec's body every function's name.
                for f in funs do defer f.Body (shadowMany (f.Name :: f.Params) active)
                active <- shadowMany (funs |> List.map _.Name) active
                current <- body
            | CpsHalt v ->
                useValue v
                running <- false
    let constants =
        if invariant &&& found = 0UL then Map.empty else
        let mutable values = Map.empty
        let mutable i = 0
        for arg in initial do
            if invariant &&& found &&& (1UL <<< i) <> 0UL then
                values <- Map.add names.[i] arg values
            i <- i + 1
        values
    let live = found &&& ~~~invariant
    if live = all then ValueNone
    else
        ValueSome { Params = def.Params; Constants = constants
                    Keep = List.init names.Length (fun i -> live &&& (1UL <<< i) <> 0UL) }

let private collectContinuationParamInfo (facts: ContinuationFacts) =
    let result = System.Collections.Generic.Dictionary<Ident, ContParamInfo>()
    for KeyValue(name, def) in facts.Defs do
        if not def.Params.IsEmpty && safeOneShotContinuation facts name def.Kind then
            if def.Params.Length < 64 then
                match parameterFacts facts name def with
                | ValueSome info -> result.[name] <- info
                | ValueNone -> ()
            else
                let keep = def.Params |> List.map (fun p -> recExprUsesContOrValue p def.Body)
                if List.exists not keep then
                    result.[name] <- { Params = def.Params; Keep = keep; Constants = Map.empty }
    result

let private pruneContinuationParams substitute factsFor (program: CpsProgram) =
    // Most generated continuations have no parameters. Do not build use counts
    // and scan every continuation body when there is nothing to prune.
    let hasParams body =
        existsNode (function CpsLetCont(_, _ :: _, _, _, _) -> true | _ -> false) body
    let info =
        if not (program.Functions |> List.exists (fun f -> hasParams f.Body)) && not (hasParams program.Main) then
            null
        else collectContinuationParamInfo (factsFor program)
    let mutable paramsRemoved = 0L
    let mutable argsRemoved = 0L

    let project (keep: bool list) values =
        let mutable rest = keep
        values |> List.filter (fun _ ->
            let take = rest.Head
            rest <- rest.Tail
            take)

    let filterArgs (name: Ident) (args: CpsValue list) =
        match info.TryGetValue name with
        | true, pinfo when pinfo.Keep.Length = args.Length ->
            let kept = project pinfo.Keep args
            argsRemoved <- argsRemoved + int64 (args.Length - kept.Length)
            kept
        | _ -> args

    let rewrite e =
        match e with
        | CpsLetCont(name, pars, kind, contBody, body) ->
            match info.TryGetValue name with
            | true, pinfo when pinfo.Params.Length = pars.Length ->
                let kept = project pinfo.Keep pars
                paramsRemoved <- paramsRemoved + int64 (pars.Length - kept.Length)
                CpsLetCont(name, kept, kind, substitute pinfo.Constants contBody, body)
            | _ -> e
        | CpsAppCont(name, args) ->
            let kept = filterArgs name args
            if obj.ReferenceEquals(kept, args) then e else CpsAppCont(name, kept)
        | _ -> e
    let result =
        if isNull info || info.Count = 0 then program
        else mapProgramBodies (rewriteTree descendAll rewrite >> fst) program
    result, paramsRemoved, argsRemoved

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

/// The list itself when no element changes.
let private substituteValues (subst: Map<Ident, CpsValue>) (values: CpsValue list) =
    if Map.isEmpty subst then values
    else
        let rec changed (xs: CpsValue list) =
            match xs with
            | [] -> false
            | x :: rest -> not (obj.ReferenceEquals(substituteValue subst x, x)) || changed rest
        if changed values then values |> List.map (substituteValue subst) else values

let private removeSubst name subst =
    // A missing binding must retain the same persistent map: removing it
    // would create another Map wrapper for every non-alias CPS binder.
    if Map.isEmpty subst || not (Map.containsKey name subst) then subst
    else Map.remove name subst

let private removeManySubst names subst =
    names |> List.fold (fun acc name -> removeSubst name acc) subst

let private instantiateForwardArgs pars callArgs targetArgs =
    match tryBuildSubstitution pars callArgs with
    | Some subst -> Some(targetArgs |> List.map (substituteValue subst))
    | None -> None

// Skip shadowing bindings and, for single-use substitution, stop
// descending as soon as its first replacement has been made.
let private rewriteApps name maxReplacements replace body =
    let mutable changed = 0
    let enter e =
        let descend =
            changed < maxReplacements &&
            match e with CpsLetCont(k, _, _, _, _) -> k <> name | _ -> true
        struct (e, descend)
    let rewrite e =
        match e with
        | CpsAppCont(k, args) when k = name ->
            match replace args with
            | Some result -> changed <- changed + 1; result
            | None -> e
        | _ -> e
    let result, _ = rewriteTree enter rewrite body
    changed, result

let private forwardJumpContinuations factsFor (program: CpsProgram) =
    let facts = factsFor program
    let hasCandidate =
        facts.Defs |> Seq.exists (fun (KeyValue(name, def)) ->
            match def.Body with
            | CpsAppCont(target, _) ->
                target <> name && safeOneShotContinuation facts name def.Kind && directCallCount facts name > 0
            | _ -> false)
    let mutable retargeted = 0L
    let mutable forwarded = 0L
    let rewrite e =
        match e with
        | CpsLetCont(name, pars, kind, CpsAppCont(target, targetArgs), body)
            when target <> name && safeOneShotContinuation facts name kind && directCallCount facts name > 0 ->
            let replace args =
                instantiateForwardArgs pars args targetArgs |> Option.map (fun a -> CpsAppCont(target, a))
            let count, result = rewriteApps name System.Int32.MaxValue replace body
            if count = 0 then e
            else
                retargeted <- retargeted + int64 count
                forwarded <- forwarded + 1L
                result
        | _ -> e
    let result =
        if not hasCandidate then program else mapProgramBodies (rewriteTree descendAll rewrite >> fst) program
    result, forwarded, retargeted

let private removeUnusedContinuations factsFor (program: CpsProgram) =
    let facts = factsFor program
    // A dead normal-return continuation may still enclose a live catch-handler CpsLetCont
    // referenced by an enclosing CpsPushCatch (when the try body always throws). Never drop
    // an outer continuation if its contBody defines an Unsafe/catch-referenced continuation.
    let definesUnsafeCont (expr: CpsExpr) =
        existsNode (function CpsLetCont(k, _, _, _, _) -> facts.Unsafe.Contains k | _ -> false) expr
    let canDrop name kind contBody =
        safeOneShotContinuation facts name kind
        && directCallCount facts name = 0
        && not (definesUnsafeCont contBody)
    let hasCandidate =
        facts.Defs |> Seq.exists (fun (KeyValue(name, def)) -> canDrop name def.Kind def.Body)
    let mutable removed = 0L
    let rec enter e =
        match e with
        | CpsLetCont(name, _, kind, contBody, body)
            when canDrop name kind contBody ->
            removed <- removed + 1L
            enter body
        | _ -> struct (e, true)
    let result =
        if not hasCandidate then program else mapProgramBodies (rewriteTree enter id >> fst) program
    result, removed

let private isCpsAggregateCtorName (name: string) =
    name = "fsharp_tuple_new"
    || name.StartsWith("fsharp_tuple_new:", System.StringComparison.Ordinal)
    || name.StartsWith("fsharp_record_new:", System.StringComparison.Ordinal)
    || name.StartsWith("fsharp_union_new:", System.StringComparison.Ordinal)
    || name = "fsharp_list_cons"
    || name.StartsWith("fsharp_list_cons:", System.StringComparison.Ordinal)

let private purePrimitiveCanDrop = function
    | CpsOp op -> Op.isTotal op
    | CpsSemanticBuiltin sb -> isCpsAggregateCtorName sb.Name
    | _ ->
        false

// The same scoped substitution walk serves both cleanup and beta-reduction.
//
// It runs on explicit stacks: a function body is one CPS term whose let-chains and
// continuations nest as deep as the function is long, and a recursive walk ran out of a
// 1 GB stack on a whole-program build (the layout engine). A frame is a node whose
// children are being rewritten, with the substitution in force at it and where its
// children's results start; a removed binding or a folded branch is not a frame, its
// successor takes its place. A node whose operands and children come back unchanged is
// the result itself: unchanged subtrees are shared with the input, not copied.
let private rewriteValues purePrimDce foldBranches substitutionOnly initialSubst body =
    // Demand flows out of the surviving children. Don't count the operands
    // of a dropped binding or a folded-away branch. A shadowed name in a
    // sibling can conservatively retain a binding, never delete a live one.
    let demand = if substitutionOnly then null else System.Collections.Generic.HashSet<Ident>()
    let recordUses term =
        if not substitutionOnly then
            visitOperands (function CpsVar v -> demand.Add v |> ignore | _ -> ()) ignore term
    let mutable letsRemoved = 0L
    let mutable primsRemoved = 0L
    let mutable branchesFolded = 0L
    // A term to visit (-1), or a frame and where its children's results start.
    let work = Pooled<struct (CpsExpr * Map<Ident, CpsValue> * int)>.Rent()
    let results = ExprStack.Rent()
    let inline eq (a: 'T) (b: 'T) = obj.ReferenceEquals(a, b)
    // Children are visited in field order: pushed last first.
    let inline visit e subst = work.Push(struct (e, subst, -1))
    let inline enter e subst = work.Push(struct (e, subst, results.Count))

    // Visit one term: emit its result, or enter it as a frame and schedule its children.
    let step (e0: CpsExpr) (subst0: Map<Ident, CpsValue>) =
        let mutable e = e0
        let mutable next = subst0
        let mutable again = true
        while again do
            again <- false
            let subst = next
            let inline sv value = substituteValue subst value
            let inline svs values = substituteValues subst values
            if substitutionOnly && Map.isEmpty subst then results.Push e
            else
            match e with
            | CpsLetVal(v, value, body) ->
                let value' = sv value
                let substForBody = removeSubst v subst
                match value' with
                | CpsVar x when not substitutionOnly && x <> v ->
                    letsRemoved <- letsRemoved + 1L
                    next <- Map.add v value' substForBody
                    e <- body
                    again <- true
                | _ ->
                    enter e subst
                    visit body substForBody
            | CpsLetPrim(v, _, _, body)
            | CpsLetLoad(v, _, _, _, body)
            | CpsLetAllocBox(v, _, body)
            | CpsLetLoadBox(v, _, body)
            | CpsLetMakeClosure(v, _, _, body)
            | CpsLetEnvGet(v, _, body)
            | CpsLetJsPropGet(v, _, _, body)
            | CpsLetJsPropGetDyn(v, _, _, body)
            | CpsLetJsNewArray(v, _, body)
            | CpsLetFuncAddr(v, _, body)
            | CpsLetICGet(v, _, _, _, body) ->
                enter e subst
                visit body (removeSubst v subst)
            | CpsStore(_, _, _, body)
            | CpsStoreBox(_, _, body)
            | CpsJsPropSet(_, _, _, body)
            | CpsJsPropSetDyn(_, _, _, body)
            | CpsPushCatch(_, body)
            | CpsPopCatch body ->
                enter e subst
                visit body subst
            | CpsGuard(_, _, _, body) ->
                enter e subst
                visit body subst
            | CpsLetCont(_, pars, _, contBody, body) ->
                enter e subst
                visit body subst
                visit contBody (removeManySubst pars subst)
            | CpsIfTaggedBool(cond, thn, els) ->
                let cond' = sv cond
                match cond' with
                | CpsConst n when foldBranches && (tryTaggedBoolLiteral n).IsSome ->
                    branchesFolded <- branchesFolded + 1L
                    e <- if (tryTaggedBoolLiteral n).Value then thn else els
                    again <- true
                | _ ->
                    enter e subst
                    visit els subst
                    visit thn subst
            | CpsIfRawBool(cond, thn, els) ->
                let cond' = sv cond
                match cond' with
                | CpsConst n when foldBranches && (tryRawBoolLiteral n).IsSome ->
                    branchesFolded <- branchesFolded + 1L
                    e <- if (tryRawBoolLiteral n).Value then thn else els
                    again <- true
                | _ ->
                    enter e subst
                    visit els subst
                    visit thn subst
            | CpsTry(body, catches, catchAll) ->
                enter e subst
                match catchAll with Some c -> visit c subst | None -> ()
                for (_, pars, h) in List.rev catches do visit h (removeManySubst pars subst)
                visit body subst
            | CpsLetRec(funs, body) ->
                enter e subst
                visit body subst
                for f in List.rev funs do visit f.Body (removeManySubst f.Params subst)
            | CpsAppFun(func, args, cont) ->
                let args' = svs args
                results.Push(if eq args' args then e else CpsAppFun(func, args', cont))
            | CpsAppFunIndirect(addr, args, cont) ->
                let addr', args' = sv addr, svs args
                results.Push(if eq addr' addr && eq args' args then e else CpsAppFunIndirect(addr', args', cont))
            | CpsAppJsFun(func, args, cont) ->
                let args' = svs args
                results.Push(if eq args' args then e else CpsAppJsFun(func, args', cont))
            | CpsAppJsFunIndirect(addr, args, cont) ->
                let addr', args' = sv addr, svs args
                results.Push(if eq addr' addr && eq args' args then e else CpsAppJsFunIndirect(addr', args', cont))
            | CpsAppJsClosure(closure, args, cont) ->
                let closure', args' = sv closure, svs args
                results.Push(if eq closure' closure && eq args' args then e else CpsAppJsClosure(closure', args', cont))
            | CpsAppInternalClosure(closure, args, cont) ->
                let closure', args' = sv closure, svs args
                results.Push(if eq closure' closure && eq args' args then e else CpsAppInternalClosure(closure', args', cont))
            | CpsAppCont(cont, args) ->
                let args' = svs args
                results.Push(if eq args' args then e else CpsAppCont(cont, args'))
            | CpsThrow(tag, payload) ->
                let payload' = svs payload
                results.Push(if eq payload' payload then e else CpsThrow(tag, payload'))
            | CpsTransfer(siteId, liveArgs) ->
                let liveArgs' = svs liveArgs
                results.Push(if eq liveArgs' liveArgs then e else CpsTransfer(siteId, liveArgs'))
            | CpsHalt value ->
                let value' = sv value
                results.Push(if eq value' value then e else CpsHalt value')

    // Rebuild a frame from its children's results (results.[first..], in field order).
    let build (e: CpsExpr) (subst: Map<Ident, CpsValue>) first =
        let inline sv value = substituteValue subst value
        let inline svs values = substituteValues subst values
        let inline child i = results.[first + i]
        let inline one same body (rebuild: CpsExpr -> CpsExpr) =
            let b = child 0
            if same && eq b body then e else rebuild b
        let result =
            match e with
            | CpsLetVal(v, CpsConst _, _) when not substitutionOnly && not (demand.Contains v) ->
                letsRemoved <- letsRemoved + 1L
                child 0
            | CpsLetPrim(v, prim, _, _) when purePrimDce && purePrimitiveCanDrop prim && not (demand.Contains v) ->
                primsRemoved <- primsRemoved + 1L
                child 0
            | CpsLetMakeClosure(v, _, _, _) when not substitutionOnly && purePrimDce && not (demand.Contains v) ->
                primsRemoved <- primsRemoved + 1L
                child 0
            | CpsLetFuncAddr(v, _, _) when not substitutionOnly && purePrimDce && not (demand.Contains v) ->
                primsRemoved <- primsRemoved + 1L
                child 0
            | CpsLetVal(v, value, body) ->
                let value' = sv value
                one (eq value' value) body (fun b -> CpsLetVal(v, value', b))
            | CpsLetPrim(v, prim, args, body) ->
                let args' = svs args
                one (eq args' args) body (fun b -> CpsLetPrim(v, prim, args', b))
            | CpsLetLoad(v, width, kind, ptr, body) ->
                let ptr' = sv ptr
                one (eq ptr' ptr) body (fun b -> CpsLetLoad(v, width, kind, ptr', b))
            | CpsStore(width, ptr, value, body) ->
                let ptr', value' = sv ptr, sv value
                one (eq ptr' ptr && eq value' value) body (fun b -> CpsStore(width, ptr', value', b))
            | CpsLetAllocBox(v, initial, body) ->
                let initial' = sv initial
                one (eq initial' initial) body (fun b -> CpsLetAllocBox(v, initial', b))
            | CpsLetLoadBox(v, box, body) ->
                let box' = sv box
                one (eq box' box) body (fun b -> CpsLetLoadBox(v, box', b))
            | CpsStoreBox(box, value, body) ->
                let box', value' = sv box, sv value
                one (eq box' box && eq value' value) body (fun b -> CpsStoreBox(box', value', b))
            | CpsLetMakeClosure(v, funcName, captures, body) ->
                let captures' = svs captures
                one (eq captures' captures) body (fun b -> CpsLetMakeClosure(v, funcName, captures', b))
            | CpsLetEnvGet(v, slot, body) ->
                one true body (fun b -> CpsLetEnvGet(v, slot, b))
            | CpsLetJsPropGet(v, obj, prop, body) ->
                let obj' = sv obj
                one (eq obj' obj) body (fun b -> CpsLetJsPropGet(v, obj', prop, b))
            | CpsJsPropSet(obj, prop, value, body) ->
                let obj', value' = sv obj, sv value
                one (eq obj' obj && eq value' value) body (fun b -> CpsJsPropSet(obj', prop, value', b))
            | CpsLetJsPropGetDyn(v, obj, key, body) ->
                let obj', key' = sv obj, sv key
                one (eq obj' obj && eq key' key) body (fun b -> CpsLetJsPropGetDyn(v, obj', key', b))
            | CpsJsPropSetDyn(obj, key, value, body) ->
                let obj', key', value' = sv obj, sv key, sv value
                one (eq obj' obj && eq key' key && eq value' value) body (fun b -> CpsJsPropSetDyn(obj', key', value', b))
            | CpsLetJsNewArray(v, elems, body) ->
                let elems' = svs elems
                one (eq elems' elems) body (fun b -> CpsLetJsNewArray(v, elems', b))
            | CpsLetFuncAddr(v, funcName, body) ->
                one true body (fun b -> CpsLetFuncAddr(v, funcName, b))
            | CpsLetICGet(v, obj, propHash, icDataAddr, body) ->
                let obj' = sv obj
                one (eq obj' obj) body (fun b -> CpsLetICGet(v, obj', propHash, icDataAddr, b))
            | CpsPushCatch(handler, body) ->
                one true body (fun b -> CpsPushCatch(handler, b))
            | CpsPopCatch body ->
                one true body CpsPopCatch
            | CpsGuard(cond, siteId, liveArgs, body) ->
                let cond' = sv cond
                let liveArgs' = svs liveArgs
                one (eq cond' cond && eq liveArgs' liveArgs) body (fun b -> CpsGuard(cond', siteId, liveArgs', b))
            | CpsLetCont(name, pars, kind, contBody, body) ->
                let c, b = child 0, child 1
                if eq c contBody && eq b body then e else CpsLetCont(name, pars, kind, c, b)
            | CpsIfTaggedBool(cond, thn, els) ->
                let cond' = sv cond
                let t, f = child 0, child 1
                if eq cond' cond && eq t thn && eq f els then e else CpsIfTaggedBool(cond', t, f)
            | CpsIfRawBool(cond, thn, els) ->
                let cond' = sv cond
                let t, f = child 0, child 1
                if eq cond' cond && eq t thn && eq f els then e else CpsIfRawBool(cond', t, f)
            | CpsTry(body, catches, catchAll) ->
                let body' = child 0
                let mutable same = eq body' body
                let catches' =
                    catches |> List.mapi (fun i (tag, pars, h) ->
                        let h' = child (1 + i)
                        if not (eq h' h) then same <- false
                        tag, pars, h')
                let catchAll' =
                    match catchAll with
                    | Some c ->
                        let c' = child (1 + catches.Length)
                        if not (eq c' c) then same <- false
                        Some c'
                    | None -> None
                if same then e else CpsTry(body', catches', catchAll')
            | CpsLetRec(funs, body) ->
                let mutable same = true
                let funs' =
                    funs |> List.mapi (fun i (f: CpsFunDef) ->
                        let b = child i
                        if not (eq b f.Body) then same <- false
                        { f with Body = b })
                let body' = child funs.Length
                if same && eq body' body then e else CpsLetRec(funs', body')
            | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _ | CpsAppJsFunIndirect _
            | CpsAppJsClosure _ | CpsAppInternalClosure _ | CpsAppCont _ | CpsThrow _ | CpsTransfer _ | CpsHalt _ ->
                invalidOp "CPS rewrite: a leaf has no frame"
        if not (eq result (child 0)) then recordUses result
        results.Truncate first
        results.Push result

    work.Push(struct (body, initialSubst, -1))
    while work.Count <> 0 do
        let struct (e, subst, first) = work.Pop()
        if first < 0 then
            let n = results.Count
            step e subst
            if results.Count > n then recordUses results.[n]
        else build e subst first
    let result = results.[0]
    ExprStack.Return results
    Pooled<_>.Return work
    struct (result, letsRemoved, primsRemoved, branchesFolded)

let private substituteExpr subst expr =
    if Map.isEmpty subst then expr
    else
        let struct (result, _, _, _) = rewriteValues false false true subst expr
        result

let private cleanupExprs profile foldBranches purePrimDce (program: CpsProgram) =
    let candidate = function
        | CpsLetVal(v, value, _) -> not (valueUses v value)
        | CpsLetPrim(_, prim, _, _) -> purePrimDce && purePrimitiveCanDrop prim
        | CpsLetMakeClosure _ | CpsLetFuncAddr _ -> purePrimDce
        | CpsIfTaggedBool(CpsConst n, _, _) -> foldBranches && (tryTaggedBoolLiteral n).IsSome
        | CpsIfRawBool(CpsConst n, _, _) -> foldBranches && (tryRawBoolLiteral n).IsSome
        | _ -> false
    let mutable lets, prims, branches = 0L, 0L, 0L
    let mutable candidateVisits = 0L
    let rewrite body =
        let found =
            if not profile then existsNode candidate body
            else existsNode (fun node ->
                candidateVisits <- candidateVisits + 1L
                candidate node) body
        if not found then body
        else
            let struct (result, l, p, b) = rewriteValues purePrimDce foldBranches false Map.empty body
            lets <- lets + l
            prims <- prims + p
            branches <- branches + b
            result
    let result = mapProgramBodies rewrite program
    result, lets, prims, branches, candidateVisits

let private inlineSingleUseContinuations factsFor maxInlineNodes (program: CpsProgram) =
    let facts = factsFor program
    // A fixed-point iteration often has no remaining single-use continuation;
    // avoid rebuilding its entire CPS tree when no definition can be inlined.
    let candidates = System.Collections.Generic.HashSet<Ident>()
    for KeyValue(name, def) in facts.Defs do
        if safeOneShotContinuation facts name def.Kind
           && directCallCount facts name = 1
           && withinNodeBudget maxInlineNodes def.Body
           && not (recExprUsesContOrValue name def.Body) then
            candidates.Add name |> ignore
    let mutable inlined = 0L
    let mutable substitutions = 0L
    let rewrite e =
        match e with
        | CpsLetCont(name, pars, _, contBody, body) when candidates.Contains name ->
            let replace args =
                tryBuildSubstitution pars args |> Option.map (fun subst -> substituteExpr subst contBody)
            let count, result = rewriteApps name 1 replace body
            if count = 0 then e
            else
                inlined <- inlined + 1L
                substitutions <- substitutions + int64 pars.Length
                result
        | _ -> e
    let result =
        if candidates.Count = 0 then program else mapProgramBodies (rewriteTree descendAll rewrite >> fst) program
    result, inlined, substitutions

let private continuationBodyCanDuplicate expr =
    not (existsNode (function
        | CpsIfTaggedBool _ | CpsIfRawBool _ | CpsAppFun _ | CpsAppFunIndirect _
        | CpsAppJsFun _ | CpsAppJsFunIndirect _ | CpsAppJsClosure _ | CpsAppInternalClosure _
        | CpsAppCont _ | CpsThrow _ | CpsTransfer _ | CpsHalt _ -> false
        | _ -> true) expr)

let private inlineSmallMultiUseContinuations factsFor maxInlineNodes maxTotalNodes maxUses (program: CpsProgram) =
    let facts = factsFor program
    // Multi-use inlining is rare in generated code. Check definitions before
    // traversing and rebuilding every node, then reuse the eligibility result.
    let candidates = System.Collections.Generic.HashSet<Ident>()
    for KeyValue(name, def) in facts.Defs do
        let calls = directCallCount facts name
        if safeOneShotContinuation facts name def.Kind
           && calls > 1 && calls <= maxUses
           && withinNodeBudget (min maxInlineNodes (maxTotalNodes / int64 calls)) def.Body
           && continuationBodyCanDuplicate def.Body
           && not (recExprUsesContOrValue name def.Body) then
            candidates.Add name |> ignore
    let mutable inlined = 0L
    let mutable substitutions = 0L
    let rewrite e =
        match e with
        | CpsLetCont(name, pars, _, contBody, body) when candidates.Contains name ->
            let calls = directCallCount facts name
            let replace args =
                tryBuildSubstitution pars args |> Option.map (fun subst -> substituteExpr subst contBody)
            let count, result = rewriteApps name System.Int32.MaxValue replace body
            if count = calls then
                inlined <- inlined + 1L
                substitutions <- substitutions + int64 count * int64 pars.Length
                result
            else e
        | _ -> e
    let result =
        if candidates.Count = 0 then program else mapProgramBodies (rewriteTree descendAll rewrite >> fst) program
    result, inlined, substitutions

// ============================================================================
// Wave 3: CPS IR Verifier + Kennedy-Style Functional CPS Passes
//   - CPS IR structural verifier (lexical cont/value scoping + arity)
//   - Alpha-renaming (stack-safe, Kind-preserving)
//   - Fluet-Weeks Contification (CpsProgram.Functions + CpsLetRec -> CpsLetCont)
//   - Non-recursive function beta-inlining in CPS
//   - Commuting conversions (pushing OneShot continuations into If branches)
//   - CPS constructor/projection/tag fusion
// ============================================================================

/// Verify CPS IR structural well-formedness on a single expression:
/// - Every CpsAppCont(k, args) refers to a CpsLetCont in lexical scope with exact arity.
/// - Every CpsPushCatch(h, _) refers to a CpsLetCont in lexical scope.
/// - When `checkValueScope` is true, every CpsVar x is bound in lexical scope (or in `initialValues`).
let verifyCpsExpr (checkValueScope: bool) (initialValues: Set<Ident>) (context: string) (expr: CpsExpr) : Result<unit, string list> =
    let errors = ResizeArray<string>()
    let addErr msg =
        if errors.Count < 32 then errors.Add(sprintf "%s: %s" context msg)
    // Pre-scan all CpsLetCont names in `expr` for CpsPushCatch forward handler references
    // (CpsEmit may emit CpsPushCatch before the handler CpsLetCont is lexically defined,
    // which LowerToLowIR.preRegisterHandlerConts resolves across the function body).
    let allContsInExpr = System.Collections.Generic.HashSet<Ident>()
    let scanConts = ExprStack.Rent()
    scanConts.Push expr
    while scanConts.Count > 0 do
        let n = scanConts.Pop()
        match n with
        | CpsLetCont(k, _, _, _, _) -> allContsInExpr.Add k |> ignore
        | _ -> ()
        pushChildren scanConts.Push n
    ExprStack.Return scanConts
    let work = System.Collections.Generic.Stack<struct (CpsExpr * Map<Ident, int> * Set<Ident>)>()
    let checkVal (vals: Set<Ident>) = function
        | CpsConst _ -> ()
        | CpsVar v ->
            if checkValueScope && not (Set.contains v vals) then
                addErr (sprintf "unbound value variable '%s'" (Ident.toLabel v))
    let checkVals vals vs = for v in vs do checkVal vals v
    let checkCont (conts: Map<Ident, int>) (k: Ident) (argCount: int) =
        match Map.tryFind k conts with
        | Some expected when expected <> argCount ->
            addErr (sprintf "continuation '%s' arity mismatch: got %d args, expected %d" (Ident.toLabel k) argCount expected)
        | None ->
            addErr (sprintf "unbound continuation '%s'" (Ident.toLabel k))
        | Some _ -> ()

    work.Push(struct (expr, Map.empty, initialValues))
    while work.Count > 0 do
        let struct (node, conts, vals) = work.Pop()
        let mutable cur = node
        let mutable curConts = conts
        let mutable curVals = vals
        let mutable looping = true
        while looping do
            match cur with
            | CpsLetVal(v, value, body) ->
                checkVal curVals value
                curVals <- Set.add v curVals
                cur <- body
            | CpsLetPrim(v, _, args, body) ->
                checkVals curVals args
                curVals <- Set.add v curVals
                cur <- body
            | CpsLetLoad(v, _, _, ptr, body) ->
                checkVal curVals ptr
                curVals <- Set.add v curVals
                cur <- body
            | CpsStore(_, ptr, value, body) ->
                checkVal curVals ptr
                checkVal curVals value
                cur <- body
            | CpsLetAllocBox(v, initial, body) ->
                checkVal curVals initial
                curVals <- Set.add v curVals
                cur <- body
            | CpsLetLoadBox(v, bx, body) ->
                checkVal curVals bx
                curVals <- Set.add v curVals
                cur <- body
            | CpsStoreBox(bx, value, body) ->
                checkVal curVals bx
                checkVal curVals value
                cur <- body
            | CpsLetMakeClosure(v, _, captures, body) ->
                checkVals curVals captures
                curVals <- Set.add v curVals
                cur <- body
            | CpsLetEnvGet(v, _, body) ->
                curVals <- Set.add v curVals
                cur <- body
            | CpsLetJsPropGet(v, obj, _, body) ->
                checkVal curVals obj
                curVals <- Set.add v curVals
                cur <- body
            | CpsJsPropSet(obj, _, value, body) ->
                checkVal curVals obj
                checkVal curVals value
                cur <- body
            | CpsLetJsPropGetDyn(v, obj, key, body) ->
                checkVal curVals obj
                checkVal curVals key
                curVals <- Set.add v curVals
                cur <- body
            | CpsJsPropSetDyn(obj, key, value, body) ->
                checkVal curVals obj
                checkVal curVals key
                checkVal curVals value
                cur <- body
            | CpsLetJsNewArray(v, elems, body) ->
                checkVals curVals elems
                curVals <- Set.add v curVals
                cur <- body
            | CpsLetFuncAddr(v, _, body) ->
                curVals <- Set.add v curVals
                cur <- body
            | CpsLetICGet(v, obj, _, _, body) ->
                checkVal curVals obj
                curVals <- Set.add v curVals
                cur <- body
            | CpsPushCatch(handler, body) ->
                if not (Map.containsKey handler curConts || allContsInExpr.Contains handler) then
                    addErr (sprintf "CpsPushCatch references unbound handler continuation '%s'" (Ident.toLabel handler))
                cur <- body
            | CpsPopCatch body ->
                cur <- body
            | CpsGuard(cond, _, liveArgs, body) ->
                checkVal curVals cond
                checkVals curVals liveArgs
                cur <- body
            | CpsTransfer(_, liveArgs) ->
                checkVals curVals liveArgs
                looping <- false
            | CpsLetCont(name, pars, _, contBody, body) ->
                let conts' = Map.add name pars.Length curConts
                let valsForCont = pars |> List.fold (fun s p -> Set.add p s) curVals
                work.Push(struct (body, conts', curVals))
                curConts <- conts'
                curVals <- valsForCont
                cur <- contBody
            | CpsAppCont(k, args) ->
                checkCont curConts k args.Length
                checkVals curVals args
                looping <- false
            | CpsIfTaggedBool(cond, thn, els)
            | CpsIfRawBool(cond, thn, els) ->
                checkVal curVals cond
                work.Push(struct (els, curConts, curVals))
                cur <- thn
            | CpsAppFun(_, args, k)
            | CpsAppJsFun(_, args, k) ->
                checkVals curVals args
                checkCont curConts k 1
                looping <- false
            | CpsAppFunIndirect(addr, args, k)
            | CpsAppJsFunIndirect(addr, args, k)
            | CpsAppJsClosure(addr, args, k)
            | CpsAppInternalClosure(addr, args, k) ->
                checkVal curVals addr
                checkVals curVals args
                checkCont curConts k 1
                looping <- false
            | CpsTry(body, catches, catchAll) ->
                catchAll |> Option.iter (fun h -> work.Push(struct (h, curConts, curVals)))
                for _, pars, h in List.rev catches do
                    let hVals = pars |> List.fold (fun s p -> Set.add p s) curVals
                    work.Push(struct (h, curConts, hVals))
                cur <- body
            | CpsThrow(_, payload) ->
                checkVals curVals payload
                looping <- false
            | CpsLetRec(funs, body) ->
                let valsWithFuns = funs |> List.fold (fun s f -> Set.add f.Name s) curVals
                work.Push(struct (body, curConts, valsWithFuns))
                for f in List.rev funs do
                    let fVals = f.Params |> List.fold (fun s p -> Set.add p s) valsWithFuns
                    work.Push(struct (f.Body, Map.empty, fVals))
                looping <- false
            | CpsHalt v ->
                checkVal curVals v
                looping <- false
    if errors.Count = 0 then Ok () else Error (List.ofSeq errors)

/// Verify CPS IR well-formedness across an entire CpsProgram.
let verifyCpsProgram (checkValueScope: bool) (program: CpsProgram) : Result<unit, string list> =
    let errors = ResizeArray<string>()
    let funNames = program.Functions |> List.map _.Name |> Set.ofList
    for f in program.Functions do
        let initVals = f.Params |> List.fold (fun s p -> Set.add p s) funNames
        match verifyCpsExpr checkValueScope initVals (Ident.toLabel f.Name) f.Body with
        | Ok () -> ()
        | Error errs -> for e in errs do errors.Add e
    match verifyCpsExpr checkValueScope funNames "<main>" program.Main with
    | Ok () -> ()
    | Error errs -> for e in errs do errors.Add e
    if errors.Count = 0 then Ok () else Error (List.ofSeq errors)

let mutable private alphaRenameCounter = 0

let private freshIdentLike (old: Ident) (tag: string) : Ident =
    let n = System.Threading.Interlocked.Increment(&alphaRenameCounter)
    Ident.renamed old (sprintf "%s_%s_%d" (Ident.name old) tag n) Ident.Gen

/// Stack-safe alpha-renaming of all locally bound value and continuation names inside `expr`.
/// Preserves free variables, external function references, and every binder's `Ident.kind`.
let private alphaRenameExpr (initialValMap: Map<Ident, Ident>) (initialContMap: Map<Ident, Ident>) (tag: string) (expr: CpsExpr) : CpsExpr =
    let work = Pooled<struct (CpsExpr * Map<Ident, Ident> * Map<Ident, Ident> * int)>.Rent()
    let results = ExprStack.Rent()
    let rVal (vm: Map<Ident, Ident>) (v: CpsValue) =
        match v with
        | CpsConst _ -> v
        | CpsVar id ->
            match Map.tryFind id vm with
            | Some id' -> CpsVar id'
            | None -> v
    let rVals vm vs = vs |> List.map (rVal vm)
    let rCont (cm: Map<Ident, Ident>) (k: Ident) =
        match Map.tryFind k cm with
        | Some k' -> k'
        | None -> k
    let bindOne (vm: Map<Ident, Ident>) (id: Ident) =
        let id' = freshIdentLike id tag
        id', Map.add id id' vm
    let bindMany (vm: Map<Ident, Ident>) (ids: Ident list) =
        let mutable cur = vm
        let out = ResizeArray<Ident>(ids.Length)
        for id in ids do
            let id' = freshIdentLike id tag
            cur <- Map.add id id' cur
            out.Add id'
        List.ofSeq out, cur

    // Store renamed head nodes so rebuild only plugs in renamed children.
    let heads = ExprStack.Rent()
    work.Push(struct (expr, initialValMap, initialContMap, -1))
    while work.Count <> 0 do
        let struct (node, vm, cm, first) = work.Pop()
        if first < 0 then
            let f0 = results.Count
            let inline pushSingle (head: CpsExpr) (child: CpsExpr) vm' cm' =
                heads.Push head
                work.Push(struct (head, vm, cm, f0))
                work.Push(struct (child, vm', cm', -1))
            match node with
            | CpsLetVal(v, value, body) ->
                let v', vm' = bindOne vm v
                pushSingle (CpsLetVal(v', rVal vm value, body)) body vm' cm
            | CpsLetPrim(v, prim, args, body) ->
                let v', vm' = bindOne vm v
                pushSingle (CpsLetPrim(v', prim, rVals vm args, body)) body vm' cm
            | CpsLetLoad(v, w, lk, ptr, body) ->
                let v', vm' = bindOne vm v
                pushSingle (CpsLetLoad(v', w, lk, rVal vm ptr, body)) body vm' cm
            | CpsStore(w, ptr, value, body) ->
                pushSingle (CpsStore(w, rVal vm ptr, rVal vm value, body)) body vm cm
            | CpsLetAllocBox(v, initial, body) ->
                let v', vm' = bindOne vm v
                pushSingle (CpsLetAllocBox(v', rVal vm initial, body)) body vm' cm
            | CpsLetLoadBox(v, bx, body) ->
                let v', vm' = bindOne vm v
                pushSingle (CpsLetLoadBox(v', rVal vm bx, body)) body vm' cm
            | CpsStoreBox(bx, value, body) ->
                pushSingle (CpsStoreBox(rVal vm bx, rVal vm value, body)) body vm cm
            | CpsLetMakeClosure(v, fn, caps, body) ->
                let v', vm' = bindOne vm v
                pushSingle (CpsLetMakeClosure(v', fn, rVals vm caps, body)) body vm' cm
            | CpsLetEnvGet(v, slot, body) ->
                let v', vm' = bindOne vm v
                pushSingle (CpsLetEnvGet(v', slot, body)) body vm' cm
            | CpsLetJsPropGet(v, obj, prop, body) ->
                let v', vm' = bindOne vm v
                pushSingle (CpsLetJsPropGet(v', rVal vm obj, prop, body)) body vm' cm
            | CpsJsPropSet(obj, prop, value, body) ->
                pushSingle (CpsJsPropSet(rVal vm obj, prop, rVal vm value, body)) body vm cm
            | CpsLetJsPropGetDyn(v, obj, key, body) ->
                let v', vm' = bindOne vm v
                pushSingle (CpsLetJsPropGetDyn(v', rVal vm obj, rVal vm key, body)) body vm' cm
            | CpsJsPropSetDyn(obj, key, value, body) ->
                pushSingle (CpsJsPropSetDyn(rVal vm obj, rVal vm key, rVal vm value, body)) body vm cm
            | CpsLetJsNewArray(v, elems, body) ->
                let v', vm' = bindOne vm v
                pushSingle (CpsLetJsNewArray(v', rVals vm elems, body)) body vm' cm
            | CpsLetFuncAddr(v, fn, body) ->
                let v', vm' = bindOne vm v
                pushSingle (CpsLetFuncAddr(v', fn, body)) body vm' cm
            | CpsLetICGet(v, obj, h, ic, body) ->
                let v', vm' = bindOne vm v
                pushSingle (CpsLetICGet(v', rVal vm obj, h, ic, body)) body vm' cm
            | CpsPushCatch(h, body) ->
                pushSingle (CpsPushCatch(rCont cm h, body)) body vm cm
            | CpsPopCatch body ->
                pushSingle (CpsPopCatch body) body vm cm
            | CpsGuard(cond, siteId, liveArgs, body) ->
                pushSingle (CpsGuard(rVal vm cond, siteId, rVals vm liveArgs, body)) body vm cm
            | CpsLetCont(k, pars, kind, contBody, body) ->
                let k' = freshIdentLike k tag
                let cm' = Map.add k k' cm
                let pars', vmCont = bindMany vm pars
                let head = CpsLetCont(k', pars', kind, contBody, body)
                heads.Push head
                work.Push(struct (head, vm, cm, f0))
                work.Push(struct (body, vm, cm', -1))
                work.Push(struct (contBody, vmCont, cm', -1))
            | CpsIfTaggedBool(cond, thn, els) ->
                let head = CpsIfTaggedBool(rVal vm cond, thn, els)
                heads.Push head
                work.Push(struct (head, vm, cm, f0))
                work.Push(struct (els, vm, cm, -1))
                work.Push(struct (thn, vm, cm, -1))
            | CpsIfRawBool(cond, thn, els) ->
                let head = CpsIfRawBool(rVal vm cond, thn, els)
                heads.Push head
                work.Push(struct (head, vm, cm, f0))
                work.Push(struct (els, vm, cm, -1))
                work.Push(struct (thn, vm, cm, -1))
            | CpsTry(body, catches, catchAll) ->
                let catchesWithRenamed =
                    catches |> List.map (fun (t, ps, h) ->
                        let ps', vmH = bindMany vm ps
                        t, ps', h, vmH)
                let head = CpsTry(body, catchesWithRenamed |> List.map (fun (t, ps', h, _) -> t, ps', h), catchAll)
                heads.Push head
                work.Push(struct (head, vm, cm, f0))
                catchAll |> Option.iter (fun h -> work.Push(struct (h, vm, cm, -1)))
                for (_, _, h, vmH) in List.rev catchesWithRenamed do
                    work.Push(struct (h, vmH, cm, -1))
                work.Push(struct (body, vm, cm, -1))
            | CpsLetRec(funs, body) ->
                let funPairs =
                    funs |> List.map (fun f ->
                        let ps', vmF = bindMany vm f.Params
                        { f with Params = ps' }, vmF)
                let head = CpsLetRec(funPairs |> List.map fst, body)
                heads.Push head
                work.Push(struct (head, vm, cm, f0))
                work.Push(struct (body, vm, cm, -1))
                for (f', vmF) in List.rev funPairs do
                    work.Push(struct (f'.Body, vmF, cm, -1))
            | CpsAppCont(k, args) ->
                results.Push(CpsAppCont(rCont cm k, rVals vm args))
            | CpsAppFun(fn, args, k) ->
                results.Push(CpsAppFun(fn, rVals vm args, rCont cm k))
            | CpsAppFunIndirect(addr, args, k) ->
                results.Push(CpsAppFunIndirect(rVal vm addr, rVals vm args, rCont cm k))
            | CpsAppJsFun(fn, args, k) ->
                results.Push(CpsAppJsFun(fn, rVals vm args, rCont cm k))
            | CpsAppJsFunIndirect(addr, args, k) ->
                results.Push(CpsAppJsFunIndirect(rVal vm addr, rVals vm args, rCont cm k))
            | CpsAppJsClosure(clo, args, k) ->
                results.Push(CpsAppJsClosure(rVal vm clo, rVals vm args, rCont cm k))
            | CpsAppInternalClosure(clo, args, k) ->
                results.Push(CpsAppInternalClosure(rVal vm clo, rVals vm args, rCont cm k))
            | CpsThrow(t, payload) ->
                results.Push(CpsThrow(t, rVals vm payload))
            | CpsTransfer(siteId, liveArgs) ->
                results.Push(CpsTransfer(siteId, rVals vm liveArgs))
            | CpsHalt v ->
                results.Push(CpsHalt(rVal vm v))
        else
            let head = heads.Pop()
            let mutable cursor = first
            let next () =
                let c = results.[cursor]
                cursor <- cursor + 1
                c
            let rebuilt = rebuildChildren next head
            results.Truncate first
            results.Push rebuilt

    let out = results.[0]
    ExprStack.Return heads
    ExprStack.Return results
    Pooled<_>.Return work
    out

/// Check whether `expr` contains any exception handling, env-get, or nested LetRec.
let private hasContifyBlockingForm (expr: CpsExpr) : bool =
    existsNode (function
        | CpsTry _ | CpsPushCatch _ | CpsPopCatch _ | CpsLetEnvGet _ | CpsLetRec _ | CpsGuard _ | CpsTransfer _ -> true
        | _ -> false) expr

/// Find all OneShot continuations in `expr` whose body is trivially `CpsHalt(CpsVar p)` for its sole parameter `p`.
let private collectHaltConts (expr: CpsExpr) : System.Collections.Generic.HashSet<Ident> =
    let haltConts = System.Collections.Generic.HashSet<Ident>()
    let work = ExprStack.Rent()
    work.Push expr
    while work.Count > 0 do
        let node = work.Pop()
        match node with
        | CpsLetCont(k, [p], OneShot, CpsHalt(CpsVar r), _) when p = r ->
            haltConts.Add k |> ignore
        | _ -> ()
        pushChildren work.Push node
    ExprStack.Return work
    haltConts

/// Rewrite all `CpsHalt v` inside `expr` to `CpsAppCont(targetCont, [v])` (and optionally
/// rewrite self tail-calls `CpsAppFun(selfName, args, k)` where `k` is in `selfHaltConts`
/// to `CpsAppCont(selfContName, args)`).
let private rewriteHaltAndSelfCalls
    (targetContOpt: Ident option)
    (selfTargetOpt: (Ident * Ident * System.Collections.Generic.HashSet<Ident>) option)
    (expr: CpsExpr) : CpsExpr =
    let rewrite node =
        match node with
        | CpsHalt v ->
            match targetContOpt with
            | Some k -> CpsAppCont(k, [v])
            | None -> node
        | CpsAppFun(fn, args, k) ->
            match selfTargetOpt with
            | Some(selfName, selfCont, selfHaltConts) when fn = selfName && selfHaltConts.Contains k ->
                CpsAppCont(selfCont, args)
            | _ -> node
        | _ -> node
    fst (rewriteTree descendAll rewrite expr)

/// Detect whether `program` is a runtime/library batch where Main is a trivial constant halt
/// and all functions in `program.Functions` are external entry points.
let private isLibraryBatchProgram (program: CpsProgram) : bool =
    program.Functions.Length > 1
    && match program.Main with
       | CpsHalt(CpsConst _) -> true
       | CpsLetVal(v, CpsConst _, CpsHalt(CpsVar v')) when v = v' -> true
       | _ -> false

type private ContifyTarget =
    | ContifyToTailReturn of callerIdx: int   // -1 = Main, >= 0 = program.Functions.[callerIdx]
    | ContifyToSingleCont of callerIdx: int * targetCont: Ident

/// Compute the set of function indices reachable from `Main` (and `keepLive` roots, or all
/// functions in a library batch) so dead uncalled functions left in open-world `prog.Functions`
/// do not block further contification/inlining iterations.
let private computeReachableFunctionIndices
    (isBatch: bool)
    (funsArr: CpsFunDef[])
    (funIndex: System.Collections.Generic.Dictionary<Ident, int>)
    (mainExpr: CpsExpr) : bool[] =
    let reachable = Array.create funsArr.Length isBatch
    if isBatch then reachable
    else
        let q = System.Collections.Generic.Queue<int>()
        let enqueueFun (fn: Ident) =
            match funIndex.TryGetValue fn with
            | true, fi when not reachable.[fi] ->
                reachable.[fi] <- true
                q.Enqueue fi
            | _ -> ()
        let scanExpr (expr: CpsExpr) =
            let w = ExprStack.Rent()
            w.Push expr
            while w.Count > 0 do
                let node = w.Pop()
                match node with
                | CpsAppFun(fn, _, _) | CpsAppJsFun(fn, _, _)
                | CpsLetFuncAddr(_, fn, _) | CpsLetMakeClosure(_, fn, _, _) ->
                    enqueueFun fn
                | _ -> ()
                visitOperands (function CpsVar v -> enqueueFun v | _ -> ()) ignore node
                pushChildren w.Push node
            ExprStack.Return w
        scanExpr mainExpr
        for i = 0 to funsArr.Length - 1 do
            if keepLive funsArr.[i].Name && not reachable.[i] then
                reachable.[i] <- true
                q.Enqueue i
        while q.Count > 0 do
            let fi = q.Dequeue()
            scanExpr funsArr.[fi].Body
        reachable

/// Fluet-Weeks Contification on `CpsProgram.Functions` and `CpsLetRec`:
/// Converts non-escaping module-internal functions (including recursive loops!) whose
/// external calls all originate from a single caller and share a single return continuation
/// (either a shared OneShot `CpsLetCont` or the caller's tail-return) into local `CpsLetCont`s!
let private contifyFunctions (dropDeadFunctions: bool) (program: CpsProgram) : CpsProgram * int64 =
    let isBatch = isLibraryBatchProgram program
    let funsArr = List.toArray program.Functions
    let funIndex = System.Collections.Generic.Dictionary<Ident, int>(funsArr.Length)
    let dupFunNames = System.Collections.Generic.HashSet<Ident>()
    for i = 0 to funsArr.Length - 1 do
        let name = funsArr.[i].Name
        if not (funIndex.TryAdd(name, i)) then
            dupFunNames.Add name |> ignore

    let reachable = computeReachableFunctionIndices isBatch funsArr funIndex program.Main

    // Collect escaping function references, arity mismatches, and per-function call sites.
    let escaped = System.Collections.Generic.HashSet<Ident>()
    // External calls to funIdx: list of (callerIdx, contIdent, isTailCall)
    let externalCalls = Array.init funsArr.Length (fun _ -> ResizeArray<struct (int * Ident * bool)>())
    let selfNonTail = Array.create funsArr.Length false
    let haltContsByCaller = Array.init (funsArr.Length + 1) (fun i ->
        if i = 0 then collectHaltConts program.Main
        elif reachable.[i - 1] then collectHaltConts funsArr.[i - 1].Body
        else System.Collections.Generic.HashSet<Ident>())

    let scanBody (callerIdx: int) (expr: CpsExpr) =
        let callerHaltConts = haltContsByCaller.[callerIdx + 1]
        let work = ExprStack.Rent()
        work.Push expr
        while work.Count > 0 do
            let node = work.Pop()
            match node with
            | CpsLetFuncAddr(_, fn, _)
            | CpsLetMakeClosure(_, fn, _, _)
            | CpsAppJsFun(fn, _, _) ->
                if funIndex.ContainsKey fn then escaped.Add fn |> ignore
            | CpsAppFun(fn, args, k) ->
                match funIndex.TryGetValue fn with
                | true, fi ->
                    if args.Length <> funsArr.[fi].Params.Length then
                        escaped.Add fn |> ignore
                    else
                        let isTail = callerHaltConts.Contains k
                        if callerIdx = fi then
                            if not isTail then selfNonTail.[fi] <- true
                        else
                            externalCalls.[fi].Add(struct (callerIdx, k, isTail))
                | false, _ -> ()
            | _ -> ()
            visitOperands (function CpsVar v when funIndex.ContainsKey v -> escaped.Add v |> ignore | _ -> ()) ignore node
            pushChildren work.Push node
        ExprStack.Return work

    scanBody -1 program.Main
    for i = 0 to funsArr.Length - 1 do
        if reachable.[i] then scanBody i funsArr.[i].Body

    // Collect safe OneShot single-param continuation definitions per caller to validate Case B.
    let safeOneShotSingleParamConts (expr: CpsExpr) =
        let defs = System.Collections.Generic.Dictionary<Ident, int>()
        let bad = System.Collections.Generic.HashSet<Ident>()
        let work = ExprStack.Rent()
        work.Push expr
        while work.Count > 0 do
            let node = work.Pop()
            match node with
            | CpsLetCont(k, pars, kind, _, _) ->
                if defs.ContainsKey k || kind <> OneShot || pars.Length <> 1 then
                    bad.Add k |> ignore
                else
                    defs.[k] <- pars.Length
            | CpsPushCatch(h, _) ->
                bad.Add h |> ignore
            | _ -> ()
            pushChildren work.Push node
        ExprStack.Return work
        let ok = System.Collections.Generic.HashSet<Ident>()
        for kv in defs do
            if not (bad.Contains kv.Key) then ok.Add kv.Key |> ignore
        ok

    let callerSafeConts = System.Collections.Generic.Dictionary<int, System.Collections.Generic.HashSet<Ident>>()
    let getCallerSafeConts (callerIdx: int) =
        match callerSafeConts.TryGetValue callerIdx with
        | true, s -> s
        | false, _ ->
            let body = if callerIdx = -1 then program.Main else funsArr.[callerIdx].Body
            let s = safeOneShotSingleParamConts body
            callerSafeConts.[callerIdx] <- s
            s

    // Verify that every call `CpsAppFun(fn, _, targetK)` inside `callerBody` occurs strictly
    // inside the scope (`body` arm) of `CpsLetCont(targetK, ...)` with no intervening Try/PushCatch.
    let allCallsInsideContScope (fn: Ident) (targetK: Ident) (callerBody: CpsExpr) : bool =
        let mutable ok = true
        let mutable sawCall = false
        let work = System.Collections.Generic.Stack<struct (CpsExpr * bool * int)>()
        work.Push(struct (callerBody, false, 0))
        while ok && work.Count > 0 do
            let struct (node, inKScope, tryDepth) = work.Pop()
            match node with
            | CpsLetCont(k, _, OneShot, contBody, body) when k = targetK ->
                // targetK is only valid inside `body` (at tryDepth 0 relative to its definition)
                work.Push(struct (body, true, 0))
                work.Push(struct (contBody, false, tryDepth))
            | CpsLetCont(_, _, _, contBody, body) ->
                work.Push(struct (body, inKScope, tryDepth))
                work.Push(struct (contBody, inKScope, tryDepth))
            | CpsTry(b, catches, catchAll) ->
                Option.iter (fun h -> work.Push(struct (h, inKScope, tryDepth + 1))) catchAll
                for _, _, h in catches do work.Push(struct (h, inKScope, tryDepth + 1))
                work.Push(struct (b, inKScope, tryDepth + 1))
            | CpsPushCatch(_, b) ->
                work.Push(struct (b, inKScope, tryDepth + 1))
            | CpsPopCatch b ->
                work.Push(struct (b, inKScope, max 0 (tryDepth - 1)))
            | CpsAppFun(f, _, k) when f = fn ->
                sawCall <- true
                if not inKScope || k <> targetK || tryDepth <> 0 then ok <- false
            | _ ->
                pushChildren (fun c -> work.Push(struct (c, inKScope, tryDepth))) node
        ok && sawCall

    // Verify all tail calls to `fn` in `callerBody` occur at tryDepth 0 (not inside a Try/PushCatch).
    let allTailCallsCatchFree (fn: Ident) (callerBody: CpsExpr) : bool =
        let mutable ok = true
        let work = System.Collections.Generic.Stack<struct (CpsExpr * int)>()
        work.Push(struct (callerBody, 0))
        while ok && work.Count > 0 do
            let struct (node, tryDepth) = work.Pop()
            match node with
            | CpsTry(b, catches, catchAll) ->
                Option.iter (fun h -> work.Push(struct (h, tryDepth + 1))) catchAll
                for _, _, h in catches do work.Push(struct (h, tryDepth + 1))
                work.Push(struct (b, tryDepth + 1))
            | CpsPushCatch(_, b) ->
                work.Push(struct (b, tryDepth + 1))
            | CpsPopCatch b ->
                work.Push(struct (b, max 0 (tryDepth - 1)))
            | CpsAppFun(f, _, _) when f = fn ->
                if tryDepth <> 0 then ok <- false
            | _ ->
                pushChildren (fun c -> work.Push(struct (c, tryDepth))) node
        ok

    // Select eligible functions to contify (one wave per fixpoint iteration so caller bodies
    // don't race against being themselves contified in the same step).
    let chosenTargets = System.Collections.Generic.Dictionary<int, ContifyTarget>()
    let claimedCallers = System.Collections.Generic.HashSet<int>()
    for i = 0 to funsArr.Length - 1 do
        let f = funsArr.[i]
        let calls = externalCalls.[i]
        if calls.Count > 0
           && not (dupFunNames.Contains f.Name)
           && not (escaped.Contains f.Name)
           && not (keepOutOfLine f.Name)
           && not f.Conv.HasThis
           && not f.Conv.HasEnv
           && not selfNonTail.[i]
           && not (hasContifyBlockingForm f.Body) then
            let struct (firstCaller, firstCont, _) = calls.[0]
            let sameCaller =
                let mutable allSame = true
                for c = 1 to calls.Count - 1 do
                    let struct (ci, _, _) = calls.[c]
                    if ci <> firstCaller then allSame <- false
                allSame
            if sameCaller
               && not (chosenTargets.ContainsKey firstCaller)
               && (firstCaller = -1 || not (keepOutOfLine funsArr.[firstCaller].Name)) then
                let allTail =
                    let mutable ok = true
                    for c = 0 to calls.Count - 1 do
                        let struct (_, _, isTail) = calls.[c]
                        if not isTail then ok <- false
                    ok
                let allSameCont =
                    let mutable ok = true
                    for c = 1 to calls.Count - 1 do
                        let struct (_, k, _) = calls.[c]
                        if k <> firstCont then ok <- false
                    ok
                let callerBody = if firstCaller = -1 then program.Main else funsArr.[firstCaller].Body
                if allTail && allTailCallsCatchFree f.Name callerBody then
                    chosenTargets.[i] <- ContifyToTailReturn firstCaller
                    claimedCallers.Add firstCaller |> ignore
                elif allSameCont
                     && (getCallerSafeConts firstCaller).Contains firstCont
                     && allCallsInsideContScope f.Name firstCont callerBody then
                    chosenTargets.[i] <- ContifyToSingleCont(firstCaller, firstCont)
                    claimedCallers.Add firstCaller |> ignore

    // Do not contify a function that is ITSELF a caller receiving another contified function in the same wave.
    let toRemove = ResizeArray<int>()
    for kv in chosenTargets do
        if claimedCallers.Contains kv.Key then toRemove.Add kv.Key
    for k in toRemove do chosenTargets.Remove k |> ignore

    let mutable contifiedCount = 0L

    // Apply contifications into callers.
    let mutable mainExpr = program.Main
    let updatedFuns = Array.copy funsArr
    let dropFunc = Array.create funsArr.Length false

    let applyContifyInto (callerExpr: CpsExpr) (fi: int) (target: ContifyTarget) : CpsExpr =
        let f = funsArr.[fi]
        let k_f = freshIdentLike f.Name "contify"
        let selfHaltConts = haltContsByCaller.[fi + 1]
        // First rewrite self tail-calls and halts inside f.Body before alpha-renaming.
        let targetContOpt =
            match target with
            | ContifyToTailReturn _ -> None
            | ContifyToSingleCont(_, targetK) -> Some targetK
        let rawBody = rewriteHaltAndSelfCalls targetContOpt (Some(f.Name, k_f, selfHaltConts)) f.Body
        // Alpha-rename f's params and body so local binders/continuations cannot clash with caller's.
        let paramMap =
            f.Params
            |> List.map (fun p -> p, freshIdentLike p "cp")
            |> Map.ofList
        let fParams' = f.Params |> List.map (fun p -> Map.find p paramMap)
        let fBody' = alphaRenameExpr paramMap Map.empty "cf" rawBody
        match target with
        | ContifyToTailReturn _ ->
            let rewriteCall = function
                | CpsAppFun(fn, args, _) when fn = f.Name -> CpsAppCont(k_f, args)
                | node -> node
            let callerBody' = fst (rewriteTree descendAll rewriteCall callerExpr)
            CpsLetCont(k_f, fParams', OneShot, fBody', callerBody')
        | ContifyToSingleCont(_, targetK) ->
            let rewriteCall = function
                | CpsAppFun(fn, args, k) when fn = f.Name && k = targetK -> CpsAppCont(k_f, args)
                | node -> node
            let insertAtTargetK = function
                | CpsLetCont(k, pars, OneShot, kBody, scope) when k = targetK ->
                    let scope' = fst (rewriteTree descendAll rewriteCall scope)
                    CpsLetCont(k, pars, OneShot, kBody, CpsLetCont(k_f, fParams', OneShot, fBody', scope'))
                | node -> node
            fst (rewriteTree descendAll insertAtTargetK callerExpr)

    if chosenTargets.Count > 0 then
        for kv in chosenTargets do
            let fi = kv.Key
            let target = kv.Value
            let callerIdx =
                match target with
                | ContifyToTailReturn ci -> ci
                | ContifyToSingleCont(ci, _) -> ci
            if callerIdx = -1 then
                mainExpr <- applyContifyInto mainExpr fi target
            else
                updatedFuns.[callerIdx] <- { updatedFuns.[callerIdx] with Body = applyContifyInto updatedFuns.[callerIdx].Body fi target }
            contifiedCount <- contifiedCount + 1L
            if dropDeadFunctions && not isBatch && not (keepLive funsArr.[fi].Name) then
                dropFunc.[fi] <- true

    // Also contify single-function non-escaping local `CpsLetRec([f], body)` nodes!
    let contifyLetRecExpr (expr: CpsExpr) : CpsExpr =
        if not (existsNode (function CpsLetRec _ -> true | _ -> false) expr) then expr
        else
            let rewrite node =
                match node with
                | CpsLetRec([f], scope)
                    when not (keepOutOfLine f.Name)
                         && not f.Conv.HasThis && not f.Conv.HasEnv
                         && not (hasContifyBlockingForm f.Body) ->
                    let scopeHalts = collectHaltConts scope
                    let selfHalts = collectHaltConts f.Body
                    let mutable ok = true
                    let mutable escapedLocal = false
                    let mutable callCount = 0
                    let mutable allTail = true
                    let mutable sharedCont : Ident option = None
                    let mutable sameCont = true
                    // Check self-calls in f.Body
                    let wSelf = ExprStack.Rent()
                    wSelf.Push f.Body
                    while wSelf.Count > 0 do
                        let n = wSelf.Pop()
                        match n with
                        | CpsAppFun(fn, args, k) when fn = f.Name ->
                            if args.Length <> f.Params.Length || not (selfHalts.Contains k) then ok <- false
                        | CpsLetFuncAddr(_, fn, _) | CpsLetMakeClosure(_, fn, _, _) | CpsAppJsFun(fn, _, _) when fn = f.Name ->
                            escapedLocal <- true
                        | _ -> ()
                        visitOperands (function CpsVar v when v = f.Name -> escapedLocal <- true | _ -> ()) ignore n
                        pushChildren wSelf.Push n
                    ExprStack.Return wSelf
                    // Check calls in scope
                    let wScope = ExprStack.Rent()
                    wScope.Push scope
                    while wScope.Count > 0 do
                        let n = wScope.Pop()
                        match n with
                        | CpsAppFun(fn, args, k) when fn = f.Name ->
                            callCount <- callCount + 1
                            if args.Length <> f.Params.Length then ok <- false
                            if not (scopeHalts.Contains k) then allTail <- false
                            match sharedCont with
                            | None -> sharedCont <- Some k
                            | Some prev when prev <> k -> sameCont <- false
                            | _ -> ()
                        | CpsLetFuncAddr(_, fn, _) | CpsLetMakeClosure(_, fn, _, _) | CpsAppJsFun(fn, _, _) when fn = f.Name ->
                            escapedLocal <- true
                        | _ -> ()
                        visitOperands (function CpsVar v when v = f.Name -> escapedLocal <- true | _ -> ()) ignore n
                        pushChildren wScope.Push n
                    ExprStack.Return wScope
                    if ok && not escapedLocal && callCount > 0 then
                        if allTail && allTailCallsCatchFree f.Name scope then
                            let k_f = freshIdentLike f.Name "contify"
                            let rawBody = rewriteHaltAndSelfCalls None (Some(f.Name, k_f, selfHalts)) f.Body
                            let paramMap = f.Params |> List.map (fun p -> p, freshIdentLike p "cp") |> Map.ofList
                            let fParams' = f.Params |> List.map (fun p -> Map.find p paramMap)
                            let fBody' = alphaRenameExpr paramMap Map.empty "cf" rawBody
                            let scope' = fst (rewriteTree descendAll (function CpsAppFun(fn, args, _) when fn = f.Name -> CpsAppCont(k_f, args) | x -> x) scope)
                            contifiedCount <- contifiedCount + 1L
                            CpsLetCont(k_f, fParams', OneShot, fBody', scope')
                        elif sameCont && sharedCont.IsSome && (safeOneShotSingleParamConts scope).Contains sharedCont.Value && allCallsInsideContScope f.Name sharedCont.Value scope then
                            let targetK = sharedCont.Value
                            let k_f = freshIdentLike f.Name "contify"
                            let rawBody = rewriteHaltAndSelfCalls (Some targetK) (Some(f.Name, k_f, selfHalts)) f.Body
                            let paramMap = f.Params |> List.map (fun p -> p, freshIdentLike p "cp") |> Map.ofList
                            let fParams' = f.Params |> List.map (fun p -> Map.find p paramMap)
                            let fBody' = alphaRenameExpr paramMap Map.empty "cf" rawBody
                            let rewriteCall = function CpsAppFun(fn, args, k) when fn = f.Name && k = targetK -> CpsAppCont(k_f, args) | x -> x
                            let insertAtK = function
                                | CpsLetCont(k, pars, OneShot, kBody, kScope) when k = targetK ->
                                    CpsLetCont(k, pars, OneShot, kBody, CpsLetCont(k_f, fParams', OneShot, fBody', fst (rewriteTree descendAll rewriteCall kScope)))
                                | x -> x
                            contifiedCount <- contifiedCount + 1L
                            fst (rewriteTree descendAll insertAtK scope)
                        else node
                    else node
                | _ -> node
            fst (rewriteTree descendAll rewrite expr)

    let mutable anyLetRecChange = false
    for i = 0 to updatedFuns.Length - 1 do
        if not dropFunc.[i] then
            let b' = contifyLetRecExpr updatedFuns.[i].Body
            if not (obj.ReferenceEquals(b', updatedFuns.[i].Body)) then
                updatedFuns.[i] <- { updatedFuns.[i] with Body = b' }
                anyLetRecChange <- true
    let mainExpr' = contifyLetRecExpr mainExpr
    if not (obj.ReferenceEquals(mainExpr', mainExpr)) then
        mainExpr <- mainExpr'
        anyLetRecChange <- true

    if contifiedCount = 0L && not anyLetRecChange then
        program, 0L
    else
        let finalFuns =
            [ for i = 0 to updatedFuns.Length - 1 do
                if not dropFunc.[i] then yield updatedFuns.[i] ]
        { Functions = finalFuns; Main = mainExpr }, contifiedCount

/// Beta-inline small or single-use non-recursive module-internal functions in CPS.
/// Replaces `CpsAppFun(f, args, k)` with alpha-renamed `f.Body` where `CpsHalt v` -> `CpsAppCont(k, [v])`.
let private inlineCpsFunctions (dropDeadFunctions: bool) (program: CpsProgram) : CpsProgram * int64 =
    if program.Functions.IsEmpty then program, 0L
    else
    let isBatch = isLibraryBatchProgram program
    let funsArr = List.toArray program.Functions
    let funIndex = System.Collections.Generic.Dictionary<Ident, int>(funsArr.Length)
    let dupNames = System.Collections.Generic.HashSet<Ident>()
    for i = 0 to funsArr.Length - 1 do
        if not (funIndex.TryAdd(funsArr.[i].Name, i)) then
            dupNames.Add funsArr.[i].Name |> ignore

    let reachable = computeReachableFunctionIndices isBatch funsArr funIndex program.Main
    let callCounts = Array.zeroCreate<int> funsArr.Length
    let escaped = System.Collections.Generic.HashSet<Ident>()
    let adj = Array.init funsArr.Length (fun _ -> ResizeArray<int>())
    let scanCalls (callerIdx: int) (expr: CpsExpr) =
        let work = ExprStack.Rent()
        work.Push expr
        while work.Count > 0 do
            let node = work.Pop()
            match node with
            | CpsLetFuncAddr(_, fn, _) | CpsLetMakeClosure(_, fn, _, _) | CpsAppJsFun(fn, _, _) ->
                if funIndex.ContainsKey fn then escaped.Add fn |> ignore
            | CpsAppFun(fn, args, _) ->
                match funIndex.TryGetValue fn with
                | true, fi ->
                    if args.Length <> funsArr.[fi].Params.Length then
                        escaped.Add fn |> ignore
                    else
                        callCounts.[fi] <- callCounts.[fi] + 1
                        if callerIdx >= 0 then adj.[callerIdx].Add fi
                | false, _ -> ()
            | _ -> ()
            visitOperands (function CpsVar v when funIndex.ContainsKey v -> escaped.Add v |> ignore | _ -> ()) ignore node
            pushChildren work.Push node
        ExprStack.Return work

    scanCalls -1 program.Main
    for i = 0 to funsArr.Length - 1 do
        if reachable.[i] then scanCalls i funsArr.[i].Body

    // Detect whether each function belongs to a cycle in the call graph via iterative Tarjan SCC
    // (O(V+E), no recursion so large call graphs cannot stack-overflow).
    let inCycle =
        let n = funsArr.Length
        let index = Array.create n -1
        let lowlink = Array.zeroCreate<int> n
        let onStack = Array.zeroCreate<bool> n
        let sccStack = System.Collections.Generic.Stack<int>()
        let sccId = Array.create n -1
        let sccSizes = ResizeArray<int>()
        let mutable nextIndex = 0
        let callNode = System.Collections.Generic.Stack<int>()
        let callEdge = System.Collections.Generic.Stack<int>()
        for start = 0 to n - 1 do
            if index.[start] = -1 then
                index.[start] <- nextIndex
                lowlink.[start] <- nextIndex
                nextIndex <- nextIndex + 1
                sccStack.Push start
                onStack.[start] <- true
                callNode.Push start
                callEdge.Push 0
                while callNode.Count > 0 do
                    let u = callNode.Peek()
                    let ei = callEdge.Pop()
                    let edges = adj.[u]
                    if ei < edges.Count then
                        callEdge.Push(ei + 1)
                        let w = edges.[ei]
                        if index.[w] = -1 then
                            index.[w] <- nextIndex
                            lowlink.[w] <- nextIndex
                            nextIndex <- nextIndex + 1
                            sccStack.Push w
                            onStack.[w] <- true
                            callNode.Push w
                            callEdge.Push 0
                        elif onStack.[w] then
                            if index.[w] < lowlink.[u] then
                                lowlink.[u] <- index.[w]
                    else
                        callNode.Pop() |> ignore
                        if lowlink.[u] = index.[u] then
                            let id = sccSizes.Count
                            let mutable sz = 0
                            let mutable donePop = false
                            while not donePop do
                                let w = sccStack.Pop()
                                onStack.[w] <- false
                                sccId.[w] <- id
                                sz <- sz + 1
                                if w = u then donePop <- true
                            sccSizes.Add sz
                        if callNode.Count > 0 then
                            let parent = callNode.Peek()
                            if lowlink.[u] < lowlink.[parent] then
                                lowlink.[parent] <- lowlink.[u]
        Array.init n (fun i -> sccSizes.[sccId.[i]] > 1 || adj.[i].Contains i)

    let inlineable = System.Collections.Generic.Dictionary<Ident, int>()
    for i = 0 to funsArr.Length - 1 do
        let f = funsArr.[i]
        let cc = callCounts.[i]
        if cc > 0
           && not (dupNames.Contains f.Name)
           && not (keepOutOfLine f.Name)
           && not f.Conv.HasThis && not f.Conv.HasEnv
           && not (hasContifyBlockingForm f.Body)
           && not inCycle.[i] then
            let singleUse = cc = 1 && not (escaped.Contains f.Name)
            let budget = if singleUse then 96L elif cc <= 6 then 28L else 0L
            if budget > 0L && withinNodeBudget budget f.Body then
                inlineable.[f.Name] <- i

    if inlineable.Count = 0 then program, 0L
    else
        // To guarantee bounded growth per pass, avoid inlining a callee into a caller if the callee
        // itself calls another inlineable function in the same pass (subsequent iterations handle chains).
        let toSkip = ResizeArray<Ident>()
        for kv in inlineable do
            let fi = kv.Value
            let callsInlineable = adj.[fi] |> Seq.exists (fun dst -> inlineable.ContainsKey funsArr.[dst].Name)
            if callsInlineable then toSkip.Add kv.Key
        for k in toSkip do inlineable.Remove k |> ignore

        if inlineable.Count = 0 then program, 0L
        else
            let mutable inlinedCount = 0L
            let inlinedCallsByFun = Array.zeroCreate<int> funsArr.Length
            let rewriteCall = function
                | CpsAppFun(fn, args, k) as node ->
                    match inlineable.TryGetValue fn with
                    | true, fi ->
                        let f = funsArr.[fi]
                        if args.Length = f.Params.Length then
                            let paramMap = f.Params |> List.map (fun p -> p, freshIdentLike p "ip") |> Map.ofList
                            let fParams' = f.Params |> List.map (fun p -> Map.find p paramMap)
                            let bodyWithK = rewriteHaltAndSelfCalls (Some k) None f.Body
                            let body' = alphaRenameExpr paramMap Map.empty "in" bodyWithK
                            let bound = List.foldBack2 (fun p a acc -> CpsLetVal(p, a, acc)) fParams' args body'
                            inlinedCount <- inlinedCount + 1L
                            inlinedCallsByFun.[fi] <- inlinedCallsByFun.[fi] + 1
                            bound
                        else node
                    | false, _ -> node
                | node -> node

            let newMain = fst (rewriteTree descendAll rewriteCall program.Main)
            let newFuns =
                funsArr |> Array.mapi (fun i f ->
                    if not reachable.[i] || inlineable.ContainsKey f.Name then f
                    else { f with Body = fst (rewriteTree descendAll rewriteCall f.Body) })
            if inlinedCount = 0L then program, 0L
            else
                let keptFuns =
                    [ for i = 0 to newFuns.Length - 1 do
                        let f = newFuns.[i]
                        let drop =
                            dropDeadFunctions
                            && not isBatch
                            && not (keepLive f.Name)
                            && not (escaped.Contains f.Name)
                            && inlineable.ContainsKey f.Name
                            && inlinedCallsByFun.[i] = callCounts.[i]
                        if not drop then yield f ]
                { Functions = keptFuns; Main = newMain }, inlinedCount

/// Kennedy-style Commuting Conversions:
/// Pushes a small non-recursive OneShot continuation `k` into `If` branches when at least one
/// call site passes a constant literal or fresh aggregate constructor to `k`, enabling immediate
/// branch folding and constructor/destructor cancellation (e.g. `match (if c then Some x else None) ...`).
let private commuteContinuations factsFor (program: CpsProgram) : CpsProgram * int64 =
    let facts = factsFor program
    let maxCommuteNodes = 56L
    let maxCommuteUses = 4

    // Identify candidates: safe OneShot, 2..4 calls, non-recursive, within budget, and at least
    // one call site in its scope passes a constant or fresh aggregate ctor!
    let scopeHasCommuteTrigger (k: Ident) (scope: CpsExpr) : bool =
        let ctors = System.Collections.Generic.HashSet<Ident>()
        let mutable triggered = false
        let work = ExprStack.Rent()
        work.Push scope
        while not triggered && work.Count > 0 do
            let node = work.Pop()
            match node with
            | CpsLetPrim(v, CpsSemanticBuiltin sb, _, body) ->
                if isCpsAggregateCtorName sb.Name then ctors.Add v |> ignore
                work.Push body
            | CpsLetVal(v, CpsVar src, body) ->
                if ctors.Contains src then ctors.Add v |> ignore
                work.Push body
            | CpsLetVal(v, CpsConst _, body) ->
                ctors.Add v |> ignore
                work.Push body
            | CpsAppCont(cont, args) when cont = k ->
                let hasTriggerArg =
                    args |> List.exists (function
                        | CpsConst _ -> true
                        | CpsVar v -> ctors.Contains v)
                if hasTriggerArg then triggered <- true
            | _ -> pushChildren work.Push node
        ExprStack.Return work
        triggered

    let candidates = System.Collections.Generic.HashSet<Ident>()
    for KeyValue(name, def) in facts.Defs do
        let calls = directCallCount facts name
        if safeOneShotContinuation facts name def.Kind
           && calls >= 2 && calls <= maxCommuteUses
           && not def.Params.IsEmpty
           && withinNodeBudget maxCommuteNodes def.Body
           && not (recExprUsesContOrValue name def.Body)
           && not (hasContifyBlockingForm def.Body)
           && scopeHasCommuteTrigger name def.Entry then
            candidates.Add name |> ignore

    if candidates.Count = 0 then program, 0L
    else
        let mutable commuted = 0L
        let rewrite = function
            | CpsLetCont(name, pars, OneShot, contBody, scope) as node when candidates.Contains name ->
                let calls = directCallCount facts name
                let replace (args: CpsValue list) =
                    if args.Length <> pars.Length then None
                    else
                        let paramMap = pars |> List.map (fun p -> p, freshIdentLike p "cm") |> Map.ofList
                        let pars' = pars |> List.map (fun p -> Map.find p paramMap)
                        let body' = alphaRenameExpr paramMap Map.empty "cc" contBody
                        Some (List.foldBack2 (fun p a acc -> CpsLetVal(p, a, acc)) pars' args body')
                let count, result = rewriteApps name System.Int32.MaxValue replace scope
                if count = calls then
                    commuted <- commuted + 1L
                    result
                else node
            | node -> node
        let result = mapProgramBodies (rewriteTree descendAll rewrite >> fst) program
        result, commuted

let private tryCpsProjectionSlot (ctorName: string) (primName: string) (args: CpsValue list) : (Ident * int) option =
    match primName, args with
    | ("fsharp_union_tag" | "fsharp_private_union_tag"), [CpsVar agg]
        when ctorName.StartsWith("fsharp_union_new:", System.StringComparison.Ordinal) ->
        Some(agg, 0)
    | "fsharp_list_head", [CpsVar agg]
        when ctorName = "fsharp_list_cons" || ctorName.StartsWith("fsharp_list_cons:", System.StringComparison.Ordinal) ->
        Some(agg, 0)
    | "fsharp_list_tail", [CpsVar agg]
        when ctorName = "fsharp_list_cons" || ctorName.StartsWith("fsharp_list_cons:", System.StringComparison.Ordinal) ->
        Some(agg, 1)
    | ("fsharp_compact_field_get"
      | "fsharp_compact_field_get_smi"
      | "fsharp_private_field_get_smi"
      | "fsharp_private_field_get_smi_unchecked"
      | "fsharp_private_immutable_field_get"
      | "fsharp_private_immutable_field_get_unchecked"
      | "fsharp_private_immutable_field_get_raw"
      | "fsharp_private_immutable_field_get_smi"), [CpsVar agg; CpsConst slot]
        when slot >= 0L && slot <= 64L ->
        Some(agg, int slot)
    | _ -> None

let private isCpsImmutableCtorName (name: string) =
    name = "fsharp_tuple_new"
    || name.StartsWith("fsharp_tuple_new:", System.StringComparison.Ordinal)
    || name.StartsWith("fsharp_union_new:", System.StringComparison.Ordinal)
    || name = "fsharp_list_cons"
    || name.StartsWith("fsharp_list_cons:", System.StringComparison.Ordinal)

let private isCpsMutatingBuiltin (name: string) =
    name.Contains("_set", System.StringComparison.Ordinal)
    || name.Contains("_add_smi", System.StringComparison.Ordinal)
    || name = "fsharp_private_field_set_unchecked"

/// Constructor/projection/tag fusion directly in CPS:
/// Folds `Proj(i, Ctor(v0..vn)) -> vi` and `UnionTag(Union(tag, payload...)) -> tag`
/// for immutable, non-shadowed fresh aggregates. Combined with dead constructor DCE and
/// constant branch folding, this cancels intermediate Option/Result/tuple/record allocations!
let private foldCpsConstructors (program: CpsProgram) : CpsProgram * int64 =
    let mutable folded = 0L
    let foldBody (initialParams: Ident list) (expr: CpsExpr) : CpsExpr =
        let hasCtor =
            existsNode (function
                | CpsLetPrim(_, CpsSemanticBuiltin sb, _, _) -> isCpsAggregateCtorName sb.Name
                | _ -> false) expr
        if not hasCtor then expr
        else
            // Find any duplicate binders (shadowed variables) and any potentially-mutated
            // aggregate roots. Tuples/unions/list_cons are always immutable in F#; records
            // may contain `mutable` fields, so any record passed to a constructor, box,
            // array, load, mutating op, call, store, closure, or unknown builtin is
            // conservatively marked mutated, and mutation propagates across all aliases.
            let seenBinders = System.Collections.Generic.HashSet<Ident>()
            let dupBinders = System.Collections.Generic.HashSet<Ident>()
            let mutatedVars = System.Collections.Generic.HashSet<Ident>()
            let aliasAdj = System.Collections.Generic.Dictionary<Ident, ResizeArray<Ident>>()
            let addAliasEdge a b =
                if a <> b then
                    let link x y =
                        match aliasAdj.TryGetValue x with
                        | true, list -> list.Add y
                        | false, _ ->
                            let list = ResizeArray<Ident>(2)
                            list.Add y
                            aliasAdj.[x] <- list
                    link a b
                    link b a
            let markMutatedVal = function
                | CpsVar v -> mutatedVars.Add v |> ignore
                | CpsConst _ -> ()
            let noteBinder v =
                if not (seenBinders.Add v) then dupBinders.Add v |> ignore
            for p in initialParams do
                noteBinder p
            let wScan = ExprStack.Rent()
            wScan.Push expr
            while wScan.Count > 0 do
                let node = wScan.Pop()
                match node with
                | CpsLetVal(v, CpsVar src, _) ->
                    noteBinder v
                    addAliasEdge v src
                | CpsLetVal(v, _, _)
                | CpsLetEnvGet(v, _, _)
                | CpsLetFuncAddr(v, _, _) ->
                    noteBinder v
                | CpsLetLoad(v, _, _, ptr, _) ->
                    noteBinder v
                    markMutatedVal ptr
                | CpsLetAllocBox(v, initial, _) ->
                    noteBinder v
                    markMutatedVal initial
                | CpsLetLoadBox(v, _, _) ->
                    noteBinder v
                | CpsLetJsPropGet(v, obj, _, _) | CpsLetICGet(v, obj, _, _, _) ->
                    noteBinder v
                    markMutatedVal obj
                | CpsLetJsPropGetDyn(v, obj, key, _) ->
                    noteBinder v
                    markMutatedVal obj
                    markMutatedVal key
                | CpsLetJsNewArray(v, elems, _) ->
                    noteBinder v
                    for e in elems do markMutatedVal e
                | CpsLetMakeClosure(v, _, caps, _) ->
                    noteBinder v
                    for c in caps do markMutatedVal c
                | CpsLetPrim(v, prim, args, _) ->
                    noteBinder v
                    match prim with
                    | CpsSemanticBuiltin sb ->
                        let isPureProjection =
                            (tryCpsProjectionSlot "fsharp_record_new:" sb.Name args).IsSome
                            || sb.Name = "fsharp_union_tag"
                            || sb.Name = "fsharp_private_union_tag"
                            || sb.Name = "fsharp_list_head"
                            || sb.Name = "fsharp_list_tail"
                        if not isPureProjection then
                            for a in args do markMutatedVal a
                    | CpsOp _ -> ()
                    | _ ->
                        for a in args do markMutatedVal a
                | CpsStore(_, ptr, value, _) ->
                    markMutatedVal ptr; markMutatedVal value
                | CpsStoreBox(bx, value, _) ->
                    markMutatedVal bx; markMutatedVal value
                | CpsJsPropSet(obj, _, value, _) ->
                    markMutatedVal obj; markMutatedVal value
                | CpsJsPropSetDyn(obj, key, value, _) ->
                    markMutatedVal obj; markMutatedVal key; markMutatedVal value
                | CpsAppFun(_, args, _) | CpsAppJsFun(_, args, _) ->
                    for a in args do markMutatedVal a
                | CpsAppFunIndirect(addr, args, _) | CpsAppJsFunIndirect(addr, args, _)
                | CpsAppJsClosure(addr, args, _) | CpsAppInternalClosure(addr, args, _) ->
                    markMutatedVal addr
                    for a in args do markMutatedVal a
                | CpsAppCont(_, args) ->
                    for a in args do markMutatedVal a
                | CpsThrow(_, payload) ->
                    for a in payload do markMutatedVal a
                | CpsGuard(cond, _, liveArgs, _) ->
                    markMutatedVal cond
                    for a in liveArgs do markMutatedVal a
                | CpsTransfer(_, liveArgs) ->
                    for a in liveArgs do markMutatedVal a
                | CpsLetCont(_, pars, _, _, _) ->
                    for p in pars do noteBinder p
                | CpsTry(_, catches, _) ->
                    for _, pars, _ in catches do
                        for p in pars do noteBinder p
                | CpsLetRec(funs, _) ->
                    for f in funs do
                        noteBinder f.Name
                        for p in f.Params do noteBinder p
                | _ -> ()
                pushChildren wScan.Push node
            ExprStack.Return wScan

            // Propagate mutatedVars to a fixpoint across all undirected alias edges.
            if mutatedVars.Count > 0 && aliasAdj.Count > 0 then
                let mutStack = System.Collections.Generic.Stack<Ident>()
                for v in mutatedVars do mutStack.Push v
                while mutStack.Count > 0 do
                    let u = mutStack.Pop()
                    match aliasAdj.TryGetValue u with
                    | true, neighbors ->
                        for w in neighbors do
                            if mutatedVars.Add w then
                                mutStack.Push w
                    | false, _ -> ()

            // Scoped top-down rewrite with explicit stack.
            // Tracks both fresh aggregate constructors (`env`) and known constants (`constEnv`)
            // so folded tags immediately fold `ICmp` and `CpsIfRawBool`, unlocking dead-branch
            // and dead-constructor elimination in the same pass.
            let evalConst (cenv: Map<Ident, int64>) = function
                | CpsConst n -> Some n
                | CpsVar v -> Map.tryFind v cenv
            let tryFoldConstCmp (cenv: Map<Ident, int64>) (op: Op) (args: CpsValue list) : int64 option =
                match op, args with
                | ICmp(W64, cmp), [a; b] ->
                    match evalConst cenv a, evalConst cenv b with
                    | Some x, Some y ->
                        let ok =
                            match cmp with
                            | Eq -> x = y | Ne -> x <> y | Lt -> x < y
                            | Le -> x <= y | Gt -> x > y | Ge -> x >= y
                        Some (if ok then 1L else 0L)
                    | _ -> None
                | ICmpU(W64, cmp), [a; b] ->
                    match evalConst cenv a, evalConst cenv b with
                    | Some x, Some y ->
                        let ux, uy = uint64 x, uint64 y
                        let ok =
                            match cmp with
                            | Eq -> ux = uy | Ne -> ux <> uy | Lt -> ux < uy
                            | Le -> ux <= uy | Gt -> ux > uy | Ge -> ux >= uy
                        Some (if ok then 1L else 0L)
                    | _ -> None
                | _ -> None

            let work = Pooled<struct (CpsExpr * Map<Ident, string * CpsValue[]> * Map<Ident, int64> * int)>.Rent()
            let results = ExprStack.Rent()
            let heads = ExprStack.Rent()
            work.Push(struct (expr, Map.empty, Map.empty, -1))
            while work.Count > 0 do
                let struct (node, env, cenv, first) = work.Pop()
                if first < 0 then
                    let f0 = results.Count
                    match node with
                    | CpsLetPrim(v, CpsSemanticBuiltin sb, args, body) ->
                        let tryFolded =
                            match args with
                            | CpsVar agg :: _ ->
                                match Map.tryFind agg env with
                                | Some(ctorName, elems) ->
                                    match tryCpsProjectionSlot ctorName sb.Name args with
                                    | Some(_, slot) when slot >= 0 && slot < elems.Length ->
                                        let elemVal = elems.[slot]
                                        let safeElem =
                                            match elemVal with
                                            | CpsConst _ -> true
                                            | CpsVar ev -> not (dupBinders.Contains ev)
                                        if safeElem then Some elemVal else None
                                    | _ -> None
                                | None -> None
                            | _ -> None
                        match tryFolded with
                        | Some repl ->
                            folded <- folded + 1L
                            let env' =
                                match repl with
                                | CpsVar src when Map.containsKey src env -> Map.add v (Map.find src env) env
                                | _ -> Map.remove v env
                            let cenv' =
                                match evalConst cenv repl with
                                | Some n when not (dupBinders.Contains v) -> Map.add v n cenv
                                | _ -> Map.remove v cenv
                            let head = CpsLetVal(v, repl, body)
                            heads.Push head
                            work.Push(struct (head, env, cenv, f0))
                            work.Push(struct (body, env', cenv', -1))
                        | None ->
                            let canTrack =
                                isCpsAggregateCtorName sb.Name
                                && not (dupBinders.Contains v)
                                && (isCpsImmutableCtorName sb.Name || not (mutatedVars.Contains v))
                            let env' =
                                if canTrack then
                                    Map.add v (sb.Name, List.toArray args) env
                                else
                                    Map.remove v env
                            heads.Push node
                            work.Push(struct (node, env, cenv, f0))
                            work.Push(struct (body, env', Map.remove v cenv, -1))
                    | CpsLetPrim(v, CpsOp op, args, body) ->
                        match tryFoldConstCmp cenv op args with
                        | Some foldedVal ->
                            folded <- folded + 1L
                            let cenv' = if not (dupBinders.Contains v) then Map.add v foldedVal cenv else Map.remove v cenv
                            let head = CpsLetVal(v, CpsConst foldedVal, body)
                            heads.Push head
                            work.Push(struct (head, env, cenv, f0))
                            work.Push(struct (body, Map.remove v env, cenv', -1))
                        | None ->
                            heads.Push node
                            work.Push(struct (node, env, cenv, f0))
                            work.Push(struct (body, Map.remove v env, Map.remove v cenv, -1))
                    | CpsLetVal(v, CpsConst n, body) ->
                        let cenv' = if not (dupBinders.Contains v) then Map.add v n cenv else Map.remove v cenv
                        heads.Push node
                        work.Push(struct (node, env, cenv, f0))
                        work.Push(struct (body, Map.remove v env, cenv', -1))
                    | CpsLetVal(v, CpsVar src, body) ->
                        let env' =
                            match Map.tryFind src env with
                            | Some((ctorName, _) as entry) when not (dupBinders.Contains v) && (isCpsImmutableCtorName ctorName || not (mutatedVars.Contains v)) ->
                                Map.add v entry env
                            | _ -> Map.remove v env
                        let cenv' =
                            match Map.tryFind src cenv with
                            | Some n when not (dupBinders.Contains v) -> Map.add v n cenv
                            | _ -> Map.remove v cenv
                        heads.Push node
                        work.Push(struct (node, env, cenv, f0))
                        work.Push(struct (body, env', cenv', -1))
                    | CpsLetPrim(v, _, _, body) | CpsLetLoad(v, _, _, _, body)
                    | CpsLetAllocBox(v, _, body) | CpsLetLoadBox(v, _, body) | CpsLetMakeClosure(v, _, _, body)
                    | CpsLetEnvGet(v, _, body) | CpsLetJsPropGet(v, _, _, body) | CpsLetJsPropGetDyn(v, _, _, body)
                    | CpsLetJsNewArray(v, _, body) | CpsLetFuncAddr(v, _, body) | CpsLetICGet(v, _, _, _, body) ->
                        heads.Push node
                        work.Push(struct (node, env, cenv, f0))
                        work.Push(struct (body, Map.remove v env, Map.remove v cenv, -1))
                    | CpsStore(_, _, _, body) | CpsStoreBox(_, _, body) | CpsJsPropSet(_, _, _, body)
                    | CpsJsPropSetDyn(_, _, _, body) | CpsPushCatch(_, body) | CpsPopCatch body
                    | CpsGuard(_, _, _, body) ->
                        heads.Push node
                        work.Push(struct (node, env, cenv, f0))
                        work.Push(struct (body, env, cenv, -1))
                    | CpsLetCont(_, pars, kind, contBody, body) ->
                        let contEnv =
                            match kind with
                            | Escaping -> Map.empty
                            | OneShot -> pars |> List.fold (fun m p -> Map.remove p m) env
                        let contCenv =
                            match kind with
                            | Escaping -> Map.empty
                            | OneShot -> pars |> List.fold (fun m p -> Map.remove p m) cenv
                        heads.Push node
                        work.Push(struct (node, env, cenv, f0))
                        work.Push(struct (body, env, cenv, -1))
                        work.Push(struct (contBody, contEnv, contCenv, -1))
                    | CpsIfRawBool(cond, thn, els) ->
                        match evalConst cenv cond |> Option.bind tryRawBoolLiteral with
                        | Some taken ->
                            folded <- folded + 1L
                            work.Push(struct ((if taken then thn else els), env, cenv, -1))
                        | None ->
                            heads.Push node
                            work.Push(struct (node, env, cenv, f0))
                            work.Push(struct (els, env, cenv, -1))
                            work.Push(struct (thn, env, cenv, -1))
                    | CpsIfTaggedBool(cond, thn, els) ->
                        match evalConst cenv cond |> Option.bind tryTaggedBoolLiteral with
                        | Some taken ->
                            folded <- folded + 1L
                            work.Push(struct ((if taken then thn else els), env, cenv, -1))
                        | None ->
                            heads.Push node
                            work.Push(struct (node, env, cenv, f0))
                            work.Push(struct (els, env, cenv, -1))
                            work.Push(struct (thn, env, cenv, -1))
                    | CpsTry(body, catches, catchAll) ->
                        heads.Push node
                        work.Push(struct (node, env, cenv, f0))
                        catchAll |> Option.iter (fun h -> work.Push(struct (h, env, cenv, -1)))
                        for _, pars, h in List.rev catches do
                            let hEnv = pars |> List.fold (fun m p -> Map.remove p m) env
                            let hCenv = pars |> List.fold (fun m p -> Map.remove p m) cenv
                            work.Push(struct (h, hEnv, hCenv, -1))
                        work.Push(struct (body, env, cenv, -1))
                    | CpsLetRec(funs, body) ->
                        heads.Push node
                        work.Push(struct (node, env, cenv, f0))
                        work.Push(struct (body, env, cenv, -1))
                        for f in List.rev funs do
                            work.Push(struct (f.Body, Map.empty, Map.empty, -1))
                    | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _ | CpsAppJsFunIndirect _
                    | CpsAppJsClosure _ | CpsAppInternalClosure _ | CpsAppCont _ | CpsThrow _ | CpsTransfer _ | CpsHalt _ ->
                        results.Push node
                else
                    let head = heads.Pop()
                    let mutable cursor = first
                    let next () =
                        let c = results.[cursor]
                        cursor <- cursor + 1
                        c
                    let rebuilt = rebuildChildren next head
                    results.Truncate first
                    results.Push rebuilt
            let out = results.[0]
            ExprStack.Return heads
            ExprStack.Return results
            Pooled<_>.Return work
            out
    let newFuns =
        program.Functions
        |> List.map (fun f ->
            let b' = foldBody f.Params f.Body
            if obj.ReferenceEquals(b', f.Body) then f else { f with Body = b' })
    let newMain = foldBody [] program.Main
    { Functions = newFuns; Main = newMain }, folded

let optionsFromEnvironment () =
    let wholeProgram =
        wholeProgramActive || System.Environment.GetEnvironmentVariable("JS_CPS_WHOLE_PROGRAM") = "1"
    let envOpt name defaultOn =
        match System.Environment.GetEnvironmentVariable(name) with
        | "0" -> false
        | "1" -> true
        | _ -> defaultOn
    { AdminContinuations = envOpt "JS_CPS_OPT_ADMIN" true
      ForwardContinuations = envOpt "JS_CPS_OPT_FORWARD" true
      InlineSingleUseContinuations = envOpt "JS_CPS_OPT_INLINE" true
      InlineSmallMultiUseContinuations = envOpt "JS_CPS_OPT_MULTI_INLINE" true
      PruneContinuationParams = envOpt "JS_CPS_OPT_PRUNE_PARAMS" true
      Cleanup = envOpt "JS_CPS_OPT_CLEANUP" true
      FoldConstantBranches = envOpt "JS_CPS_OPT_FOLD_BRANCHES" true
      PurePrimitiveDce = envOpt "JS_CPS_OPT_PRIM_DCE" true
      RemoveUnusedContinuations = envOpt "JS_CPS_OPT_UNUSED_CONTS" true
      ContifyFunctions = envOpt "JS_CPS_OPT_CONTIFY" wholeProgram
      InlineFunctions = envOpt "JS_CPS_OPT_INLINE_FUNS" wholeProgram
      DropDeadFunctions = envOpt "JS_CPS_OPT_DROP_DEAD_FUNS" wholeProgram
      CommuteContinuations = envOpt "JS_CPS_OPT_COMMUTE" false
      FoldConstructors = envOpt "JS_CPS_OPT_FOLD_CTORS" false
      GvnSccp = envOpt "JS_CPS_OPT_GVN" true
      Licm = envOpt "JS_CPS_OPT_LICM" true
      Lsr = envOpt "JS_CPS_OPT_LSR" true
      Dse = envOpt "JS_CPS_OPT_DSE" true
      Sink = envOpt "JS_CPS_OPT_SINK" true
      WholeProgram = wholeProgram
      VerifyAfterEveryPass = System.Environment.GetEnvironmentVariable("JS_CPS_VERIFY") = "1"
      MaxIterations =
        match System.Int32.TryParse(System.Environment.GetEnvironmentVariable("JS_CPS_OPT_MAX_ITERATIONS")) with
        | true, n when n > 0 -> n
        | _ -> 6
      MaxInlineNodes = if wholeProgram then 120L else 80L
      MaxMultiInlineNodes = 1L
      MaxMultiInlineTotalNodes = 24L
      MaxMultiInlineUses = 8 }

let private anyPassEnabled options =
    options.AdminContinuations
    || options.ForwardContinuations
    || options.InlineSingleUseContinuations
    || options.InlineSmallMultiUseContinuations
    || options.PruneContinuationParams
    || options.Cleanup
    || options.RemoveUnusedContinuations
    || options.ContifyFunctions
    || options.InlineFunctions
    || options.CommuteContinuations
    || options.FoldConstructors
    || options.GvnSccp
    || options.Licm
    || options.Lsr
    || options.Dse
    || options.Sink

let private optTraceEnabled () =
    System.Environment.GetEnvironmentVariable("JS_CPS_OPT_TRACE") = "1"

let private eliminateAdminContinuations (program: CpsProgram) =
    let mutable removed = 0L
    let rewrite expr =
        let body, count = optimizeExpr expr
        removed <- removed + count
        body
    let result = mapProgramBodies rewrite program
    result, removed

let private optimizeOneIteration factsFor cleanupFor trace iteration options program =
    let mutable current = program
    let mutable stats = emptyPassStats
    let runPass name apply describe =
        let sw =
            if trace then Some(System.Diagnostics.Stopwatch.StartNew())
            else None
        let allocated = if trace then System.GC.GetAllocatedBytesForCurrentThread() else 0L
        let result = apply()
        match sw with
        | Some timer ->
            let kb = (System.GC.GetAllocatedBytesForCurrentThread() - allocated) / 1024L
            System.Console.Error.WriteLine($"[cps-opt-pass] iter={iteration} pass={name} ms={timer.ElapsedMilliseconds} alloc_kb={kb} {describe result}")
        | None -> ()
        result

    let verifyPass (passName: string) (p: CpsProgram) =
        if options.VerifyAfterEveryPass then
            match verifyCpsProgram false p with
            | Ok () -> ()
            | Error errs ->
                failwithf "CPS IR verification failed after pass '%s' (iter %d):\n%s"
                    passName iteration (String.concat "\n" (errs |> List.truncate 16))

    if options.WholeProgram then
        let optimized, wp =
            runPass
                "whole-program"
                (fun () -> CpsWholeProgram.runWholeProgramPasses keepLive keepOutOfLine current)
                (fun (_, wp) ->
                    $"devirt={wp.Devirtualized} hof={wp.HofsSpecialized} wwP={wp.ParamsUnboxed} wwR={wp.ReturnsUnboxed} const={wp.ConstantsPropagated}")
        current <- optimized
        verifyPass "whole-program" current

    if options.ContifyFunctions then
        let optimized, contified =
            runPass
                "contify"
                (fun () -> contifyFunctions options.DropDeadFunctions current)
                (fun (_, contified) -> sprintf "contified=%d" contified)
        current <- optimized
        verifyPass "contify" current
        stats <- addPassStats stats { emptyPassStats with FunctionsContified = contified }

    if options.InlineFunctions then
        let optimized, inlinedFuns =
            runPass
                "inline-funs"
                (fun () -> inlineCpsFunctions options.DropDeadFunctions current)
                (fun (_, inlinedFuns) -> sprintf "inlined=%d" inlinedFuns)
        current <- optimized
        verifyPass "inline-funs" current
        stats <- addPassStats stats { emptyPassStats with FunctionsInlined = inlinedFuns }

    if options.AdminContinuations then
        let optimized, removed =
            runPass
                "admin"
                (fun () -> eliminateAdminContinuations current)
                (fun (_, removed) -> sprintf "removed=%d" removed)
        current <- optimized
        verifyPass "admin" current
        stats <- addPassStats stats { emptyPassStats with AdminContinuationsRemoved = removed }

    if options.ForwardContinuations then
        let optimized, forwarded, retargeted =
            runPass
                "forward"
                (fun () -> forwardJumpContinuations factsFor current)
                (fun (_, forwarded, retargeted) -> $"forwarded={forwarded} retargeted={retargeted}")
        current <- optimized
        verifyPass "forward" current
        stats <- addPassStats stats { emptyPassStats with ContinuationsForwarded = forwarded; ContinuationAppsRetargeted = retargeted }

    if options.InlineSingleUseContinuations then
        let optimized, inlined, substitutions =
            runPass
                "inline"
                (fun () -> inlineSingleUseContinuations factsFor options.MaxInlineNodes current)
                (fun (_, inlined, substitutions) -> $"inlined={inlined} substitutions={substitutions}")
        current <- optimized
        verifyPass "inline" current
        stats <- addPassStats stats { emptyPassStats with ContinuationsInlined = inlined; ContinuationBetaSubstitutions = substitutions }

    if options.InlineSmallMultiUseContinuations then
        let optimized, inlined, substitutions =
            runPass
                "multi-inline"
                (fun () ->
                    inlineSmallMultiUseContinuations
                        factsFor options.MaxMultiInlineNodes
                        options.MaxMultiInlineTotalNodes
                        options.MaxMultiInlineUses
                        current)
                (fun (_, inlined, substitutions) -> $"inlined={inlined} substitutions={substitutions}")
        current <- optimized
        verifyPass "multi-inline" current
        stats <- addPassStats stats { emptyPassStats with ContinuationsMultiInlined = inlined; ContinuationMultiBetaSubstitutions = substitutions }

    if options.CommuteContinuations then
        let optimized, commuted =
            runPass
                "commute"
                (fun () -> commuteContinuations factsFor current)
                (fun (_, commuted) -> sprintf "commuted=%d" commuted)
        current <- optimized
        verifyPass "commute" current
        stats <- addPassStats stats { emptyPassStats with CommutingConversions = commuted }

    if options.FoldConstructors then
        let optimized, folded =
            runPass
                "fold-ctors"
                (fun () -> foldCpsConstructors current)
                (fun (_, folded) -> sprintf "folded=%d" folded)
        current <- optimized
        verifyPass "fold-ctors" current
        stats <- addPassStats stats { emptyPassStats with ConstructorsFolded = folded }

    if options.GvnSccp then
        let optimized, gs =
            runPass
                "sccp-gvn"
                (fun () -> CpsPasses.sccpGvnPass current)
                (fun (_, gs) ->
                    $"const={gs.ConstantsFolded} simp={gs.ExprsSimplified} gvn={gs.GvnHits} memGvn={gs.MemGvnHits} fwd={gs.MemForwarded} bce={gs.BceFolded} br={gs.BranchesFolded}")
        current <- optimized
        verifyPass "sccp-gvn" current
        stats <- addPassStats stats {
            emptyPassStats with
                GvnConstantsFolded = gs.ConstantsFolded
                GvnExprsSimplified = gs.ExprsSimplified
                GvnHits = gs.GvnHits
                GvnMemHits = gs.MemGvnHits
                GvnMemForwarded = gs.MemForwarded
                BceFolded = gs.BceFolded
                GvnBranchesFolded = gs.BranchesFolded
        }

    if options.Dse then
        let optimized, ds =
            runPass
                "dse"
                (fun () -> CpsPasses.dsePass current)
                (fun (_, ds) -> $"storesRemoved={ds.StoresRemoved}")
        current <- optimized
        verifyPass "dse" current
        stats <- addPassStats stats { emptyPassStats with DseStoresRemoved = ds.StoresRemoved }

    if options.Licm then
        let optimized, ls =
            runPass
                "licm"
                (fun () -> CpsPasses.licmPass current)
                (fun (_, ls) -> $"hoisted={ls.Hoisted} loops={ls.LoopsTransformed}")
        current <- optimized
        verifyPass "licm" current
        stats <- addPassStats stats { emptyPassStats with LicmHoisted = ls.Hoisted }

    if options.Lsr then
        let optimized, rs =
            runPass
                "lsr"
                (fun () -> CpsPasses.lsrPass current)
                (fun (_, rs) -> $"reduced={rs.Reduced} loops={rs.LoopsTransformed}")
        current <- optimized
        verifyPass "lsr" current
        stats <- addPassStats stats { emptyPassStats with LsrReduced = rs.Reduced }

    if options.PruneContinuationParams then
        let optimized, prunedParams, prunedArgs =
            runPass
                "prune"
                (fun () -> pruneContinuationParams substituteExpr factsFor current)
                (fun (_, prunedParams, prunedArgs) -> $"params={prunedParams} args={prunedArgs}")
        current <- optimized
        verifyPass "prune" current
        stats <- addPassStats stats { emptyPassStats with ContinuationParamsRemoved = prunedParams; ContinuationArgsRemoved = prunedArgs }

    if options.Cleanup then
        let optimized, letsRemoved, primsRemoved, branchesFolded, _ =
            runPass
                "cleanup"
                (fun () -> cleanupFor current)
                (fun (_, letsRemoved, primsRemoved, branchesFolded, visits) ->
                    $"lets={letsRemoved} prims={primsRemoved} branches={branchesFolded} visits={visits}")
        current <- optimized
        verifyPass "cleanup" current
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
                (fun () -> removeUnusedContinuations factsFor current)
                (fun (_, removed) -> sprintf "removed=%d" removed)
        current <- optimized
        verifyPass "unused" current
        stats <- addPassStats stats { emptyPassStats with ContinuationsRemoved = removed }

    if options.DropDeadFunctions && not (isLibraryBatchProgram current) then
        let optimized, droppedFuns =
            runPass
                "drop-dead-funs"
                (fun () -> CpsWholeProgram.dropUnreachableFunctions keepLive current)
                (fun (_, dropped) -> sprintf "dropped=%d" dropped)
        current <- optimized
        verifyPass "drop-dead-funs" current
        ignore droppedFuns

    current, stats

let private runPasses (options: OptimizeOptions) (program: CpsProgram) =
    let mutable current = program
    let mutable totalStats = emptyPassStats
    let mutable iterations = 0
    let trace = optTraceEnabled()
    // A pass returning the very same immutable program has not invalidated
    // continuation topology or uses. Reuse its facts across those passes and
    // fixed-point iterations; a changed program identity forces a fresh scan.
    let mutable cachedProgram : CpsProgram voption = ValueNone
    let mutable cachedFacts : ContinuationFacts voption = ValueNone
    let factsFor (p: CpsProgram) =
        match cachedProgram, cachedFacts with
        | ValueSome previous, ValueSome facts when obj.ReferenceEquals(p, previous) -> facts
        | _ ->
            let facts = collectContinuationFacts p
            cachedProgram <- ValueSome p
            cachedFacts <- ValueSome facts
            facts
    // A negative cleanup scan is stable for the exact same immutable program.
    // Other passes may return it unchanged, including across fixed-point rounds.
    let mutable noCleanupCandidate : CpsProgram voption = ValueNone
    let profile = System.Environment.GetEnvironmentVariable("JS_CPS_OPT_PROFILE") = "1"
    let mutable cleanupVisits = 0L
    let mutable cleanupRewrites = 0L
    let mutable cleanupRebuilds = 0L
    let mutable cleanupReuses = 0L
    let cleanupFor (p: CpsProgram) =
        match noCleanupCandidate with
        | ValueSome previous when obj.ReferenceEquals(previous, p) ->
            cleanupReuses <- cleanupReuses + 1L
            p, 0L, 0L, 0L, 0L
        | _ ->
            let result, lets, prims, branches, visits =
                cleanupExprs profile options.FoldConstantBranches options.PurePrimitiveDce p
            cleanupVisits <- cleanupVisits + visits
            cleanupRewrites <- cleanupRewrites + lets + prims + branches
            if obj.ReferenceEquals(p, result) then
                noCleanupCandidate <- ValueSome p
                cleanupReuses <- cleanupReuses + 1L
            else
                noCleanupCandidate <- ValueNone
                cleanupRebuilds <- cleanupRebuilds + 1L
            result, lets, prims, branches, visits

    if anyPassEnabled options then
        let maxIterations = max 1 options.MaxIterations
        let minResidualProgress = minResidualIterationProgress()
        let mutable keepGoing = true
        while keepGoing && iterations < maxIterations do
            iterations <- iterations + 1
            let optimized, iterationStats = optimizeOneIteration factsFor cleanupFor trace iterations options current
            current <- optimized
            totalStats <- addPassStats totalStats iterationStats
            keepGoing <- shouldContinueIteration minResidualProgress iterationStats
            if trace && passStatsChanged iterationStats && not keepGoing && iterations < maxIterations then
                System.Console.Error.WriteLine($"[cps-opt] stopping after iter={iterations} residualProgress={residualCleanupProgress iterationStats} minResidualProgress={minResidualProgress}")

        if options.Sink then
            let sw = if trace then Some(System.Diagnostics.Stopwatch.StartNew()) else None
            let sunkProg, ss = CpsPasses.sinkPass current
            current <- sunkProg
            if options.VerifyAfterEveryPass then
                match verifyCpsProgram false current with
                | Ok () -> ()
                | Error errs ->
                    failwithf "CPS IR verification failed after pass 'sink':\n%s"
                        (String.concat "\n" (errs |> List.truncate 16))
            match sw with
            | Some timer ->
                System.Console.Error.WriteLine($"[cps-opt-pass] post pass=sink ms={timer.ElapsedMilliseconds} sunk={ss.Sunk}")
            | None -> ()
            totalStats <- addPassStats totalStats { emptyPassStats with BindingsSunk = ss.Sunk }

    if profile then
        eprintfn "[cps-opt-profile] visits=%d rewrites=%d rebuilds=%d reused=%d" cleanupVisits cleanupRewrites cleanupRebuilds cleanupReuses
    struct (current, iterations, totalStats)

let optimizeProgramWithOptions (options: OptimizeOptions) (program: CpsProgram) : CpsProgram * OptimizeStats =
    let struct (current, iterations, totalStats) = runPasses options program
    let before = measureProgram program
    let after = if obj.ReferenceEquals(program, current) then before else measureProgram current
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
      BranchesFolded = totalStats.BranchesFolded
      FunctionsContified = totalStats.FunctionsContified
      FunctionsInlined = totalStats.FunctionsInlined
      CommutingConversions = totalStats.CommutingConversions
      ConstructorsFolded = totalStats.ConstructorsFolded
      GvnConstantsFolded = totalStats.GvnConstantsFolded
      GvnExprsSimplified = totalStats.GvnExprsSimplified
      GvnHits = totalStats.GvnHits
      GvnMemHits = totalStats.GvnMemHits
      GvnMemForwarded = totalStats.GvnMemForwarded
      BceFolded = totalStats.BceFolded
      GvnBranchesFolded = totalStats.GvnBranchesFolded
      LicmHoisted = totalStats.LicmHoisted
      LsrReduced = totalStats.LsrReduced
      DseStoresRemoved = totalStats.DseStoresRemoved
      BindingsSunk = totalStats.BindingsSunk }

let optimizeProgramWithStats (program: CpsProgram) : CpsProgram * OptimizeStats =
    optimizeProgramWithOptions (optionsFromEnvironment()) program

let optimizeProgram program =
    let struct (optimized, _, _) = runPasses (optionsFromEnvironment()) program
    optimized
