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
    | CpsPopCatch body -> push body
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
    | CpsAppJsClosure _ | CpsAppInternalClosure _ | CpsAppCont _ | CpsThrow _ | CpsHalt _ -> ()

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
    | CpsLetCont(name, pars, kind, _, _) -> CpsLetCont(name, pars, kind, pop (), pop ())
    | CpsIfTaggedBool(cond, _, _) -> CpsIfTaggedBool(cond, pop (), pop ())
    | CpsIfRawBool(cond, _, _) -> CpsIfRawBool(cond, pop (), pop ())
    | CpsTry(_, catches, catchAll) ->
        CpsTry(pop (), catches |> List.map (fun (tag, pars, _) -> tag, pars, pop ()), catchAll |> Option.map (fun _ -> pop ()))
    | CpsLetRec(funs, _) ->
        CpsLetRec(funs |> List.map (fun f -> { f with Body = pop () }), pop ())
    | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _ | CpsAppJsFunIndirect _
    | CpsAppJsClosure _ | CpsAppInternalClosure _ | CpsAppCont _ | CpsThrow _ | CpsHalt _ -> expr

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
    | CpsAppCont(_, args) | CpsThrow(_, args) -> values args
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
    let hasCandidate =
        facts.Defs |> Seq.exists (fun (KeyValue(name, def)) ->
            safeOneShotContinuation facts name def.Kind && directCallCount facts name = 0)
    let mutable removed = 0L
    let rec enter e =
        match e with
        | CpsLetCont(name, _, kind, _, body)
            when safeOneShotContinuation facts name kind && directCallCount facts name = 0 ->
            removed <- removed + 1L
            enter body
        | _ -> struct (e, true)
    let result =
        if not hasCandidate then program else mapProgramBodies (rewriteTree enter id >> fst) program
    result, removed

let private purePrimitiveCanDrop = function
    | CpsOp op -> Op.isTotal op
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
            | CpsAppJsClosure _ | CpsAppInternalClosure _ | CpsAppCont _ | CpsThrow _ | CpsHalt _ ->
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
        | CpsAppCont _ | CpsThrow _ | CpsHalt _ -> false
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
      MaxInlineNodes = 80L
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
                (fun () -> forwardJumpContinuations factsFor current)
                (fun (_, forwarded, retargeted) -> $"forwarded={forwarded} retargeted={retargeted}")
        current <- optimized
        stats <- addPassStats stats { emptyPassStats with ContinuationsForwarded = forwarded; ContinuationAppsRetargeted = retargeted }

    if options.InlineSingleUseContinuations then
        let optimized, inlined, substitutions =
            runPass
                "inline"
                (fun () -> inlineSingleUseContinuations factsFor options.MaxInlineNodes current)
                (fun (_, inlined, substitutions) -> $"inlined={inlined} substitutions={substitutions}")
        current <- optimized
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
        stats <- addPassStats stats { emptyPassStats with ContinuationsMultiInlined = inlined; ContinuationMultiBetaSubstitutions = substitutions }

    if options.PruneContinuationParams then
        let optimized, prunedParams, prunedArgs =
            runPass
                "prune"
                (fun () -> pruneContinuationParams substituteExpr factsFor current)
                (fun (_, prunedParams, prunedArgs) -> $"params={prunedParams} args={prunedArgs}")
        current <- optimized
        stats <- addPassStats stats { emptyPassStats with ContinuationParamsRemoved = prunedParams; ContinuationArgsRemoved = prunedArgs }

    if options.Cleanup then
        let optimized, letsRemoved, primsRemoved, branchesFolded, _ =
            runPass
                "cleanup"
                (fun () -> cleanupFor current)
                (fun (_, letsRemoved, primsRemoved, branchesFolded, visits) ->
                    $"lets={letsRemoved} prims={primsRemoved} branches={branchesFolded} visits={visits}")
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
                (fun () -> removeUnusedContinuations factsFor current)
                (fun (_, removed) -> sprintf "removed=%d" removed)
        current <- optimized
        stats <- addPassStats stats { emptyPassStats with ContinuationsRemoved = removed }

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
      BranchesFolded = totalStats.BranchesFolded }

let optimizeProgramWithStats (program: CpsProgram) : CpsProgram * OptimizeStats =
    optimizeProgramWithOptions (optionsFromEnvironment()) program

let optimizeProgram program =
    let struct (optimized, _, _) = runPasses (optionsFromEnvironment()) program
    optimized
