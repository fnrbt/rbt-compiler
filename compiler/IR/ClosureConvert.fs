/// Closure conversion pass on Core IR
/// Runs between HLToCore and CoreToCFG.
///
/// Handles TLetRec nodes where functions ESCAPE (are used as first-class values).
/// Non-escaping TLetRec functions (only called directly) are left for CoreToCFG's
/// lambda lifting.
///
/// For escaping functions:
/// - Mutable captured variables are boxed (EAllocBox/ELoadBox/SStoreBox)
/// - Free variables are replaced with EEnvGet in function bodies
/// - env param added before user params, after explicit this when present
/// - EMakeClosure wraps the function with its captures
/// - Call sites become explicit JS, F#, or internal closure-call forms
module Js.IR.ClosureConvert

open System.Collections.Generic
open Js.IR.Types
open Js.IR.Ident

module C = Js.IR.Core

let private legacyBuiltinError pass name =
    failwithf "%s requires explicit ESemanticBuiltin nodes; found legacy builtin '%s'" pass name

type private RefComparer<'T when 'T : not struct>() =
    interface System.Collections.Generic.IEqualityComparer<'T> with
        member _.Equals(x, y) = obj.ReferenceEquals(x, y)
        member _.GetHashCode x = System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode x

let private traceCC = System.Environment.GetEnvironmentVariable("TRACE_CC") <> null
let private traceCCTiming = System.Environment.GetEnvironmentVariable("TRACE_CC_TIMING") <> null
let private traceCCProgress = System.Environment.GetEnvironmentVariable("TRACE_CC_PROGRESS") <> null
let private ccTimingThresholdMs =
    match System.Int32.TryParse(System.Environment.GetEnvironmentVariable("TRACE_CC_TIMING_MS")) with
    | true, ms when ms >= 0 -> ms
    | _ -> 50
let private termComparer = RefComparer<C.Term>()
let private funComparer = RefComparer<C.FunDef>()
type private References = {
    All: Set<Ident>
    Values: Set<Ident>
    NonTail: Set<Ident>
    Tail: Set<Ident>
    Nested: Set<Ident>
    ReadsEnv: bool
    HasGroup: bool
}

/// A conversion runs on one thread from start to end. Drop its memo tables
/// before the next pass so they don't keep the whole input Core graph alive.
[<Sealed; AllowNullLiteral>]
type private ConvertState() =
    member val DefinedVarsTermCache = System.Collections.Generic.Dictionary<C.Term, Set<C.Var>>(termComparer)
    member val FreeVarsTermCache = System.Collections.Generic.Dictionary<C.Term, Set<C.Var>>(termComparer)
    member val References = System.Collections.Generic.Dictionary<C.Term, References>(termComparer)
    member val SetTargetsTermCache = System.Collections.Generic.Dictionary<C.Term, Set<C.Var>>(termComparer)
    member val MutatedVarsTermCache = System.Collections.Generic.Dictionary<C.Term, Set<C.Var>>(termComparer)
    member val SeqLetVarsTermCache = System.Collections.Generic.Dictionary<C.Term, Set<C.Var>>(termComparer)
    member val ModuleFunNames = HashSet<Ident>()
    /// Variables (globally unique after CoreUniquify) whose ClosureConvert box must
    /// hold a TAGGED value. Set once per `convert`; read at box read/write/alloc sites.
    member val RawFloatVars : Set<C.Var> = Set.empty with get, set

[<AbstractClass; Sealed>]
type private ConvertThread =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private state: ConvertState
    static member State =
        let s = ConvertThread.state
        if isNull s then
            let fresh = ConvertState()
            ConvertThread.state <- fresh
            fresh
        else s
    static member Release() = ConvertThread.state <- null

let inline private cc () = ConvertThread.State

// ============================================================================
// Language-pack extension point: boxes for untagged 64-bit values
//
// A ClosureConvert box has one 32-bit value slot. A front-end that keeps some
// variables as raw 64-bit bits (the typed F# front-end does this for `float`
// locals) must therefore tag such a value on the way into a box and untag it
// on the way out. Which variables those are, and how to tag them, is the
// front-end's business: it supplies both through its language pack
// (Js.IR.Backend.install). With no hook installed - the JS configuration -
// every box holds the value it is given, unchanged.
// ============================================================================

type RawBoxValueHook = {
    /// Variables of the module whose box slot needs the tagged form.
    Analyze: C.Term -> Set<C.Var>
    /// Wrap a value being stored into such a box.
    Tag: C.Expr -> C.Expr
    /// Wrap a value just loaded from such a box.
    Untag: C.Expr -> C.Expr
    /// If `e` is `Tag inner`, return `inner`.
    TryUntagged: C.Expr -> C.Expr option
}

let mutable packRawBoxValueHook : RawBoxValueHook option = None

let private isRawFloatVar (v: C.Var) : bool = Set.contains v (cc().RawFloatVars)

let private tagBoxValue (e: C.Expr) : C.Expr =
    match packRawBoxValueHook with
    | Some hook -> hook.Tag e
    | None -> e
let private untagBoxValue (e: C.Expr) : C.Expr =
    match packRawBoxValueHook with
    | Some hook -> hook.Untag e
    | None -> e

/// Wrap a box VALUE READ (load_box result) so a raw-value box untags to raw bits.
let private wrapBoxLoad (v: C.Var) (loadExpr: C.Expr) : C.Expr =
    if isRawFloatVar v then untagBoxValue loadExpr else loadExpr
/// Wrap a box STORE value so a raw-value box holds a tagged value.
let private wrapBoxStoreVal (v: C.Var) (valExpr: C.Expr) : C.Expr =
    if isRawFloatVar v then tagBoxValue valExpr else valExpr
/// Wrap a box INIT value (EAllocBox arg). An EUndefined placeholder becomes tagged 0.
/// A box's one slot is 32 bits wide and the collector traces it as a JS value, so a variable
/// stated a raw kind (an integer, an address, raw float bits) that the pack does not tag cannot
/// live in one: its bits would be truncated, and read as a reference. Every box is made here.
let private wrapBoxInit (v: C.Var) (initExpr: C.Expr) : C.Expr =
    if isRawFloatVar v then
        match initExpr with
        | C.EUndefined -> tagBoxValue (C.ELit 0L)
        | e -> tagBoxValue e
    else
        match Ident.kind v with
        | ValueSome kind when not (ValueKind.isRoot kind) ->
            failwithf
                "ClosureConvert: %s holds a raw %s and is assigned while a closure that escapes captures it; its box holds one 32-bit JS value. Capture a tagged value instead"
                (Ident.toLabel v) (ValueKind.name kind)
        | _ -> initExpr

// ============================================================================
// Fresh name generator
// ============================================================================

type private FreshGen() =
    let mutable counter = 0
    /// Generate a compiler-generated variable (Gen namespace, so isSourceVar returns false)
    member _.Fresh(prefix: string) : C.Var =
        counter <- counter + 1
        Ident.gen (prefix + "_" + string counter)
    /// Generate a capturable variable (Source namespace, so isSourceVar returns true).
    /// Used for materialized sibling closure vars that nested closures need to capture.
    member _.FreshCapturable(prefix: string) : C.Var =
        counter <- counter + 1
        Ident.src (prefix + "_sib" + string counter)
    /// A compiler-generated variable that holds a heap object this pass allocates or loads (a
    /// closure, a box): it states a reference.
    member this.FreshRef(prefix: string) : C.Var =
        this.Fresh prefix |> Ident.withKind Js.IR.Types.ValueKind.Ref
    /// A capturable variable (FreshCapturable) that holds a closure: it states a reference.
    member this.FreshCapturableRef(prefix: string) : C.Var =
        this.FreshCapturable prefix |> Ident.withKind Js.IR.Types.ValueKind.Ref

// ============================================================================
// Free variable analysis
// ============================================================================

/// `a` without the elements of `b`, in time proportional to `a`. Set.difference walks its SECOND
/// set, and here that is usually the large one (everything a long sequence has defined so far),
/// which made free-variable analysis quadratic in the length of a function body.
let private setMinus (a: Set<'T>) (b: Set<'T>) : Set<'T> =
    if a.IsEmpty || b.IsEmpty then a else Set.filter (fun x -> not (b.Contains x)) a

/// The parts of a TSeqTerm chain, in order, without recursing along the chain.
let private seqTermParts (t: C.Term) : C.Term list =
    let parts = ResizeArray<C.Term>()
    let work = System.Collections.Generic.Stack<C.Term>()
    work.Push t
    while work.Count > 0 do
        match work.Pop() with
        | C.TSeqTerm(t1, t2) ->
            work.Push t2
            work.Push t1
        | part -> parts.Add part
    List.ofSeq parts

module Walk = Js.IR.CoreUniquify.Walk

// Let the reducer request each operand directly on shallow trees. This avoids
// enumerating operands twice and building a work stack for nested expressions.
// Hand deep subtrees to the iterative walker before recursion grows unbounded.
let private mapExpr children finish root =
    let mutable depth = 0
    let rec visit e =
        if depth = 32 then Walk.mapExpr children finish e
        else
            depth <- depth + 1
            let result = finish visit e
            depth <- depth - 1
            result
    visit root

let private collectExprNames children select root =
    // Ident equality ignores its stated kind. Keep union grouping, rather than
    // inserting into one accumulator and potentially changing the representative.
    let merge child e =
        let seed = match select e with ValueSome v -> Set.singleton v | ValueNone -> Set.empty
        List.fold (fun acc x -> Set.union acc (child x)) seed (children e)
    mapExpr children merge root

let private freeVarsExpr e =
    collectExprNames Walk.operands (function C.EVar v -> ValueSome v | _ -> ValueNone) e

let private freeVarsStmt (s: C.Stmt) =
    match s with
    | C.SLet(_, e) | C.SDo e -> freeVarsExpr e
    | C.SSet(v, e) -> Set.add v (freeVarsExpr e)
    | C.SStore(_, ptr, v) | C.SJsPropSet(ptr, _, v) | C.SStoreBox(ptr, v) ->
        Set.union (freeVarsExpr ptr) (freeVarsExpr v)
    | C.SJsPropSetDyn(obj, key, v) ->
        Set.unionMany [freeVarsExpr obj; freeVarsExpr key; freeVarsExpr v]

// Cache misses schedule children before publishing their parent's result.
// A hit skips the subtree, including when two edges share the same term.
let private cachedTermSet (cache: System.Collections.Generic.Dictionary<C.Term, Set<Ident>>) full sequence reduce root =
    match cache.TryGetValue root with
    | true, value -> value
    | _ ->
        let work = System.Collections.Generic.Stack<struct (bool * C.Term * C.Term list)>()
        let push t = work.Push(struct (false,t,[]))
        let get t = cache.[t]
        push root
        while work.Count > 0 do
            let struct (finish,t,parts) = work.Pop()
            if finish then
                cache.[t] <- match parts, sequence with _ :: _, Some (_,merge) -> merge get parts | _ -> reduce get t
            elif not (cache.ContainsKey t) then
                match t, sequence with
                | C.TSeqTerm _, Some (split,_) ->
                    let parts = split t
                    work.Push(struct (true,t,parts))
                    for part in List.rev parts do push part
                | _ ->
                    work.Push(struct (true,t,[]))
                    Walk.pushTerms push full t
        get root

let private unionParts = seqTermParts, (fun get parts -> List.fold (fun acc part -> Set.union acc (get part)) Set.empty parts)

/// Variables defined in a term, excluding the bodies of its nested functions.
let private definedVarsTerm t =
    cachedTermSet (cc().DefinedVarsTermCache) false None (fun get t ->
        match t with
        | C.TSeq(stmts, term) ->
            let stmtDefs = stmts |> List.fold (fun acc s ->
                match s with C.SLet(v, _) -> Set.add v acc | _ -> acc) Set.empty
            Set.union stmtDefs (get term)
        | C.TSeqTerm(t1, t2) -> Set.union (get t1) (get t2)
        | C.TIfTaggedBool(_, t, e)
        | C.TIfRawBool(_, t, e) -> Set.union (get t) (get e)
        | C.TBlock body | C.TLoop body -> get body
        | C.TLetRec(funs, body) ->
            let funcNames = funs |> List.map (fun f -> f.Name) |> Set.ofList
            Set.union funcNames (get body)
        | C.TTry(body, exn, handler) ->
            Set.add exn (Set.union (get body) (get handler))
        | _ -> Set.empty) t

type private ShallowStep =
    | ShallowVisit of C.Term
    | ShallowFinish of C.Term * int
    | ShallowPart of C.Term * C.Term list * Set<Ident> * Set<Ident>

let private computeFreeVarsTerm full t =
    let sequence get parts =
        let mutable free = Set.empty
        let mutable defined = Set.empty
        for part in parts do
            free <- Set.union free (setMinus (get part) defined)
            defined <- Set.union defined (definedVarsTerm part)
        free
    // The original free-variable equation groups the left operand as a unit;
    // flatten only the right spine, so definitions and union grouping agree.
    let split root =
        let mutable rest = root
        let mutable rev = []
        let mutable more = true
        while more do
            match rest with
            | C.TSeqTerm(a,b) -> rev <- a :: rev; rest <- b
            | _ -> more <- false
        List.rev (rest :: rev)
    let reduce get t =
        match t with
        | C.THalt e -> freeVarsExpr e
        | C.TSeq([], term) -> get term
        | C.TSeq([s], term) ->
            let rest = get term
            let tail =
                match s with
                | C.SLet(v, _) when not rest.IsEmpty -> Set.filter ((<>) v) rest
                | _ -> rest
            Set.union (freeVarsStmt s) tail
        | C.TSeq(stmts, term) ->
            // Only membership matters for binders. Keep the same union order
            // for free uses, whose representative carries the stated kind.
            let bound = HashSet<Ident>()
            let unbound uses =
                if bound.Count = 0 || Set.isEmpty uses then uses
                else Set.filter (fun v -> not (bound.Contains v)) uses
            let mutable free = Set.empty
            for s in stmts do
                free <- Set.union free (unbound (freeVarsStmt s))
                match s with C.SLet(v, _) -> bound.Add v |> ignore | _ -> ()
            Set.union free (unbound (get term))
        | C.TSeqTerm _ -> invalidOp "Sequence handled by cachedTermSet"
        | C.TIfTaggedBool(cond, thn, els)
        | C.TIfRawBool(cond, thn, els) ->
            Set.unionMany [freeVarsExpr cond; get thn; get els]
        | C.TBlock body | C.TLoop body -> get body
        | C.TBreak(_, vs) | C.TContinue(_, vs) | C.TReturn vs | C.TThrow(_, vs) ->
            vs |> List.fold (fun acc e -> Set.union acc (freeVarsExpr e)) Set.empty
        | C.TLetRec(funs, body) ->
            let funcNameIdents = funs |> List.map (fun f -> f.Name) |> Set.ofList
            let bodyFree = get body
            if not full then setMinus bodyFree funcNameIdents else
            let bodyDefined = definedVarsTerm body
            let funsFree =
                funs |> List.fold (fun acc (f: C.FunDef) ->
                    let paramBound = Set.ofList f.Params
                    let restBound = match f.Rest with Some r -> Set.singleton (r) | None -> Set.empty
                    let localBound = Set.unionMany [funcNameIdents; paramBound; restBound]
                    let fv = setMinus (get f.Body) localBound
                    Set.union acc fv) Set.empty
            Set.union (setMinus bodyFree funcNameIdents) (setMinus funsFree bodyDefined)
        | C.TTry(body, exnVar, handler) ->
            Set.union (get body) (Set.remove exnVar (get handler))
    if full then cachedTermSet (cc().FreeVarsTermCache) true (Some (split,sequence)) reduce t
    else
        // Only the full scan is queried repeatedly by enclosing groups. The
        // shallow scan is one-shot: consume results as their parent finishes,
        // rather than retaining every intermediate persistent set.
        let work = System.Collections.Generic.Stack<ShallowStep>()
        let values = ResizeArray<Set<Ident>>()
        let visit t = work.Push(ShallowVisit t)
        visit t
        while work.Count > 0 do
            match work.Pop() with
            | ShallowVisit(C.TSeqTerm _ as t) ->
                let parts = split t
                work.Push(ShallowPart(parts.Head,parts.Tail,Set.empty,Set.empty))
                visit parts.Head
            | ShallowPart(part,remaining,free,defined) ->
                let i = values.Count - 1
                let free = Set.union free (setMinus values.[i] defined)
                match remaining with
                | [] -> values.[i] <- free
                | next :: rest ->
                    values.RemoveAt i
                    work.Push(ShallowPart(next,rest,free,Set.union defined (definedVarsTerm part)))
                    visit next
            | ShallowVisit t ->
                work.Push(ShallowFinish(t,values.Count))
                Walk.pushTerms visit false t
            | ShallowFinish(t,start) ->
                let mutable i = start
                let take _ =
                    let value = values.[i]
                    i <- i + 1
                    value
                let free = reduce take t
                values.RemoveRange(start,values.Count - start)
                values.Add free
        values.[0]

let private freeVarsTerm t = computeFreeVarsTerm true t
let private shallowFreeVarsTerm t = computeFreeVarsTerm false t

/// Compute free variables for each function in a TLetRec group.
/// Do not filter out compiler-generated names here: closure conversion can
/// introduce boxed capture vars that must remain capturable.
let private computeFunFreeVars (names: Set<Ident>) (funs: C.FunDef list) =
    let parameters = HashSet<Ident>()
    funs |> List.map (fun f ->
        let rawFv = freeVarsTerm f.Body
        if rawFv.IsEmpty then f.Name, rawFv else
        parameters.Clear()
        for p in f.Params do parameters.Add p |> ignore
        match f.Rest with Some r -> parameters.Add r |> ignore | None -> ()
        f.Name, Set.filter (fun v -> not (parameters.Contains v || names.Contains v)) rawFv)
    |> Map.ofList

/// Collect all variables that are targets of SSet in a term
let private mutatedVarsTerm t =
    cachedTermSet (cc().MutatedVarsTermCache) true (Some unionParts) (fun get t ->
        match t with
        | C.THalt _ -> Set.empty
        | C.TSeq(stmts, term) ->
            let stmtMuts =
                stmts |> List.fold (fun acc s ->
                    match s with
                    | C.SSet(v, _) -> Set.add v acc
                    | _ -> acc) Set.empty
            Set.union stmtMuts (get term)
        | C.TSeqTerm _ -> invalidOp "Sequence handled by cachedTermSet"
        | C.TIfTaggedBool(_, thn, els)
        | C.TIfRawBool(_, thn, els) -> Set.union (get thn) (get els)
        | C.TBlock body | C.TLoop body -> get body
        | C.TBreak _ | C.TContinue _ | C.TReturn _ | C.TThrow _ -> Set.empty
        | C.TLetRec(funs, body) ->
            let funMuts = funs |> List.fold (fun acc f ->
                let paramBound = Set.ofList f.Params
                let restBound = match f.Rest with Some r -> Set.singleton r | None -> Set.empty
                let localBound = Set.union paramBound restBound
                Set.union acc (setMinus (get f.Body) localBound)) Set.empty
            Set.union funMuts (get body)
        | C.TTry(body, _, handler) -> Set.union (get body) (get handler)) t

// ============================================================================
// Escape analysis: which TLetRec functions are used as values?
// ============================================================================

let private functionValue = function
    | C.EFuncAddr v -> ValueSome v
    | C.EVar v when (cc().ModuleFunNames).Contains v -> ValueSome v
    | _ -> ValueNone

let private noRefs =
    { All = Set.empty; Values = Set.empty; NonTail = Set.empty; Tail = Set.empty
      Nested = Set.empty; ReadsEnv = false; HasGroup = false }

let private combineRefs a b =
    if obj.ReferenceEquals(a,noRefs) then b
    elif obj.ReferenceEquals(b,noRefs) then a
    else
        { All = Set.union a.All b.All; Values = Set.union a.Values b.Values
          NonTail = Set.union a.NonTail b.NonTail; Tail = Set.union a.Tail b.Tail
          Nested = Set.union a.Nested b.Nested; ReadsEnv = a.ReadsEnv || b.ReadsEnv
          HasGroup = a.HasGroup || b.HasGroup }

/// Tail positions are relative to this term. Demote only its own tail calls
/// when composing a sequence, loop or protected body, never a nested function's.
let private nonTail refs =
    if refs.Tail.IsEmpty then refs
    else { refs with NonTail = Set.union refs.NonTail refs.Tail; Tail = Set.empty }

let private expressionRefs tail root =
    let children = function
        | C.ECall(C.EFuncAddr _,xs) | C.EJsCall(C.EFuncAddr _,xs)
        | C.ERuntimeCall(C.EFuncAddr _,xs) | C.EPlainClosureCall(C.EFuncAddr _,xs,_) -> xs
        | e -> Walk.operands e
    let visit child e =
        let seed =
            match e with
            | C.ECall(C.EFuncAddr v,_) | C.ERuntimeCall(C.EFuncAddr v,_)
            | C.EPlainClosureCall(C.EFuncAddr v,_,_) when tail && obj.ReferenceEquals(e,root) ->
                let names = Set.singleton v
                { noRefs with All = names; Tail = names }
            | C.ECall(C.EFuncAddr v,_) | C.ERuntimeCall(C.EFuncAddr v,_)
            | C.EPlainClosureCall(C.EFuncAddr v,_,_) | C.EJsCall(C.EFuncAddr v,_) ->
                let names = Set.singleton v
                { noRefs with All = names; NonTail = names }
            | C.EMakeClosure(v,_) -> { noRefs with All = Set.singleton v }
            | C.EEnvGet _ -> { noRefs with ReadsEnv = true }
            | _ ->
                match functionValue e with
                | ValueSome v ->
                    let names = Set.singleton v
                    { noRefs with All = names; Values = names }
                | ValueNone -> noRefs
        List.fold (fun acc x -> combineRefs acc (child x)) seed (children e)
    mapExpr children visit root

/// One postorder traversal supplies direct edges, escapes, nested references,
/// non-tail calls and pre-existing environment dependencies for every group.
let private references root =
    let cache = cc().References
    match cache.TryGetValue root with
    | true, refs -> refs
    | _ ->
        let get t = cache.[t]
        let expr acc e = combineRefs acc (expressionRefs false e)
        let stmt acc = function
            | C.SLet(_,e) | C.SSet(_,e) | C.SDo e -> expr acc e
            | C.SStore(_,p,v) | C.SJsPropSet(p,_,v) | C.SStoreBox(p,v) -> expr (expr acc p) v
            | C.SJsPropSetDyn(o,k,v) -> expr (expr (expr acc o) k) v
        let reduce = function
            | C.THalt e -> expressionRefs true e
            | C.TSeq(ss,t) -> combineRefs (List.fold stmt noRefs ss) (get t)
            | C.TSeqTerm(a,b) -> combineRefs (nonTail (get a)) (get b)
            | C.TIfRawBool(c,a,b) | C.TIfTaggedBool(c,a,b) -> expr (combineRefs (get a) (get b)) c
            | C.TBlock t -> get t
            | C.TLoop t -> nonTail (get t)
            | C.TTry(a,_,b) -> nonTail (combineRefs (get a) (get b))
            | C.TBreak(_,xs) | C.TContinue(_,xs) | C.TReturn xs | C.TThrow(_,xs) -> List.fold expr noRefs xs
            | C.TLetRec(fs,b) ->
                ({ (get b) with HasGroup = true }, fs) ||> List.fold (fun acc f ->
                    let r = get f.Body
                    combineRefs acc { r with Tail = Set.empty; Nested = r.All; ReadsEnv = false })
        let work = System.Collections.Generic.Stack<struct (bool * C.Term)>()
        let push t = work.Push(struct (false,t))
        push root
        while work.Count > 0 do
            let struct (finish,t) = work.Pop()
            if finish then cache.[t] <- reduce t
            elif not (cache.ContainsKey t) then
                work.Push(struct (true,t))
                Walk.pushTerms push true t
        get root

let private allFuncAddrsTerm t = (references t).All

/// Every variable assigned by an SSet anywhere in a term, nested function bodies included.
let private setTargetsTerm t =
    cachedTermSet (cc().SetTargetsTermCache) true (Some unionParts) (fun get t ->
        let ofStmts stmts = stmts |> List.fold (fun acc s -> match s with C.SSet(v, _) -> Set.add v acc | _ -> acc) Set.empty
        match t with
        | C.TSeq(stmts, term) -> Set.union (ofStmts stmts) (get term)
        | C.TSeqTerm _ -> invalidOp "Sequence handled by cachedTermSet"
        | C.TIfTaggedBool(_, thn, els) | C.TIfRawBool(_, thn, els) -> Set.union (get thn) (get els)
        | C.TBlock body | C.TLoop body -> get body
        | C.THalt _ | C.TBreak _ | C.TContinue _ | C.TReturn _ | C.TThrow _ -> Set.empty
        | C.TLetRec(funs, body) ->
            funs |> List.fold (fun acc f -> Set.union acc (get f.Body)) (get body)
        | C.TTry(body, _, handler) -> Set.union (get body) (get handler)) t

/// The variables an SLet defines in a term, outside nested function bodies.
let private seqLetVarsTerm t =
    cachedTermSet (cc().SeqLetVarsTermCache) false (Some unionParts) (fun get t ->
        match t with
        | C.TSeq(stmts, term) ->
            stmts |> List.fold (fun a s -> match s with C.SLet(v, _) -> Set.add v a | _ -> a) (get term)
        | C.TSeqTerm _ -> invalidOp "Sequence handled by cachedTermSet"
        | C.TIfTaggedBool(_, thn, els)
        | C.TIfRawBool(_, thn, els) -> Set.union (get thn) (get els)
        | C.TBlock b | C.TLoop b -> get b
        | C.TLetRec(_, b) -> get b
        | C.TTry(b, _, h) -> Set.union (get b) (get h)
        | _ -> Set.empty) t

type private CaptureFacts = {
    Free: Set<Ident>
    GroupCalls: Map<Ident, Set<Ident>>
    Group: Map<Ident,C.FunDef>
    Forward: Set<Ident>
}

type private BoxPlan = {
    Escapes: System.Collections.Generic.HashSet<C.FunDef>
    Facts: System.Collections.Generic.Dictionary<C.FunDef, CaptureFacts>
    MutableFunctions: Set<Ident>
    MainEntry: C.Stmt list
    Entries: System.Collections.Generic.Dictionary<C.FunDef,C.Stmt list>
    Iterations: System.Collections.Generic.Dictionary<C.Term, C.Stmt list>
    Symbols: HashSet<Ident>
}

type private RewriteCtx = {
    /// Variables that have been boxed: original var → box variable
    BoxedVars: Dictionary<C.Var, C.Var>
    /// Variables captured via env slots (inside closure-converted function bodies)
    EnvVars: Map<C.Var, int>
    /// Maps escaping function names to their closure variable (for body continuation)
    ClosureVars: Map<Ident, C.Var>
    Gen: FreshGen
    /// Current function being rewritten (for self-recursion detection)
    CurrentFunc: Ident option
    /// Whether the current function is escaping (has env param)
    IsEscaping: bool
    Plan: BoxPlan
    /// Canonical closure boxes for the siblings referenced by a function body.
    /// A box symbol resolves through the caller's own env, or through a lifted local.
    SiblingClosureBoxes: Map<Ident, C.Var>
    /// The definition of every function in scope, by name: its declared (pre-conversion) calling
    /// convention, and its name, which states what calls of it return.
    Functions: Map<Ident, C.FunDef>
    /// The sibling pre-replacement that applies to every term rewritten under
    /// this context: applied where each expression and statement is rewritten instead of to
    /// the whole term up front (see composeSib).
    PendingSib: Map<Ident, C.Var>
}

/// Resolve a variable for use as a closure capture expression.
/// Returns the box pointer for boxed vars, or the value for non-boxed vars.
/// Uses the current function's context (EnvVars, BoxedVars) to resolve.
let private resolveForCapture (ctx: RewriteCtx) (v: C.Var) : C.Expr =
    match ctx.BoxedVars.TryGetValue v with
    | true, boxName ->
        // Boxed var: want the box pointer (not the value inside)
        match Map.tryFind v ctx.EnvVars with
        | Some slot -> C.EEnvGet slot  // env slot holds box pointer
        | None ->
            match Map.tryFind boxName ctx.EnvVars with
            | Some slot -> C.EEnvGet slot
            | None -> C.EVar boxName
    | _ ->
        match Map.tryFind v ctx.EnvVars with
        | Some slot -> C.EEnvGet slot
        | None -> C.EVar v

let private envIdent : C.Var = Ident.closureEnv

let private siblingClosure (ctx: RewriteCtx) name =
    Map.tryFind name ctx.SiblingClosureBoxes
    |> Option.map (fun box -> C.ELoadBox(resolveForCapture ctx box))

let private functionClosure (ctx: RewriteCtx) name =
    if ctx.BoxedVars.ContainsKey name then Some(C.ELoadBox(resolveForCapture ctx name))
    elif ctx.CurrentFunc = Some name && ctx.IsEscaping then Some(C.EVar envIdent)
    else
        match Map.tryFind name ctx.ClosureVars with
        | Some closVar -> Some(C.EVar closVar)
        | None -> siblingClosure ctx name

/// Closure conversion is where a function acquires its env parameter. The
/// function's declared convention says where it goes (after the receiver, if
/// it has one) and is updated to record that it now has one.
let private withEnvParam (f: C.FunDef) : FunConv * Ident list =
    FunConv.addEnv envIdent f.Conv f.Params

/// The declared convention of a function referred to by name. Every such name
/// is bound by an enclosing TLetRec, whose functions are all in `Functions`;
/// there is no default, because a guessed convention is a miscompile.
let private declaredConv (ctx: RewriteCtx) (name: Ident) : FunConv =
    match Map.tryFind name ctx.Functions with
    | Some f -> f.Conv
    | None ->
        failwithf "ClosureConvert: call to '%s', whose calling convention is not in scope" (Ident.toLabel name)

/// What a call of `callee` (before conversion) returns: `stated` when the call says, else, when
/// `callee` names a function in scope, what that function's definition states. Conversion turns
/// such a call into a call of the function's closure; the closure call keeps the kind.
let private callResult (ctx: RewriteCtx) (stated: ValueKind voption) (callee: C.Expr) : ValueKind voption =
    match stated, callee with
    | ValueSome _, _ -> stated
    | ValueNone, (C.EFuncAddr name | C.EVar name) ->
        match Map.tryFind name ctx.Functions with
        | Some f -> Ident.kind f.Name
        | None -> ValueNone
    | ValueNone, _ -> ValueNone

let private insertEnvArgExpr (ctx: RewriteCtx) (name: Ident) (envExpr: C.Expr) (args: C.Expr list) =
    FunConv.addEnvArg envExpr (declaredConv ctx name) args

/// An F#-style positional call `name(args)` that has to go through the closure
/// VALUE of `name` (the caller holds the closure, not the callee's env). The
/// callee is known here by name, so the call states the callee's convention:
/// a receiver-taking function is entered with the JS closure-call protocol
/// (first argument in the `this` slot, closure as env), any other function with
/// the plain closure protocol. This is the only place that choice is made;
/// lowering never has to recover the callee of a closure call.
let private namedClosureCall (ctx: RewriteCtx) (name: Ident) (clo: C.Expr) (args: C.Expr list) : C.Expr =
    if (declaredConv ctx name).HasThis then C.EJsClosureCall(clo, args)
    else C.EPlainClosureCall(clo, args, callResult ctx ValueNone (C.EFuncAddr name))

/// Check every scope against the completed boxing plan.

let private validateNoStaleBoxedAccess (boxedVars: Dictionary<C.Var, C.Var>) (symbols: HashSet<Ident>) (t: C.Term) : unit =
    if boxedVars.Count > 0 then
        let fail kind v detail =
            failwithf "ClosureConvert invariant failed: stale %s of boxed var '%s'%s" kind (Ident.toLabel v) detail
        let validateExpr allowBoxInit root =
            // Only tag wrappers pass the initial-value exemption to their child.
            let mutable allowed = allowBoxInit
            let children e =
                match e with
                | C.ESemanticBuiltin(_, [_]) when allowed ->
                    match packRawBoxValueHook |> Option.bind (fun hook -> hook.TryUntagged e) with
                    | Some inner -> [inner]
                    | None -> allowed <- false; Walk.operands e
                | _ -> allowed <- false; Walk.operands e
            Walk.existsExpr children (fun e ->
                match e with
                | C.EVar v when not allowed && boxedVars.ContainsKey v -> fail "read" v (sprintf " in expr `%s`" (C.prettyExpr e))
                | _ -> ()
                false) root |> ignore
        let validateStmt s =
            try
                match s with
                | C.SLet(v, C.EAllocBox init) when symbols.Contains v ->
                    validateExpr true init
                | C.SLet(_, e) | C.SDo e -> validateExpr false e
                | C.SSet(v, e) ->
                    if boxedVars.ContainsKey v then fail "write" v (sprintf " in stmt `%s`" (C.prettyStmt s))
                    validateExpr false e
                | C.SStore(_, ptr, v) | C.SJsPropSet(ptr, _, v) | C.SStoreBox(ptr, v) ->
                    validateExpr false ptr
                    validateExpr false v
                | C.SJsPropSetDyn(obj, key, v) ->
                    validateExpr false obj
                    validateExpr false key
                    validateExpr false v
            with ex ->
                failwithf "%s\nwhile validating stmt `%s`" ex.Message (C.prettyStmt s)
        let pending = System.Collections.Generic.Stack<struct (C.Term * Ident list)>()
        pending.Push(struct (t, []))
        while pending.Count > 0 do
            let struct (term, parents) = pending.Pop()
            let push child = pending.Push(struct (child, parents))
            try
                match term with
                | C.THalt e | C.TIfTaggedBool(e,_,_) | C.TIfRawBool(e,_,_) -> validateExpr false e
                | C.TSeq(ss,_) -> List.iter validateStmt ss
                | C.TBreak(_,xs) | C.TContinue(_,xs) | C.TReturn xs | C.TThrow(_,xs) -> List.iter (validateExpr false) xs
                | _ -> ()
                match term with
                | C.TLetRec(fs,b) ->
                    push b
                    for f in List.rev fs do pending.Push(struct (f.Body, f.Name :: parents))
                | _ -> Walk.pushTerms push false term
            with ex ->
                if List.isEmpty parents then reraise()
                let message = System.Text.StringBuilder(ex.Message)
                for f in parents do message.AppendFormat("\nin function '{0}'", Ident.toLabel f) |> ignore
                failwith (message.ToString())

let private rewriteOperands = function
    | C.EBuiltin _ -> []
    | C.ECall(C.EFuncAddr _,xs) | C.ECall(C.ELit _,xs) | C.EJsCall(C.EFuncAddr _,xs)
    | C.EPlainClosureCall(C.EFuncAddr _,xs,_) -> xs
    // These calls decide the call form from the original callee *after*
    // rewriting their arguments; a computed callee is visited last.
    | C.ECall(f,xs) | C.EJsCall(f,xs) | C.EPlainClosureCall(f,xs,_) -> xs @ [f]
    | e -> Walk.operands e

let private rewriteExpr (ctx: RewriteCtx) e =
    let rebuild re e =
        match e with
        | C.EVar v ->
            match Map.tryFind v ctx.EnvVars with
            | Some slot ->
                if ctx.BoxedVars.ContainsKey v then wrapBoxLoad v (C.ELoadBox(C.EEnvGet slot))
                else C.EEnvGet slot
            | None ->
                match ctx.BoxedVars.TryGetValue v with
                | true, boxName ->
                    match Map.tryFind boxName ctx.EnvVars with
                    | Some slot -> wrapBoxLoad v (C.ELoadBox(C.EEnvGet slot))
                    | None -> wrapBoxLoad v (C.ELoadBox(C.EVar boxName))
                | _ when (cc().ModuleFunNames).Contains v -> functionClosure ctx v |> Option.defaultValue e
                | _ -> e
        | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined -> e
        | C.EFuncAddr name -> functionClosure ctx name |> Option.defaultValue e
        | C.EEnvGet _ -> e
        | C.EPrim(op, args) -> C.EPrim(op, args |> List.map re)
        | C.EJsPrim(op, args) -> C.EJsPrim(op, args |> List.map re)
        | C.ELoad(w, k, ptr) -> C.ELoad(w, k, re ptr)
        | C.EJsPropGet(obj, prop) -> C.EJsPropGet(re obj, prop)
        | C.EJsPropGetDyn(obj, key) -> C.EJsPropGetDyn(re obj, re key)
        | C.EJsNewArray elems -> C.EJsNewArray(elems |> List.map re)
        | C.EICGet(obj, h, ic) -> C.EICGet(re obj, h, ic)
        | C.ECall(f, args) ->
            let args' = args |> List.map re
            let result = callResult ctx ValueNone f
            match f with
            | C.EFuncAddr name when ctx.Plan.MutableFunctions.Contains name ->
                C.EInternalClosureCall(C.ELoadBox(resolveForCapture ctx name),args',result)
            | C.EFuncAddr name ->
                match Map.tryFind name ctx.ClosureVars with
                | Some _ when ctx.CurrentFunc <> Some name ->
                    C.EInternalClosureCall(Option.get (functionClosure ctx name), args', result)
                | _ ->
                    let args =
                        match functionClosure ctx name with
                        | Some closure -> insertEnvArgExpr ctx name closure args'
                        | None -> args'
                    C.ECall(f, args)
            | C.EVar _ ->
                // Opaque compiler-internal callee values use the internal closure-object ABI.
                C.EInternalClosureCall(re f, args', result)
            | C.ELit _ ->
                // Literal callee = raw code address from callIndirect — NOT a closure.
                // Preserve as ECall so it lowers to CallIndirect, not ClosureCall.
                C.ECall(f, args')
            | _ ->
                // Computed compiler-internal callees use the internal closure-object ABI.
                C.EInternalClosureCall(re f, args', result)
        | C.ERuntimeCall(f, args) ->
            C.ERuntimeCall(re f, args |> List.map re)
        | C.EJsCall(f, args) ->
            let args' = args |> List.map re
            match f with
            | C.EFuncAddr name when ctx.Plan.MutableFunctions.Contains name ->
                C.EJsClosureCall(C.ELoadBox(resolveForCapture ctx name),args')
            | C.EFuncAddr name ->
                match Map.tryFind name ctx.ClosureVars with
                | Some _ when ctx.CurrentFunc <> Some name ->
                    C.EJsClosureCall(Option.get (functionClosure ctx name), args')
                | _ ->
                    let args =
                        match functionClosure ctx name with
                        | Some closure -> insertEnvArgExpr ctx name closure args'
                        | None -> args'
                    C.EJsCall(f, args)
            | _ ->
                C.EJsClosureCall(re f, args')
        | C.EJsClosureCall(clo, args) ->
            C.EJsClosureCall(re clo, args |> List.map re)
        | C.EInternalClosureCall(clo, args, result) ->
            C.EInternalClosureCall(re clo, args |> List.map re, callResult ctx result clo)
        | C.EPlainClosureCall(clo, args, result) ->
            let args' = args |> List.map re
            match clo with
            | C.EFuncAddr name when ctx.Plan.MutableFunctions.Contains name ->
                namedClosureCall ctx name (C.ELoadBox(resolveForCapture ctx name)) args'
            | C.EFuncAddr name ->
                let args =
                    match functionClosure ctx name with
                    | Some closure -> insertEnvArgExpr ctx name closure args'
                    | None -> args'
                C.ECall(clo, args)
            | _ ->
                C.EPlainClosureCall(re clo, args', callResult ctx result clo)
        | C.EBuiltin(name, _) -> legacyBuiltinError "ClosureConvert" name
        | C.ESemanticBuiltin(builtin, args) -> C.ESemanticBuiltin(builtin, args |> List.map re)
        | C.EIntrinsic(intr, args) -> C.EIntrinsic(intr, args |> List.map re)
        | C.EMakeClosure(name, caps) -> C.EMakeClosure(name, caps |> List.map re)
        | C.EAllocBox e -> C.EAllocBox(re e)
        | C.ELoadBox e -> C.ELoadBox(re e)
    mapExpr rewriteOperands rebuild e

let private rewriteStmt (ctx: RewriteCtx) (s: C.Stmt) : C.Stmt =
    match s with
    | C.SLet(v, e) ->
        match ctx.BoxedVars.TryGetValue v with
        | true, boxName ->
            // Variable is boxed — store value into the pre-allocated box.
            // Resolve box pointer through EnvVars (inside closure) or EVar (body scope).
            let storeVal = wrapBoxStoreVal v (rewriteExpr ctx e)
            match Map.tryFind v ctx.EnvVars with
            | Some slot -> C.SStoreBox(C.EEnvGet slot, storeVal)
            | None ->
                match Map.tryFind boxName ctx.EnvVars with
                | Some slot -> C.SStoreBox(C.EEnvGet slot, storeVal)
                | None -> C.SStoreBox(C.EVar boxName, storeVal)
        | _ -> C.SLet(v, rewriteExpr ctx e)
    | C.SSet(v, e) ->
        let storeVal () = wrapBoxStoreVal v (rewriteExpr ctx e)
        match Map.tryFind v ctx.EnvVars with
        | Some slot -> C.SStoreBox(C.EEnvGet slot, storeVal ())
        | None ->
            match ctx.BoxedVars.TryGetValue v with
            | true, boxName ->
                match Map.tryFind boxName ctx.EnvVars with
                | Some slot -> C.SStoreBox(C.EEnvGet slot, storeVal ())
                | None -> C.SStoreBox(C.EVar boxName, storeVal ())
            | _ ->
                // Check if target is a closure variable (LetRec function name with closure).
                // Without this, reads go through closure var but writes bypass it.
                match Map.tryFind v ctx.ClosureVars with
                | Some closVar -> C.SSet(closVar, rewriteExpr ctx e)
                | None -> C.SSet(v, rewriteExpr ctx e)
    | C.SDo e -> C.SDo(rewriteExpr ctx e)
    | C.SStore(w, ptr, v) -> C.SStore(w, rewriteExpr ctx ptr, rewriteExpr ctx v)
    | C.SJsPropSet(obj, prop, v) -> C.SJsPropSet(rewriteExpr ctx obj, prop, rewriteExpr ctx v)
    | C.SJsPropSetDyn(obj, key, v) -> C.SJsPropSetDyn(rewriteExpr ctx obj, rewriteExpr ctx key, rewriteExpr ctx v)
    | C.SStoreBox(b, v) -> C.SStoreBox(rewriteExpr ctx b, rewriteExpr ctx v)


// ============================================================================
// Pre-replacement of EFuncAddr → EVar for outer sibling closures
// ============================================================================

/// Replace references to an enclosing closure with its local alias, including calls
/// from separately compiled nested bodies. Runtime calls retain their raw call form.
let private preSibExpr (ctx: RewriteCtx) (m: Map<Ident, C.Var>) e =
    let children = function
        | C.EBuiltin _ -> []
        | C.ECall(C.EFuncAddr n,xs) | C.EJsCall(C.EFuncAddr n,xs) | C.EPlainClosureCall(C.EFuncAddr n,xs,_) when m.ContainsKey n -> xs
        | x -> Walk.operands x
    let rebuild r e =
        match e with
        | C.EFuncAddr name | C.EVar name ->
            match Map.tryFind name m with
            | Some v -> C.EVar v
            | None -> e
        | C.ECall(C.EFuncAddr name, args) when Map.containsKey name m ->
            C.EInternalClosureCall(C.EVar(Map.find name m), List.map r args, callResult ctx ValueNone (C.EFuncAddr name))
        | C.ERuntimeCall(f, args) -> C.ERuntimeCall(r f, List.map r args)
        | C.EJsCall(C.EFuncAddr name, args) when Map.containsKey name m ->
            C.EJsClosureCall(C.EVar(Map.find name m), List.map r args)
        | C.EPlainClosureCall(C.EFuncAddr name, args, _) when Map.containsKey name m ->
            namedClosureCall ctx name (C.EVar(Map.find name m)) (List.map r args)
        | C.ECall(f, args) -> C.ECall(r f, List.map r args)
        | C.EJsCall(f, args) -> C.EJsCall(r f, List.map r args)
        | C.EJsClosureCall(f, args) -> C.EJsClosureCall(r f, List.map r args)
        | C.EInternalClosureCall(f, args, result) -> C.EInternalClosureCall(r f, List.map r args, callResult ctx result f)
        | C.EPlainClosureCall(f, args, result) -> C.EPlainClosureCall(r f, List.map r args, callResult ctx result f)
        | C.EPrim(op, args) -> C.EPrim(op, List.map r args)
        | C.EJsPrim(op, args) -> C.EJsPrim(op, List.map r args)
        | C.EBuiltin(name, _) -> legacyBuiltinError "ClosureConvert" name
        | C.ESemanticBuiltin(builtin, args) -> C.ESemanticBuiltin(builtin, List.map r args)
        | C.EIntrinsic(i, args) -> C.EIntrinsic(i, List.map r args)
        | C.EJsNewArray elems -> C.EJsNewArray(List.map r elems)
        | C.ELoad(w, k, p) -> C.ELoad(w, k, r p)
        | C.EJsPropGet(o, p) -> C.EJsPropGet(r o, p)
        | C.EJsPropGetDyn(o, k) -> C.EJsPropGetDyn(r o, r k)
        | C.EICGet(o, h, ic) -> C.EICGet(r o, h, ic)
        | C.EAllocBox e -> C.EAllocBox(r e)
        | C.ELoadBox e -> C.ELoadBox(r e)
        | C.EMakeClosure(n, c) -> C.EMakeClosure(n, List.map r c)
        | _ -> e
    mapExpr children rebuild e

let private preSibStmt (ctx: RewriteCtx) (m: Map<Ident, C.Var>) (s: C.Stmt) : C.Stmt =
    let r = preSibExpr ctx m
    match s with
    | C.SLet(v, e) -> C.SLet(v, r e)
    | C.SSet(v, e) ->
        let v' = match Map.tryFind v m with Some closVar -> closVar | None -> v
        C.SSet(v', r e)
    | C.SDo e -> C.SDo(r e)
    | C.SStore(w, p, v) -> C.SStore(w, r p, r v)
    | C.SJsPropSet(o, p, v) -> C.SJsPropSet(r o, p, r v)
    | C.SJsPropSetDyn(o, k, v) -> C.SJsPropSetDyn(r o, r k, r v)
    | C.SStoreBox(b, v) -> C.SStoreBox(r b, r v)


// ----------------------------------------------------------------------------
// Pending sibling pre-replacement
//
// Every TLetRec in an escaping function (and every TLetRec with closure variables in
// scope) pre-replaces EFuncAddr(f) by the closure variable of f in its functions and its
// body. Applied to the term up front, that rebuilt the rest of the function at every
// nesting level, and every analysis of the rebuilt term missed its memo: quadratic in the
// number of local functions. The replacement is kept in the context instead and applied
// where rewriteTerm reaches each expression and statement; the analyses of a replaced
// term are derived from those of the original (memoized once). It allocates no fresh name.
// ----------------------------------------------------------------------------

/// Pre-replacing with `m` a term already pre-replaced with `pending`: a name `pending`
/// replaced is no EFuncAddr any more, and the closure variables it introduced are no
/// function names, so the composition is `pending` plus the rest of `m`.
let private composeSib (pending: Map<Ident, C.Var>) (m: Map<Ident, C.Var>) : Map<Ident, C.Var> =
    if Map.isEmpty pending then m
    elif Map.isEmpty m then pending
    else m |> Map.fold (fun acc k v -> if Map.containsKey k acc then acc else Map.add k v acc) pending

let private sibExpr (ctx: RewriteCtx) (e: C.Expr) : C.Expr =
    if Map.isEmpty ctx.PendingSib then e else preSibExpr ctx ctx.PendingSib e

let private sibStmt (ctx: RewriteCtx) (s: C.Stmt) : C.Stmt =
    if Map.isEmpty ctx.PendingSib then s else preSibStmt ctx ctx.PendingSib s

/// Ignore names already replaced with local closure aliases. Iterate the smaller
/// set: a large matcher group can have very few sibling references per function.
let private withinGroup (pending: Map<Ident,C.Var>) (names: Set<Ident>) (within: Set<Ident>) =
    if names.IsEmpty || within.IsEmpty then Set.empty
    elif Set.minElement within = Set.maxElement within then
        let v = Set.minElement within
        if names.Contains v && not (pending.ContainsKey v) then within else Set.empty
    else
        // FSharpSet.Count walks the entire tree. Race the enumerators instead:
        // work is bounded by the smaller input, even for singleton groups.
        use a = (names :> seq<_>).GetEnumerator()
        use b = (within :> seq<_>).GetEnumerator()
        let mutable more = a.MoveNext()
        while more && b.MoveNext() do more <- a.MoveNext()
        let small, large = if more then within, names else names, within
        small |> Set.filter (fun n -> large.Contains n && not (pending.ContainsKey n))

let private sibAllFuncAddrsWithin (ctx: RewriteCtx) (t: C.Term) within =
    withinGroup ctx.PendingSib (allFuncAddrsTerm t) within

/// SSet targets already count as free uses. Replace those as well as
/// address expressions, without constructing an alternate tree to analyze.
let private sibFreeVars (ctx: RewriteCtx) (f: C.FunDef) : Set<C.Var> =
    let free = ctx.Plan.Facts.[f].Free
    if Map.isEmpty ctx.PendingSib then free
    else
        let renamed =
            (free,free) ||> Set.fold (fun acc v ->
                match Map.tryFind v ctx.PendingSib with
                | Some alias -> Set.add alias (Set.remove v acc)
                | None -> acc)
        (renamed, allFuncAddrsTerm f.Body)
        ||> Set.fold (fun free name ->
            match Map.tryFind name ctx.PendingSib with
            | Some alias -> Set.add alias (Set.remove name free)
            | None -> free)

let private indexCallers follows (refs: Map<Ident, Set<Ident>>) =
    let callers = System.Collections.Generic.Dictionary<Ident, ResizeArray<Ident>>()
    for KeyValue(caller, targets) in refs do
        for callee in targets do
            if caller <> callee && follows callee then
                match callers.TryGetValue callee with
                | true, users -> users.Add caller
                | _ -> callers.Add(callee, ResizeArray([caller]))
    callers

/// A plain sibling takes its lexical captures as trailing arguments. Propagate
/// those requirements through its callers, including chains and cycles, but do
/// not cross a closure call: its canonical object supplies its own environment.
let private propagateCaptures follows refs (captures: Dictionary<Ident, Set<C.Var>>) =
    let callers = indexCallers follows refs
    if callers.Count <> 0 then
        // Iterative Kosaraju. Visit callers first so components of the
        // original graph are emitted callee-first. Each plain recursive
        // component needs one shared union; closure edges stop propagation.
        let seen = System.Collections.Generic.HashSet<Ident>()
        let order = System.Collections.Generic.Stack<Ident>()
        let work = System.Collections.Generic.Stack<struct (Ident * bool)>()
        for KeyValue(name,_) in refs do
            if not (seen.Contains name) then
                work.Push(struct (name,false))
                while work.Count > 0 do
                    let struct (v,finish) = work.Pop()
                    if finish then order.Push v
                    elif seen.Add v then
                        work.Push(struct (v,true))
                        match callers.TryGetValue v with
                        | true, users -> for user in users do work.Push(struct (user,false))
                        | _ -> ()
        seen.Clear()
        let members = ResizeArray<Ident>()
        // Publish a component only after computing its entire union. Until
        // then all its members still hold their original requirements.
        while order.Count > 0 do
            let root = order.Pop()
            if seen.Add root then
                members.Clear()
                members.Add root
                let mutable needed = Set.empty
                let mutable i = 0
                while i < members.Count do
                    let v = members.[i]
                    i <- i + 1
                    needed <- Set.union needed captures.[v]
                    for target in refs.[v] do
                        if follows target && target <> v then
                            if seen.Add target then members.Add target
                            else needed <- Set.union needed captures.[target]
                for v in members do captures.[v] <- needed

/// Solve the monotone dependencies on the original, uniquified Core. A
/// closure needs the captures of every plain helper it calls. A mutable or
/// forward capture then needs a box, which promotes every other user, even
/// across groups or in the opposite arm of a branch. No rewrite is speculative.
let private planBoxes (gen: FreshGen) (mutated: HashSet<Ident>) root =
    // Generated function labels can repeat in disjoint lexical groups
    // (e.g. two independent pairs of fulfilled/rejected callbacks). Only
    // edges *within* a group can use names; plan nodes are the definitions.
    let facts = System.Collections.Generic.Dictionary<C.FunDef, CaptureFacts>(funComparer)
    let users = System.Collections.Generic.Dictionary<Ident, ResizeArray<C.FunDef>>()
    let envUsers = System.Collections.Generic.Dictionary<C.FunDef, ResizeArray<C.FunDef>>(funComparer)
    let addUser (index: System.Collections.Generic.Dictionary<'K, ResizeArray<C.FunDef>>) key name =
        match index.TryGetValue key with
        | true, names -> names.Add name
        | _ -> index.Add(key, ResizeArray([name]))
    let forUsers (index: System.Collections.Generic.Dictionary<'K, ResizeArray<'V>>) key action =
        match index.TryGetValue key with
        | true, names -> for name in names do action name
        | _ -> ()
    let escapes = System.Collections.Generic.HashSet<C.FunDef>(funComparer)
    let queued = System.Collections.Generic.Queue<C.FunDef>()
    let promote name = if escapes.Add name then queued.Enqueue name
    let mutableFunctions = mutated |> Seq.filter (cc().ModuleFunNames).Contains |> Set.ofSeq
    let work = System.Collections.Generic.Stack<struct (C.FunDef option * Map<Ident,C.FunDef> * C.Term)>()
    let push parent visible t = work.Push(struct (parent,visible,t))
    push None Map.empty root
    while work.Count > 0 do
        let struct (parent,visible,t) = work.Pop()
        match t with
        | C.TLetRec(fs,body) ->
            let group = fs |> List.map (fun f -> f.Name,f) |> Map.ofList
            let scope = if visible.IsEmpty then group else Map.foldBack Map.add group visible
            let names = group |> Map.keys |> Set.ofSeq
            let free = computeFunFreeVars names fs
            let refs = references t
            let groupCalls =
                fs |> List.map (fun f -> f.Name, withinGroup Map.empty (references f.Body).All names) |> Map.ofList
            let mutable nonTailTargets = Set.empty
            let mutable nested = (references body).Nested
            for f in fs do
                let r = references f.Body
                nonTailTargets <- Set.union nonTailTargets r.NonTail
                nested <- Set.union nested r.Nested
            let forward = lazy (seqLetVarsTerm body)
            for f in fs do
                let name = f.Name
                let fv = free.[name]
                let late =
                    if fv.IsEmpty then Set.empty
                    else fv |> Set.filter (fun v -> not (mutated.Contains v) && forward.Value.Contains v)
                facts.[f] <- { Free = fv; GroupCalls = groupCalls; Group = group; Forward = late }
                for v in fv do addUser users v f
                match parent with
                | Some owner when Set.exists facts.[owner].Free.Contains fv -> addUser envUsers owner f
                | _ -> ()
                // An enclosing direct target only becomes a captured local
                // after its promotion to a closure. Account for this before
                // classifying an otherwise closed recursive or nested target.
                if fv.IsEmpty && (nonTailTargets.Contains name || nested.Contains name) then
                    for target in (references f.Body).All do
                        match Map.tryFind target visible with
                        | Some outer when not (names.Contains target) -> addUser envUsers outer f
                        | _ -> ()
                if mutableFunctions.Contains name || refs.Values.Contains name || (references f.Body).ReadsEnv ||
                   (not fv.IsEmpty &&
                     (nonTailTargets.Contains name || Set.exists (mutatedVarsTerm f.Body).Contains fv)) then
                    promote f
                push (Some f) scope f.Body
            // Capturable targets of calls from nested functions cannot be
            // extracted as closed entry points. Follow direct chains and cycles.
            if Set.exists nested.Contains names then
                let callers = indexCallers (fun _ -> true) groupCalls
                let capturable = System.Collections.Generic.HashSet<Ident>()
                let pending = System.Collections.Generic.Queue<Ident>()
                let mark name = if capturable.Add name then pending.Enqueue name
                for KeyValue(name,fv) in free do
                    if not fv.IsEmpty then mark name
                while pending.Count > 0 do forUsers callers (pending.Dequeue()) mark
                for name in names do
                    if nested.Contains name && capturable.Contains name && not (escapes.Contains group.[name]) then
                        promote group.[name]
                        pending.Enqueue name
                if pending.Count > 0 then
                    for f in fs do if escapes.Contains f then pending.Enqueue f.Name
                    while pending.Count > 0 do
                        for target in groupCalls.[pending.Dequeue()] do
                            if capturable.Contains target && not (escapes.Contains group.[target]) then
                                promote group.[target]
                                pending.Enqueue target
            push parent scope body
        | _ -> Walk.pushTerms (push parent visible) false t

    let boxed = System.Collections.Generic.HashSet<Ident>()
    // A reassigned function binding must use its canonical sibling cell,
    // not a snapshot of the original closure under a generated alias.
    for name in mutableFunctions do
        boxed.Add name |> ignore
        forUsers users name promote
    let required = System.Collections.Generic.HashSet<C.FunDef>(funComparer)
    let deps = System.Collections.Generic.Stack<C.FunDef>()
    while queued.Count > 0 do
        let name = queued.Dequeue()
        forUsers envUsers name promote
        deps.Push name
        while deps.Count > 0 do
            let target = deps.Pop()
            if required.Add target then
                let info = facts.[target]
                for v in info.Free do
                    if (mutated.Contains v || info.Forward.Contains v) && boxed.Add v then
                        forUsers users v promote
                for callee in info.GroupCalls.[target.Name] do deps.Push info.Group.[callee]

    // Ownership is by binding, not by the first closure encountered. A let
    // under a loop is fresh per iteration; parameters, rest and catch values
    // already exist at their entry and must seed the box with their value.
    let boxes = Dictionary<Ident, Ident>(boxed.Count)
    let mutable mainEntry = []
    let entries = System.Collections.Generic.Dictionary<C.FunDef,C.Stmt list>(funComparer)
    let iterations = System.Collections.Generic.Dictionary<C.Term, C.Stmt list>(termComparer)
    let allocate owner region v init =
        if boxed.Contains v && not (boxes.ContainsKey v) then
            let symbol = gen.FreshRef(Ident.name v + "_box")
            boxes.Add(v, symbol)
            let stmt = C.SLet(symbol, C.EAllocBox(wrapBoxInit v init))
            match owner,region with
            | None,None -> mainEntry <- stmt :: mainEntry
            | Some f,None ->
                match entries.TryGetValue f with
                | true, stmts -> entries.[f] <- stmt :: stmts
                | _ -> entries.Add(f,[stmt])
            | _,Some node ->
                match iterations.TryGetValue node with
                | true, stmts -> iterations.[node] <- stmt :: stmts
                | _ -> iterations.Add(node,[stmt])
    if boxed.Count > 0 then
        let scopes = System.Collections.Generic.Stack<struct (C.FunDef option * C.Term option * C.Term)>()
        let visit owner region t = scopes.Push(struct (owner,region,t))
        visit None None root
        while scopes.Count > 0 do
            let struct (owner,region,t) = scopes.Pop()
            match t with
            | C.TSeq(ss,b) ->
                for s in ss do
                    match s with
                    | C.SLet(v,_) -> allocate owner region v C.EUndefined
                    | _ -> ()
                visit owner region b
            | C.TLetRec(fs,b) ->
                for f in fs do
                    let param v = if boxed.Contains v then allocate (Some f) None v (C.EVar v)
                    List.iter param f.Params
                    Option.iter param f.Rest
                    visit (Some f) None f.Body
                visit owner region b
            | C.TLoop b -> visit owner (Some t) b
            | C.TTry(b,v,h) ->
                if boxed.Contains v then allocate owner (Some t) v (C.EVar v)
                visit owner region b
                visit owner region h
            | _ -> Walk.pushTerms (visit owner region) false t
        for v in boxed do
            if mutableFunctions.Contains v then
                boxes.[v] <- gen.FreshRef(Ident.name v + "_closbox")
            elif not (boxes.ContainsKey v) then allocate None None v (C.EVar v)
    let plan =
        { Escapes = escapes; Facts = facts; MutableFunctions = mutableFunctions
          MainEntry = mainEntry; Entries = entries; Iterations = iterations
          Symbols = HashSet<Ident>(boxes.Values) }
    plan, boxes

// Each sequence frame is one suspended rewrite phase: its yielded child is
// run by the driver, never by invoking a nested enumerator on the CLR stack.
type private RewriteStep =
    | Rewrite of RewriteCtx * C.Term
    | Group of RewriteCtx * C.FunDef list * C.Term
    | WrapPrefix of C.Stmt list
    | SeqRight of RewriteCtx * C.Term
    | JoinSeq of C.Term
    | Resume of System.Collections.Generic.IEnumerator<RewriteStep>

let private enterScope ctx f body =
    match ctx.Plan.Entries.TryGetValue f with
    | true,stmts -> C.TSeq(stmts,body)
    | _ -> body

let private enterRegion ctx node body =
    match ctx.Plan.Iterations.TryGetValue node with
    | true, stmts -> C.TSeq(stmts,body)
    | _ -> body

let private rewriteNonSeqTerm (last: C.Term ref) ctx t : seq<RewriteStep> = seq {
    match t with
    | C.THalt _ | C.TSeq _ | C.TSeqTerm _ -> invalidOp "Expected non-sequential closure conversion term"
    | C.TIfTaggedBool(cond, thn, els) | C.TIfRawBool(cond, thn, els) ->
        let test = rewriteExpr ctx (sibExpr ctx cond)
        yield Rewrite(ctx,thn)
        let yes = last.Value
        yield Rewrite(ctx,els)
        last.Value <-
            match t with
            | C.TIfRawBool _ -> C.TIfRawBool(test,yes,last.Value)
            | _ -> C.TIfTaggedBool(test,yes,last.Value)
    | C.TBlock body ->
        yield Rewrite(ctx,body)
        last.Value <- C.TBlock last.Value
    | C.TLoop body ->
        yield Rewrite(ctx,body)
        last.Value <- C.TLoop(enterRegion ctx t last.Value)
    | C.TBreak(n, vs) -> last.Value <- C.TBreak(n, vs |> List.map (sibExpr ctx >> rewriteExpr ctx))
    | C.TContinue(n, vs) -> last.Value <- C.TContinue(n, vs |> List.map (sibExpr ctx >> rewriteExpr ctx))
    | C.TReturn vs -> last.Value <- C.TReturn(vs |> List.map (sibExpr ctx >> rewriteExpr ctx))
    | C.TThrow(tag, vs) -> last.Value <- C.TThrow(tag, vs |> List.map (sibExpr ctx >> rewriteExpr ctx))
    | C.TTry(body, exnVar, handler) ->
        yield Rewrite(ctx,body)
        let protectedBody = last.Value
        yield Rewrite(ctx,handler)
        last.Value <- C.TTry(protectedBody,exnVar,enterRegion ctx t last.Value)
    | C.TLetRec(funs, body) ->
        // Bind the enclosing closure values once where their environments are
        // available. Nested functions capture the aliases, not another function's
        // slot indices, and neither self nor sibling references allocate copies.
        let outerRefs =
            let names = ctx.SiblingClosureBoxes |> Map.keys |> Set.ofSeq
            let names =
                match ctx.CurrentFunc, ctx.IsEscaping with
                | Some name, true -> Set.add name names
                | _ -> names
            if names.IsEmpty then Set.empty
            else
                funs |> List.fold (fun refs f -> Set.union refs (sibAllFuncAddrsWithin ctx f.Body names))
                    (sibAllFuncAddrsWithin ctx body names)
        let bindings, aliases =
            (([], ctx.ClosureVars), outerRefs)
            ||> Set.fold (fun (bindings, aliases) name ->
                if ctx.BoxedVars.ContainsKey name then bindings, Map.add name name aliases
                else
                    let alias = ctx.Gen.FreshCapturableRef(Ident.name name + "_outer")
                    let closure = functionClosure ctx name |> Option.get
                    C.SLet(alias, closure) :: bindings, Map.add name alias aliases)
        let innerCtx =
            { ctx with
                ClosureVars = aliases
                SiblingClosureBoxes = Map.empty
                PendingSib = composeSib ctx.PendingSib aliases }
        yield Group(innerCtx,funs,body)
        if not bindings.IsEmpty then last.Value <- C.TSeq(bindings,last.Value)
}

/// Handle a TLetRec node.
///
/// Only performs closure conversion on functions that ESCAPE (used as values).
/// Non-escaping functions are left untouched for CoreToCFG inline dispatch.
let private convertLetRec (last: C.Term ref) (ctx: RewriteCtx) (funs: C.FunDef list) (body: C.Term) : seq<RewriteStep> = seq {
    let timer = if traceCCTiming then Some(System.Diagnostics.Stopwatch.StartNew()) else None
    let sample () = funs |> List.truncate 8 |> List.map (fun f -> Ident.toLabel f.Name) |> String.concat ", "
    if traceCCProgress then eprintfn "[cc-progress] phase=start sample=[%s]" (sample ())
    let gen = ctx.Gen
    let closureFuns, otherFuns = List.partition ctx.Plan.Escapes.Contains funs
    let functions =
        match funs with
        | f :: _ when ctx.Functions.IsEmpty -> ctx.Plan.Facts.[f].Group
        | _ -> funs |> List.fold (fun acc f -> Map.add f.Name f acc) ctx.Functions
    let ctx = { ctx with Functions = functions }
    if closureFuns.IsEmpty then
        let rewritten = ResizeArray<C.FunDef>()
        for f in funs do
            let inner = { ctx with CurrentFunc = Some f.Name; IsEscaping = false; EnvVars = Map.empty }
            yield Rewrite(inner,f.Body)
            rewritten.Add({ f with Body = enterScope ctx f last.Value })
        yield Rewrite(ctx,body)
        last.Value <- C.TLetRec(List.ofSeq rewritten,last.Value)
    else
        // Pending aliases only name enclosing groups, so reuse the original
        // sorted graph. Per-node lookups need neither ordering nor persistence.
        let group = ctx.Plan.Facts.[closureFuns.Head]
        let refs = group.GroupCalls
        let escaping = HashSet<Ident>()
        for f in closureFuns do escaping.Add f.Name |> ignore
        let siblingRefs = Dictionary<Ident, Set<Ident>>()
        let mutable boxNames = Set.empty
        for KeyValue(name, edges) in refs do
            if ctx.BoxedVars.ContainsKey name then boxNames <- Set.add name boxNames
            let mutable targets =
                edges |> Set.filter (fun target ->
                    (target <> name || ctx.BoxedVars.ContainsKey target) && escaping.Contains target)
            if not ctx.Plan.MutableFunctions.IsEmpty then
                for v in setTargetsTerm group.Group.[name].Body do
                    if ctx.BoxedVars.ContainsKey v && refs.ContainsKey v then targets <- Set.add v targets
            siblingRefs.Add(name, targets)
            boxNames <- Set.union boxNames targets
        let closureBoxMap =
            boxNames |> Set.fold (fun acc name ->
                let box =
                    match ctx.BoxedVars.TryGetValue name with
                    | true, symbol -> symbol
                    | _ -> gen.FreshRef(Ident.name name + "_closbox")
                Map.add name box acc) Map.empty
        let needed = Dictionary<Ident, Set<Ident>>(siblingRefs.Count)
        for KeyValue(name, f) in group.Group do
            let captures =
                (sibFreeVars ctx f, siblingRefs.[name])
                ||> Set.fold (fun captures target -> Set.add closureBoxMap.[target] captures)
            needed.Add(name, captures)
        propagateCaptures (escaping.Contains >> not) refs needed
        let allNeededFreeVars =
            if ctx.EnvVars.IsEmpty then Set.empty
            else refs |> Map.fold (fun acc name _ -> Set.union acc needed.[name]) Set.empty

        // Extract env-captured variables into locals before the LetRec. This makes
        // them available as EVar to non-escaping functions (which don't have an env
        // parameter and can't use EEnvGet). The SLet is emitted in the enclosing
        // function's scope where the env parameter IS available.
        let envExtractStmts =
            allNeededFreeVars
            |> Set.toList
            |> List.choose (fun v ->
                match Map.tryFind v ctx.EnvVars with
                | Some slot -> Some (C.SLet(v, C.EEnvGet slot))
                | None -> None)
        // Remove extracted vars from EnvVars — they're now locals
        let strippedEnvVars =
            envExtractStmts |> List.fold (fun acc stmt ->
                match stmt with
                | C.SLet(v, _) -> Map.remove v acc
                | _ -> acc) ctx.EnvVars
        let ctx = { ctx with EnvVars = strippedEnvVars }

        let closureVarMap =
            closureFuns |> List.map (fun f ->
                (f.Name, gen.FreshCapturableRef(Ident.name f.Name + "_clos"))) |> Map.ofList
        let contCtx =
            { ctx with
                ClosureVars =
                    closureVarMap |> Map.fold (fun acc name alias ->
                        Map.add name (if ctx.BoxedVars.ContainsKey name then name else alias) acc) ctx.ClosureVars
                SiblingClosureBoxes = Map.empty }
        let withSiblingBoxes name inner =
            let boxes =
                siblingRefs.[name] |> Set.fold (fun acc target -> Map.add target closureBoxMap.[target] acc) Map.empty
            { inner with SiblingClosureBoxes = boxes }

        // Plain siblings use the same boxes through lambda-lifted parameters.
        let rewritten = ResizeArray<C.FunDef>()
        for f in otherFuns do
            let inner =
                { ctx with EnvVars = Map.empty; CurrentFunc = Some f.Name; IsEscaping = false }
                |> withSiblingBoxes f.Name
            yield Rewrite(inner,f.Body)
            rewritten.Add({ f with Body = enterScope inner f last.Value })

        let closures = ResizeArray<C.Stmt>()
        for f in closureFuns do
            let captures = Set.toList needed.[f.Name]
            // An env slot for a boxed capture holds the pointer. Both its
            // original name and its symbol must resolve to that same slot.
            let env =
                (Map.empty, List.indexed captures)
                ||> List.fold (fun env (slot, v) ->
                    let env = Map.add v slot env
                    match ctx.BoxedVars.TryGetValue v with
                    | true, box -> Map.add box slot env
                    | _ -> env)
            let inner =
                { ctx with EnvVars = env; CurrentFunc = Some f.Name; IsEscaping = true }
                |> withSiblingBoxes f.Name
            yield Rewrite(inner,f.Body)
            let conv, pars = withEnvParam f
            // Lambda-lifted calls consume local variables rather than env
            // expressions. Materialize the slots once at function entry.
            let nested = (references f.Body).HasGroup
            let extracts =
                if not nested && otherFuns.IsEmpty && ctx.BoxedVars.Count = 0 &&
                   closureBoxMap.IsEmpty && envExtractStmts.IsEmpty then []
                else env |> Map.toList |> List.map (fun (v,slot) -> C.SLet(v,C.EEnvGet slot))
            let body = enterScope inner f last.Value
            let body = if extracts.IsEmpty then body else C.TSeq(extracts,body)
            // If a lifted helper exposed an implicit outer box, bind its
            // symbol to a trailing slot. All uses are already pointer uses;
            // neither this function nor its nested groups need a second pass.
            let extras =
                if not nested || ctx.Plan.Symbols.Count = 0 then []
                else
                    shallowFreeVarsTerm body
                    |> Set.filter (fun v -> ctx.Plan.Symbols.Contains v && not (List.contains v pars))
                    |> Set.toList
            let layout, body =
                if extras.IsEmpty then captures,body
                else
                    let start = captures.Length
                    let bindings = extras |> List.mapi (fun i v -> C.SLet(v,C.EEnvGet(start+i)))
                    captures @ extras, C.TSeq(bindings,body)
            rewritten.Add({ f with Params = pars; Conv = conv; Body = body })
            closures.Add(C.SLet(closureVarMap.[f.Name], C.EMakeClosure(f.Name, List.map (resolveForCapture contCtx) layout)))

        yield Rewrite(contCtx,body)
        let boxes = closureBoxMap |> Map.toList
        for name,box in boxes do
            closures.Add(C.SStoreBox(C.EVar box, C.EVar closureVarMap.[name]))
        let group = C.TLetRec(List.ofSeq rewritten,C.TSeq(List.ofSeq closures,last.Value))
        let allocations = boxes |> List.map (fun (_,box) -> C.SLet(box,C.EAllocBox C.EUndefined))
        let prefix = envExtractStmts @ allocations
        last.Value <- if prefix.IsEmpty then group else C.TSeq(prefix,group)
    match timer with
    | Some sw when sw.ElapsedMilliseconds >= int64 ccTimingThresholdMs ->
        eprintfn "[cc-timing] total=%dms funs=%d closure=%d other=%d sample=[%s]"
            sw.ElapsedMilliseconds funs.Length closureFuns.Length otherFuns.Length (sample ())
    | _ -> ()
}

let private rewriteTerm ctx t =
    let work = System.Collections.Generic.Stack<RewriteStep>()
    let last = ref t
    work.Push(Rewrite(ctx,t))
    while work.Count > 0 do
        match work.Pop() with
        | Rewrite(ctx,C.THalt e) -> last.Value <- C.THalt(rewriteExpr ctx (sibExpr ctx e))
        | Rewrite(ctx,C.TSeq(ss,b)) ->
            work.Push(WrapPrefix(List.map (fun s -> rewriteStmt ctx (sibStmt ctx s)) ss))
            work.Push(Rewrite(ctx,b))
        | WrapPrefix ss -> last.Value <- C.TSeq(ss,last.Value)
        | Rewrite(ctx,C.TSeqTerm(a,b)) ->
            work.Push(SeqRight(ctx,b))
            work.Push(Rewrite(ctx,a))
        | SeqRight(ctx,b) ->
            work.Push(JoinSeq last.Value)
            work.Push(Rewrite(ctx,b))
        | JoinSeq first -> last.Value <- C.TSeqTerm(first,last.Value)
        | Rewrite(ctx,t) -> work.Push(Resume((rewriteNonSeqTerm last ctx t).GetEnumerator()))
        | Group(ctx,fs,b) -> work.Push(Resume((convertLetRec last ctx fs b).GetEnumerator()))
        | Resume frame as step ->
            if frame.MoveNext() then
                work.Push step
                work.Push frame.Current
            else frame.Dispose()
    last.Value

// ============================================================================
// Entry point
// ============================================================================

// Prove the small closed-unit shape before allocating any of the conversion
// pass's analysis tables. Bindings in the entry and in the function are kept
// separate: an entry local referenced by the function is a capture.
let private tryClosedUnit (m: C.Module) =
    let locals = System.Collections.Generic.HashSet<Ident>()
    let added = System.Collections.Generic.List<Ident>()
    let bind v =
        if locals.Add v then
            added.Add v
            true
        else false
    let rollback mark =
        while added.Count > mark do
            let i = added.Count - 1
            locals.Remove added.[i] |> ignore
            added.RemoveAt i
    let isSelf self v =
        match self with Some name -> name = v | None -> false
    let rec expr depth (self: Ident option) e =
        if depth = 0 then false else
        let nested = expr (depth - 1) self
        match e with
        | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined -> true
        | C.EVar v -> not (isSelf self v) && locals.Contains v
        | C.EPrim(_, xs) | C.EJsPrim(_, xs) | C.ESemanticBuiltin(_, xs)
        | C.EIntrinsic(_, xs) | C.EJsNewArray xs -> List.forall nested xs
        | C.ELoad(_, _, p) | C.EICGet(p, _, _) | C.EJsPropGet(p, _) -> nested p
        | C.EJsPropGetDyn(p, k) -> nested p && nested k
        | C.EJsClosureCall(callee, args) -> nested callee && List.forall nested args
        | C.ECall(C.EFuncAddr name, args) when isSelf self name -> List.forall nested args
        // In particular, never accept function addresses as values, opaque
        // callees, closure operations, or the legacy builtin representation.
        | _ -> false
    let stmt self s =
        let check = expr 256 self
        match s with
        | C.SLet(v, e) -> not (isSelf self v) && check e && bind v
        | C.SSet(v, e) -> not (isSelf self v) && locals.Contains v && check e
        | C.SDo e -> check e
        | C.SStore(_, p, v) | C.SJsPropSet(p, _, v) -> check p && check v
        | C.SJsPropSetDyn(p, k, v) -> check p && check k && check v
        | _ -> false
    let term self root =
        // A straight-line descent needs no return frame. Only a pending sibling
        // can observe a binding after a TSeq ends: restore its entry scope
        // before visiting it. The caller discards the function scope on exit.
        let pending = System.Collections.Generic.Stack<struct (C.Term * int)>()
        let check = expr 256 self
        let mutable current = root
        let mutable valid = true
        let mutable running = true
        let finish accepted =
            if not accepted then valid <- false
            elif pending.Count = 0 then running <- false
            else
                let struct (next, mark) = pending.Pop()
                rollback mark
                current <- next
        while valid && running do
            match current with
            | C.TSeq(stmts, body) ->
                valid <- List.forall (stmt self) stmts
                current <- body
            | C.TSeqTerm(a, b) ->
                pending.Push(struct (b, added.Count))
                current <- a
            | C.TIfTaggedBool(c, a, b) | C.TIfRawBool(c, a, b) ->
                if check c then
                    pending.Push(struct (b, added.Count))
                    current <- a
                else valid <- false
            | C.TBlock body | C.TLoop body -> current <- body
            | C.TBreak(_, xs) | C.TContinue(_, xs) | C.TReturn xs | C.TThrow(_, xs) ->
                finish (List.forall check xs)
            | C.THalt e -> finish (check e)
            | C.TLetRec _ | C.TTry _ -> valid <- false
        valid
    let rec entryPrefix depth t =
        if depth = 0 then false else
        match t with
        | C.TSeq(stmts, body) ->
            (stmts |> List.forall (function C.SLet(v, e) -> expr 256 None e && bind v | _ -> false))
            && entryPrefix (depth - 1) body
        | C.TLetRec([f], continuation) ->
            // Check the closed body with only its parameters in scope.
            let entryLocals = added.ToArray()
            rollback 0
            let closed =
                f.Rest.IsNone
                && List.forall bind f.Params
                && not (locals.Contains f.Name)
                && term (Some f.Name) f.Body
            rollback 0
            for v in entryLocals do bind v |> ignore
            let self = Some f.Name
            let rec directEntry depth t =
                if depth = 0 then false else
                match t with
                | C.TSeq([C.SLet(v, C.ECall(C.EFuncAddr name, args))], C.TReturn [C.EVar result])
                    when name = f.Name && v = result && not (isSelf self v) && not (locals.Contains v) ->
                    List.forall (expr 256 self) args
                | C.TSeq(stmts, body) ->
                    List.forall (stmt self) stmts && directEntry (depth - 1) body
                | C.TReturn [C.ECall(C.EFuncAddr name, args)] when name = f.Name ->
                    List.forall (expr 256 self) args
                | _ -> false
            closed && not (locals.Contains f.Name) && directEntry 256 continuation
        | _ -> false
    match m.Main with
    | C.TLetRec([f], C.THalt(C.EFuncAddr name)) when name = f.Name ->
        // Returning a closed function still needs a closure and its env parameter.
        // No self in scope: even a direct recursive call would need an env argument.
        if f.Rest.IsNone && List.forall bind f.Params && not (locals.Contains name)
           && term None f.Body then
            let conv, pars = withEnvParam f
            let closure = FreshGen().FreshCapturableRef(Ident.name name + "_clos")
            let result = C.TSeq([C.SLet(closure, C.EMakeClosure(name, []))], C.THalt(C.EVar closure))
            ValueSome { C.Main = C.TLetRec([{ f with Conv = conv; Params = pars }], result) }
        else ValueNone
    | _ when entryPrefix 256 m.Main -> ValueSome m
    | _ -> ValueNone

let private convertSlow (m: C.Module) : C.Module =
    // Both module-wide queries are membership tests. Collect them together;
    // per-body assignment sets are only needed for mutable function bindings.
    let names = cc().ModuleFunNames
    let mutated = HashSet<Ident>()
    Walk.iterTerm true (function
        | C.TLetRec(fs, _) -> for f in fs do names.Add f.Name |> ignore
        | C.TSeq(ss, _) ->
            for s in ss do
                match s with C.SSet(v, _) -> mutated.Add v |> ignore | _ -> ()
        | _ -> ()) m.Main
    // Which variables hold raw 64-bit bits that the installed language pack wants
    // tagged through a box (the box value slot is 32-bit). None without a pack hook.
    cc().RawFloatVars <-
        match packRawBoxValueHook with
        | Some hook -> hook.Analyze m.Main
        | None -> Set.empty
    if traceCC && not (Set.isEmpty (cc().RawFloatVars)) then
        eprintfn "[CC-RAWF64] %d raw-f64 vars: %s"
            (Set.count (cc().RawFloatVars))
            ((cc().RawFloatVars) |> Set.toList |> List.truncate 16 |> List.map Ident.toLabel |> String.concat ", ")
    let gen = FreshGen()
    let plan, boxes = planBoxes gen mutated m.Main
    let ctx = {
        BoxedVars = boxes
        EnvVars = Map.empty
        ClosureVars = Map.empty
        Gen = gen
        CurrentFunc = None
        IsEscaping = false
        Plan = plan
        SiblingClosureBoxes = Map.empty
        Functions = Map.empty
        PendingSib = Map.empty
    }
    let rewritten = rewriteTerm ctx m.Main
    let main' = if plan.MainEntry.IsEmpty then rewritten else C.TSeq(plan.MainEntry,rewritten)
    validateNoStaleBoxedAccess boxes plan.Symbols main'
    { C.Module.Main = main' }

let convert (m: C.Module) : C.Module =
    // Most modules do not have a singleton definition at the end of an entry
    // let-prefix; reject them without allocating the proof's local tables.
    let mutable cursor = m.Main
    let mutable depth = 256
    while depth > 0 && (match cursor with C.TSeq _ -> true | _ -> false) do
        match cursor with C.TSeq(_, body) -> cursor <- body | _ -> ()
        depth <- depth - 1
    let candidate =
        depth > 0 && (match cursor with C.TLetRec([_], _) -> true | _ -> false)
    match (if candidate then tryClosedUnit m else ValueNone) with
    | ValueSome converted -> converted
    | ValueNone ->
        try convertSlow m
        finally ConvertThread.Release()
