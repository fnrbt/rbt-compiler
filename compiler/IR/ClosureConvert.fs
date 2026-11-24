/// Closure conversion pass on Core IR
/// Runs between HLToCore and CoreToCFG.
///
/// Handles TLetRec nodes where functions ESCAPE (are used as first-class values).
/// Non-escaping TLetRec functions (only called directly) are left for CoreToCFG's
/// inline dispatch mechanism.
///
/// For escaping functions:
/// - Mutable captured variables are boxed (EAllocBox/ELoadBox/SStoreBox)
/// - Free variables are replaced with EEnvGet in function bodies
/// - env param added before user params, after explicit this when present
/// - EMakeClosure wraps the function with its captures
/// - Call sites become explicit JS, F#, or internal closure-call forms
module Js.IR.ClosureConvert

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
let private simpleEscapingSingletonCache = System.Collections.Generic.Dictionary<struct(Ident * C.Var list), C.FunDef>()
let private termComparer = RefComparer<C.Term>()
let private definedVarsTermCache = System.Collections.Generic.Dictionary<C.Term, Set<C.Var>>(termComparer)
let private freeVarsTermCache = System.Collections.Generic.Dictionary<C.Term, Set<C.Var>>(termComparer)
let private allFuncAddrsTermCache = System.Collections.Generic.Dictionary<C.Term, Set<Ident>>(termComparer)
let private escapingAddrsTermCache = System.Collections.Generic.Dictionary<C.Term, Set<Ident>>(termComparer)
let private setTargetsTermCache = System.Collections.Generic.Dictionary<C.Term, Set<C.Var>>(termComparer)
let private mutatedVarsTermCache = System.Collections.Generic.Dictionary<C.Term, Set<C.Var>>(termComparer)
let private nestedFunAddrsTermCache = System.Collections.Generic.Dictionary<C.Term, Set<Ident>>(termComparer)
let private nonTailCallsInTailCache = System.Collections.Generic.Dictionary<C.Term, Set<Ident>>(termComparer)
let private nonTailCallsNotTailCache = System.Collections.Generic.Dictionary<C.Term, Set<Ident>>(termComparer)
let private seqLetVarsTermCache = System.Collections.Generic.Dictionary<C.Term, Set<C.Var>>(termComparer)
/// The SSet targets of a term that are function names (the names a sibling pre-replacement
/// can rename), and every TLetRec function name of the module being converted.
let private funNameSetTargetsCache = System.Collections.Generic.Dictionary<C.Term, Set<C.Var>>(termComparer)
let mutable private moduleFunNames : Set<Ident> = Set.empty
/// The BoxAccum of the module's top-level scope in the current fixpoint round, and whether
/// that round's term is certain to be discarded once the top-level scope boxes a variable
/// (see `runRound`).
let mutable private rootBoxAccum : System.Collections.Generic.Dictionary<C.Var, C.Var> = null
let mutable private earlyRound = false

let private memoTermSet (cache: System.Collections.Generic.Dictionary<C.Term, Set<'T>>) (term: C.Term) compute =
    match cache.TryGetValue term with
    | true, result -> result
    | false, _ ->
        let result = compute()
        cache.[term] <- result
        result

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

/// Variables (globally unique after CoreUniquify) whose ClosureConvert box must
/// hold a TAGGED value. Set once per `convert`; read at box read/write/alloc sites.
let mutable private rawFloatVars : Set<C.Var> = Set.empty
let private isRawFloatVar (v: C.Var) : bool = Set.contains v rawFloatVars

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

/// Compute free variables in a Core.Expr
let rec private freeVarsExpr (e: C.Expr) : Set<C.Var> =
    match e with
    | C.EVar v -> Set.singleton v
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined -> Set.empty
    | C.EFuncAddr _ | C.EEnvGet _ -> Set.empty
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.ESemanticBuiltin(_, args) | C.EIntrinsic(_, args) ->
        args |> List.fold (fun acc a -> Set.union acc (freeVarsExpr a)) Set.empty
    | C.ELoad(_, _, ptr) | C.EAllocBox ptr | C.ELoadBox ptr -> freeVarsExpr ptr
    | C.EJsPropGet(obj, _) | C.EICGet(obj, _, _) -> freeVarsExpr obj
    | C.EJsPropGetDyn(obj, key) -> Set.union (freeVarsExpr obj) (freeVarsExpr key)
    | C.ECall(f, args) | C.ERuntimeCall(f, args) | C.EJsCall(f, args) | C.EJsClosureCall(f, args) | C.EInternalClosureCall(f, args, _) | C.EPlainClosureCall(f, args, _) ->
        args |> List.fold (fun acc a -> Set.union acc (freeVarsExpr a)) (freeVarsExpr f)
    | C.EMakeClosure(_, caps) -> caps |> List.fold (fun acc e -> Set.union acc (freeVarsExpr e)) Set.empty

let rec private containsEnvGetExpr (e: C.Expr) : bool =
    match e with
    | C.EEnvGet _ -> true
    | C.EVar _ | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined | C.EFuncAddr _ -> false
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.ESemanticBuiltin(_, args) | C.EIntrinsic(_, args) ->
        args |> List.exists containsEnvGetExpr
    | C.ELoad(_, _, ptr) | C.EAllocBox ptr | C.ELoadBox ptr -> containsEnvGetExpr ptr
    | C.EJsPropGet(obj, _) | C.EICGet(obj, _, _) -> containsEnvGetExpr obj
    | C.EJsPropGetDyn(obj, key) -> containsEnvGetExpr obj || containsEnvGetExpr key
    | C.ECall(f, args) | C.ERuntimeCall(f, args) | C.EJsCall(f, args) | C.EJsClosureCall(f, args) | C.EInternalClosureCall(f, args, _) | C.EPlainClosureCall(f, args, _) ->
        containsEnvGetExpr f || (args |> List.exists containsEnvGetExpr)
    | C.EMakeClosure(_, caps) -> caps |> List.exists containsEnvGetExpr

let private containsEnvGetStmt (s: C.Stmt) : bool =
    match s with
    | C.SLet(_, e) | C.SSet(_, e) | C.SDo e -> containsEnvGetExpr e
    | C.SStore(_, ptr, v) -> containsEnvGetExpr ptr || containsEnvGetExpr v
    | C.SJsPropSet(obj, _, v) -> containsEnvGetExpr obj || containsEnvGetExpr v
    | C.SJsPropSetDyn(obj, key, v) -> containsEnvGetExpr obj || containsEnvGetExpr key || containsEnvGetExpr v
    | C.SStoreBox(b, v) -> containsEnvGetExpr b || containsEnvGetExpr v

let rec private containsEnvGetTerm (t: C.Term) : bool =
    match t with
    | C.THalt e -> containsEnvGetExpr e
    | C.TSeq(stmts, term) ->
        (stmts |> List.exists containsEnvGetStmt) || containsEnvGetTerm term
    | C.TSeqTerm(t1, t2) -> containsEnvGetTerm t1 || containsEnvGetTerm t2
    | (C.TIfTaggedBool(cond, thn, els)
    | C.TIfRawBool(cond, thn, els)) as term ->
        containsEnvGetExpr cond || containsEnvGetTerm thn || containsEnvGetTerm els
    | C.TBlock body | C.TLoop body -> containsEnvGetTerm body
    | C.TBreak(_, vs) | C.TContinue(_, vs) | C.TReturn vs | C.TThrow(_, vs) ->
        vs |> List.exists containsEnvGetExpr
    | C.TLetRec(funs, body) ->
        (funs |> List.exists (fun f -> containsEnvGetTerm f.Body)) || containsEnvGetTerm body
    | C.TTry(body, _, handler) -> containsEnvGetTerm body || containsEnvGetTerm handler

let private containsNestedLetRecTerm (t: C.Term) : bool =
    let work = System.Collections.Generic.Stack<C.Term>()
    work.Push(t)
    let mutable found = false
    while not found && work.Count > 0 do
        match work.Pop() with
        | C.THalt _ -> ()
        | C.TSeq(_, term) -> work.Push(term)
        | C.TSeqTerm(t1, t2) ->
            work.Push(t2)
            work.Push(t1)
        | C.TIfTaggedBool(_, thn, els)
        | C.TIfRawBool(_, thn, els) ->
            work.Push(els)
            work.Push(thn)
        | C.TBlock body | C.TLoop body -> work.Push(body)
        | C.TBreak _ | C.TContinue _ | C.TReturn _ | C.TThrow _ -> ()
        | C.TLetRec(funs, body) ->
            found <- true
            work.Push(body)
            for f in funs do work.Push(f.Body)
        | C.TTry(body, _, handler) ->
            work.Push(handler)
            work.Push(body)
    found

let private termNodeCount (t: C.Term) : int =
    let work = System.Collections.Generic.Stack<C.Term>()
    work.Push(t)
    let mutable count = 0
    while work.Count > 0 do
        count <- count + 1
        match work.Pop() with
        | C.THalt _ -> ()
        | C.TSeq(_, term) -> work.Push(term)
        | C.TSeqTerm(t1, t2) ->
            work.Push(t2)
            work.Push(t1)
        | C.TIfTaggedBool(_, thn, els)
        | C.TIfRawBool(_, thn, els) ->
            work.Push(els)
            work.Push(thn)
        | C.TBlock body | C.TLoop body -> work.Push(body)
        | C.TBreak _ | C.TContinue _ | C.TReturn _ | C.TThrow _ -> ()
        | C.TLetRec(funs, body) ->
            work.Push(body)
            for f in funs do work.Push(f.Body)
        | C.TTry(body, _, handler) ->
            work.Push(handler)
            work.Push(body)
    count

let private freeVarsStmt (s: C.Stmt) : Set<C.Var> * Set<C.Var> =
    match s with
    | C.SLet(v, e) -> (freeVarsExpr e, Set.singleton v)
    | C.SSet(v, e) -> (Set.add v (freeVarsExpr e), Set.empty)
    | C.SDo e -> (freeVarsExpr e, Set.empty)
    | C.SStore(_, ptr, v) -> (Set.union (freeVarsExpr ptr) (freeVarsExpr v), Set.empty)
    | C.SJsPropSet(obj, _, v) -> (Set.union (freeVarsExpr obj) (freeVarsExpr v), Set.empty)
    | C.SJsPropSetDyn(obj, key, v) ->
        (Set.unionMany [freeVarsExpr obj; freeVarsExpr key; freeVarsExpr v], Set.empty)
    | C.SStoreBox(b, v) -> (Set.union (freeVarsExpr b) (freeVarsExpr v), Set.empty)

/// Variables defined (via SLet) in a term — used for scope tracking in TSeqTerm.
let rec private definedVarsTerm (t: C.Term) : Set<C.Var> =
    memoTermSet definedVarsTermCache t (fun () ->
        match t with
        | C.TSeq(stmts, term) ->
            let stmtDefs = stmts |> List.fold (fun acc s ->
                match s with C.SLet(v, _) -> Set.add v acc | _ -> acc) Set.empty
            Set.union stmtDefs (definedVarsTerm term)
        | C.TSeqTerm(t1, t2) -> Set.union (definedVarsTerm t1) (definedVarsTerm t2)
        | C.TIfTaggedBool(_, t, e)
        | C.TIfRawBool(_, t, e) -> Set.union (definedVarsTerm t) (definedVarsTerm e)
        | C.TBlock body | C.TLoop body -> definedVarsTerm body
        | C.TLetRec(funs, body) ->
            let funcNames = funs |> List.map (fun f -> f.Name) |> Set.ofList
            Set.union funcNames (definedVarsTerm body)
        | C.TTry(body, exn, handler) ->
            Set.add exn (Set.union (definedVarsTerm body) (definedVarsTerm handler))
        | _ -> Set.empty)

let rec private freeVarsTerm (t: C.Term) : Set<C.Var> =
    memoTermSet freeVarsTermCache t (fun () ->
        match t with
        | C.THalt e -> freeVarsExpr e
        | C.TSeq(stmts, term) ->
            let mutable free = Set.empty
            let mutable bound = Set.empty
            for s in stmts do
                let (sfree, sdefined) = freeVarsStmt s
                free <- Set.union free (setMinus sfree bound)
                bound <- Set.union bound sdefined
            Set.union free (setMinus (freeVarsTerm term) bound)
        | C.TSeqTerm _ ->
            // Iterative processing avoids quadratic recomputation of definedVarsTerm on
            // long cons-shaped sequence chains.
            let parts = ResizeArray<C.Term>()
            let mutable cur = t
            let mutable looping = true
            while looping do
                match cur with
                | C.TSeqTerm(t1, t2) ->
                    parts.Add(t1)
                    cur <- t2
                | _ ->
                    parts.Add(cur)
                    looping <- false
            let mutable free = Set.empty
            let mutable defined = Set.empty
            for part in parts do
                free <- Set.union free (setMinus (freeVarsTerm part) defined)
                defined <- Set.union defined (definedVarsTerm part)
            free
        | C.TIfTaggedBool(cond, thn, els)
        | C.TIfRawBool(cond, thn, els) ->
            Set.unionMany [freeVarsExpr cond; freeVarsTerm thn; freeVarsTerm els]
        | C.TBlock body | C.TLoop body -> freeVarsTerm body
        | C.TBreak(_, vs) | C.TContinue(_, vs) | C.TReturn vs | C.TThrow(_, vs) ->
            vs |> List.fold (fun acc e -> Set.union acc (freeVarsExpr e)) Set.empty
        | C.TLetRec(funs, body) ->
            let funcNameIdents = funs |> List.map (fun f -> f.Name) |> Set.ofList
            let bodyFree = freeVarsTerm body
            let bodyDefined = definedVarsTerm body
            let funsFree =
                funs |> List.fold (fun acc (f: C.FunDef) ->
                    let paramBound = Set.ofList f.Params
                    let restBound = match f.Rest with Some r -> Set.singleton (r) | None -> Set.empty
                    let localBound = Set.unionMany [funcNameIdents; paramBound; restBound]
                    let fv = setMinus (freeVarsTerm f.Body) localBound
                    Set.union acc fv) Set.empty
            Set.union (setMinus bodyFree funcNameIdents) (setMinus funsFree bodyDefined)
        | C.TTry(body, exnVar, handler) ->
            Set.union (freeVarsTerm body) (Set.remove exnVar (freeVarsTerm handler)))

let rec private shallowFreeVarsTerm (t: C.Term) : Set<C.Var> =
    match t with
    | C.THalt e -> freeVarsExpr e
    | C.TSeq(stmts, term) ->
        let mutable free = Set.empty
        let mutable bound = Set.empty
        for s in stmts do
            let (sfree, sdefined) = freeVarsStmt s
            free <- Set.union free (setMinus sfree bound)
            bound <- Set.union bound sdefined
        Set.union free (setMinus (shallowFreeVarsTerm term) bound)
    | C.TSeqTerm _ ->
        let parts = ResizeArray<C.Term>()
        let mutable cur = t
        let mutable looping = true
        while looping do
            match cur with
            | C.TSeqTerm(t1, t2) ->
                parts.Add(t1)
                cur <- t2
            | _ ->
                parts.Add(cur)
                looping <- false
        let mutable free = Set.empty
        let mutable defined = Set.empty
        for part in parts do
            free <- Set.union free (setMinus (shallowFreeVarsTerm part) defined)
            defined <- Set.union defined (definedVarsTerm part)
        free
    | C.TIfTaggedBool(cond, thn, els)
    | C.TIfRawBool(cond, thn, els) ->
        Set.unionMany [freeVarsExpr cond; shallowFreeVarsTerm thn; shallowFreeVarsTerm els]
    | C.TBlock body | C.TLoop body -> shallowFreeVarsTerm body
    | C.TBreak(_, vs) | C.TContinue(_, vs) | C.TReturn vs | C.TThrow(_, vs) ->
        vs |> List.fold (fun acc e -> Set.union acc (freeVarsExpr e)) Set.empty
    | C.TLetRec(funs, body) ->
        let funcNameIdents = funs |> List.map (fun f -> f.Name) |> Set.ofList
        setMinus (shallowFreeVarsTerm body) funcNameIdents
    | C.TTry(body, exnVar, handler) ->
        Set.union (shallowFreeVarsTerm body) (Set.remove exnVar (shallowFreeVarsTerm handler))

/// Compute free variables for each function in a TLetRec group.
/// Do not filter out compiler-generated names here: closure conversion can
/// introduce boxed capture vars that must remain capturable.
let private computeFunFreeVars (funs: C.FunDef list) : Map<Ident, Set<C.Var>> =
    let funcNameIdents = funs |> List.map (fun f -> f.Name) |> Set.ofList
    funs |> List.map (fun f ->
        let paramBound = Set.ofList f.Params
        let restBound = match f.Rest with Some r -> Set.singleton (r) | None -> Set.empty
        let localBound = Set.unionMany [funcNameIdents; paramBound; restBound]
        let rawFv = freeVarsTerm f.Body
        let fv = setMinus rawFv localBound
        (f.Name, fv))
    |> Map.ofList

/// Collect all variables that are targets of SSet in a term
let rec private mutatedVarsTerm (t: C.Term) : Set<C.Var> =
    memoTermSet mutatedVarsTermCache t (fun () ->
        match t with
        | C.THalt _ -> Set.empty
        | C.TSeq(stmts, term) ->
            let stmtMuts =
                stmts |> List.fold (fun acc s ->
                    match s with
                    | C.SSet(v, _) -> Set.add v acc
                    | _ -> acc) Set.empty
            Set.union stmtMuts (mutatedVarsTerm term)
        | C.TSeqTerm _ -> seqTermParts t |> List.fold (fun acc part -> Set.union acc (mutatedVarsTerm part)) Set.empty
        | C.TIfTaggedBool(_, thn, els)
        | C.TIfRawBool(_, thn, els) -> Set.union (mutatedVarsTerm thn) (mutatedVarsTerm els)
        | C.TBlock body | C.TLoop body -> mutatedVarsTerm body
        | C.TBreak _ | C.TContinue _ | C.TReturn _ | C.TThrow _ -> Set.empty
        | C.TLetRec(funs, body) ->
            let funMuts = funs |> List.fold (fun acc f ->
                let paramBound = Set.ofList f.Params
                let restBound = match f.Rest with Some r -> Set.singleton r | None -> Set.empty
                let localBound = Set.union paramBound restBound
                Set.union acc (setMinus (mutatedVarsTerm f.Body) localBound)) Set.empty
            Set.union funMuts (mutatedVarsTerm body)
        | C.TTry(body, _, handler) -> Set.union (mutatedVarsTerm body) (mutatedVarsTerm handler))

// ============================================================================
// Escape analysis: which TLetRec functions are used as values?
// ============================================================================

/// Collect EFuncAddr names that appear in "escaping" positions.
/// A name escapes if EFuncAddr(name) appears anywhere except as the callee in
/// a known direct call form.
let rec private escapingAddrsExpr (e: C.Expr) : Set<Ident> =
    match e with
    | C.ECall(C.EFuncAddr _, args)
    | C.ERuntimeCall(C.EFuncAddr _, args)
    | C.EJsCall(C.EFuncAddr _, args) ->
        // Callee is NOT escaping — but args might contain escaping refs
        args |> List.fold (fun acc a -> Set.union acc (escapingAddrsExpr a)) Set.empty
    | C.EPlainClosureCall(C.EFuncAddr _, args, _) ->
        // F# direct calls are initially represented as EPlainClosureCall so
        // first-class F# function values can use the F# calling convention.
        // A literal EFuncAddr callee is still a direct call, not a value escape.
        args |> List.fold (fun acc a -> Set.union acc (escapingAddrsExpr a)) Set.empty
    | C.EFuncAddr name -> Set.singleton name
    | C.EVar _ | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _
    | C.ENull | C.EUndefined | C.EEnvGet _ -> Set.empty
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.ESemanticBuiltin(_, args) | C.EIntrinsic(_, args) ->
        args |> List.fold (fun acc a -> Set.union acc (escapingAddrsExpr a)) Set.empty
    | C.ELoad(_, _, ptr) | C.EAllocBox ptr | C.ELoadBox ptr -> escapingAddrsExpr ptr
    | C.EJsPropGet(obj, _) | C.EICGet(obj, _, _) -> escapingAddrsExpr obj
    | C.EJsPropGetDyn(obj, key) -> Set.union (escapingAddrsExpr obj) (escapingAddrsExpr key)
    | C.ECall(f, args) ->
        args |> List.fold (fun acc a -> Set.union acc (escapingAddrsExpr a)) (escapingAddrsExpr f)
    | C.ERuntimeCall(f, args) ->
        args |> List.fold (fun acc a -> Set.union acc (escapingAddrsExpr a)) (escapingAddrsExpr f)
    | C.EJsCall(f, args) ->
        args |> List.fold (fun acc a -> Set.union acc (escapingAddrsExpr a)) (escapingAddrsExpr f)
    | C.EJsClosureCall(clo, args) ->
        args |> List.fold (fun acc a -> Set.union acc (escapingAddrsExpr a)) (escapingAddrsExpr clo)
    | C.EInternalClosureCall(clo, args, _) ->
        args |> List.fold (fun acc a -> Set.union acc (escapingAddrsExpr a)) (escapingAddrsExpr clo)
    | C.EPlainClosureCall(clo, args, _) ->
        args |> List.fold (fun acc a -> Set.union acc (escapingAddrsExpr a)) (escapingAddrsExpr clo)
    | C.EMakeClosure(_, caps) ->
        caps |> List.fold (fun acc e -> Set.union acc (escapingAddrsExpr e)) Set.empty

let private escapingAddrsStmt (s: C.Stmt) : Set<Ident> =
    match s with
    | C.SLet(_, e) | C.SSet(_, e) | C.SDo e -> escapingAddrsExpr e
    | C.SStore(_, ptr, v) -> Set.union (escapingAddrsExpr ptr) (escapingAddrsExpr v)
    | C.SJsPropSet(obj, _, v) -> Set.union (escapingAddrsExpr obj) (escapingAddrsExpr v)
    | C.SJsPropSetDyn(obj, key, v) ->
        Set.unionMany [escapingAddrsExpr obj; escapingAddrsExpr key; escapingAddrsExpr v]
    | C.SStoreBox(b, v) -> Set.union (escapingAddrsExpr b) (escapingAddrsExpr v)

let rec private escapingAddrsTerm (t: C.Term) : Set<Ident> =
    memoTermSet escapingAddrsTermCache t (fun () ->
        match t with
        | C.THalt e -> escapingAddrsExpr e
        | C.TSeq(stmts, term) ->
            let ss = stmts |> List.fold (fun acc s -> Set.union acc (escapingAddrsStmt s)) Set.empty
            Set.union ss (escapingAddrsTerm term)
        | C.TSeqTerm _ -> seqTermParts t |> List.fold (fun acc part -> Set.union acc (escapingAddrsTerm part)) Set.empty
        | (C.TIfTaggedBool(cond, thn, els)
          | C.TIfRawBool(cond, thn, els)) as term ->
            Set.unionMany [escapingAddrsExpr cond; escapingAddrsTerm thn; escapingAddrsTerm els]
        | C.TBlock body | C.TLoop body -> escapingAddrsTerm body
        | C.TBreak(_, vs) | C.TContinue(_, vs) | C.TReturn vs | C.TThrow(_, vs) ->
            vs |> List.fold (fun acc e -> Set.union acc (escapingAddrsExpr e)) Set.empty
        | C.TLetRec(funs, body) ->
            let fe = funs |> List.fold (fun acc f -> Set.union acc (escapingAddrsTerm f.Body)) Set.empty
            Set.union fe (escapingAddrsTerm body)
        | C.TTry(body, _, handler) -> Set.union (escapingAddrsTerm body) (escapingAddrsTerm handler))

// ============================================================================
// Non-tail direct call collection
// ============================================================================

/// Collect names that appear in NON-TAIL direct call position.
/// Tail calls (THalt(ECall(EFuncAddr name, ...))) are safe for CoreToCFG inline dispatch.
/// Non-tail calls overwrite the shared return-address variable, breaking recursion.
let rec private nonTailCallAddrsExpr (e: C.Expr) : Set<Ident> =
    match e with
    | C.ECall(C.EFuncAddr name, args) ->
        // ALL ECall(EFuncAddr) in expr position are non-tail (result is used)
        args |> List.fold (fun acc a -> Set.union acc (nonTailCallAddrsExpr a)) (Set.singleton name)
    | C.ERuntimeCall(C.EFuncAddr name, args) ->
        args |> List.fold (fun acc a -> Set.union acc (nonTailCallAddrsExpr a)) (Set.singleton name)
    | C.EJsCall(C.EFuncAddr name, args) ->
        args |> List.fold (fun acc a -> Set.union acc (nonTailCallAddrsExpr a)) (Set.singleton name)
    | C.EPlainClosureCall(C.EFuncAddr name, args, _) ->
        // Same direct-call shape as ECall(EFuncAddr, ...) once closure conversion
        // lowers it, so preserve the non-tail promotion rule for capturable locals.
        args |> List.fold (fun acc a -> Set.union acc (nonTailCallAddrsExpr a)) (Set.singleton name)
    | C.ECall(f, args) ->
        args |> List.fold (fun acc a -> Set.union acc (nonTailCallAddrsExpr a)) (nonTailCallAddrsExpr f)
    | C.ERuntimeCall(f, args) ->
        args |> List.fold (fun acc a -> Set.union acc (nonTailCallAddrsExpr a)) (nonTailCallAddrsExpr f)
    | C.EJsCall(f, args) ->
        args |> List.fold (fun acc a -> Set.union acc (nonTailCallAddrsExpr a)) (nonTailCallAddrsExpr f)
    | C.EJsClosureCall(clo, args) ->
        args |> List.fold (fun acc a -> Set.union acc (nonTailCallAddrsExpr a)) (nonTailCallAddrsExpr clo)
    | C.EInternalClosureCall(clo, args, _) ->
        args |> List.fold (fun acc a -> Set.union acc (nonTailCallAddrsExpr a)) (nonTailCallAddrsExpr clo)
    | C.EPlainClosureCall(clo, args, _) ->
        args |> List.fold (fun acc a -> Set.union acc (nonTailCallAddrsExpr a)) (nonTailCallAddrsExpr clo)
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.ESemanticBuiltin(_, args) | C.EIntrinsic(_, args) ->
        args |> List.fold (fun acc a -> Set.union acc (nonTailCallAddrsExpr a)) Set.empty
    | C.ELoad(_, _, ptr) | C.EAllocBox ptr | C.ELoadBox ptr -> nonTailCallAddrsExpr ptr
    | C.EJsPropGet(obj, _) | C.EICGet(obj, _, _) -> nonTailCallAddrsExpr obj
    | C.EJsPropGetDyn(obj, key) -> Set.union (nonTailCallAddrsExpr obj) (nonTailCallAddrsExpr key)
    | C.EMakeClosure(_, caps) -> caps |> List.fold (fun acc e -> Set.union acc (nonTailCallAddrsExpr e)) Set.empty
    | _ -> Set.empty

let private nonTailCallAddrsStmt (s: C.Stmt) : Set<Ident> =
    match s with
    | C.SLet(_, e) | C.SSet(_, e) | C.SDo e -> nonTailCallAddrsExpr e
    | C.SStore(_, p, v) -> Set.union (nonTailCallAddrsExpr p) (nonTailCallAddrsExpr v)
    | C.SJsPropSet(o, _, v) -> Set.union (nonTailCallAddrsExpr o) (nonTailCallAddrsExpr v)
    | C.SJsPropSetDyn(o, k, v) -> Set.unionMany [nonTailCallAddrsExpr o; nonTailCallAddrsExpr k; nonTailCallAddrsExpr v]
    | C.SStoreBox(b, v) -> Set.union (nonTailCallAddrsExpr b) (nonTailCallAddrsExpr v)

/// `tail`: is this term the last thing its function does? A THalt is a tail call only there. The
/// left of a TSeqTerm runs for its effects and the program goes on; a loop body runs again; a
/// protected body has a handler to return through.
let rec private nonTailCallAddrsTermIn (tail: bool) (t: C.Term) : Set<Ident> =
    memoTermSet (if tail then nonTailCallsInTailCache else nonTailCallsNotTailCache) t (fun () ->
        match t with
        | C.THalt(C.ECall(C.EFuncAddr _, args))
        | C.THalt(C.ERuntimeCall(C.EFuncAddr _, args))
        | C.THalt(C.EPlainClosureCall(C.EFuncAddr _, args, _)) when tail ->
            // Tail call — the callee name is NOT added, only recurse into args
            args |> List.fold (fun acc a -> Set.union acc (nonTailCallAddrsExpr a)) Set.empty
        | C.THalt e -> nonTailCallAddrsExpr e
        | C.TSeq(stmts, term) ->
            let ss = stmts |> List.fold (fun acc s -> Set.union acc (nonTailCallAddrsStmt s)) Set.empty
            Set.union ss (nonTailCallAddrsTermIn tail term)
        | C.TSeqTerm _ ->
            // Every part but the last is in non-tail position.
            let parts = seqTermParts t
            let last = List.length parts - 1
            parts |> List.mapi (fun i part -> nonTailCallAddrsTermIn (tail && i = last) part) |> List.fold Set.union Set.empty
        | (C.TIfTaggedBool(cond, thn, els)
          | C.TIfRawBool(cond, thn, els)) as term ->
            Set.unionMany [nonTailCallAddrsExpr cond; nonTailCallAddrsTermIn tail thn; nonTailCallAddrsTermIn tail els]
        | C.TBlock body -> nonTailCallAddrsTermIn tail body
        | C.TLoop body -> nonTailCallAddrsTermIn false body
        | C.TBreak(_, vs) | C.TContinue(_, vs) | C.TReturn vs | C.TThrow(_, vs) ->
            vs |> List.fold (fun acc e -> Set.union acc (nonTailCallAddrsExpr e)) Set.empty
        | C.TLetRec(funs, body) ->
            let fe = funs |> List.fold (fun acc f -> Set.union acc (nonTailCallAddrsTermIn true f.Body)) Set.empty
            Set.union fe (nonTailCallAddrsTermIn tail body)
        | C.TTry(body, _, handler) -> Set.union (nonTailCallAddrsTermIn false body) (nonTailCallAddrsTermIn false handler))

let private nonTailCallAddrsTerm (t: C.Term) : Set<Ident> = nonTailCallAddrsTermIn true t

// ============================================================================
// Nested function body EFuncAddr collection
// ============================================================================

/// Collect ALL EFuncAddr names from an expression (including call position).
let rec private allFuncAddrsExpr (e: C.Expr) : Set<Ident> =
    match e with
    | C.EFuncAddr name -> Set.singleton name
    | C.EVar _ | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _
    | C.ENull | C.EUndefined | C.EEnvGet _ -> Set.empty
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.ESemanticBuiltin(_, args) | C.EIntrinsic(_, args) ->
        args |> List.fold (fun acc a -> Set.union acc (allFuncAddrsExpr a)) Set.empty
    | C.ELoad(_, _, ptr) | C.EAllocBox ptr | C.ELoadBox ptr -> allFuncAddrsExpr ptr
    | C.EJsPropGet(obj, _) | C.EICGet(obj, _, _) -> allFuncAddrsExpr obj
    | C.EJsPropGetDyn(obj, key) -> Set.union (allFuncAddrsExpr obj) (allFuncAddrsExpr key)
    | C.ECall(f, args) | C.ERuntimeCall(f, args) | C.EJsCall(f, args) | C.EJsClosureCall(f, args) | C.EInternalClosureCall(f, args, _) | C.EPlainClosureCall(f, args, _) ->
        args |> List.fold (fun acc a -> Set.union acc (allFuncAddrsExpr a)) (allFuncAddrsExpr f)
    | C.EMakeClosure(name, caps) ->
        caps |> List.fold (fun acc e -> Set.union acc (allFuncAddrsExpr e)) (Set.singleton name)

let private allFuncAddrsStmt (s: C.Stmt) : Set<Ident> =
    match s with
    | C.SLet(_, e) | C.SSet(_, e) | C.SDo e -> allFuncAddrsExpr e
    | C.SStore(_, ptr, v) -> Set.union (allFuncAddrsExpr ptr) (allFuncAddrsExpr v)
    | C.SJsPropSet(obj, _, v) -> Set.union (allFuncAddrsExpr obj) (allFuncAddrsExpr v)
    | C.SJsPropSetDyn(obj, key, v) ->
        Set.unionMany [allFuncAddrsExpr obj; allFuncAddrsExpr key; allFuncAddrsExpr v]
    | C.SStoreBox(b, v) -> Set.union (allFuncAddrsExpr b) (allFuncAddrsExpr v)

let rec private allFuncAddrsTerm (t: C.Term) : Set<Ident> =
    memoTermSet allFuncAddrsTermCache t (fun () ->
        match t with
        | C.THalt e -> allFuncAddrsExpr e
        | C.TSeq(stmts, term) ->
            let ss = stmts |> List.fold (fun acc s -> Set.union acc (allFuncAddrsStmt s)) Set.empty
            Set.union ss (allFuncAddrsTerm term)
        | C.TSeqTerm _ -> seqTermParts t |> List.fold (fun acc part -> Set.union acc (allFuncAddrsTerm part)) Set.empty
        | (C.TIfTaggedBool(cond, thn, els)
          | C.TIfRawBool(cond, thn, els)) as term ->
            Set.unionMany [allFuncAddrsExpr cond; allFuncAddrsTerm thn; allFuncAddrsTerm els]
        | C.TBlock body | C.TLoop body -> allFuncAddrsTerm body
        | C.TBreak(_, vs) | C.TContinue(_, vs) | C.TReturn vs | C.TThrow(_, vs) ->
            vs |> List.fold (fun acc e -> Set.union acc (allFuncAddrsExpr e)) Set.empty
        | C.TLetRec(funs, body) ->
            let fe = funs |> List.fold (fun acc f -> Set.union acc (allFuncAddrsTerm f.Body)) Set.empty
            Set.union fe (allFuncAddrsTerm body)
        | C.TTry(body, _, handler) -> Set.union (allFuncAddrsTerm body) (allFuncAddrsTerm handler))

/// Every variable assigned by an SSet anywhere in a term, nested function bodies included.
let rec private setTargetsTerm (t: C.Term) : Set<C.Var> =
    memoTermSet setTargetsTermCache t (fun () ->
        let ofStmts stmts = stmts |> List.fold (fun acc s -> match s with C.SSet(v, _) -> Set.add v acc | _ -> acc) Set.empty
        match t with
        | C.TSeq(stmts, term) -> Set.union (ofStmts stmts) (setTargetsTerm term)
        | C.TSeqTerm _ -> seqTermParts t |> List.fold (fun acc part -> Set.union acc (setTargetsTerm part)) Set.empty
        | C.TIfTaggedBool(_, thn, els) | C.TIfRawBool(_, thn, els) -> Set.union (setTargetsTerm thn) (setTargetsTerm els)
        | C.TBlock body | C.TLoop body -> setTargetsTerm body
        | C.THalt _ | C.TBreak _ | C.TContinue _ | C.TReturn _ | C.TThrow _ -> Set.empty
        | C.TLetRec(funs, body) ->
            funs |> List.fold (fun acc f -> Set.union acc (setTargetsTerm f.Body)) (setTargetsTerm body)
        | C.TTry(body, _, handler) -> Set.union (setTargetsTerm body) (setTargetsTerm handler))

/// The variables an SLet defines in a term, outside nested function bodies.
let rec private seqLetVarsTerm (t: C.Term) : Set<C.Var> =
    memoTermSet seqLetVarsTermCache t (fun () ->
        match t with
        | C.TSeq(stmts, term) ->
            stmts |> List.fold (fun a s -> match s with C.SLet(v, _) -> Set.add v a | _ -> a) (seqLetVarsTerm term)
        | C.TSeqTerm _ -> seqTermParts t |> List.fold (fun acc part -> Set.union acc (seqLetVarsTerm part)) Set.empty
        | C.TIfTaggedBool(_, thn, els)
        | C.TIfRawBool(_, thn, els) -> Set.union (seqLetVarsTerm thn) (seqLetVarsTerm els)
        | C.TBlock b | C.TLoop b -> seqLetVarsTerm b
        | C.TLetRec(_, b) -> seqLetVarsTerm b
        | C.TTry(b, _, h) -> Set.union (seqLetVarsTerm b) (seqLetVarsTerm h)
        | _ -> Set.empty)

/// Collect EFuncAddr names that appear inside nested function definition bodies.
/// Functions in nested TLetRec groups may be compiled as separate functions by
/// CoreToCFG, so any EFuncAddr target they reference must be a module-level symbol.
let rec private funcAddrsInNestedFunBodies (t: C.Term) : Set<Ident> =
    memoTermSet nestedFunAddrsTermCache t (fun () ->
        match t with
        | C.TLetRec(funs, body) ->
            let inFunBodies = funs |> List.fold (fun acc f ->
                Set.union acc (allFuncAddrsTerm f.Body)) Set.empty
            Set.union inFunBodies (funcAddrsInNestedFunBodies body)
        | C.TSeq(_, term) -> funcAddrsInNestedFunBodies term
        | C.TSeqTerm _ -> seqTermParts t |> List.fold (fun acc part -> Set.union acc (funcAddrsInNestedFunBodies part)) Set.empty
        | C.TIfTaggedBool(_, thn, els)
        | C.TIfRawBool(_, thn, els) -> Set.union (funcAddrsInNestedFunBodies thn) (funcAddrsInNestedFunBodies els)
        | C.TBlock body | C.TLoop body -> funcAddrsInNestedFunBodies body
        | C.TTry(body, _, handler) -> Set.union (funcAddrsInNestedFunBodies body) (funcAddrsInNestedFunBodies handler)
        | _ -> Set.empty)

// ============================================================================
// Rewriting
// ============================================================================

type private RewriteCtx = {
    /// Variables that have been boxed: original var → box variable
    BoxedVars: Map<C.Var, C.Var>
    /// Variables captured via env slots (inside closure-converted function bodies)
    EnvVars: Map<C.Var, int>
    /// Maps escaping function names to their closure variable (for body continuation)
    ClosureVars: Map<Ident, C.Var>
    Gen: FreshGen
    /// Current function being rewritten (for self-recursion detection)
    CurrentFunc: Ident option
    /// Whether the current function is escaping (has env param)
    IsEscaping: bool
    /// Escaping siblings in the current TLetRec group: name → sorted capture list
    /// Used for within-group calls to escaping siblings
    EscapingSiblingCaptures: Map<Ident, C.Var list>
    /// Mutable accumulator for boxing decisions that propagate across TSeqTerm siblings.
    /// When convertLetRec boxes a variable, it adds to this dictionary so that later
    /// siblings in the same TSeqTerm chain can see the boxing.
    /// Scoped per function body — each function body gets a fresh one.
    BoxAccum: System.Collections.Generic.Dictionary<C.Var, C.Var>
    /// All mutations reachable from the enclosing function body.
    /// Used so that when two sibling TLetRec groups capture the same variable
    /// and one mutates it, both groups see it as needing boxing.
    ScopeMutations: Set<C.Var>
    /// Maps escaping sibling function names to env slot indices that hold boxes
    /// containing the canonical closure object. Used by escaping siblings.
    SiblingClosureBoxSlots: Map<Ident, int>
    /// Maps escaping sibling function names to box variable names.
    /// Used by non-escaping siblings to get the canonical closure via ELoadBox(EVar(box)).
    SiblingClosureBoxVars: Map<Ident, C.Var>
    /// The definition of every function in scope, by name: its declared (pre-conversion) calling
    /// convention, and its name, which states what calls of it return.
    Functions: Map<Ident, C.FunDef>
    /// The sibling pre-replacement (preSibTerm) that applies to every term rewritten under
    /// this context: applied where each expression and statement is rewritten instead of to
    /// the whole term up front (see composeSib).
    PendingSib: Map<Ident, C.Var>
}

/// Resolve a variable for use as a closure capture expression.
/// Returns the box pointer for boxed vars, or the value for non-boxed vars.
/// Uses the current function's context (EnvVars, BoxedVars) to resolve.
let private resolveForCapture (ctx: RewriteCtx) (v: C.Var) : C.Expr =
    match Map.tryFind v ctx.BoxedVars with
    | Some _ ->
        // Boxed var: want the box pointer (not the value inside)
        match Map.tryFind v ctx.EnvVars with
        | Some slot -> C.EEnvGet slot  // env slot holds box pointer
        | None ->
            let boxName = Map.find v ctx.BoxedVars
            match Map.tryFind boxName ctx.EnvVars with
            | Some slot -> C.EEnvGet slot
            | None -> C.EVar boxName
    | None ->
        match Map.tryFind v ctx.EnvVars with
        | Some slot -> C.EEnvGet slot
        | None -> C.EVar v

let private envIdent : C.Var = Ident.closureEnv

/// Closure conversion is where a function acquires its env parameter. The
/// function's declared convention says where it goes (after the receiver, if
/// it has one) and is updated to record that it now has one.
let private withEnvParam (f: C.FunDef) : FunConv * Ident list =
    FunConv.addEnv envIdent f.Conv f.Params

/// The env argument of a call goes where the callee's env parameter is; `conv`
/// is the callee's convention as declared, before conversion.
let private insertEnvArgForConv (conv: FunConv) (args: C.Expr list) =
    FunConv.addEnvArg (C.EVar envIdent) conv args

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

let private insertEnvArg (ctx: RewriteCtx) (name: Ident) (args: C.Expr list) =
    insertEnvArgForConv (declaredConv ctx name) args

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

/// Every (var, box) boxing decision made during the current rewrite round,
/// including inside nested function-body scopes whose BoxAccum is private.
/// Cleared per fixpoint round in `convert`; used only for final validation.
let private allBoxingsThisRound = ResizeArray<C.Var * C.Var>()

let private validateNoStaleBoxedAccess (boxedVars: Map<C.Var, C.Var>) (t: C.Term) : unit =
    if not boxedVars.IsEmpty then
        let boxedSet0 = boxedVars |> Map.toSeq |> Seq.map fst |> Set.ofSeq
        let boxNameSet0 = boxedVars |> Map.toSeq |> Seq.map snd |> Set.ofSeq
        let fail kind v detail =
            failwithf "ClosureConvert invariant failed: stale %s of boxed var '%s'%s" kind (Ident.toLabel v) detail
        let rec validateExpr boxedSet allowBoxInit e =
            match e with
            | C.EVar v when Set.contains v boxedSet && not allowBoxInit -> fail "read" v (sprintf " in expr `%s`" (C.prettyExpr e))
            // A raw-value box's init is `alloc_box(<pack tag>(<initial value>))`;
            // the initial-value read is the same legitimate capture read a bare init is,
            // so thread allowBoxInit through the tagging wrapper.
            | C.ESemanticBuiltin(_, [_]) when (packRawBoxValueHook |> Option.bind (fun hook -> hook.TryUntagged e)).IsSome ->
                let inner = (packRawBoxValueHook |> Option.bind (fun hook -> hook.TryUntagged e)).Value
                validateExpr boxedSet allowBoxInit inner
            | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
            | C.EBuiltin(_, args) | C.ESemanticBuiltin(_, args) | C.EIntrinsic(_, args) | C.EMakeClosure(_, args) ->
                args |> List.iter (validateExpr boxedSet false)
            | C.ELoad(_, _, ptr) | C.EAllocBox ptr | C.ELoadBox ptr -> validateExpr boxedSet false ptr
            | C.EJsPropGet(obj, _) | C.EICGet(obj, _, _) -> validateExpr boxedSet false obj
            | C.EJsPropGetDyn(obj, key) ->
                validateExpr boxedSet false obj
                validateExpr boxedSet false key
            | C.ECall(f, args) | C.ERuntimeCall(f, args) | C.EJsCall(f, args) | C.EJsClosureCall(f, args) | C.EInternalClosureCall(f, args, _) | C.EPlainClosureCall(f, args, _) ->
                validateExpr boxedSet false f
                args |> List.iter (validateExpr boxedSet false)
            | _ -> ()
        let rec validateStmt boxedSet boxNameSet s =
            try
                match s with
                | C.SLet(v, C.EAllocBox init) when Set.contains v boxNameSet ->
                    validateExpr boxedSet true init
                | C.SLet(_, e) -> validateExpr boxedSet false e
                | C.SSet(v, e) ->
                    if Set.contains v boxedSet then fail "write" v (sprintf " in stmt `%s`" (C.prettyStmt s))
                    validateExpr boxedSet false e
                | C.SDo e -> validateExpr boxedSet false e
                | C.SStore(_, ptr, v) -> validateExpr boxedSet false ptr; validateExpr boxedSet false v
                | C.SJsPropSet(obj, _, v) -> validateExpr boxedSet false obj; validateExpr boxedSet false v
                | C.SJsPropSetDyn(obj, key, v) ->
                    validateExpr boxedSet false obj
                    validateExpr boxedSet false key
                    validateExpr boxedSet false v
                | C.SStoreBox(b, v) ->
                    validateExpr boxedSet false b
                    validateExpr boxedSet false v
            with ex ->
                failwithf "%s\nwhile validating stmt `%s`" ex.Message (C.prettyStmt s)
        let rec validateTerm boxedSet boxNameSet t =
            match t with
            | C.THalt e -> validateExpr boxedSet false e
            | C.TSeq(stmts, term) ->
                stmts |> List.iter (validateStmt boxedSet boxNameSet)
                validateTerm boxedSet boxNameSet term
            | C.TSeqTerm(t1, t2) ->
                validateTerm boxedSet boxNameSet t1
                validateTerm boxedSet boxNameSet t2
            | C.TIfTaggedBool(cond, thn, els)
            | C.TIfRawBool(cond, thn, els) ->
                validateExpr boxedSet false cond
                validateTerm boxedSet boxNameSet thn
                validateTerm boxedSet boxNameSet els
            | C.TBlock body | C.TLoop body -> validateTerm boxedSet boxNameSet body
            | C.TBreak(_, vs) | C.TContinue(_, vs) | C.TReturn vs | C.TThrow(_, vs) ->
                vs |> List.iter (validateExpr boxedSet false)
            | C.TLetRec(funs, body) ->
                funs |> List.iter (fun f ->
                    try validateTerm boxedSet boxNameSet f.Body
                    with ex ->
                        failwithf "%s\nin function '%s'" ex.Message (Ident.toLabel f.Name))
                validateTerm boxedSet boxNameSet body
            | C.TTry(body, _, handler) ->
                validateTerm boxedSet boxNameSet body
                validateTerm boxedSet boxNameSet handler
        validateTerm boxedSet0 boxNameSet0 t

let rec private rewriteExpr (ctx: RewriteCtx) (e: C.Expr) : C.Expr =
    match e with
    | C.EVar v ->
        match Map.tryFind v ctx.EnvVars with
        | Some slot ->
            if Map.containsKey v ctx.BoxedVars then wrapBoxLoad v (C.ELoadBox(C.EEnvGet slot))
            else C.EEnvGet slot
        | None ->
            match Map.tryFind v ctx.BoxedVars with
            | Some boxName ->
                match Map.tryFind boxName ctx.EnvVars with
                | Some slot -> wrapBoxLoad v (C.ELoadBox(C.EEnvGet slot))
                | None -> wrapBoxLoad v (C.ELoadBox(C.EVar boxName))
            | None ->
            // EVar for a sibling LetRec function name (e.g., `new Constructor()` compiles
            // via compileExpr producing EVar, not EFuncAddr). Resolve the same way as
            // EFuncAddr in non-call position — return the closure object.
            if ctx.CurrentFunc = Some v && ctx.IsEscaping then
                C.EVar envIdent
            else
            match Map.tryFind v ctx.ClosureVars with
            | Some closVar -> C.EVar closVar
            | None ->
            match Map.tryFind v ctx.SiblingClosureBoxSlots with
            | Some slot when ctx.IsEscaping -> C.ELoadBox(C.EEnvGet slot)
            | _ ->
            match Map.tryFind v ctx.SiblingClosureBoxVars with
            | Some boxVar -> C.ELoadBox(C.EVar boxVar)
            | None ->
            match Map.tryFind v ctx.EscapingSiblingCaptures with
            | Some captures ->
                let captureExprs = captures |> List.map (resolveForCapture ctx)
                C.EMakeClosure(v, captureExprs)
            | None -> e
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined -> e
    // EFuncAddr in non-call position — rewrite to closure variable when escaping
    | C.EFuncAddr name ->
        // Self-reference in value position: env IS the closure for the current function.
        // Without this, EFuncAddr returns a raw code address that segfaults when called
        // via EInternalClosureCall (e.g., passing `next` to a callback: `fn(next)`).
        if ctx.CurrentFunc = Some name && ctx.IsEscaping then
            C.EVar envIdent
        else
        match Map.tryFind name ctx.ClosureVars with
        | Some closVar -> C.EVar closVar
        | None ->
            // Check if sibling closure is available via boxed env slot (escaping context)
            // or via box variable (non-escaping context). This ensures we get the SAME
            // closure object (not a fresh copy) so property mutations are shared.
            match Map.tryFind name ctx.SiblingClosureBoxSlots with
            | Some slot when ctx.IsEscaping -> C.ELoadBox(C.EEnvGet slot)
            | _ ->
            match Map.tryFind name ctx.SiblingClosureBoxVars with
            | Some boxVar -> C.ELoadBox(C.EVar boxVar)
            | None ->
            // Check if target is an escaping sibling — create inline closure
            match Map.tryFind name ctx.EscapingSiblingCaptures with
            | Some captures ->
                let captureExprs = captures |> List.map (resolveForCapture ctx)
                C.EMakeClosure(name, captureExprs)
            | None -> e
    | C.EEnvGet _ -> e
    | C.EPrim(op, args) -> C.EPrim(op, args |> List.map (rewriteExpr ctx))
    | C.EJsPrim(op, args) -> C.EJsPrim(op, args |> List.map (rewriteExpr ctx))
    | C.ELoad(w, k, ptr) -> C.ELoad(w, k, rewriteExpr ctx ptr)
    | C.EJsPropGet(obj, prop) -> C.EJsPropGet(rewriteExpr ctx obj, prop)
    | C.EJsPropGetDyn(obj, key) -> C.EJsPropGetDyn(rewriteExpr ctx obj, rewriteExpr ctx key)
    | C.EJsNewArray elems -> C.EJsNewArray(elems |> List.map (rewriteExpr ctx))
    | C.EICGet(obj, h, ic) -> C.EICGet(rewriteExpr ctx obj, h, ic)
    | C.ECall(f, args) ->
        let args' = args |> List.map (rewriteExpr ctx)
        let result = callResult ctx ValueNone f
        match f with
        | C.EFuncAddr name ->
            // Self-recursive calls — pass env through
            if ctx.CurrentFunc = Some name && ctx.IsEscaping then
                C.ECall(C.EFuncAddr name, insertEnvArg ctx name args')
            else
                // Check if target has a closure variable (body continuation scope)
                match Map.tryFind name ctx.ClosureVars with
                | Some closVar ->
                    C.EInternalClosureCall(C.EVar closVar, args', result)
                | None ->
                    // Check if target is an escaping sibling in the same TLetRec group
                    match Map.tryFind name ctx.EscapingSiblingCaptures with
                    | Some _ when ctx.IsEscaping ->
                        // Escaping sibling call from an escaping function body:
                        // siblings in the group share env layout, so reuse current env
                        // and call target directly instead of synthesizing inline closures.
                        C.ECall(C.EFuncAddr name, insertEnvArg ctx name args')
                    | Some captures ->
                        // Non-escaping context: materialize inline closure for sibling target.
                        let captureExprs = captures |> List.map (resolveForCapture ctx)
                        C.EInternalClosureCall(C.EMakeClosure(name, captureExprs), args', result)
                    | None ->
                        C.ECall(C.EFuncAddr name, args')
        | C.EVar _ ->
            // Opaque compiler-internal callee values use the internal closure-object ABI.
            C.EInternalClosureCall(rewriteExpr ctx f, args', result)
        | C.ELit _ ->
            // Literal callee = raw code address from callIndirect — NOT a closure.
            // Preserve as ECall so it lowers to CallIndirect, not ClosureCall.
            C.ECall(f, args')
        | _ ->
            // Computed compiler-internal callees use the internal closure-object ABI.
            C.EInternalClosureCall(rewriteExpr ctx f, args', result)
    | C.ERuntimeCall(f, args) ->
        C.ERuntimeCall(rewriteExpr ctx f, args |> List.map (rewriteExpr ctx))
    | C.EJsCall(f, args) ->
        let args' = args |> List.map (rewriteExpr ctx)
        match f with
        | C.EFuncAddr name ->
            if ctx.CurrentFunc = Some name && ctx.IsEscaping then
                C.EJsCall(C.EFuncAddr name, insertEnvArg ctx name args')
            else
                match Map.tryFind name ctx.ClosureVars with
                | Some closVar ->
                    C.EJsClosureCall(C.EVar closVar, args')
                | None ->
                    match Map.tryFind name ctx.EscapingSiblingCaptures with
                    | Some _ when ctx.IsEscaping ->
                        C.EJsCall(C.EFuncAddr name, insertEnvArg ctx name args')
                    | Some captures ->
                        let captureExprs = captures |> List.map (resolveForCapture ctx)
                        C.EJsClosureCall(C.EMakeClosure(name, captureExprs), args')
                    | None ->
                        C.EJsCall(C.EFuncAddr name, args')
        | _ ->
            C.EJsClosureCall(rewriteExpr ctx f, args')
    | C.EJsClosureCall(clo, args) ->
        C.EJsClosureCall(rewriteExpr ctx clo, args |> List.map (rewriteExpr ctx))
    | C.EInternalClosureCall(clo, args, result) ->
        C.EInternalClosureCall(rewriteExpr ctx clo, args |> List.map (rewriteExpr ctx), callResult ctx result clo)
    | C.EPlainClosureCall(clo, args, result) ->
        let args' = args |> List.map (rewriteExpr ctx)
        match clo with
        | C.EFuncAddr name ->
            if ctx.CurrentFunc = Some name && ctx.IsEscaping then
                C.ECall(C.EFuncAddr name, insertEnvArg ctx name args')
            else
                match Map.tryFind name ctx.ClosureVars with
                | Some closVar ->
                    C.ECall(C.EFuncAddr name, insertEnvArgExpr ctx name (C.EVar closVar) args')
                | None ->
                    match Map.tryFind name ctx.EscapingSiblingCaptures with
                    | Some _ when ctx.IsEscaping ->
                        C.ECall(C.EFuncAddr name, insertEnvArg ctx name args')
                    | Some captures ->
                        let captureExprs = captures |> List.map (resolveForCapture ctx)
                        namedClosureCall ctx name (C.EMakeClosure(name, captureExprs)) args'
                    | None ->
                        C.ECall(C.EFuncAddr name, args')
        | _ ->
            C.EPlainClosureCall(rewriteExpr ctx clo, args', callResult ctx result clo)
    | C.EBuiltin(name, _) -> legacyBuiltinError "ClosureConvert" name
    | C.ESemanticBuiltin(builtin, args) -> C.ESemanticBuiltin(builtin, args |> List.map (rewriteExpr ctx))
    | C.EIntrinsic(intr, args) -> C.EIntrinsic(intr, args |> List.map (rewriteExpr ctx))
    | C.EMakeClosure(name, caps) -> C.EMakeClosure(name, caps |> List.map (rewriteExpr ctx))
    | C.EAllocBox e -> C.EAllocBox(rewriteExpr ctx e)
    | C.ELoadBox e -> C.ELoadBox(rewriteExpr ctx e)

let private rewriteStmt (ctx: RewriteCtx) (s: C.Stmt) : C.Stmt =
    match s with
    | C.SLet(v, e) ->
        match Map.tryFind v ctx.BoxedVars with
        | Some boxName ->
            // Variable is boxed — store value into the pre-allocated box.
            // Resolve box pointer through EnvVars (inside closure) or EVar (body scope).
            let storeVal = wrapBoxStoreVal v (rewriteExpr ctx e)
            match Map.tryFind v ctx.EnvVars with
            | Some slot -> C.SStoreBox(C.EEnvGet slot, storeVal)
            | None ->
                match Map.tryFind boxName ctx.EnvVars with
                | Some slot -> C.SStoreBox(C.EEnvGet slot, storeVal)
                | None -> C.SStoreBox(C.EVar boxName, storeVal)
        | None -> C.SLet(v, rewriteExpr ctx e)
    | C.SSet(v, e) ->
        let storeVal () = wrapBoxStoreVal v (rewriteExpr ctx e)
        match Map.tryFind v ctx.EnvVars with
        | Some slot -> C.SStoreBox(C.EEnvGet slot, storeVal ())
        | None ->
            match Map.tryFind v ctx.BoxedVars with
            | Some boxName ->
                match Map.tryFind boxName ctx.EnvVars with
                | Some slot -> C.SStoreBox(C.EEnvGet slot, storeVal ())
                | None -> C.SStoreBox(C.EVar boxName, storeVal ())
            | None ->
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

/// Fast-path rewrite for escaping singleton wrappers with no captures/boxes/env state.
/// In this shape, closure conversion only needs to:
/// - rewrite self references to the closure/env object
/// - thread env through self-recursive direct calls
/// - recursively process nested TLetRec groups
/// Everything else can remain structurally unchanged.
/// What a call of `callee` returns in a function whose only function in scope is itself (`selfName`).
let private selfCallResult (selfName: Ident) (stated: ValueKind voption) (callee: C.Expr) : ValueKind voption =
    match stated, callee with
    | ValueNone, (C.EFuncAddr name | C.EVar name) when name = selfName -> Ident.kind selfName
    | _ -> stated

let rec private rewriteSelfOnlyExpr (selfName: Ident) (selfConv: FunConv) (e: C.Expr) : C.Expr =
    match e with
    | C.EVar v when v = selfName -> C.EVar envIdent
    | C.EFuncAddr name when name = selfName -> C.EVar envIdent
    | C.EPrim(op, args) -> C.EPrim(op, args |> List.map (rewriteSelfOnlyExpr selfName selfConv))
    | C.EJsPrim(op, args) -> C.EJsPrim(op, args |> List.map (rewriteSelfOnlyExpr selfName selfConv))
    | C.ELoad(w, k, ptr) -> C.ELoad(w, k, rewriteSelfOnlyExpr selfName selfConv ptr)
    | C.EJsPropGet(obj, prop) -> C.EJsPropGet(rewriteSelfOnlyExpr selfName selfConv obj, prop)
    | C.EJsPropGetDyn(obj, key) -> C.EJsPropGetDyn(rewriteSelfOnlyExpr selfName selfConv obj, rewriteSelfOnlyExpr selfName selfConv key)
    | C.EJsNewArray elems -> C.EJsNewArray(elems |> List.map (rewriteSelfOnlyExpr selfName selfConv))
    | C.EICGet(obj, h, ic) -> C.EICGet(rewriteSelfOnlyExpr selfName selfConv obj, h, ic)
    | C.ECall(C.EFuncAddr name, args) when name = selfName ->
        let args' = args |> List.map (rewriteSelfOnlyExpr selfName selfConv)
        C.ECall(C.EFuncAddr name, insertEnvArgForConv selfConv args')
    | C.EJsCall(C.EFuncAddr name, args) when name = selfName ->
        let args' = args |> List.map (rewriteSelfOnlyExpr selfName selfConv)
        C.EJsCall(C.EFuncAddr name, insertEnvArgForConv selfConv args')
    | C.ECall(f, args) -> C.ECall(rewriteSelfOnlyExpr selfName selfConv f, args |> List.map (rewriteSelfOnlyExpr selfName selfConv))
    | C.ERuntimeCall(f, args) -> C.ERuntimeCall(rewriteSelfOnlyExpr selfName selfConv f, args |> List.map (rewriteSelfOnlyExpr selfName selfConv))
    | C.EJsCall(f, args) -> C.EJsCall(rewriteSelfOnlyExpr selfName selfConv f, args |> List.map (rewriteSelfOnlyExpr selfName selfConv))
    | C.EJsClosureCall(clo, args) ->
        C.EJsClosureCall(rewriteSelfOnlyExpr selfName selfConv clo, args |> List.map (rewriteSelfOnlyExpr selfName selfConv))
    | C.EInternalClosureCall(clo, args, result) ->
        C.EInternalClosureCall(rewriteSelfOnlyExpr selfName selfConv clo, args |> List.map (rewriteSelfOnlyExpr selfName selfConv), selfCallResult selfName result clo)
    | C.EPlainClosureCall(clo, args, result) ->
        let args' = args |> List.map (rewriteSelfOnlyExpr selfName selfConv)
        match clo with
        | C.EFuncAddr name when name = selfName ->
            C.ECall(C.EFuncAddr name, insertEnvArgForConv selfConv args')
        | C.EFuncAddr name ->
            C.ECall(C.EFuncAddr name, args')
        | _ ->
            C.EPlainClosureCall(rewriteSelfOnlyExpr selfName selfConv clo, args', selfCallResult selfName result clo)
    | C.EBuiltin(name, _) -> legacyBuiltinError "ClosureConvert" name
    | C.ESemanticBuiltin(builtin, args) -> C.ESemanticBuiltin(builtin, args |> List.map (rewriteSelfOnlyExpr selfName selfConv))
    | C.EIntrinsic(intr, args) -> C.EIntrinsic(intr, args |> List.map (rewriteSelfOnlyExpr selfName selfConv))
    | C.EMakeClosure(name, caps) -> C.EMakeClosure(name, caps |> List.map (rewriteSelfOnlyExpr selfName selfConv))
    | C.EAllocBox e -> C.EAllocBox(rewriteSelfOnlyExpr selfName selfConv e)
    | C.ELoadBox e -> C.ELoadBox(rewriteSelfOnlyExpr selfName selfConv e)
    | _ -> e

// ============================================================================
// Pre-replacement of EFuncAddr → EVar for outer sibling closures
// ============================================================================

/// Replace EFuncAddr(name) → EVar(closVar) for names in the map.
/// Also converts direct call nodes with EFuncAddr(name) to the matching explicit
/// closure-call form. Runtime calls are raw ABI calls and keep their call form.
/// Reconstructing a
/// sibling closure from the callee's capture list is only valid in scopes where
/// every capture is directly available; nested callers generally only have the
/// closure value itself.
let rec private preSibExpr (ctx: RewriteCtx) (m: Map<Ident, C.Var>) (e: C.Expr) : C.Expr =
    let r = preSibExpr ctx m
    match e with
    | C.EFuncAddr name ->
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

let rec private preSibTerm (ctx: RewriteCtx) (m: Map<Ident, C.Var>) (t: C.Term) : C.Term =
    // A term that names none of the replaced functions (and assigns none of them) is returned
    // as it is: every nested TLetRec of an escaping function re-applies the enclosing map to the
    // rest of the function, which made this quadratic in the number of local functions, and an
    // unchanged term keeps its identity for the memoized analyses above.
    let mentions () =
        let addrs = allFuncAddrsTerm t
        let sets = setTargetsTerm t
        m |> Map.exists (fun name _ -> addrs.Contains name || sets.Contains name)
    if Map.isEmpty m || not (mentions ()) then t
    else
    let re = preSibExpr ctx m
    let rt = preSibTerm ctx m
    match t with
    | C.THalt e -> C.THalt(re e)
    | C.TSeq(stmts, term) -> C.TSeq(List.map (preSibStmt ctx m) stmts, rt term)
    | C.TSeqTerm _ ->
        let parts = ResizeArray<C.Term>()
        let work = System.Collections.Generic.Stack<C.Term>()
        work.Push(t)
        while work.Count > 0 do
            match work.Pop() with
            | C.TSeqTerm(t1, t2) ->
                work.Push(t2)
                work.Push(t1)
            | part ->
                parts.Add(part)

        let rewritten = ResizeArray<C.Term>(parts.Count)
        for part in parts do
            rewritten.Add(rt part)

        let mutable result = rewritten.[rewritten.Count - 1]
        for i = rewritten.Count - 2 downto 0 do
            result <- C.TSeqTerm(rewritten.[i], result)
        result
    | C.TIfTaggedBool(c, th, el) -> C.TIfTaggedBool(re c, rt th, rt el)
    | C.TIfRawBool(c, th, el) -> C.TIfRawBool(re c, rt th, rt el)
    | C.TBlock b -> C.TBlock(rt b)
    | C.TLoop b -> C.TLoop(rt b)
    | C.TBreak(n, vs) -> C.TBreak(n, List.map re vs)
    | C.TContinue(n, vs) -> C.TContinue(n, List.map re vs)
    | C.TReturn vs -> C.TReturn(List.map re vs)
    | C.TThrow(tag, vs) -> C.TThrow(tag, List.map re vs)
    | C.TLetRec(funs, body) ->
        C.TLetRec(funs |> List.map (fun f -> { f with Body = rt f.Body }), rt body)
    | C.TTry(body, exn, handler) -> C.TTry(rt body, exn, rt handler)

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

/// The replacement turns every EFuncAddr of a replaced name into a variable (closure
/// conversion's input has no EMakeClosure), so a set of function names loses those names.
/// Every caller intersects with a small set (a TLetRec group, its escaping siblings), and
/// the term's own set covers everything after it: filter the small set.
let private sibWithin (ctx: RewriteCtx) (names: Set<Ident>) (within: Set<Ident>) : Set<Ident> =
    within |> Set.filter (fun n -> names.Contains n && not (Map.containsKey n ctx.PendingSib))

let private sibAllFuncAddrsWithin (ctx: RewriteCtx) (t: C.Term) within = sibWithin ctx (allFuncAddrsTerm t) within
let private sibEscapingAddrsWithin (ctx: RewriteCtx) (t: C.Term) within = sibWithin ctx (escapingAddrsTerm t) within
let private sibNestedFunAddrsWithin (ctx: RewriteCtx) (t: C.Term) within = sibWithin ctx (funcAddrsInNestedFunBodies t) within
let private sibNonTailCallAddrsWithin (ctx: RewriteCtx) (t: C.Term) within = sibWithin ctx (nonTailCallAddrsTerm t) within

/// An SSet of a replaced name is renamed too. When a term has one, its analyses are taken
/// on the replaced term itself (none seen so far; this keeps them exact).
let private sibRenamesSets (ctx: RewriteCtx) (t: C.Term) : bool =
    not (Map.isEmpty ctx.PendingSib)
    && (memoTermSet funNameSetTargetsCache t (fun () -> setTargetsTerm t |> Set.filter moduleFunNames.Contains)
        |> Set.exists (fun v -> Map.containsKey v ctx.PendingSib))

let private sibMutatedVars (ctx: RewriteCtx) (t: C.Term) : Set<C.Var> =
    if sibRenamesSets ctx t then mutatedVarsTerm (preSibTerm ctx ctx.PendingSib t)
    else mutatedVarsTerm t

/// Each replaced EFuncAddr becomes a use of the closure variable.
let private sibFreeVars (ctx: RewriteCtx) (t: C.Term) : Set<C.Var> =
    if Map.isEmpty ctx.PendingSib then freeVarsTerm t
    elif sibRenamesSets ctx t then freeVarsTerm (preSibTerm ctx ctx.PendingSib t)
    else
        let added =
            allFuncAddrsTerm t |> Seq.choose (fun n -> Map.tryFind n ctx.PendingSib) |> Set.ofSeq
        if added.IsEmpty then freeVarsTerm t else Set.union (freeVarsTerm t) added

let private sibComputeFunFreeVars (ctx: RewriteCtx) (funs: C.FunDef list) : Map<Ident, Set<C.Var>> =
    if Map.isEmpty ctx.PendingSib then computeFunFreeVars funs
    else
        let funcNameIdents = funs |> List.map (fun f -> f.Name) |> Set.ofList
        funs |> List.map (fun f ->
            let paramBound = Set.ofList f.Params
            let restBound = match f.Rest with Some r -> Set.singleton r | None -> Set.empty
            let localBound = Set.unionMany [funcNameIdents; paramBound; restBound]
            (f.Name, setMinus (sibFreeVars ctx f.Body) localBound))
        |> Map.ofList

let rec private rewriteTerm (ctx: RewriteCtx) (t: C.Term) : C.Term =
    match t with
    | C.THalt e -> C.THalt(rewriteExpr ctx (sibExpr ctx e))
    | C.TSeq(stmts, (C.TSeq _ as tail)) ->
        // Statements in the tail can discover a box needed by an earlier
        // prefix, so unwind in the same order as the original recursive walk.
        let prefixes = ResizeArray<_>()
        prefixes.Add(struct (stmts, tail))
        let mutable rest = tail
        let mutable scanning = true
        while scanning do
            match rest with
            | C.TSeq(stmts, tail) ->
                prefixes.Add(struct (stmts, tail))
                rest <- tail
            | _ -> scanning <- false
        let mutable result = rewriteTerm ctx rest
        for i = prefixes.Count - 1 downto 0 do
            let struct (stmts, originalTail) = prefixes.[i]
            result <- rewritePrefixStmts ctx stmts originalTail result
        result
    | C.TSeq(stmts, tail) -> rewritePrefixStmts ctx stmts tail (rewriteTerm ctx tail)
    | _ -> rewriteNonSeqTerm ctx t

and private rewritePrefixStmts ctx stmts term tail =
        let pending =
            [ for kv in ctx.BoxAccum do
                if not (Map.containsKey kv.Key ctx.BoxedVars) then yield kv.Key, kv.Value ]
        if pending.IsEmpty then
            C.TSeq(stmts |> List.map (fun s -> rewriteStmt ctx (sibStmt ctx s)), tail)
        else
            let uses, definitions =
                stmts |> List.fold (fun (uses, definitions) statement ->
                    let reads, binds = freeVarsStmt (sibStmt ctx statement)
                    Set.union uses reads, Set.union definitions binds) (Set.empty, Set.empty)
            // A closure in the tail can box a value initialized by this prefix.
            // Revisit that prefix and tail with the same box, including inside
            // function-body scopes that the module's boxing fixpoint cannot see.
            // Leave tail-local boxes alone, especially per-iteration loop locals.
            let prefixVars = Set.union uses definitions
            let boxes = pending |> List.filter (fun (variable, _) -> Set.contains variable prefixVars)
            if boxes.IsEmpty then
                C.TSeq(stmts |> List.map (fun s -> rewriteStmt ctx (sibStmt ctx s)), tail)
            else
                let boxed = boxes |> List.fold (fun vars (variable, box) -> Map.add variable box vars) ctx.BoxedVars
                let updatedCtx = { ctx with BoxedVars = boxed }
                let allocations =
                    boxes |> List.map (fun (variable, box) ->
                        let initial =
                            if Set.contains variable definitions then C.EUndefined
                            else rewriteExpr ctx (C.EVar variable)
                        C.SLet(box, C.EAllocBox(wrapBoxInit variable initial)))
                let prefix = stmts |> List.map (fun s -> rewriteStmt updatedCtx (sibStmt updatedCtx s))
                C.TSeq(allocations @ prefix, rewriteTerm updatedCtx term)

and private rewriteNonSeqTerm ctx t =
    match t with
    | C.THalt _ | C.TSeq _ -> invalidOp "Expected non-sequential closure conversion term"
    | C.TSeqTerm _ ->
        // Iterative processing of TSeqTerm chains to avoid deep stack growth (200K+ nodes).
        // A later sibling can force boxing for an outer variable used by earlier siblings,
        // so we may need a second pass with the final boxed set for the whole chain.
        let parts = ResizeArray<C.Term>()
        let mutable cur = t
        let mutable looping = true
        while looping do
            match cur with
            | C.TSeqTerm(t1, t2) ->
                parts.Add(t1)
                cur <- t2
            | _ ->
                parts.Add(cur)
                looping <- false

        let hasPendingBoxesAtEntry =
            ctx.BoxAccum
            |> Seq.exists (fun kv -> not (Map.containsKey kv.Key ctx.BoxedVars))

        let rewriteChain (baseCtx: RewriteCtx) : struct (ResizeArray<C.Term> * int) =
            let rewritten = ResizeArray<C.Term>(parts.Count)
            let mutable curCtx = baseCtx
            let mutable lastNewBoxPart = -1
            for part in parts do
                let partIndex = rewritten.Count
                rewritten.Add(rewriteTerm curCtx part)
                if curCtx.BoxAccum.Count > 0 then
                    let mutable newBoxed = curCtx.BoxedVars
                    let mutable anyNew = false
                    for kv in curCtx.BoxAccum do
                        if not (Map.containsKey kv.Key newBoxed) then
                            newBoxed <- Map.add kv.Key kv.Value newBoxed
                            anyNew <- true
                            if not (Map.containsKey kv.Key baseCtx.BoxedVars) then
                                lastNewBoxPart <- partIndex
                    if anyNew then curCtx <- { curCtx with BoxedVars = newBoxed }
            struct (rewritten, lastNewBoxPart)

        let rewritePrefix (baseCtx: RewriteCtx) (count: int) : ResizeArray<C.Term> =
            let rewritten = ResizeArray<C.Term>(count)
            let mutable curCtx = baseCtx
            for i = 0 to count - 1 do
                rewritten.Add(rewriteTerm curCtx parts.[i])
                if curCtx.BoxAccum.Count > 0 then
                    let mutable newBoxed = curCtx.BoxedVars
                    let mutable anyNew = false
                    for kv in curCtx.BoxAccum do
                        if not (Map.containsKey kv.Key newBoxed) then
                            newBoxed <- Map.add kv.Key kv.Value newBoxed
                            anyNew <- true
                    if anyNew then curCtx <- { curCtx with BoxedVars = newBoxed }
            rewritten

        let struct (firstPass, lastNewBoxPart) = rewriteChain ctx
        let newBoxEntries =
            [ for kv in ctx.BoxAccum do
                if not (Map.containsKey kv.Key ctx.BoxedVars) then
                    yield (kv.Key, kv.Value) ]
        let finalParts =
            if newBoxEntries.IsEmpty then
                firstPass
            elif earlyRound && obj.ReferenceEquals(ctx.BoxAccum, rootBoxAccum) then
                // A new box of the top-level scope: this round's term is discarded, and the next
                // round rewrites the original with the box seeded. Rewriting the chain again
                // here only finds boxes that round finds too, and in a chain nested at every
                // local function (the thin DOM install) it was most of the conversion.
                firstPass
            else
                let updatedBoxed =
                    newBoxEntries |> List.fold (fun acc (k, v) -> Map.add k v acc) ctx.BoxedVars
                let updatedCtx = { ctx with BoxedVars = updatedBoxed }
                let rewritePrefixCount =
                    if hasPendingBoxesAtEntry then parts.Count
                    // A box introduced by a later sibling can affect any earlier sibling.
                    // Siblings after the last new box already saw the final boxed context.
                    // The sibling that introduced the box is rewritten too: its first-pass
                    // form allocates the box itself, from the variable's unboxed value, and
                    // the box hoisted below would be shadowed by that second, stale one
                    // (a closure captured `undefined` instead of what the earlier siblings
                    // stored).
                    elif lastNewBoxPart < 0 then 0
                    else lastNewBoxPart + 1
                if rewritePrefixCount = 0 then
                    firstPass
                else
                    let prefix = rewritePrefix updatedCtx rewritePrefixCount
                    let finalParts = ResizeArray<C.Term>(parts.Count)
                    for i = 0 to parts.Count - 1 do
                        if i < rewritePrefixCount then finalParts.Add(prefix.[i])
                        else finalParts.Add(firstPass.[i])
                    finalParts

        let mutable result = finalParts.[finalParts.Count - 1]
        for i = finalParts.Count - 2 downto 0 do
            result <- C.TSeqTerm(finalParts.[i], result)
        if newBoxEntries.IsEmpty then
            result
        else
            let chainDefined =
                parts |> Seq.fold (fun acc part -> Set.union acc (definedVarsTerm part)) Set.empty
            let hoistStmts =
                newBoxEntries |> List.map (fun (origVar, boxName) ->
                    let initExpr =
                        if Set.contains origVar chainDefined then C.EUndefined
                        else rewriteExpr ctx (C.EVar origVar)
                    C.SLet(boxName, C.EAllocBox(wrapBoxInit origVar initExpr)))
            C.TSeq(hoistStmts, result)
    | (C.TIfTaggedBool(cond, thn, els)
      | C.TIfRawBool(cond, thn, els)) as term ->
        let rebuild cond thn els =
            match term with
            | C.TIfRawBool _ -> C.TIfRawBool(cond, thn, els)
            | _ -> C.TIfTaggedBool(cond, thn, els)
        // Track box allocations created inside conditional branches.
        // If a TLetRec inside a branch boxes a variable (adding to BoxAccum),
        // the allocation is conditional — it won't run if the branch is dead.
        // We hoist a "guard" allocation before the branch so the box variable is
        // always defined.  If the branch does run, its allocation overwrites
        // the guard (both closures share the branch-allocated box).
        let savedKeys = System.Collections.Generic.HashSet<_>(ctx.BoxAccum.Keys)
        let thn' = rewriteTerm ctx thn
        // Propagate boxing decisions from then-branch to else-branch context
        // (same pattern as TSeqTerm). Without this, assignments to captured
        // variables in the else branch use unboxed slots while reads elsewhere
        // use boxed slots.
        let elsCtx =
            if ctx.BoxAccum.Count > savedKeys.Count then
                let mutable newBoxed = ctx.BoxedVars
                let mutable anyNew = false
                for kv in ctx.BoxAccum do
                    if not (Map.containsKey kv.Key newBoxed) then
                        newBoxed <- Map.add kv.Key kv.Value newBoxed
                        anyNew <- true
                if anyNew then { ctx with BoxedVars = newBoxed } else ctx
            else ctx
        let els' = rewriteTerm elsCtx els
        let newBoxEntries =
            [ for kv in ctx.BoxAccum do
                if not (savedKeys.Contains kv.Key) then
                    yield (kv.Key, kv.Value) ]
        if newBoxEntries.IsEmpty then
            rebuild (rewriteExpr ctx (sibExpr ctx cond)) thn' els'
        else
            // Re-rewrite both branches with the shared boxed context. Without this,
            // a branch that does not introduce the boxing itself can still emit
            // stale SSet/EVar nodes targeting the pre-boxed variable, while
            // code after the branch reads through the hoisted box.
            let updatedBoxed =
                newBoxEntries |> List.fold (fun acc (k, v) -> Map.add k v acc) ctx.BoxedVars
            let updatedCtx = { ctx with BoxedVars = updatedBoxed }
            let thn'' = rewriteTerm updatedCtx thn
            let els'' = rewriteTerm updatedCtx els
            let branchDefined = Set.union (definedVarsTerm thn) (definedVarsTerm els)
            let hoistStmts = newBoxEntries |> List.map (fun (origVar, boxName) ->
                let initExpr =
                    if Set.contains origVar branchDefined then C.EUndefined
                    else rewriteExpr ctx (C.EVar origVar)
                C.SLet(boxName, C.EAllocBox(wrapBoxInit origVar initExpr)))
            C.TSeq(hoistStmts, rebuild (rewriteExpr updatedCtx (sibExpr updatedCtx cond)) thn'' els'')
    | C.TBlock body ->
        // Track boxing introduced inside a block. Blocks execute exactly once,
        // so any required box allocation can be inserted at the block entry.
        let savedKeys = System.Collections.Generic.HashSet<_>(ctx.BoxAccum.Keys)
        let body' = rewriteTerm ctx body
        let newBoxEntries =
            [ for kv in ctx.BoxAccum do
                if not (savedKeys.Contains kv.Key) then
                    yield (kv.Key, kv.Value) ]
        if newBoxEntries.IsEmpty then
            C.TBlock(body')
        else
            let updatedCtx =
                newBoxEntries |> List.fold (fun c (origVar, boxName) ->
                    { c with BoxedVars = Map.add origVar boxName c.BoxedVars }) ctx
            let body'' = rewriteTerm updatedCtx body
            let blockDefined = definedVarsTerm body
            let blockStmts = newBoxEntries |> List.map (fun (origVar, boxName) ->
                let initExpr =
                    if Set.contains origVar blockDefined then C.EUndefined
                    else rewriteExpr ctx (C.EVar origVar)
                C.SLet(boxName, C.EAllocBox(wrapBoxInit origVar initExpr)))
            C.TBlock(C.TSeq(blockStmts, body''))
    | C.TLoop body ->
        // Track box allocations created inside the loop body.
        let savedKeys = System.Collections.Generic.HashSet<_>(ctx.BoxAccum.Keys)
        let body' = rewriteTerm ctx body
        let newBoxEntries =
            [ for kv in ctx.BoxAccum do
                if not (savedKeys.Contains kv.Key) then
                    yield (kv.Key, kv.Value) ]
        let loopBodyDefs = definedVarsTerm body
        // A variable this body declares that an enclosing construct boxed already (a block, a
        // branch or a sequence that re-rewrote this loop after boxing it, with its allocation at
        // its own entry, outside the loop) still needs a fresh box per iteration: otherwise
        // every closure made in the loop shares the one box and sees the last iteration's value.
        let inheritedLoopLocal =
            [ for KeyValue(origVar, boxName) in ctx.BoxedVars do
                if Set.contains origVar loopBodyDefs then yield (origVar, boxName) ]
        if newBoxEntries.IsEmpty then
            if inheritedLoopLocal.IsEmpty then C.TLoop(body')
            else
                let perIterAllocs = inheritedLoopLocal |> List.map (fun (origVar, boxName) ->
                    C.SLet(boxName, C.EAllocBox(wrapBoxInit origVar C.EUndefined)))
                C.TLoop(C.TSeq(perIterAllocs, body'))
        else
            // Partition: variables defined inside the loop body (block-scoped const/let)
            // need a fresh box per iteration. Variables defined outside (var) get one box
            // hoisted before the loop.
            let (loopLocalEntries, outerEntries) =
                newBoxEntries |> List.partition (fun (origVar, _) -> Set.contains origVar loopBodyDefs)
            let loopLocalEntries =
                loopLocalEntries
                @ (inheritedLoopLocal |> List.filter (fun (v, _) -> not (List.exists (fun (n, _) -> n = v) newBoxEntries)))
            // Re-process body with ALL boxed vars in context
            let updatedCtx =
                newBoxEntries |> List.fold (fun c (origVar, boxName) ->
                    { c with BoxedVars = Map.add origVar boxName c.BoxedVars }) ctx
            let body'' = rewriteTerm updatedCtx body
            // Per-iteration box allocations go at the start of the loop body
            let perIterAllocs = loopLocalEntries |> List.map (fun (origVar, boxName) ->
                C.SLet(boxName, C.EAllocBox(wrapBoxInit origVar C.EUndefined)))
            let bodyWithPerIter =
                if perIterAllocs.IsEmpty then body''
                else C.TSeq(perIterAllocs, body'')
            // Outer box allocations are hoisted before the loop
            let hoistStmts = outerEntries |> List.map (fun (origVar, boxName) ->
                C.SLet(boxName, C.EAllocBox(wrapBoxInit origVar (rewriteExpr ctx (C.EVar origVar)))))
            if hoistStmts.IsEmpty then C.TLoop(bodyWithPerIter)
            else C.TSeq(hoistStmts, C.TLoop(bodyWithPerIter))
    | C.TBreak(n, vs) -> C.TBreak(n, vs |> List.map (sibExpr ctx >> rewriteExpr ctx))
    | C.TContinue(n, vs) -> C.TContinue(n, vs |> List.map (sibExpr ctx >> rewriteExpr ctx))
    | C.TReturn vs -> C.TReturn(vs |> List.map (sibExpr ctx >> rewriteExpr ctx))
    | C.TThrow(tag, vs) -> C.TThrow(tag, vs |> List.map (sibExpr ctx >> rewriteExpr ctx))
    | C.TTry(body, exnVar, handler) ->
        // Track boxing introduced by the try body (e.g., from a LetRec with
        // mutable captured variables). The handler also needs to see this boxing,
        // otherwise it reads stale unboxed copies of variables mutated in the body.
        let savedKeys = System.Collections.Generic.HashSet<_>(ctx.BoxAccum.Keys)
        let body1 = rewriteTerm ctx body
        let newBoxEntries =
            [ for kv in ctx.BoxAccum do
                if not (savedKeys.Contains kv.Key) then
                    yield (kv.Key, kv.Value) ]
        if newBoxEntries.IsEmpty then
            C.TTry(body1, exnVar, rewriteTerm ctx handler)
        else
            // Boxing was introduced inside the try body. Both body and handler
            // need to share the same box variables. Pre-allocate boxes before
            // the TTry and re-rewrite both with the updated context (so
            // convertLetRec won't redundantly re-box, since vars are already
            // in BoxedVars).
            let updatedBoxed = newBoxEntries |> List.fold (fun acc (k, v) -> Map.add k v acc) ctx.BoxedVars
            let updatedCtx = { ctx with BoxedVars = updatedBoxed }
            let body2 = rewriteTerm updatedCtx body
            let handler' = rewriteTerm updatedCtx handler
            let tryDefined = definedVarsTerm body
            let boxStmts = newBoxEntries |> List.map (fun (origVar, boxName) ->
                let initExpr =
                    if Set.contains origVar tryDefined then C.EUndefined
                    else rewriteExpr ctx (C.EVar origVar)
                C.SLet(boxName, C.EAllocBox(wrapBoxInit origVar initExpr)))
            C.TSeq(boxStmts, C.TTry(body2, exnVar, handler'))
    | C.TLetRec(funs, body) ->
        let selfRefBindings, preReplaceMap =
            let m = ctx.ClosureVars
            match ctx.CurrentFunc, ctx.IsEscaping with
            | Some name, true ->
                let selfRef = ctx.Gen.FreshRef(Ident.name name + "_self")
                // Use the closure box to get the canonical self closure, not envIdent.
                // When called from a sibling, envIdent is the CALLER's closure (shared layout)
                // not the callee's own closure object. The box holds the correct identity.
                let selfExpr =
                    match Map.tryFind name ctx.SiblingClosureBoxSlots with
                    | Some slot -> C.ELoadBox(C.EEnvGet slot)
                    | None ->
                        match Map.tryFind name ctx.SiblingClosureBoxVars with
                        | Some boxVar -> C.ELoadBox(C.EVar boxVar)
                        | None -> C.EVar envIdent
                [C.SLet(selfRef, selfExpr)], Map.add name selfRef m
            | _ -> [], m
        let ctx =
            if Map.isEmpty preReplaceMap then ctx
            else { ctx with PendingSib = composeSib ctx.PendingSib preReplaceMap }
        let wrapSelfRef result =
            if List.isEmpty selfRefBindings then result
            else C.TSeq(selfRefBindings, result)
        if Map.isEmpty ctx.EscapingSiblingCaptures then
            wrapSelfRef (convertLetRec ctx funs body)
        else
            // Outer escaping siblings exist. Nested closures may reference them via
            // EFuncAddr, but those functions are closure-converted and need env.
            // Materialize outer sibling closures as local bindings and pre-replace
            // EFuncAddr references so free-var analysis can track them properly.
            let referencedSiblingNames =
                let siblingNames = ctx.EscapingSiblingCaptures |> Map.toSeq |> Seq.map fst |> Set.ofSeq
                let bodyRefs = sibAllFuncAddrsWithin ctx body siblingNames
                let funRefs = funs |> List.fold (fun acc f -> Set.union acc (sibAllFuncAddrsWithin ctx f.Body siblingNames)) Set.empty
                Set.union bodyRefs funRefs
            let neededSiblingCaptures =
                ctx.EscapingSiblingCaptures
                |> Map.toList
                |> List.filter (fun (name, _) -> Set.contains name referencedSiblingNames)

            if List.isEmpty neededSiblingCaptures then
                wrapSelfRef (convertLetRec ctx funs body)
            else
            let siblingInfo =
                neededSiblingCaptures |> List.map (fun (name, captures) ->
                    let closVar = ctx.Gen.FreshCapturableRef(Ident.name name + "_sib")
                    // Prefer loading from sibling closure box (preserves identity) over
                    // creating a fresh EMakeClosure (which produces a different object
                    // whose .prototype lacks methods set on the original).
                    let expr =
                        match Map.tryFind name ctx.SiblingClosureBoxSlots with
                        | Some slot when ctx.IsEscaping ->
                            C.ELoadBox(C.EEnvGet slot)
                        | _ ->
                        match Map.tryFind name ctx.SiblingClosureBoxVars with
                        | Some boxVar ->
                            C.ELoadBox(C.EVar boxVar)
                        | None ->
                            let captureExprs = captures |> List.map (resolveForCapture ctx)
                            C.EMakeClosure(name, captureExprs)
                    (name, closVar, C.SLet(closVar, expr)))
            let nameToVar =
                siblingInfo |> List.fold (fun acc (name, closVar, _) ->
                    Map.add name closVar acc) Map.empty
            let stmts = siblingInfo |> List.map (fun (_, _, stmt) -> stmt)
            // Pre-replace EFuncAddr(sibling) → EVar(closVar) in nested function bodies
            let newClosureVars =
                siblingInfo |> List.fold (fun acc (name, closVar, _) ->
                    Map.add name closVar acc) ctx.ClosureVars
            let newCtx = {
                ctx with
                    ClosureVars = newClosureVars
                    EscapingSiblingCaptures = Map.empty
                    PendingSib = composeSib ctx.PendingSib nameToVar
            }
            wrapSelfRef (C.TSeq(stmts, convertLetRec newCtx funs body))

/// Handle a TLetRec node.
///
/// Only performs closure conversion on functions that ESCAPE (used as values).
/// Non-escaping functions are left untouched for CoreToCFG inline dispatch.
and private convertLetRecWithForced (forcedEscaping: Set<Ident>) (ctx: RewriteCtx) (funs: C.FunDef list) (body: C.Term) : C.Term =
    let ccSw = if traceCCTiming then Some(System.Diagnostics.Stopwatch.StartNew()) else None
    let sampleNames =
        funs
        |> List.truncate 8
        |> List.map (fun f -> Ident.toLabel f.Name)
        |> String.concat ", "
    let markCc phase detail =
        match ccSw with
        | Some _ when not traceCCProgress -> ()
        | Some sw ->
            eprintfn
                "[cc-progress] phase=%s elapsed=%dms funs=%d forced=%d sample=[%s]%s"
                phase
                sw.ElapsedMilliseconds
                funs.Length
                forcedEscaping.Count
                sampleNames
                (if System.String.IsNullOrWhiteSpace detail then "" else " " + detail)
        | None -> ()
    let mutable timeFree = 0L
    let mutable timeEscape = 0L
    let mutable timeCross = 0L
    let mutable timeFixpoint = 0L
    let mutable timeNested = 0L
    let mutable timeResidualProbe = 0L
    let mutable timeRwOther = 0L
    let mutable timeRwClosure = 0L
    let mutable timeRwClosureFirst = 0L
    let mutable timeRwClosureScan = 0L
    let mutable timeRwClosureSecond = 0L
    let mutable rwClosureSecondPasses = 0
    let mutable rwClosureEmergentCaptures = 0
    let mutable timeBody = 0L
    let mutable timeValidate = 0L
    let gen = ctx.Gen
    let funcNames = funs |> List.map (fun f -> f.Name) |> Set.ofList
    markCc "start" ""
    let freeVarsMap =
        let sw = if traceCCTiming then Some(System.Diagnostics.Stopwatch.StartNew()) else None
        let res = sibComputeFunFreeVars ctx funs
        match sw with | Some s -> timeFree <- timeFree + s.ElapsedMilliseconds | None -> ()
        res
    markCc "free-vars" (sprintf "ms=%d" timeFree)
    let funMutationsMap =
        let sw = if traceCCTiming then Some(System.Diagnostics.Stopwatch.StartNew()) else None
        let res =
            funs
            |> List.map (fun f -> (f.Name, sibMutatedVars ctx f.Body))
            |> Map.ofList
        match sw with
        | Some s -> markCc "fun-mutations" (sprintf "ms=%d" s.ElapsedMilliseconds)
        | None -> ()
        res
    let bodyMutations =
        lazy
            let sw = if traceCCTiming then Some(System.Diagnostics.Stopwatch.StartNew()) else None
            let res = sibMutatedVars ctx body
            match sw with
            | Some s -> markCc "body-mutations" (sprintf "ms=%d" s.ElapsedMilliseconds)
            | None -> ()
            res
    // Determine which functions escape (used as first-class values)
    let initialEscaping =
        let sw = if traceCCTiming then Some(System.Diagnostics.Stopwatch.StartNew()) else None
        let funEsc = funs |> List.fold (fun acc f -> Set.union acc (sibEscapingAddrsWithin ctx f.Body funcNames)) Set.empty
        let bodyEsc = sibEscapingAddrsWithin ctx body funcNames
        let result = Set.intersect funcNames (Set.union funEsc bodyEsc)
        if traceCC && not (Set.isEmpty result) then
            let fromFun = Set.intersect funcNames funEsc
            let fromBody = Set.intersect funcNames bodyEsc
            if not (Set.isEmpty fromFun) then
                eprintfn "[CC-ESC] from fun bodies: %s" (fromFun |> Set.toList |> List.map Ident.toLabel |> String.concat ", ")
            if not (Set.isEmpty fromBody) then
                eprintfn "[CC-ESC] from body: %s" (fromBody |> Set.toList |> List.map Ident.toLabel |> String.concat ", ")
        match sw with | Some s -> timeEscape <- timeEscape + s.ElapsedMilliseconds | None -> ()
        Set.union result forcedEscaping
    markCc "initial-escaping" (sprintf "escaping=%d ms=%d" initialEscaping.Count timeEscape)

    // Nested letrecs inside an escaping function can reference outer captures via EnvVars.
    // Those functions must be closure-converted as well; otherwise EEnvGet can appear in
    // function bodies that never receive an env parameter.
    let outerEnvBound =
        if Map.isEmpty ctx.EnvVars then Set.empty
        else ctx.EnvVars |> Map.toSeq |> Seq.map fst |> Set.ofSeq
    let envCapturePromoted =
        if Set.isEmpty outerEnvBound then Set.empty
        else
            funs
            |> List.fold (fun acc f ->
                if Set.contains f.Name initialEscaping then acc
                else
                    let fv = Map.find f.Name freeVarsMap
                    if Set.isEmpty (Set.intersect fv outerEnvBound) then acc
                    else Set.add f.Name acc) Set.empty
    let initialEscaping =
        if Set.isEmpty envCapturePromoted then initialEscaping
        else
            if traceCC then
                eprintfn "[CC] Promoting due to outer-env capture: %s" (envCapturePromoted |> Set.toList |> List.map Ident.toLabel |> String.concat ", ")
            Set.union initialEscaping envCapturePromoted

    // Debug: trace all escaping functions
    if traceCC && not (Set.isEmpty initialEscaping) then
        eprintfn "[CC] LetRec escaping: %s  in group [%s]" (initialEscaping |> Set.toList |> List.map Ident.toLabel |> String.concat ", ") (funcNames |> Set.toList |> List.map Ident.toLabel |> String.concat ", ")
        for name in initialEscaping do
            let fv = Map.find name freeVarsMap
            eprintfn "[CC]   %s free(%d): %s  params: %s" (Ident.toLabel name) (Set.count fv) (fv |> Set.toList |> List.map Ident.toLabel |> String.concat ", ") ((funs |> List.find (fun f -> f.Name = name)).Params |> List.map Ident.toLabel |> String.concat ", ")

    // Promote non-escaping functions that mutate their own captured (free) variables
    // or have nested functions that do. Without this, CoreToCFG would pass the captured
    // variables by value, breaking shared mutable state across function boundaries.
    // Example: IIFE capturing `count` where a nested callback does `count = count - 1`.
    let crossBoundaryPromoted =
        let sw = if traceCCTiming then Some(System.Diagnostics.Stopwatch.StartNew()) else None
        let res =
            funs |> List.fold (fun acc f ->
                if Set.contains f.Name initialEscaping then acc
                else
                    let fv = Map.find f.Name freeVarsMap
                    let bodyMuts = Map.find f.Name funMutationsMap
                    if Set.isEmpty (Set.intersect fv bodyMuts) then acc
                    else Set.add f.Name acc
            ) Set.empty
        match sw with | Some s -> timeCross <- timeCross + s.ElapsedMilliseconds | None -> ()
        res
    let initialEscaping =
        if Set.isEmpty crossBoundaryPromoted then initialEscaping
        else
            if traceCC then
                eprintfn "[CC] Promoting due to cross-boundary mutation: %s" (crossBoundaryPromoted |> Set.toList |> List.map Ident.toLabel |> String.concat ", ")
            Set.union initialEscaping crossBoundaryPromoted

    // Compute which free vars need boxing (captured by escaping functions AND mutated).
    // Iterate to fixed point: promoting a non-escaping function to escaping may introduce
    // new boxed variables, which may require promoting more functions.
    let allMutated =
        lazy
            let funMuts = funs |> List.fold (fun acc f ->
                let paramBound = Set.ofList f.Params
                let restBound = match f.Rest with Some r -> Set.singleton r | None -> Set.empty
                let localBound = Set.union paramBound restBound
                Set.union acc (setMinus (Map.find f.Name funMutationsMap) localBound)) Set.empty
            let localMuts = Set.union funMuts bodyMutations.Value
            // Include mutations from the enclosing scope so that sibling TLetRec groups
            // that capture the same variable both see it as mutated (shared mutable closure).
            Set.union localMuts ctx.ScopeMutations

    let parentBoxedNames = ctx.BoxedVars |> Map.toList |> List.map fst |> Set.ofList

    // An escaping function exposes its mutated captures; a newly boxed name
    // promotes all functions that capture it. Index that reverse relation
    // only if there is a box to propagate, and expand each name once.
    let captureUsers = lazy (
        let users = System.Collections.Generic.Dictionary<Ident, ResizeArray<Ident>>()
        for KeyValue(f, captures) in freeVarsMap do
            for v in captures do
                match users.TryGetValue v with
                | true, names -> names.Add f
                | _ ->
                    let names = ResizeArray()
                    names.Add f
                    users.Add(v, names)
        users)
    let fixpoint (escaping: Set<Ident>) =
        if escaping.IsEmpty && parentBoxedNames.IsEmpty then escaping
        else
            let pending = System.Collections.Generic.Queue<Ident>()
            let seen = System.Collections.Generic.HashSet<Ident>()
            let box v = if seen.Add v then pending.Enqueue v
            let expose name =
                for v in Map.find name freeVarsMap do
                    if allMutated.Value.Contains v then box v
            for v in parentBoxedNames do box v
            for name in escaping do expose name
            let mutable promoted = escaping
            while pending.Count > 0 do
                match captureUsers.Value.TryGetValue(pending.Dequeue()) with
                | true, names ->
                    for name in names do
                        if not (promoted.Contains name) then
                            promoted <- promoted.Add name
                            expose name
                | _ -> ()
            promoted

    let allEscaping =
        let sw = if traceCCTiming then Some(System.Diagnostics.Stopwatch.StartNew()) else None
        let res = fixpoint initialEscaping
        match sw with | Some s -> timeFixpoint <- timeFixpoint + s.ElapsedMilliseconds | None -> ()
        res
    markCc "fixpoint" (sprintf "escaping=%d ms=%d" allEscaping.Count timeFixpoint)

    // Promote non-escaping functions that have NON-TAIL recursive calls AND free vars.
    // CoreToCFG's inline dispatch for capturable functions uses a shared return-address
    // variable per binding. Tail calls (THalt(ECall(...))) work fine — they jump to entry
    // without changing retAddr. But non-tail calls set retAddr then jump; when the callee
    // returns, dispatch uses the OVERWRITTEN retAddr, causing infinite loops.
    // Closure-converting such functions gives them real stack frames per call.
    let nonTailCallsInBodies =
        funs |> List.fold (fun acc f -> Set.union acc (sibNonTailCallAddrsWithin ctx f.Body funcNames)) Set.empty
    let recursivePromoted =
        funs |> List.fold (fun acc f ->
            if Set.contains f.Name allEscaping then acc  // already escaping
            elif Set.isEmpty (Map.find f.Name freeVarsMap) then acc  // no captures, CoreToCFG extracts
            elif not (Set.contains f.Name nonTailCallsInBodies) then acc  // only tail-recursive, safe
            else Set.add f.Name acc) Set.empty
    let allEscaping =
        if Set.isEmpty recursivePromoted then allEscaping
        else
            if traceCC then
                eprintfn "[CC] Promoting non-tail-recursive+capturing to escaping: %s" (recursivePromoted |> Set.toList |> List.map Ident.toLabel |> String.concat ", ")
            Set.union allEscaping recursivePromoted

    // Promote non-escaping capturable functions referenced from nested function bodies.
    // Nested TLetRec functions (in the body or in group function bodies) may be compiled
    // as separate functions by CoreToCFG. If they contain EFuncAddr references to a
    // capturable function in this group, that function must be a module-level symbol.
    // Closure conversion achieves this by making it a proper closure.
    let nestedRefs =
        let sw = if traceCCTiming then Some(System.Diagnostics.Stopwatch.StartNew()) else None
        let bodyRefs = sibNestedFunAddrsWithin ctx body funcNames
        let funBodyRefs = funs |> List.fold (fun acc f -> Set.union acc (sibNestedFunAddrsWithin ctx f.Body funcNames)) Set.empty
        match sw with | Some s -> timeNested <- timeNested + s.ElapsedMilliseconds | None -> ()
        Set.intersect funcNames (Set.union bodyRefs funBodyRefs)
    let allEscaping =
        if Set.isEmpty nestedRefs then allEscaping
        else
            // Start with directly referenced capturable functions
            let mutable promoted = Set.empty
            for f in funs do
                if not (Set.contains f.Name allEscaping)
                   && not (Set.isEmpty (Map.find f.Name freeVarsMap))
                   && Set.contains f.Name nestedRefs then
                    promoted <- Set.add f.Name promoted
            // Transitive closure: if a newly-promoted function's body references another
            // non-escaping capturable in the group via EFuncAddr, promote it too — its
            // body will be compiled separately and needs the callee to be module-level.
            if not (Set.isEmpty promoted) then
                let intraGroupRefs =
                    funs |> List.map (fun f ->
                        (f.Name, sibAllFuncAddrsWithin ctx f.Body funcNames)) |> Map.ofList
                let queue = System.Collections.Generic.Queue<Ident>(Set.union allEscaping promoted)
                while queue.Count > 0 do
                    for callee in Map.find (queue.Dequeue()) intraGroupRefs do
                        if not (allEscaping.Contains callee || promoted.Contains callee)
                           && not (Map.find callee freeVarsMap).IsEmpty then
                            promoted <- promoted.Add callee
                            queue.Enqueue callee
            if Set.isEmpty promoted then allEscaping
            else
                if traceCC then
                    eprintfn "[CC] Promoting due to nested function body reference: %s" (promoted |> Set.toList |> List.map Ident.toLabel |> String.concat ", ")
                fixpoint (Set.union allEscaping promoted)

    let allEscaping =
        if funs.Length <> 1 then allEscaping
        else
            let f = funs.Head
            if Set.contains f.Name allEscaping then allEscaping
            else
                let bodyNodes = termNodeCount f.Body
                if bodyNodes >= 5000 && containsNestedLetRecTerm f.Body then
                    fixpoint (Set.add f.Name allEscaping)
                else allEscaping

    // A function whose rewritten body still contains EEnvGet is not actually
    // lambda-liftable as a plain capture-param function. This usually comes from
    // nested closure/self-box rewriting inside the body. Promote it so closure
    // conversion gives it an env parameter explicitly.
    let residualEnvPromoted =
        let sw = if traceCCTiming then Some(System.Diagnostics.Stopwatch.StartNew()) else None
        let res =
            funs |> List.fold (fun acc f ->
                if Set.contains f.Name allEscaping then acc
                else
                    let probeCtx =
                        { ctx with
                            CurrentFunc = Some f.Name
                            IsEscaping = false
                            BoxAccum = System.Collections.Generic.Dictionary<_,_>()
                            ScopeMutations = Map.find f.Name funMutationsMap }
                    let rewrittenBody = rewriteTerm probeCtx f.Body
                    if containsEnvGetTerm rewrittenBody then Set.add f.Name acc else acc
            ) Set.empty
        match sw with | Some s -> timeResidualProbe <- timeResidualProbe + s.ElapsedMilliseconds | None -> ()
        res
    markCc "residual-probe" (sprintf "promoted=%d ms=%d" residualEnvPromoted.Count timeResidualProbe)
    let allEscaping =
        if Set.isEmpty residualEnvPromoted then allEscaping
        else
            if traceCC then
                eprintfn "[CC] Promoting due to residual env dependency: %s"
                    (residualEnvPromoted |> Set.toList |> List.map Ident.toLabel |> String.concat ", ")
            fixpoint (Set.union allEscaping residualEnvPromoted)

    // All escaping functions need closure conversion — even those with no free vars.
    // Function values in JS must be heap-allocated closure objects (32-bit heap offsets)
    // because object properties use 32-bit tagged values. Raw 64-bit code addresses
    // from EFuncAddr would be truncated when stored as property values.
    let needsClosureConversion = allEscaping

    // If no functions need closure conversion, just recurse into bodies for nested TLetRec
    if Set.isEmpty needsClosureConversion then
        markCc "rewrite-nonclosure-start" ""
        let funs' = funs |> List.map (fun f ->
            { f with Body = rewriteTerm { ctx with BoxAccum = System.Collections.Generic.Dictionary<_,_>(); ScopeMutations = Map.find f.Name funMutationsMap } f.Body })
        markCc "rewrite-nonclosure-done" ""
        let residualEnvPromoted =
            funs'
            |> List.choose (fun f -> if containsEnvGetTerm f.Body then Some f.Name else None)
            |> Set.ofList
        if not (Set.isEmpty residualEnvPromoted) then
            if traceCC then
                eprintfn "[CC] Promoting non-escaping group due to residual env dependency: %s"
                    (residualEnvPromoted |> Set.toList |> List.map Ident.toLabel |> String.concat ", ")
            convertLetRecWithForced (Set.union forcedEscaping residualEnvPromoted) ctx funs body
        else
            let body' = rewriteTerm ctx body
            C.TLetRec(funs', body')
    else
        // Split functions into three categories:
        // 1. closureFuns: escaping + has free vars → full closure conversion
        // 2. escapingNoCapture: escaping + no free vars → leave as-is in TLetRec
        // 3. nonEscapingFuns: not escaping → leave as-is in TLetRec
        let closureFuns = funs |> List.filter (fun f -> Set.contains f.Name needsClosureConversion)
        let otherFuns = funs |> List.filter (fun f -> not (Set.contains f.Name needsClosureConversion))
        markCc "closure-classified" (sprintf "escaping=%d closure=%d other=%d" needsClosureConversion.Count closureFuns.Length otherFuns.Length)
        // Recompute free vars for closure-needing functions
        let closureFreeVars =
            needsClosureConversion |> Set.fold (fun acc name ->
                Set.union acc (Map.find name freeVarsMap)) Set.empty

        // Also collect free vars of non-escaping functions that may need env-captured vars
        // (e.g., for creating inline closures when calling escaping siblings)
        let otherFreeVars =
            funs |> List.fold (fun acc f ->
                if Set.contains f.Name needsClosureConversion then acc
                else Set.union acc (Map.find f.Name freeVarsMap)) Set.empty
        let allNeededFreeVars = Set.union closureFreeVars otherFreeVars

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

        // Variables defined in the body continuation that are also captured by
        // escaping functions need boxing. Closures are created BEFORE the body
        // runs (so captured values are visible to export assignments), but
        // body-defined variables haven't been set yet at closure creation time.
        // Boxing captures the box pointer (allocated before), and the body
        // stores into the box, making the value visible to the closure.
        let bodyDefinedVars = seqLetVarsTerm body
        let bodyDefinedCaptured = Set.intersect closureFreeVars bodyDefinedVars
        let needsBoxing =
            Set.union
                (Set.intersect closureFreeVars allMutated.Value)
                bodyDefinedCaptured
            |> Set.filter (fun v -> not (Map.containsKey v ctx.BoxedVars))
        if traceCC && not (Set.isEmpty needsBoxing) then
            eprintfn "[CC-BOX] boxing %d vars for group [%s]: %s" (Set.count needsBoxing) (funcNames |> Set.toList |> List.map Ident.toLabel |> String.concat ", " |> fun s -> if s.Length > 80 then s.[..80] + "..." else s) (needsBoxing |> Set.toList |> List.map Ident.toLabel |> String.concat ", ")
        // Allocate boxes for mutable captured variables
        let newBoxedVars =
            needsBoxing |> Set.fold (fun acc v ->
                let boxName = gen.FreshRef(Ident.name v + "_box")
                // Record in BoxAccum so sibling TLetRec groups (via TSeqTerm) see this boxing
                ctx.BoxAccum.[v] <- boxName
                // Record globally so the end-of-convert validation covers vars boxed
                // inside nested function-body scopes (whose BoxAccum is scoped).
                allBoxingsThisRound.Add((v, boxName))
                Map.add v boxName acc) Map.empty
        let allBoxedVars = Map.foldBack Map.add newBoxedVars ctx.BoxedVars

        // Build closure variables only for functions that need closure conversion
        let closureVarMap =
            closureFuns |> List.map (fun f ->
                (f.Name, gen.FreshCapturableRef(Ident.name f.Name + "_clos"))) |> Map.ofList

        // Allocate boxes for each escaping function's closure so siblings (both escaping
        // and non-escaping) can share the SAME closure object identity (not fresh copies).
        // This is critical: Foo.prototype.bar = 42 must be visible from new Foo() inside make().
        let closureBoxMap =
            let escapingNames = closureFuns |> List.map (fun f -> f.Name) |> Set.ofList
            // Check if any function references an escaping sibling
            let hasEscapingSiblingRef =
                funs |> List.exists (fun f ->
                    let otherEscaping = Set.remove f.Name escapingNames
                    let refs = sibAllFuncAddrsWithin ctx f.Body otherEscaping
                    not (Set.isEmpty refs))
            if hasEscapingSiblingRef then
                closureFuns |> List.map (fun f ->
                    (f.Name, gen.FreshRef(Ident.name f.Name + "_closbox"))) |> Map.ofList
            else Map.empty

        // All escaping functions in the group share the same env layout (union of free vars).
        // This is critical: when function A calls sibling B, A needs B's captures in scope.
        let sharedCaptureList0 =
            let baseCaps = Set.toList closureFreeVars |> List.sort
            // Append closure boxes to the shared capture list so siblings can access them
            let boxCaps = closureBoxMap |> Map.toList |> List.map snd |> List.sort
            baseCaps @ boxCaps

        // Build mapping from sibling function names to their box's env slot index
        let siblingClosureBoxSlots =
            if closureBoxMap.IsEmpty then Map.empty
            else
                let slots = System.Collections.Generic.Dictionary<Ident, int>()
                sharedCaptureList0 |> List.iteri (fun i v -> slots.TryAdd(v, i) |> ignore)
                closureBoxMap |> Map.map (fun _ boxName -> slots.[boxName])

        // Build escaping sibling captures map — all siblings share same capture list
        let escapingSiblingCaptures =
            closureFuns |> List.map (fun f ->
                (f.Name, sharedCaptureList0)) |> Map.ofList

        // The declared convention of every function of this group, for every
        // scope that can name one: the function bodies and the body continuation.
        let functions =
            funs |> List.fold (fun acc (f: C.FunDef) -> Map.add f.Name f acc) ctx.Functions

        // Context for body continuation: has closure vars for closure-needing functions
        let contCtx = {
            ctx with
                Functions = functions
                BoxedVars = allBoxedVars
                ClosureVars = Map.foldBack Map.add closureVarMap ctx.ClosureVars
                EscapingSiblingCaptures = Map.empty
                SiblingClosureBoxSlots = Map.empty
        }

        // Context for function bodies
        let bodyCtx = {
            ctx with
                BoxedVars = allBoxedVars
                ClosureVars = ctx.ClosureVars
                EscapingSiblingCaptures = escapingSiblingCaptures
                SiblingClosureBoxSlots = siblingClosureBoxSlots
                SiblingClosureBoxVars = closureBoxMap
                Functions = functions
        }

        // Rewrite "other" function bodies (non-escaping + escaping-no-capture)
        // Use allBoxedVars (not filtered by fv) because non-escaping functions may create
        // inline closures for escaping siblings that need boxed var pointers as captures.
        let rwOther =
            let sw = if traceCCTiming then Some(System.Diagnostics.Stopwatch.StartNew()) else None
            let res =
                otherFuns |> List.map (fun f ->
                    let funCtx =
                        { bodyCtx with EnvVars = Map.empty; BoxedVars = allBoxedVars; CurrentFunc = Some f.Name; IsEscaping = false; BoxAccum = System.Collections.Generic.Dictionary<_,_>(); ScopeMutations = Map.find f.Name funMutationsMap }
                    let body = rewriteTerm funCtx f.Body
                    { f with Body = body })
            match sw with | Some s -> timeRwOther <- timeRwOther + s.ElapsedMilliseconds | None -> ()
            res

        let residualEnvPromoted =
            rwOther
            |> List.choose (fun f -> if containsEnvGetTerm f.Body then Some f.Name else None)
            |> Set.ofList
        if not (Set.isEmpty residualEnvPromoted) then
            if traceCC then
                eprintfn "[CC] Promoting due to residual env dependency: %s"
                    (residualEnvPromoted |> Set.toList |> List.map Ident.toLabel |> String.concat ", ")
            convertLetRecWithForced (Set.union forcedEscaping residualEnvPromoted) ctx funs body
        else

            // Shared env layout for all escaping functions in the group.
            // Add aliases for generated box symbols so both `x` and `x_box_N`
            // resolve to the same env slot when x is boxed.
            let mkSharedEnvVars (captureList: C.Var list) =
                captureList
                |> List.mapi (fun i v ->
                    let aliases =
                        match Map.tryFind v allBoxedVars with
                        | Some boxName -> [v; boxName]
                        | None -> [v]
                    (i, aliases))
                |> List.fold (fun acc (i, aliases) ->
                    aliases |> List.fold (fun m name -> Map.add name i m) acc
                ) Map.empty

            let rewriteClosureWithCaptures (captureList: C.Var list) =
                let sharedEnvVars = mkSharedEnvVars captureList
                // Nested groups can introduce boxing after an earlier assignment.
                // The expression-only fast path cannot propagate those decisions.
                let simpleSelfOnly =
                    closureFuns.Length = 1
                    && otherFuns.IsEmpty
                    && not (containsNestedLetRecTerm closureFuns.Head.Body)
                    && Map.isEmpty allBoxedVars
                    && closureBoxMap.IsEmpty
                    && envExtractStmts.IsEmpty
                let simpleCacheable =
                    simpleSelfOnly
                    && Map.isEmpty ctx.EnvVars
                    && Map.isEmpty allBoxedVars
                    && Map.isEmpty ctx.ClosureVars
                    && Map.isEmpty ctx.EscapingSiblingCaptures
                    && Map.isEmpty ctx.SiblingClosureBoxSlots
                    && Map.isEmpty ctx.SiblingClosureBoxVars
                closureFuns |> List.map (fun f ->
                    let funRewriteSw =
                        if traceCCTiming then Some(System.Diagnostics.Stopwatch.StartNew()) else None
                    let finishRewrite mode (bodyBefore: C.Term) (result: C.FunDef) =
                        match funRewriteSw with
                        | Some sw when sw.ElapsedMilliseconds >= int64 ccTimingThresholdMs ->
                            eprintfn
                                "[cc-rewrite-fun] name=%s mode=%s ms=%d bodyNodes=%d env=%d caps=%d boxed=%d"
                                (Ident.toLabel f.Name)
                                mode
                                sw.ElapsedMilliseconds
                                (termNodeCount bodyBefore)
                                sharedEnvVars.Count
                                captureList.Length
                                allBoxedVars.Count
                        | _ -> ()
                        result
                    let newConv, newParams = withEnvParam f
                    let funCtx =
                        { bodyCtx with EnvVars = sharedEnvVars; BoxedVars = allBoxedVars; CurrentFunc = Some f.Name; IsEscaping = true; EscapingSiblingCaptures = Map.empty; BoxAccum = System.Collections.Generic.Dictionary<_,_>(); ScopeMutations = Map.find f.Name funMutationsMap }
                    let rec rewriteFastExpr (e: C.Expr) : C.Expr =
                        match e with
                        | C.EVar v ->
                            match Map.tryFind v sharedEnvVars with
                            | Some slot -> C.EEnvGet slot
                            | None when v = f.Name -> C.EVar envIdent
                            | None -> e
                        | C.EFuncAddr name when name = f.Name -> C.EVar envIdent
                        | C.EPrim(op, args) -> C.EPrim(op, args |> List.map rewriteFastExpr)
                        | C.EJsPrim(op, args) -> C.EJsPrim(op, args |> List.map rewriteFastExpr)
                        | C.ELoad(w, k, ptr) -> C.ELoad(w, k, rewriteFastExpr ptr)
                        | C.EJsPropGet(obj, prop) -> C.EJsPropGet(rewriteFastExpr obj, prop)
                        | C.EJsPropGetDyn(obj, key) -> C.EJsPropGetDyn(rewriteFastExpr obj, rewriteFastExpr key)
                        | C.EJsNewArray elems -> C.EJsNewArray(elems |> List.map rewriteFastExpr)
                        | C.EICGet(obj, h, ic) -> C.EICGet(rewriteFastExpr obj, h, ic)
                        | C.ECall(callee, args) ->
                            let args' = args |> List.map rewriteFastExpr
                            match callee with
                            | C.EFuncAddr name when name = f.Name ->
                                C.ECall(C.EFuncAddr name, insertEnvArgForConv f.Conv args')
                            | C.EFuncAddr name ->
                                C.ECall(C.EFuncAddr name, args')
                            | C.ELit _ ->
                                C.ECall(callee, args')
                            | _ ->
                                C.EInternalClosureCall(rewriteFastExpr callee, args', callResult funCtx ValueNone callee)
                        | C.ERuntimeCall(callee, args) ->
                            C.ERuntimeCall(rewriteFastExpr callee, args |> List.map rewriteFastExpr)
                        | C.EJsCall(callee, args) ->
                            let args' = args |> List.map rewriteFastExpr
                            match callee with
                            | C.EFuncAddr name when name = f.Name ->
                                C.EJsCall(C.EFuncAddr name, insertEnvArgForConv f.Conv args')
                            | C.EFuncAddr name ->
                                C.EJsCall(C.EFuncAddr name, args')
                            | _ ->
                                C.EJsClosureCall(rewriteFastExpr callee, args')
                        | C.EJsClosureCall(clo, args) -> C.EJsClosureCall(rewriteFastExpr clo, args |> List.map rewriteFastExpr)
                        | C.EInternalClosureCall(clo, args, result) ->
                            C.EInternalClosureCall(rewriteFastExpr clo, args |> List.map rewriteFastExpr, callResult funCtx result clo)
                        | C.EPlainClosureCall(clo, args, result) ->
                            let args' = args |> List.map rewriteFastExpr
                            match clo with
                            | C.EFuncAddr name when name = f.Name ->
                                C.ECall(C.EFuncAddr name, insertEnvArgForConv f.Conv args')
                            | C.EFuncAddr name ->
                                C.ECall(C.EFuncAddr name, args')
                            | _ ->
                                C.EPlainClosureCall(rewriteFastExpr clo, args', callResult funCtx result clo)
                        | C.EBuiltin(name, _) -> legacyBuiltinError "ClosureConvert" name
                        | C.ESemanticBuiltin(builtin, args) -> C.ESemanticBuiltin(builtin, args |> List.map rewriteFastExpr)
                        | C.EIntrinsic(intr, args) -> C.EIntrinsic(intr, args |> List.map rewriteFastExpr)
                        | C.EMakeClosure(name, caps) -> C.EMakeClosure(name, caps |> List.map rewriteFastExpr)
                        | C.EAllocBox e -> C.EAllocBox(rewriteFastExpr e)
                        | C.ELoadBox e -> C.ELoadBox(rewriteFastExpr e)
                        | _ -> e
                    let fastTopExpr (e: C.Expr) : C.Expr = rewriteFastExpr (sibExpr funCtx e)
                    let rewriteFastStmt (s: C.Stmt) : C.Stmt =
                        match sibStmt funCtx s with
                        | C.SLet(v, e) -> C.SLet(v, rewriteFastExpr e)
                        | C.SSet(v, e) -> C.SSet(v, rewriteFastExpr e)
                        | C.SDo e -> C.SDo(rewriteFastExpr e)
                        | C.SStore(w, ptr, v) -> C.SStore(w, rewriteFastExpr ptr, rewriteFastExpr v)
                        | C.SJsPropSet(obj, prop, v) -> C.SJsPropSet(rewriteFastExpr obj, prop, rewriteFastExpr v)
                        | C.SJsPropSetDyn(obj, key, v) -> C.SJsPropSetDyn(rewriteFastExpr obj, rewriteFastExpr key, rewriteFastExpr v)
                        | C.SStoreBox(b, v) -> C.SStoreBox(rewriteFastExpr b, rewriteFastExpr v)
                    let rec rewriteFastTerm (t: C.Term) : C.Term =
                        match t with
                        | C.THalt e -> C.THalt(fastTopExpr e)
                        | C.TSeq(stmts, term) -> C.TSeq(stmts |> List.map rewriteFastStmt, rewriteFastTerm term)
                        | C.TSeqTerm _ ->
                            let parts = ResizeArray<C.Term>()
                            let mutable cur = t
                            let mutable looping = true
                            while looping do
                                match cur with
                                | C.TSeqTerm(t1, t2) ->
                                    parts.Add(t1)
                                    cur <- t2
                                | _ ->
                                    parts.Add(cur)
                                    looping <- false
                            let rewritten = parts |> Seq.map rewriteFastTerm |> ResizeArray
                            let mutable result = rewritten.[rewritten.Count - 1]
                            for i = rewritten.Count - 2 downto 0 do
                                result <- C.TSeqTerm(rewritten.[i], result)
                            result
                        | C.TIfTaggedBool(cond, thn, els) -> C.TIfTaggedBool(fastTopExpr cond, rewriteFastTerm thn, rewriteFastTerm els)
                        | C.TIfRawBool(cond, thn, els) -> C.TIfRawBool(fastTopExpr cond, rewriteFastTerm thn, rewriteFastTerm els)
                        | C.TBlock body -> C.TBlock(rewriteFastTerm body)
                        | C.TLoop body -> C.TLoop(rewriteFastTerm body)
                        | C.TBreak(label, vs) -> C.TBreak(label, vs |> List.map fastTopExpr)
                        | C.TContinue(label, vs) -> C.TContinue(label, vs |> List.map fastTopExpr)
                        | C.TReturn vs -> C.TReturn(vs |> List.map fastTopExpr)
                        | C.TThrow(tag, vs) -> C.TThrow(tag, vs |> List.map fastTopExpr)
                        | C.TLetRec _ -> failwith "ClosureConvert: nested function reached flat rewrite"
                        | C.TTry(body, exn, handler) -> C.TTry(rewriteFastTerm body, exn, rewriteFastTerm handler)
                    if simpleCacheable then
                        let cacheKey = struct (f.Name, captureList)
                        match simpleEscapingSingletonCache.TryGetValue(cacheKey) with
                        | true, cached -> cached
                        | _ ->
                            let rewrittenBody = rewriteFastTerm f.Body
                            let cached = { f with Params = newParams; Conv = newConv; Body = rewrittenBody }
                            simpleEscapingSingletonCache.[cacheKey] <- cached
                            finishRewrite "simple-cacheable" f.Body cached
                    elif simpleSelfOnly then
                        finishRewrite "simple-self" f.Body { f with Params = newParams; Conv = newConv; Body = rewriteFastTerm f.Body }
                    else
                        // Keep all boxed vars visible in closure bodies because nested rewrites can
                        // reference sibling-box symbols even when not directly in this function's FV set.
                        let relevantBoxedVars = allBoxedVars
                        let envVars = sharedEnvVars
                        let newConv, newParams = withEnvParam f
                        let selfRemoved = Map.remove f.Name bodyCtx.EscapingSiblingCaptures
                        let funCtx =
                            { bodyCtx with EnvVars = envVars; BoxedVars = relevantBoxedVars; CurrentFunc = Some f.Name; IsEscaping = true; EscapingSiblingCaptures = selfRemoved; BoxAccum = System.Collections.Generic.Dictionary<_,_>(); ScopeMutations = Map.find f.Name funMutationsMap }
                        let rewrittenBody = rewriteTerm funCtx f.Body
                        // Extract env-captured variables into locals. Non-escaping lambda-lifted
                        // siblings may reference these as captures. CoreToCFG passes captures
                        // as AVar at call sites, but inside this escaping body the var was
                        // replaced by EEnvGet. Extracting into locals makes them available
                        // for lambda-lifted call sites (transitive capture propagation).
                        let boxExtractStmts =
                            envVars |> Map.toList |> List.map (fun (v, slot) ->
                                C.SLet(v, C.EEnvGet slot))
                        let bodyWithExtracts =
                            if boxExtractStmts.IsEmpty then rewrittenBody
                            else C.TSeq(boxExtractStmts, rewrittenBody)
                        finishRewrite "full" f.Body
                            { f with
                                Params = newParams
                                Conv = newConv
                                Body = bodyWithExtracts })

            // First rewrite pass
            let rwClosure0 =
                let sw = if traceCCTiming then Some(System.Diagnostics.Stopwatch.StartNew()) else None
                let res = rewriteClosureWithCaptures sharedCaptureList0
                match sw with
                | Some s ->
                    timeRwClosureFirst <- timeRwClosureFirst + s.ElapsedMilliseconds
                    timeRwClosure <- timeRwClosure + s.ElapsedMilliseconds
                | None -> ()
                res
            // Nested conversion can introduce direct references to generated box symbols.
            // If so, expand the shared capture list and rewrite once more with the final env.
            let emergentBoxCaptures =
                let sw = if traceCCTiming then Some(System.Diagnostics.Stopwatch.StartNew()) else None
                let boxSymbolSet = allBoxedVars |> Map.toList |> List.map snd |> Set.ofList
                let res =
                    rwClosure0
                    |> List.fold (fun acc f ->
                        let paramBound = Set.ofList f.Params
                        let fv = setMinus (shallowFreeVarsTerm f.Body) paramBound
                        Set.union acc (Set.intersect fv boxSymbolSet)
                    ) Set.empty
                    |> Set.filter (fun v -> not (List.contains v sharedCaptureList0))
                match sw with | Some s -> timeRwClosureScan <- timeRwClosureScan + s.ElapsedMilliseconds | None -> ()
                rwClosureEmergentCaptures <- rwClosureEmergentCaptures + Set.count res
                res
            let sharedCaptureList =
                if Set.isEmpty emergentBoxCaptures then sharedCaptureList0
                else
                    let extras = emergentBoxCaptures |> Set.toList |> List.sort
                    sharedCaptureList0 @ extras
            let rwClosure =
                if sharedCaptureList = sharedCaptureList0 then rwClosure0
                else
                    rwClosureSecondPasses <- rwClosureSecondPasses + 1
                    let sw = if traceCCTiming then Some(System.Diagnostics.Stopwatch.StartNew()) else None
                    let res = rewriteClosureWithCaptures sharedCaptureList
                    match sw with
                    | Some s ->
                        timeRwClosureSecond <- timeRwClosureSecond + s.ElapsedMilliseconds
                        timeRwClosure <- timeRwClosure + s.ElapsedMilliseconds
                    | None -> ()
                    res

            let body' =
                let sw = if traceCCTiming then Some(System.Diagnostics.Stopwatch.StartNew()) else None
                let res = rewriteTerm contCtx body
                match sw with | Some s -> timeBody <- timeBody + s.ElapsedMilliseconds | None -> ()
                res

            // Emit AllocBox for each newly boxed variable
            let boxAllocStmts =
                newBoxedVars |> Map.toList |> List.map (fun (origVar, boxName) ->
                    // If the captured variable is defined in the LetRec body continuation,
                    // it does not exist yet at closure-allocation time. Seed its box with
                    // undefined and let the later body assignments populate the box.
                    let initExpr =
                        if Set.contains origVar bodyDefinedCaptured then C.EUndefined
                        else rewriteExpr ctx (C.EVar origVar)
                    C.SLet(boxName, C.EAllocBox(wrapBoxInit origVar initExpr)))

            // Allocate boxes for closure sharing between siblings
            let closureBoxAllocStmts =
                closureBoxMap |> Map.toList |> List.map (fun (_, boxName) ->
                    C.SLet(boxName, C.EAllocBox(C.EUndefined)))

            // Create closures — all use shared capture list (union of group free vars)
            let sharedCaptureExprs = sharedCaptureList |> List.map (resolveForCapture contCtx)
            let closureAllocStmts =
                closureFuns |> List.map (fun f ->
                    let closVar = Map.find f.Name closureVarMap
                    C.SLet(closVar, C.EMakeClosure(f.Name, sharedCaptureExprs)))

            // Store closures into their boxes so siblings can access the canonical closure
            let closureBoxStoreStmts =
                closureBoxMap |> Map.toList |> List.map (fun (funcName, boxName) ->
                    let closVar = Map.find funcName closureVarMap
                    C.SStoreBox(C.EVar boxName, C.EVar closVar))

            let allFuns = rwOther @ rwClosure

            let innerBody =
                let allAllocStmts = closureAllocStmts @ closureBoxStoreStmts
                if allAllocStmts.IsEmpty then body'
                else C.TSeq(allAllocStmts, body')

            let result =
                if allFuns.IsEmpty then innerBody
                else C.TLetRec(allFuns, innerBody)

            let allBoxAllocStmts = boxAllocStmts @ closureBoxAllocStmts
            let withBoxAllocs =
                if allBoxAllocStmts.IsEmpty then result
                else C.TSeq(allBoxAllocStmts, result)

            // NOTE: no per-group stale-boxed-access validation here. A later sibling
            // group can box a variable this group (or enclosing statements) already
            // read; the boxing fixpoint in `convert` repairs that by re-rewriting,
            // so mid-rewrite validation would reject terms the fixpoint fixes.
            // Full validation runs once on the converged term at the end of `convert`.

            // Wrap with env-extract stmts (hoists env-captured vars into locals)
            let finalResult =
                if envExtractStmts.IsEmpty then withBoxAllocs
                else C.TSeq(envExtractStmts, withBoxAllocs)
            match ccSw with
            | Some sw when sw.ElapsedMilliseconds >= int64 ccTimingThresholdMs ->
                let sampleNames =
                    funs
                    |> List.truncate 8
                    |> List.map (fun f -> Ident.toLabel f.Name)
                    |> String.concat ", "
                eprintfn "[cc-timing] total=%dms funs=%d escaping=%d closure=%d other=%d caps=%d boxed=%d env=%d clos=%d sib=%d sample=[%s] free=%dms escape=%dms cross=%dms fix=%dms nested=%dms residual=%dms rwOther=%dms rwClosure=%dms rwClosureFirst=%dms rwClosureScan=%dms rwClosureSecond=%dms rwClosureSecondPasses=%d rwClosureEmergentCaps=%d body=%dms validate=%dms"
                    sw.ElapsedMilliseconds funs.Length allEscaping.Count closureFuns.Length otherFuns.Length
                    sharedCaptureList.Length newBoxedVars.Count ctx.EnvVars.Count ctx.ClosureVars.Count ctx.EscapingSiblingCaptures.Count sampleNames
                    timeFree timeEscape timeCross timeFixpoint timeNested timeResidualProbe timeRwOther timeRwClosure timeRwClosureFirst timeRwClosureScan timeRwClosureSecond rwClosureSecondPasses rwClosureEmergentCaptures timeBody timeValidate
            | _ -> ()
            finalResult

and private convertLetRec (ctx: RewriteCtx) (funs: C.FunDef list) (body: C.Term) : C.Term =
    convertLetRecWithForced Set.empty ctx funs body

// ============================================================================
// Entry point
// ============================================================================

// Prove the small closed-unit shape before allocating any of the conversion
// pass's analysis tables. Bindings in the entry and in the function are kept
// separate: an entry local referenced by the function is a capture.
let private isClosedDirectUnit (main: C.Term) =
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
        | C.EIntrinsic(_, xs) -> List.forall nested xs
        | C.ELoad(_, _, p) -> nested p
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
        | C.SStore(_, p, v) -> check p && check v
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
    entryPrefix 256 main

let private convertSlow (m: C.Module) : C.Module =
    simpleEscapingSingletonCache.Clear()
    definedVarsTermCache.Clear()
    freeVarsTermCache.Clear()
    allFuncAddrsTermCache.Clear()
    escapingAddrsTermCache.Clear()
    setTargetsTermCache.Clear()
    mutatedVarsTermCache.Clear()
    nestedFunAddrsTermCache.Clear()
    nonTailCallsInTailCache.Clear()
    nonTailCallsNotTailCache.Clear()
    seqLetVarsTermCache.Clear()
    funNameSetTargetsCache.Clear()
    moduleFunNames <-
        let names = System.Collections.Generic.HashSet<Ident>()
        let work = System.Collections.Generic.Stack<C.Term>()
        work.Push m.Main
        while work.Count > 0 do
            match work.Pop() with
            | C.TSeq(_, t) | C.TBlock t | C.TLoop t -> work.Push t
            | C.TSeqTerm(a, b) | C.TIfTaggedBool(_, a, b) | C.TIfRawBool(_, a, b) | C.TTry(a, _, b) -> work.Push a; work.Push b
            | C.TLetRec(funs, body) ->
                for f in funs do
                    names.Add f.Name |> ignore
                    work.Push f.Body
                work.Push body
            | C.THalt _ | C.TBreak _ | C.TContinue _ | C.TReturn _ | C.TThrow _ -> ()
        Set.ofSeq names
    // Which variables hold raw 64-bit bits that the installed language pack wants
    // tagged through a box (the box value slot is 32-bit). None without a pack hook.
    rawFloatVars <-
        match packRawBoxValueHook with
        | Some hook -> hook.Analyze m.Main
        | None -> Set.empty
    if traceCC && not (Set.isEmpty rawFloatVars) then
        eprintfn "[CC-RAWF64] %d raw-f64 vars: %s"
            (Set.count rawFloatVars)
            (rawFloatVars |> Set.toList |> List.truncate 16 |> List.map Ident.toLabel |> String.concat ", ")
    let gen = FreshGen()
    let scopeMutations = mutatedVarsTerm m.Main
    let mkCtx (preBoxed: Map<C.Var, C.Var>) = {
        BoxedVars = preBoxed
        EnvVars = Map.empty
        ClosureVars = Map.empty
        Gen = gen
        CurrentFunc = None
        IsEscaping = false
        EscapingSiblingCaptures = Map.empty
        BoxAccum = System.Collections.Generic.Dictionary<C.Var, C.Var>()
        ScopeMutations = scopeMutations
        SiblingClosureBoxSlots = Map.empty
        SiblingClosureBoxVars = Map.empty
        Functions = Map.empty
        PendingSib = Map.empty
    }
    // Boxing fixpoint. A TLetRec deep in the term can force boxing of a variable
    // whose reads were already rewritten in an enclosing scope the incremental
    // BoxAccum propagation cannot reach (e.g. TSeq statements preceding the tail
    // term that contains the boxing group). Boxing decisions are monotone, so
    // re-rewriting the ORIGINAL main with the late boxes pre-seeded converges;
    // in the converged round no group discovers a new box, so no mid-term box
    // hoisting fires and the pre-seeded boxes are allocated once up front.
    let rec runRound (preBoxed: Map<C.Var, C.Var>) (round: int) : C.Term * Map<C.Var, C.Var> =
        allBoxingsThisRound.Clear()
        let ctx = mkCtx preBoxed
        rootBoxAccum <- ctx.BoxAccum
        // A round that finds a new top-level box is followed by another (round >= 4 stops);
        // the last rounds keep the full rewrite, in case convergence takes them.
        earlyRound <- round < 3
        let main' = rewriteTerm ctx m.Main
        let late =
            [ for kv in ctx.BoxAccum do
                if not (Map.containsKey kv.Key preBoxed) then yield (kv.Key, kv.Value) ]
        if late.IsEmpty || round >= 4 then
            if traceCC && round > 0 then
                eprintfn "[CC-FIXPOINT] converged round=%d preBoxed=%d" round (Map.count preBoxed)
            let finalBoxed = late |> List.fold (fun acc (k, v) -> Map.add k v acc) preBoxed
            let hoistAllocs =
                [ for KeyValue(origVar, boxName) in preBoxed -> C.SLet(boxName, C.EAllocBox(wrapBoxInit origVar C.EUndefined)) ]
            let final = if hoistAllocs.IsEmpty then main' else C.TSeq(hoistAllocs, main')
            (final, finalBoxed)
        else
            if traceCC then
                eprintfn "[CC-FIXPOINT] round=%d late=%d: %s" round late.Length
                    (late |> List.truncate 8 |> List.map (fst >> Ident.toLabel) |> String.concat ", ")
            runRound (late |> List.fold (fun acc (k, v) -> Map.add k v acc) preBoxed) (round + 1)
    let (main', finalBoxed) = runRound Map.empty 0
    // Validate the converged term against every boxing made in the final round
    // (function-body-scoped boxings included), plus the fixpoint-seeded set.
    let validationBoxed =
        allBoxingsThisRound |> Seq.fold (fun acc (v, b) -> Map.add v b acc) finalBoxed
    validateNoStaleBoxedAccess validationBoxed main'
    allBoxingsThisRound.Clear()
    rootBoxAccum <- null
    funNameSetTargetsCache.Clear()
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
    if candidate && isClosedDirectUnit m.Main then
        // This proof admits no boxing, but retain the same postcondition check.
        validateNoStaleBoxedAccess Map.empty m.Main
        m
    else
        convertSlow m
