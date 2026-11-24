/// HighLang → Core IR conversion
/// Structural tree-to-tree translation applying Expr/Stmt/Term discipline.
/// Key: HL is expression-oriented (everything returns a value).
/// Core separates Expr (pure), Stmt (effects), Term (control).
///
/// Strategy: convertTerm puts HL in tail/control position.
/// exprOf extracts a pure value, accumulating side-effect stmts.
module Js.IR.HLToCore

open Js.IR.Types
open Js.IR.Ident
open Js.IR.SemanticDomains
open System.Threading
module HL = Js.IR.HighLang
module C = Js.IR.Core

// ============================================================================
// Fresh name generator
// ============================================================================

type FreshGen() =
    let mutable counter = 0
    let mutable sourceCounter = 2
    let mutable knownFunctions = Set.empty<Ident>
    let mutable declaredVars = Set.empty<Ident>
    let renames = System.Collections.Generic.Dictionary<Ident, Ident>()
    // Each scope saves a mark; undo writes in reverse, including repeated declarations.
    let renameUndo = System.Collections.Generic.Stack<struct (Ident * Ident voption)>()
    let scopeStack = System.Collections.Generic.Stack<struct (Set<Ident> * Set<Ident> * int)>()
    // Identity keys: the lowering pre-pass rebuilds nodes but shares their descendants.
    // The same suffix of a Seq/Let chain is queried at every parent; remembering
    // each answer makes that analysis linear rather than quadratic in chain length.
    let flowCache = System.Collections.Generic.Dictionary<HL.Expr, bool>(HashIdentity.Reference)
    member _.HasControlFlow(e: HL.Expr) =
        let rec check e =
            match e with
            | HL.IfTaggedBool _ | HL.IfRawBool _ | HL.Block _ | HL.Loop _
            | HL.Break _ | HL.Continue _ | HL.Return _ | HL.LetRec _
            | HL.Throw _ | HL.Try _ | HL.Lambda _ -> true
            | HL.Seq(a, b) | HL.Let(_, a, b) ->
                match flowCache.TryGetValue e with
                | true, result -> result
                | false, _ ->
                    let result = check a || check b
                    flowCache.Add(e, result)
                    result
            | HL.Set(_, value) ->
                match flowCache.TryGetValue e with
                | true, result -> result
                | false, _ ->
                    let result = check value
                    flowCache.Add(e, result)
                    result
            | _ -> false
        check e
    member _.Fresh(prefix: string) : Ident =
        counter <- counter + 1
        Ident.gen (prefix + "_" + string counter)
    member _.FreshSourceLike(v: Ident) : Ident =
        let fresh = Ident.renamed v (Ident.name v) sourceCounter
        sourceCounter <- sourceCounter + 1
        fresh
    member _.Lookup(name: Ident) =
        match renames.TryGetValue name with
        | true, fresh -> fresh
        | false, _ -> name
    member _.PushScope() = scopeStack.Push(struct (declaredVars, knownFunctions, renameUndo.Count))
    member _.PopScope() =
        let struct (dv, kf, mark) = scopeStack.Pop()
        declaredVars <- dv
        knownFunctions <- kf
        while renameUndo.Count > mark do
            let struct (name, previous) = renameUndo.Pop()
            match previous with
            | ValueSome fresh -> renames.[name] <- fresh
            | ValueNone -> renames.Remove name |> ignore
    member _.KnownFunctions = knownFunctions
    member _.AddKnownFunction(name: Ident) =
        knownFunctions <- Set.add name knownFunctions
    /// Track a variable as declared (via HL.Let or function param).
    /// Removes the name from knownFunctions so params shadow letrec names.
    member this.DeclareVar(name: Ident) =
        let fresh =
            if Ident.isSource name then
                let fresh = this.FreshSourceLike name
                fresh
            else
                name
        if scopeStack.Count <> 0 then
            let previous =
                match renames.TryGetValue name with
                | true, old -> ValueSome old
                | false, _ -> ValueNone
            renameUndo.Push(struct (name, previous))
        renames.[name] <- fresh
        declaredVars <- Set.add fresh declaredVars
        knownFunctions <- Set.remove name knownFunctions
        knownFunctions <- Set.remove fresh knownFunctions
        fresh
    /// Check if a variable is declared (HL.Let, param, or LetRec function name).
    /// HL.Set to an undeclared variable should emit SLet (first definition).
    member this.IsDeclared(name: Ident) =
        let resolved = this.Lookup name
        declaredVars.Contains(resolved) || knownFunctions.Contains(name) || knownFunctions.Contains(resolved)
    member _.ScopeDepth = scopeStack.Count

// ============================================================================
// HL.Literal → Core.Expr
// ============================================================================

let litToExpr (lit: HL.Literal) : C.Expr =
    match lit with
    | HL.LInt n -> C.ELit n
    | HL.LFloat f -> C.EFloat f
    | HL.LBool b -> C.EBool b
    | HL.LString s -> C.EString s
    | HL.LNull -> C.ENull
    | HL.LUndefined -> C.EUndefined

// ============================================================================
// Helpers
// ============================================================================

/// Wrap a term with preceding statements
let rec wrapStmts (stmts: C.Stmt list) (term: C.Term) : C.Term =
    match stmts with
    | [] -> term
    | _ ->
        match term with
        | C.TSeq(existingStmts, innerTerm) -> C.TSeq(stmts @ existingStmts, innerTerm)
        | _ -> C.TSeq(stmts, term)

/// Check if an HL expression is "simple" (no control flow, directly translatable to Expr)
let rec isSimple (e: HL.Expr) : bool =
    match e with
    | HL.Lit _ | HL.Var _ -> true
    | HL.Op(_, args) | HL.JsOp(_, args) | HL.JsNewArray args
    | HL.SemanticBuiltin(_, args) | HL.Intrinsic(_, args) ->
        args |> List.forall isSimple
    | HL.RuntimeCall(func, args)
    | HL.JsCall(func, args)
    | HL.PlainClosureCall(func, args)
    | HL.WasmCall(func, args) -> isSimple func && args |> List.forall isSimple
    | HL.Load(_, _, ptr) -> isSimple ptr
    | HL.JsPropGet(obj, _) -> isSimple obj
    | HL.JsPropGetDyn(obj, key) -> isSimple obj && isSimple key
    | HL.ICGet(obj, _, _) -> isSimple obj
    | HL.Let _ | HL.Set _ | HL.Seq _ -> false
    | _ -> false


/// Replace all THalt(x) in a term with cont(x).
/// Used to graft continuations onto control-flow exits.
/// Does NOT recurse into TBlock/TLoop — those are self-contained and
/// produce their own result (via TBreak). Uses TSeqTerm to sequence them.
let rec replaceHalt (cont: C.Expr -> C.Term) (term: C.Term) : C.Term =
    match term with
    | C.THalt(expr) -> cont expr
    | C.TSeq(stmts, inner) -> C.TSeq(stmts, replaceHalt cont inner)
    | C.TSeqTerm(t1, t2) -> C.TSeqTerm(t1, replaceHalt cont t2)
    | C.TIfTaggedBool(cond, thn, els) -> C.TIfTaggedBool(cond, replaceHalt cont thn, replaceHalt cont els)
    | C.TIfRawBool(cond, thn, els) -> C.TIfRawBool(cond, replaceHalt cont thn, replaceHalt cont els)
    | C.TLetRec(funs, body) -> C.TLetRec(funs, replaceHalt cont body)
    | C.TTry(body, exn, handler) -> C.TTry(replaceHalt cont body, exn, replaceHalt cont handler)
    // Self-contained scopes — sequence with TSeqTerm
    | C.TBlock _ | C.TLoop _ -> C.TSeqTerm(term, cont C.EUndefined)
    // These are terminal — don't touch them
    | C.TBreak _ | C.TContinue _ | C.TReturn _ | C.TThrow _ -> term

/// A language pack's HighLang builtins that are not runtime calls but lower straight to Core
/// expressions over the converted operands (the F# pack's arithmetic). Set by Backend.install.
let mutable packBuiltinLowering : SemanticBuiltinRef -> C.Expr list -> C.Expr option = fun _ _ -> None

let private collectSeq (e: HL.Expr) : HL.Expr list * HL.Expr =
    let rec loop acc cur =
        match cur with
        | HL.Seq(a, b) -> loop (a :: acc) b
        | _ -> List.rev acc, cur
    loop [] e

let private rebuildSeq (prefix: HL.Expr list) (tail: HL.Expr) : HL.Expr =
    (tail, List.rev prefix) ||> List.fold (fun acc part -> HL.Seq(part, acc))

// ============================================================================
// Pre-pass: lift control flow from sub-expression positions into Let bindings
// ============================================================================

/// Lift control-flow sub-expressions into Let bindings.
/// Transforms e.g. f(if c then a else b) → (let _t = if c then a else b in f(_t))
/// This ensures exprOf only sees expressions without nested control flow.
let rec liftCF (gen: FreshGen) (e: HL.Expr) : HL.Expr =
    match e with
    // Already terminal / leaf
    | HL.Lit _ | HL.Var _ -> e
    // Compound expressions: lift CF from sub-expressions
    | HL.Op(op, args) ->
        let args', binds = liftArgs gen args
        wrapBinds binds (HL.Op(op, args'))
    | HL.JsOp(op, args) ->
        let args', binds = liftArgs gen args
        wrapBinds binds (HL.JsOp(op, args'))
    | HL.Load(w, k, ptr) ->
        let ptr', binds = liftArg gen ptr
        wrapBinds binds (HL.Load(w, k, ptr'))
    | HL.JsPropGet(obj, prop) ->
        let obj', binds = liftArg gen obj
        wrapBinds binds (HL.JsPropGet(obj', prop))
    | HL.JsPropGetDyn(obj, key) ->
        let obj', b1 = liftArg gen obj
        let key', b2 = liftArg gen key
        wrapBinds (b1 @ b2) (HL.JsPropGetDyn(obj', key'))
    | HL.JsNewArray elems ->
        let elems', binds = liftArgs gen elems
        wrapBinds binds (HL.JsNewArray elems')
    | HL.ICGet(obj, h, ic) ->
        let obj', binds = liftArg gen obj
        wrapBinds binds (HL.ICGet(obj', h, ic))
    | HL.RuntimeCall(func, args) ->
        let func', b0 = liftArg gen func
        let args', b1 = liftArgs gen args
        wrapBinds (b0 @ b1) (HL.RuntimeCall(func', args'))
    | HL.JsCall(func, args) ->
        let func', b0 = liftArg gen func
        let args', b1 = liftArgs gen args
        wrapBinds (b0 @ b1) (HL.JsCall(func', args'))
    | HL.PlainClosureCall(func, args) ->
        let func', b0 = liftArg gen func
        let args', b1 = liftArgs gen args
        wrapBinds (b0 @ b1) (HL.PlainClosureCall(func', args'))
    | HL.WasmCall(func, args) ->
        let func', b0 = liftArg gen func
        let args', b1 = liftArgs gen args
        wrapBinds (b0 @ b1) (HL.WasmCall(func', args'))
    | HL.SemanticBuiltin(builtin, args) ->
        let args', binds = liftArgs gen args
        wrapBinds binds (HL.SemanticBuiltin(builtin, args'))
    | HL.Intrinsic(intr, args) ->
        let args', binds = liftArgs gen args
        wrapBinds binds (HL.Intrinsic(intr, args'))
    | HL.Store(w, ptr, value) ->
        let ptr', b1 = liftArg gen ptr
        let value', b2 = liftArg gen value
        wrapBinds (b1 @ b2) (HL.Store(w, ptr', value'))
    | HL.JsPropSet(obj, prop, value) ->
        let obj', b1 = liftArg gen obj
        let value', b2 = liftArg gen value
        wrapBinds (b1 @ b2) (HL.JsPropSet(obj', prop, value'))
    | HL.JsPropSetDyn(obj, key, value) ->
        let obj', b1 = liftArg gen obj
        let key', b2 = liftArg gen key
        let value', b3 = liftArg gen value
        wrapBinds (b1 @ b2 @ b3) (HL.JsPropSetDyn(obj', key', value'))
    // Structural — recurse into sub-structures
    | HL.Let(names, rhs, body) ->
        HL.Let(names, liftCF gen rhs, liftCF gen body)
    | HL.Set(name, value) ->
        HL.Set(name, liftCF gen value)
    | HL.Seq _ ->
        let prefix, tail = collectSeq e
        let prefix' = prefix |> List.map (liftCF gen)
        let tail' = liftCF gen tail
        rebuildSeq prefix' tail'
    | HL.IfTaggedBool(cond, thn, els) ->
        let cond', binds = liftArg gen cond
        wrapBinds binds (HL.IfTaggedBool(cond', liftCF gen thn, liftCF gen els))
    | HL.IfRawBool(cond, thn, els) ->
        let cond', binds = liftArg gen cond
        wrapBinds binds (HL.IfRawBool(cond', liftCF gen thn, liftCF gen els))
    | HL.Block body -> HL.Block(liftCF gen body)
    | HL.Loop body -> HL.Loop(liftCF gen body)
    | HL.Break(n, vs) ->
        let vs', binds = liftArgs gen vs
        wrapBinds binds (HL.Break(n, vs'))
    | HL.Continue n -> e
    | HL.Return vs ->
        let vs', binds = liftArgs gen vs
        wrapBinds binds (HL.Return vs')
    | HL.LetRec(bindings, body) ->
        let bindings' = bindings |> List.map (fun (n, ps, rest, b) -> (n, ps, rest, liftCF gen b))
        HL.LetRec(bindings', liftCF gen body)
    | HL.Throw(tag, payload) ->
        let payload', binds = liftArgs gen payload
        wrapBinds binds (HL.Throw(tag, payload'))
    | HL.Try(body, catches, catchAll) ->
        let body' = liftCF gen body
        let catches' = catches |> List.map (fun (t, bs, h) -> (t, bs, liftCF gen h))
        let catchAll' = catchAll |> Option.map (liftCF gen)
        HL.Try(body', catches', catchAll')
    | HL.Lambda _ -> e

/// Lift a single arg: if it has control flow, bind to a temp var
and liftArg (gen: FreshGen) (e: HL.Expr) : HL.Expr * (Ident * HL.Expr) list =
    let e' = liftCF gen e
    if gen.HasControlFlow e' then
        let tmp = gen.Fresh("_cf")
        (HL.Var tmp, [(tmp, e')])
    else
        (e', [])

/// Lift a list of args
and liftArgs (gen: FreshGen) (args: HL.Expr list) : HL.Expr list * (Ident * HL.Expr) list =
    let results = args |> List.map (liftArg gen)
    results |> List.map fst, results |> List.collect snd

/// Wrap bindings around an expression
and wrapBinds (binds: (Ident * HL.Expr) list) (e: HL.Expr) : HL.Expr =
    match binds with
    | [] -> e
    | (name, rhs) :: rest -> HL.Let([name], rhs, wrapBinds rest e)

// ============================================================================
// HL.Expr → (Core.Stmt list, Core.Expr)
// Returns accumulated side-effect stmts + the pure result expression.
// Used for expressions in value position (arguments, RHS of let, etc.)
// ============================================================================

let rec exprOf (gen: FreshGen) (e: HL.Expr) : C.Stmt list * C.Expr =
    match e with
    | HL.Lit lit -> [], litToExpr lit
    | HL.Var x when gen.KnownFunctions.Contains x -> [], C.EFuncAddr x
    | HL.Var x -> [], C.EVar(gen.Lookup x)
    | HL.Op(op, args) ->
        let ss, es = argsOf gen args
        ss, C.EPrim(op, es)
    | HL.JsOp(op, args) ->
        let ss, es = argsOf gen args
        ss, C.EJsPrim(op, es)
    | HL.Load(w, k, ptr) ->
        let ss, e = exprOf gen ptr
        ss, C.ELoad(w, k, e)
    | HL.JsPropGet(obj, prop) ->
        let ss, o = exprOf gen obj
        ss, C.EJsPropGet(o, prop)
    | HL.JsPropGetDyn(obj, key) ->
        let s1, o = exprOf gen obj
        let s2, k = exprOf gen key
        s1 @ s2, C.EJsPropGetDyn(o, k)
    | HL.JsNewArray elems ->
        let ss, es = argsOf gen elems
        ss, C.EJsNewArray es
    | HL.ICGet(obj, h, ic) ->
        let ss, o = exprOf gen obj
        ss, C.EICGet(o, h, ic)

    | HL.RuntimeCall(HL.Var name, args) when gen.KnownFunctions.Contains name ->
        let ss, es = argsOf gen args
        ss, C.ERuntimeCall(C.EFuncAddr name, es)
    | HL.RuntimeCall(func, args) ->
        let s1, f = exprOf gen func
        let s2, es = argsOf gen args
        s1 @ s2, C.ERuntimeCall(f, es)
    | HL.JsCall(HL.Var name, args) when gen.KnownFunctions.Contains name ->
        let ss, es = argsOf gen args
        ss, C.EJsCall(C.EFuncAddr name, es)
    | HL.JsCall(func, args) ->
        let s1, f = exprOf gen func
        let s2, es = argsOf gen args
        s1 @ s2, C.EJsClosureCall(f, es)
    | HL.PlainClosureCall(HL.Var name, args) when gen.KnownFunctions.Contains name ->
        let ss, es = argsOf gen args
        ss, C.EPlainClosureCall(C.EFuncAddr name, es, ValueNone)
    | HL.PlainClosureCall(func, args) ->
        let s1, f = exprOf gen func
        let s2, es = argsOf gen args
        s1 @ s2, C.EPlainClosureCall(f, es, ValueNone)
    | HL.WasmCall(HL.Var name, args) when gen.KnownFunctions.Contains name ->
        let ss, es = argsOf gen args
        ss, C.ECall(C.EFuncAddr name, es)
    | HL.WasmCall(func, args) ->
        let s1, f = exprOf gen func
        let s2, es = argsOf gen args
        s1 @ s2, C.ECall(f, es)
    | HL.SemanticBuiltin(builtin, args) ->
        let ss, es = argsOf gen args
        match packBuiltinLowering builtin es with
        | Some lowered -> ss, lowered
        | None -> ss, C.ESemanticBuiltin(builtin, es)
    | HL.Intrinsic(intr, args) ->
        let ss, es = argsOf gen args
        ss, C.EIntrinsic(intr, es)

    // Bindings in value position
    | HL.Let(names, rhs, body) when not (gen.HasControlFlow rhs) && not (gen.HasControlFlow body) ->
        let name = List.head names
        let s1, rhsE = exprOf gen rhs
        gen.PushScope()
        let name' = gen.DeclareVar(name)
        let s2, bodyE = exprOf gen body
        gen.PopScope()
        s1 @ [C.SLet(name', rhsE)] @ s2, bodyE

    | HL.Set(name, value) when not (gen.HasControlFlow value) ->
        let ss, valE = exprOf gen value
        if gen.IsDeclared(name) then
            let name' = gen.Lookup name
            ss @ [C.SSet(name', valE)], C.EVar name'
        else
            let name' = gen.DeclareVar(name)
            ss @ [C.SLet(name', valE)], C.EVar name'

    | HL.Seq(e1, e2) when not (gen.HasControlFlow e1) ->
        let s1 = stmtsOf gen e1
        let s2, resultE = exprOf gen e2
        s1 @ s2, resultE

    // Side-effect expressions that produce a value
    | HL.Store(w, ptr, value) ->
        let s1, p = exprOf gen ptr
        let s2, v = exprOf gen value
        s1 @ s2 @ [C.SStore(w, p, v)], C.ELit 0L

    | HL.JsPropSet(obj, prop, value) ->
        let s1, o = exprOf gen obj
        let s2, v = exprOf gen value
        let tmp = gen.Fresh("_v")
        s1 @ s2 @ [C.SLet(tmp, v); C.SJsPropSet(o, prop, C.EVar tmp)], C.EVar tmp

    | HL.JsPropSetDyn(obj, key, value) ->
        let s1, o = exprOf gen obj
        let s2, k = exprOf gen key
        let s3, v = exprOf gen value
        let tmp = gen.Fresh("_v")
        s1 @ s2 @ s3 @ [C.SLet(tmp, v); C.SJsPropSetDyn(o, k, C.EVar tmp)], C.EVar tmp


    // Control flow in value position: compile as term with result variable.
    // This arises when control-flow HL expressions are nested in non-tail positions.
    | HL.Let _ | HL.Set _ | HL.Seq _
    | HL.IfTaggedBool _ | HL.IfRawBool _ | HL.Block _ | HL.Loop _ | HL.Break _ | HL.Continue _
    | HL.Return _ | HL.LetRec _ | HL.Throw _ | HL.Try _ ->
        failwithf "Control flow in value position: %A (should be handled by convertTerm)" (e.GetType().Name)

    | HL.Lambda _ -> failwith "Lambda should be closure-converted before HLToCore"

and argsOf (gen: FreshGen) (args: HL.Expr list) : C.Stmt list * C.Expr list =
    let pairs = args |> List.map (exprOf gen)
    pairs |> List.collect fst, pairs |> List.map snd

/// Convert an HL expression to just statements (discarding result value).
/// PRECONDITION: e should not contain top-level control flow.
/// Control-flow Seq/Let cases are handled by convertTerm before calling stmtsOf.
and stmtsOf (gen: FreshGen) (e: HL.Expr) : C.Stmt list =
    match e with
    | HL.Seq(_, _) when not (gen.HasControlFlow e) ->
        // A left-deep Seq used to copy every statement in its left prefix
        // at each parent (and a long right-deep Seq exhausted the stack).
        let pending = System.Collections.Generic.Stack<HL.Expr>()
        let stmts = ResizeArray<C.Stmt>()
        pending.Push e
        while pending.Count > 0 do
            match pending.Pop() with
            | HL.Seq(first, second) ->
                pending.Push second
                pending.Push first
            | part -> stmts.AddRange(stmtsOf gen part)
        List.ofSeq stmts
    | HL.Let(names, rhs, body) when not (gen.HasControlFlow rhs) && not (gen.HasControlFlow body) ->
        let name = List.head names
        let ss, rhsE = exprOf gen rhs
        gen.PushScope()
        let name' = gen.DeclareVar(name)
        let bodyStmts = stmtsOf gen body
        gen.PopScope()
        ss @ [C.SLet(name', rhsE)] @ bodyStmts
    | HL.Set(name, value) when not (gen.HasControlFlow value) ->
        let ss, valE = exprOf gen value
        if gen.IsDeclared(name) then
            ss @ [C.SSet(gen.Lookup name, valE)]
        else
            let name' = gen.DeclareVar(name)
            ss @ [C.SLet(name', valE)]
    | HL.Store(w, ptr, value) ->
        let s1, p = exprOf gen ptr
        let s2, v = exprOf gen value
        s1 @ s2 @ [C.SStore(w, p, v)]
    | HL.JsPropSet(obj, prop, value) ->
        let s1, o = exprOf gen obj
        let s2, v = exprOf gen value
        s1 @ s2 @ [C.SJsPropSet(o, prop, v)]
    | HL.JsPropSetDyn(obj, key, value) ->
        let s1, o = exprOf gen obj
        let s2, k = exprOf gen key
        let s3, v = exprOf gen value
        s1 @ s2 @ s3 @ [C.SJsPropSetDyn(o, k, v)]
    | _ when not (gen.HasControlFlow e) ->
        let ss, expr = exprOf gen e
        match expr with
        | C.ELit _ | C.EBool _ | C.ENull | C.EUndefined | C.EVar _
        | C.EString _ | C.EFloat _ -> ss
        | _ -> ss @ [C.SDo expr]
    | _ ->
        failwithf "stmtsOf: unexpected control flow in %A (should be handled by convertTerm)" (e.GetType().Name)

// ============================================================================
// HL.Expr → Core.Term (tail / control position)
// ============================================================================

and convertTerm (gen: FreshGen) (e: HL.Expr) : C.Term =
    match e with
    // Values in tail position → THalt
    | HL.Lit _ | HL.Var _
    | HL.Op _ | HL.JsOp _ | HL.Load _ | HL.JsPropGet _ | HL.JsPropGetDyn _
    | HL.JsNewArray _ | HL.ICGet _
    | HL.RuntimeCall _ | HL.JsCall _ | HL.PlainClosureCall _ | HL.WasmCall _
    | HL.SemanticBuiltin _ | HL.Intrinsic _ ->
        let ss, expr = exprOf gen e
        wrapStmts ss (C.THalt expr)

    | HL.Let(names, rhs, body) ->
        let name = List.head names
        if gen.HasControlFlow rhs then
            // RHS has control flow — use result var + TSeqTerm to avoid duplication
            let rhsTerm = convertTerm gen rhs
            gen.PushScope()
            let name' = gen.DeclareVar(name)
            // replaceHalt with a SMALL continuation (just set the var) — no duplication risk
            let setTerm = replaceHalt (fun rhsVal ->
                wrapStmts [C.SSet(name', rhsVal)] (C.THalt C.EUndefined)) rhsTerm
            let bodyTerm = convertTerm gen body
            gen.PopScope()
            wrapStmts [C.SLet(name', C.EUndefined)]
                (C.TSeqTerm(setTerm, bodyTerm))
        else
            let ss, rhsE = exprOf gen rhs
            gen.PushScope()
            let name' = gen.DeclareVar(name)
            let bodyTerm = convertTerm gen body
            gen.PopScope()
            wrapStmts (ss @ [C.SLet(name', rhsE)]) bodyTerm

    | HL.Set(name, value) ->
        let isDeclared = gen.IsDeclared(name)
        if gen.HasControlFlow value then
            let valTerm = convertTerm gen value
            let name' =
                if isDeclared then gen.Lookup name
                else gen.DeclareVar(name)
            let setTerm = replaceHalt (fun v ->
                if isDeclared then
                    wrapStmts [C.SSet(name', v)] (C.THalt C.EUndefined)
                else
                    wrapStmts [C.SLet(name', v)] (C.THalt C.EUndefined)) valTerm
            if isDeclared then
                C.TSeqTerm(setTerm, C.THalt(C.EVar name'))
            else
                C.TSeqTerm(setTerm, C.THalt(C.EVar name'))
        else
            let ss, valE = exprOf gen value
            if isDeclared then
                let name' = gen.Lookup name
                wrapStmts (ss @ [C.SSet(name', valE)]) (C.THalt(C.EVar name'))
            else
                let name' = gen.DeclareVar(name)
                wrapStmts (ss @ [C.SLet(name', valE)]) (C.THalt(C.EVar name'))

    | HL.Seq(_, _) ->
        // Flatten non-control-flow prefix iteratively to avoid stack overflow
        let stmts = ResizeArray<C.Stmt>()
        let mutable cur = e
        let mutable keepFlattening = true
        while keepFlattening do
            match cur with
            | HL.Seq(e1, e2) when not (gen.HasControlFlow e1) ->
                stmts.AddRange(stmtsOf gen e1)
                cur <- e2
            | _ ->
                keepFlattening <- false
        // cur is either a control-flow Seq or a terminal — recurse (bounded depth)
        let result =
            match cur with
            | HL.Seq(e1, e2) when gen.HasControlFlow e1 ->
                let t1 = convertTerm gen e1
                let t1' = replaceHalt (fun e ->
                    match e with
                    | C.ELit _ | C.EVar _ | C.EUndefined -> C.THalt C.EUndefined
                    | _ -> wrapStmts [C.SDo e] (C.THalt C.EUndefined)) t1
                C.TSeqTerm(t1', convertTerm gen e2)
            | HL.Seq(e1, e2) ->
                C.TSeqTerm(convertTerm gen e1, convertTerm gen e2)
            | _ ->
                convertTerm gen cur
        wrapStmts (List.ofSeq stmts) result

    | HL.IfTaggedBool(cond, thn, els) ->
        let ss, condE = exprOf gen cond
        wrapStmts ss (C.TIfTaggedBool(condE, convertTerm gen thn, convertTerm gen els))


    | HL.IfRawBool(cond, thn, els) ->
        let ss, condE = exprOf gen cond
        wrapStmts ss (C.TIfRawBool(condE, convertTerm gen thn, convertTerm gen els))


    | HL.Block(body) -> C.TBlock(convertTerm gen body)

    | HL.Loop(body) ->
        // HL.Loop: body repeats on fall-through; Break(0) exits.
        // Core TLoop serves as the break/continue target.
        // We convert the body with convertTermLoop which replaces
        // fall-through (THalt) with TContinue(0) to loop back.
        C.TLoop(convertTermLoop gen body)

    | HL.Break(depth, values) ->
        let ss, es = argsOf gen values
        wrapStmts ss (C.TBreak(depth, es))

    | HL.Continue(depth) -> C.TContinue(depth, [])

    | HL.Return(values) ->
        let ss, es = argsOf gen values
        wrapStmts ss (C.TReturn es)

    | HL.LetRec(bindings, body) ->
        gen.PushScope()
        for (name, _, _, _) in bindings do
            gen.AddKnownFunction(name)
        let funs = bindings |> List.map (fun (name, parms, rest, fbody) ->
            gen.PushScope()
            let parms' = HL.Params.all parms |> List.map gen.DeclareVar
            let rest' =
                match rest with
                | Some r -> Some(gen.DeclareVar r)
                | None -> None
            let body' = convertTerm gen fbody
            gen.PopScope()
            { C.FunDef.Name = name
              C.FunDef.Params = parms'
              C.FunDef.Rest = rest'
              C.FunDef.Conv = HL.Params.conv parms
              C.FunDef.Body = body' })
        let body' = convertTerm gen body
        gen.PopScope()
        C.TLetRec(funs, body')

    | HL.Throw(tag, payload) ->
        let ss, es = argsOf gen payload
        wrapStmts ss (C.TThrow(tag, es))

    | HL.Try(body, catches, catchAll) ->
        convertTry gen body catches catchAll


    | HL.Store(w, ptr, value) ->
        let s1, p = exprOf gen ptr
        let s2, v = exprOf gen value
        wrapStmts (s1 @ s2 @ [C.SStore(w, p, v)]) (C.THalt(C.ELit 0L))

    | HL.JsPropSet(obj, prop, value) ->
        let s1, o = exprOf gen obj
        let s2, v = exprOf gen value
        wrapStmts (s1 @ s2 @ [C.SJsPropSet(o, prop, v)]) (C.THalt v)

    | HL.JsPropSetDyn(obj, key, value) ->
        let s1, o = exprOf gen obj
        let s2, k = exprOf gen key
        let s3, v = exprOf gen value
        wrapStmts (s1 @ s2 @ s3 @ [C.SJsPropSetDyn(o, k, v)]) (C.THalt v)



    | HL.Lambda _ -> failwith "Lambda should be closure-converted before HLToCore"

/// Convert a loop body: like convertTerm but replaces fall-through (THalt)
/// with TContinue(0) to loop back.
and convertTermLoop (gen: FreshGen) (e: HL.Expr) : C.Term =
    match e with
    // Expressions that would normally fall through → TContinue(0) instead
    | HL.Lit _ | HL.Var _
    | HL.Op _ | HL.JsOp _ | HL.Load _ | HL.JsPropGet _ | HL.JsPropGetDyn _
    | HL.JsNewArray _ | HL.ICGet _
    | HL.RuntimeCall _ | HL.JsCall _ | HL.PlainClosureCall _ | HL.WasmCall _
    | HL.SemanticBuiltin _ | HL.Intrinsic _ ->
        let ss, _ = exprOf gen e
        wrapStmts ss (C.TContinue(0, []))

    | HL.Let(names, rhs, body) ->
        let name = List.head names
        if gen.HasControlFlow rhs then
            let rhsTerm = convertTerm gen rhs
            gen.PushScope()
            let name' = gen.DeclareVar(name)
            let setTerm = replaceHalt (fun rhsVal ->
                wrapStmts [C.SSet(name', rhsVal)] (C.THalt C.EUndefined)) rhsTerm
            let bodyTerm = convertTermLoop gen body
            gen.PopScope()
            wrapStmts [C.SLet(name', C.EUndefined)]
                (C.TSeqTerm(setTerm, bodyTerm))
        else
            let ss, rhsE = exprOf gen rhs
            gen.PushScope()
            let name' = gen.DeclareVar(name)
            let bodyTerm = convertTermLoop gen body
            gen.PopScope()
            wrapStmts (ss @ [C.SLet(name', rhsE)]) bodyTerm

    | HL.Set(name, value) ->
        let isDeclared = gen.IsDeclared(name)
        if gen.HasControlFlow value then
            let valTerm = convertTerm gen value
            let name' =
                if isDeclared then gen.Lookup name
                else gen.DeclareVar(name)
            let setTerm = replaceHalt (fun v ->
                if isDeclared then
                    wrapStmts [C.SSet(name', v)] (C.THalt C.EUndefined)
                else
                    wrapStmts [C.SLet(name', v)] (C.THalt C.EUndefined)) valTerm
            C.TSeqTerm(setTerm, C.TContinue(0, []))
        else
            let ss, valE = exprOf gen value
            if isDeclared then
                wrapStmts (ss @ [C.SSet(gen.Lookup name, valE)]) (C.TContinue(0, []))
            else
                let name' = gen.DeclareVar(name)
                wrapStmts (ss @ [C.SLet(name', valE)]) (C.TContinue(0, []))

    | HL.Seq(_, _) ->
        // Flatten non-control-flow prefix iteratively to avoid stack overflow
        let stmts = ResizeArray<C.Stmt>()
        let mutable cur = e
        let mutable keepFlattening = true
        while keepFlattening do
            match cur with
            | HL.Seq(e1, e2) when not (gen.HasControlFlow e1) ->
                stmts.AddRange(stmtsOf gen e1)
                cur <- e2
            | _ ->
                keepFlattening <- false
        let result =
            match cur with
            | HL.Seq(e1, e2) when gen.HasControlFlow e1 ->
                let t1 = convertTerm gen e1
                let t1' = replaceHalt (fun e ->
                    match e with
                    | C.ELit _ | C.EVar _ | C.EUndefined -> C.THalt C.EUndefined
                    | _ -> wrapStmts [C.SDo e] (C.THalt C.EUndefined)) t1
                C.TSeqTerm(t1', convertTermLoop gen e2)
            | HL.Seq(e1, e2) ->
                C.TSeqTerm(convertTerm gen e1, convertTermLoop gen e2)
            | _ ->
                convertTermLoop gen cur
        wrapStmts (List.ofSeq stmts) result

    | HL.IfTaggedBool(cond, thn, els) ->
        let ss, condE = exprOf gen cond
        wrapStmts ss (C.TIfTaggedBool(condE, convertTermLoop gen thn, convertTermLoop gen els))


    | HL.IfRawBool(cond, thn, els) ->
        let ss, condE = exprOf gen cond
        wrapStmts ss (C.TIfRawBool(condE, convertTermLoop gen thn, convertTermLoop gen els))


    | HL.Store(w, ptr, value) ->
        let s1, p = exprOf gen ptr
        let s2, v = exprOf gen value
        wrapStmts (s1 @ s2 @ [C.SStore(w, p, v)]) (C.TContinue(0, []))

    | HL.JsPropSet(obj, prop, value) ->
        let s1, o = exprOf gen obj
        let s2, v = exprOf gen value
        wrapStmts (s1 @ s2 @ [C.SJsPropSet(o, prop, v)]) (C.TContinue(0, []))

    | HL.JsPropSetDyn(obj, key, value) ->
        let s1, o = exprOf gen obj
        let s2, k = exprOf gen key
        let s3, v = exprOf gen value
        wrapStmts (s1 @ s2 @ s3 @ [C.SJsPropSetDyn(o, k, v)]) (C.TContinue(0, []))


    // Control flow: these don't fall through, so delegate to convertTerm
    | HL.Block _ | HL.Loop _ | HL.Break _ | HL.Continue _ | HL.Return _
    | HL.LetRec _ | HL.Throw _ | HL.Try _
    | HL.Lambda _ ->
        convertTerm gen e

/// Convert HL Try/Catch to Core TTry
and convertTry (gen: FreshGen) (body: HL.Expr)
               (catches: (int * Ident list * HL.Expr) list)
               (catchAll: HL.Expr option) : C.Term =
    // The thrown value: a JS value (a tagged value or a reference).
    let exnVar = gen.Fresh("_exn") |> Ident.withKind ValueKind.Value
    let bodyTerm = convertTerm gen body
    let catches' =
        catches
        |> List.map (fun (tag, binds, handler) ->
            gen.PushScope()
            let binds' = binds |> List.map gen.DeclareVar
            let handler' = convertTerm gen handler
            gen.PopScope()
            (tag, binds', handler'))
    let catchAll' = catchAll |> Option.map (convertTerm gen)
    // Collect all catch binding variable names — we pre-define them before the try
    // so they dominate all paths (including post-letrec-call continuations in finally lowering)
    let allBindVars = catches' |> List.collect (fun (_, binds, _) -> binds)
    let handlerTerm =
        match catches', catchAll' with
        | [(_, binds, handler)], None ->
            let assignStmts = binds |> List.map (fun name -> C.SSet(name, C.EVar exnVar))
            wrapStmts assignStmts handler
        | [], Some handler ->
            handler
        | _ ->
            let tagVar = gen.Fresh("exn_tag") |> Ident.withKind ValueKind.Int
            let tagStmt = C.SLet(tagVar, C.ESemanticBuiltin(HL.semanticBuiltinRef RuntimeSemantics "get_exn_tag", []))
            wrapStmts [tagStmt] (convertCatchChain gen catches' catchAll' tagVar)
    let tryTerm = C.TTry(bodyTerm, exnVar, handlerTerm)
    // Pre-define catch binding variables so they dominate the entire try scope
    let preDefs = allBindVars |> List.map (fun name -> C.SLet(name, C.EUndefined))
    wrapStmts preDefs tryTerm

and convertCatchChain (gen: FreshGen) (catches: (int * Ident list * C.Term) list)
                      (catchAll: C.Term option) (tagVar: Ident) : C.Term =
    match catches with
    | [] ->
        match catchAll with
        | Some handler -> handler
        | None -> C.TThrow(-1, [C.EVar tagVar])
    | (tag, binds, handler) :: rest ->
        let cmpExpr = C.EPrim(ICmp(W64, Eq), [C.EVar tagVar; C.ELit(int64 tag)])
        let bindStmts = binds |> List.mapi (fun i name ->
            C.SSet(name, C.ESemanticBuiltin(HL.semanticBuiltinRef RuntimeSemantics "get_exn_payload", [C.ELit(int64 i)])))
        let matchTerm = wrapStmts bindStmts handler
        let nextTerm = convertCatchChain gen rest catchAll tagVar
        C.TIfRawBool(cmpExpr, matchTerm, nextTerm)

// ============================================================================
// Entry points
// ============================================================================

let private convertDirect (m: HL.Module) : C.Module =
    let main = HL.requireCoreBoundarySemantics "HLToCore" m.Main
    let gen = FreshGen()
    let mainTerm = convertTerm gen (liftCF gen main)
    { C.Module.Main = mainTerm }

let convert (m: HL.Module) : C.Module =
    let mutable result = Unchecked.defaultof<C.Module>
    let mutable error: exn option = None
    let worker =
        Thread(ThreadStart(fun () ->
            try
                result <- convertDirect m
            with ex ->
                error <- Some ex
        ), 1024 * 1024 * 1024)
    worker.Start()
    worker.Join()
    match error with
    | Some ex -> raise ex
    | None -> result
