/// Core binder uniquification safety net.
/// Re-freshens any source-level binders that still reach Core after HL lowering.
module Js.IR.CoreUniquify

open Js.IR.Ident

module C = Js.IR.Core

let private legacyBuiltinError pass name =
    failwithf "%s requires explicit ESemanticBuiltin nodes; found legacy builtin '%s'" pass name

// Only the innermost binding is visible. Restore shadowed bindings at scope
// exit rather than building a persistent search tree at each declaration.
type private Env() =
    let visible = System.Collections.Generic.Dictionary<Ident, Ident>()
    let undo = ResizeArray<struct (Ident * Ident voption)>()
    member _.Mark = undo.Count
    member _.Lookup(v: Ident) =
        match visible.TryGetValue v with true, u -> u | _ -> v
    member _.Bind(v: Ident, fresh: Ident) =
        let previous = match visible.TryGetValue v with true, u -> ValueSome u | _ -> ValueNone
        undo.Add(struct (v, previous))
        visible.[v] <- fresh
    member _.Restore(mark: int) =
        for i = undo.Count - 1 downto mark do
            let struct (v, previous) = undo.[i]
            match previous with
            | ValueSome u -> visible.[v] <- u
            | ValueNone -> visible.Remove v |> ignore
        undo.RemoveRange(mark, undo.Count - mark)

type private FreshGen(startNs: int) =
    let mutable nextNs = startNs
    member _.FreshSourceLike(v: Ident) : Ident =
        let fresh = Ident.renamed v (Ident.name v) nextNs
        nextNs <- nextNs + 1
        fresh

let private lookup (env: Env) v = env.Lookup v

let private bindFresh (gen: FreshGen) (env: Env) (v: Ident) =
    let fresh = if Ident.isSource v then gen.FreshSourceLike v else v
    env.Bind(v, fresh)
    fresh

let rec private maxNsExpr (e: C.Expr) : int =
    let maxExprs xs = xs |> List.fold (fun acc x -> max acc (maxNsExpr x)) 0
    match e with
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined -> 0
    | C.EVar v -> Ident.ns v
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.ESemanticBuiltin(_, args) | C.EIntrinsic(_, args)
    | C.ECall(_, args) | C.ERuntimeCall(_, args) | C.EJsCall(_, args) | C.EJsClosureCall(_, args) | C.EInternalClosureCall(_, args, _) | C.EPlainClosureCall(_, args, _) | C.EMakeClosure(_, args) ->
        maxExprs args
    | C.ELoad(_, _, ptr) | C.EAllocBox ptr | C.ELoadBox ptr
    | C.EJsPropGet(ptr, _) | C.EICGet(ptr, _, _) -> maxNsExpr ptr
    | C.EJsPropGetDyn(obj, key) ->
        max (maxNsExpr obj) (maxNsExpr key)
    | C.EFuncAddr f -> Ident.ns f
    | C.EEnvGet _ -> 0

let private maxNsStmt (s: C.Stmt) : int =
    match s with
    | C.SLet(v, e) | C.SSet(v, e) -> max (Ident.ns v) (maxNsExpr e)
    | C.SDo e -> maxNsExpr e
    | C.SStore(_, a, b) | C.SJsPropSet(a, _, b) | C.SStoreBox(a, b) ->
        max (maxNsExpr a) (maxNsExpr b)
    | C.SJsPropSetDyn(a, b, c) ->
        max (maxNsExpr a) (max (maxNsExpr b) (maxNsExpr c))

let rec private maxNsTerm (t: C.Term) : int =
    match t with
    | C.TSeq(stmts, term) ->
        max (stmts |> List.fold (fun acc s -> max acc (maxNsStmt s)) 0) (maxNsTerm term)
    | C.TSeqTerm(t1, t2) -> max (maxNsTerm t1) (maxNsTerm t2)
    | C.TIfTaggedBool(c, thn, els)
    | C.TIfRawBool(c, thn, els) -> max (maxNsExpr c) (max (maxNsTerm thn) (maxNsTerm els))
    | C.TBlock body | C.TLoop body -> maxNsTerm body
    | C.TBreak(_, vs) | C.TContinue(_, vs) | C.TReturn vs | C.TThrow(_, vs) ->
        vs |> List.fold (fun acc v -> max acc (maxNsExpr v)) 0
    | C.TLetRec(funs, body) ->
        let funMax =
            funs |> List.fold (fun acc f ->
                let paramsMax = f.Params |> List.fold (fun pacc p -> max pacc (Ident.ns p)) 0
                let restMax = f.Rest |> Option.map Ident.ns |> Option.defaultValue 0
                max acc (max (Ident.ns f.Name) (max paramsMax (max restMax (maxNsTerm f.Body))))
            ) 0
        max funMax (maxNsTerm body)
    | C.TTry(body, exn, handler) ->
        max (Ident.ns exn) (max (maxNsTerm body) (maxNsTerm handler))
    | C.THalt e -> maxNsExpr e

let rec private rewriteExpr (gen: FreshGen) (env: Env) (e: C.Expr) : C.Expr =
    match e with
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined -> e
    | C.EVar v -> C.EVar(lookup env v)
    | C.EPrim(op, args) -> C.EPrim(op, args |> List.map (rewriteExpr gen env))
    | C.EJsPrim(op, args) -> C.EJsPrim(op, args |> List.map (rewriteExpr gen env))
    | C.ELoad(w, k, ptr) -> C.ELoad(w, k, rewriteExpr gen env ptr)
    | C.EJsPropGet(obj, prop) -> C.EJsPropGet(rewriteExpr gen env obj, prop)
    | C.EJsPropGetDyn(obj, key) -> C.EJsPropGetDyn(rewriteExpr gen env obj, rewriteExpr gen env key)
    | C.EJsNewArray elems -> C.EJsNewArray(elems |> List.map (rewriteExpr gen env))
    | C.EFuncAddr f -> C.EFuncAddr(lookup env f)
    | C.EICGet(obj, h, ic) -> C.EICGet(rewriteExpr gen env obj, h, ic)
    | C.ECall(f, args) -> C.ECall(rewriteExpr gen env f, args |> List.map (rewriteExpr gen env))
    | C.ERuntimeCall(f, args) -> C.ERuntimeCall(rewriteExpr gen env f, args |> List.map (rewriteExpr gen env))
    | C.EJsCall(f, args) -> C.EJsCall(rewriteExpr gen env f, args |> List.map (rewriteExpr gen env))
    | C.EJsClosureCall(f, args) -> C.EJsClosureCall(rewriteExpr gen env f, args |> List.map (rewriteExpr gen env))
    | C.EInternalClosureCall(f, args, result) -> C.EInternalClosureCall(rewriteExpr gen env f, args |> List.map (rewriteExpr gen env), result)
    | C.EPlainClosureCall(f, args, result) -> C.EPlainClosureCall(rewriteExpr gen env f, args |> List.map (rewriteExpr gen env), result)
    | C.EBuiltin(name, _) -> legacyBuiltinError "CoreUniquify" name
    | C.ESemanticBuiltin(builtin, args) -> C.ESemanticBuiltin(builtin, args |> List.map (rewriteExpr gen env))
    | C.EIntrinsic(intr, args) -> C.EIntrinsic(intr, args |> List.map (rewriteExpr gen env))
    | C.EMakeClosure(f, caps) -> C.EMakeClosure(lookup env f, caps |> List.map (rewriteExpr gen env))
    | C.EEnvGet _ -> e
    | C.EAllocBox init -> C.EAllocBox(rewriteExpr gen env init)
    | C.ELoadBox box -> C.ELoadBox(rewriteExpr gen env box)

let private rewriteStmt (gen: FreshGen) (env: Env) (s: C.Stmt) : C.Stmt =
    match s with
    | C.SLet(v, e) ->
        let e' = rewriteExpr gen env e
        C.SLet(bindFresh gen env v, e')
    | C.SSet(v, e) -> C.SSet(lookup env v, rewriteExpr gen env e)
    | C.SDo e -> C.SDo(rewriteExpr gen env e)
    | C.SStore(w, a, b) -> C.SStore(w, rewriteExpr gen env a, rewriteExpr gen env b)
    | C.SJsPropSet(a, p, b) -> C.SJsPropSet(rewriteExpr gen env a, p, rewriteExpr gen env b)
    | C.SJsPropSetDyn(a, b, c) ->
        C.SJsPropSetDyn(rewriteExpr gen env a, rewriteExpr gen env b, rewriteExpr gen env c)
    | C.SStoreBox(a, b) -> C.SStoreBox(rewriteExpr gen env a, rewriteExpr gen env b)

let rec private rewriteTerm (gen: FreshGen) (env: Env) (t: C.Term) : C.Term =
    match t with
    | C.TSeq(stmts, term) ->
        let mark = env.Mark
        let stmts' = List.map (rewriteStmt gen env) stmts
        let body = rewriteTerm gen env term
        env.Restore mark
        C.TSeq(stmts', body)
    | C.TSeqTerm(t1, t2) -> C.TSeqTerm(rewriteTerm gen env t1, rewriteTerm gen env t2)
    | C.TIfTaggedBool(c, thn, els) -> C.TIfTaggedBool(rewriteExpr gen env c, rewriteTerm gen env thn, rewriteTerm gen env els)
    | C.TIfRawBool(c, thn, els) -> C.TIfRawBool(rewriteExpr gen env c, rewriteTerm gen env thn, rewriteTerm gen env els)
    | C.TBlock body -> C.TBlock(rewriteTerm gen env body)
    | C.TLoop body -> C.TLoop(rewriteTerm gen env body)
    | C.TBreak(n, vs) -> C.TBreak(n, vs |> List.map (rewriteExpr gen env))
    | C.TContinue(n, vs) -> C.TContinue(n, vs |> List.map (rewriteExpr gen env))
    | C.TReturn vs -> C.TReturn(vs |> List.map (rewriteExpr gen env))
    | C.TLetRec(funs, body) ->
        let mark = env.Mark
        let named = funs |> List.map (fun f -> f, bindFresh gen env f.Name)
        let funs' =
            named |> List.map (fun (f, name) ->
                let paramsMark = env.Mark
                let pars = List.map (bindFresh gen env) f.Params
                let rest = Option.map (bindFresh gen env) f.Rest
                let body = rewriteTerm gen env f.Body
                env.Restore paramsMark
                { f with Name = name; Params = pars; Rest = rest; Body = body })
        let continuation = rewriteTerm gen env body
        env.Restore mark
        C.TLetRec(funs', continuation)
    | C.TTry(body, exn, handler) ->
        // Preserve the namespace order: reserve the exception name before
        // rewriting the protected body, but bind it only in the handler.
        let exn' = if Ident.isSource exn then gen.FreshSourceLike exn else exn
        let protectedBody = rewriteTerm gen env body
        let mark = env.Mark
        env.Bind(exn, exn')
        let catchBody = rewriteTerm gen env handler
        env.Restore mark
        C.TTry(protectedBody, exn', catchBody)
    | C.TThrow(tag, vs) -> C.TThrow(tag, vs |> List.map (rewriteExpr gen env))
    | C.THalt e -> C.THalt(rewriteExpr gen env e)

let convert (m: C.Module) : C.Module =
    let gen = FreshGen(maxNsTerm m.Main + 1)
    { C.Module.Main = rewriteTerm gen (Env()) m.Main }
