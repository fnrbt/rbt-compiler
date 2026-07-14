/// Core binder uniquification safety net.
/// Re-freshens any source-level binders that still reach Core after HL lowering.
module Js.IR.CoreUniquify

open Js.IR.Ident
module FrameState = Js.IR.FrameState

module C = Js.IR.Core

let private legacyBuiltinError pass name =
    failwithf "%s requires explicit ESemanticBuiltin nodes; found legacy builtin '%s'" pass name

type private Env = Map<Ident, Ident list>

type private FreshGen(startNs: int) =
    let mutable nextNs = startNs
    member _.FreshSourceLike(v: Ident) : Ident =
        let fresh = (Ident.name v, nextNs)
        nextNs <- nextNs + 1
        fresh

let private lookup (env: Env) (v: Ident) : Ident =
    match Map.tryFind v env with
    | Some (u :: _) -> u
    | Some [] | None -> v

let private push (env: Env) (oldId: Ident) (freshId: Ident) : Env =
    let stack =
        match Map.tryFind oldId env with
        | Some ids -> freshId :: ids
        | None -> [freshId]
    Map.add oldId stack env

let private bindFresh (gen: FreshGen) (env: Env) (oldId: Ident) : Ident * Env =
    let fresh =
        if Ident.isSource oldId then gen.FreshSourceLike oldId
        else oldId
    if fresh <> oldId then FrameState.copy fresh oldId
    fresh, push env oldId fresh

let rec private maxNsExpr (e: C.Expr) : int =
    let maxExprs xs = xs |> List.fold (fun acc x -> max acc (maxNsExpr x)) 0
    match e with
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined -> 0
    | C.EVar v -> Ident.ns v
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args
    | C.EBuiltin(_, args) | C.ESemanticBuiltin(_, args) | C.EIntrinsic(_, args)
    | C.ECall(_, args) | C.ERuntimeCall(_, args) | C.EJsCall(_, args) | C.EJsClosureCall(_, args) | C.EInternalClosureCall(_, args) | C.EFSharpClosureCall(_, args) | C.EMakeClosure(_, args) ->
        maxExprs args
    | C.ELoad(_, ptr) | C.EAllocBox ptr | C.ELoadBox ptr
    | C.EJsPropGet(ptr, _) | C.EICGet(ptr, _, _) -> maxNsExpr ptr
    | C.EJsPropGetDyn(obj, key) | C.EJsArrayGet(obj, key) ->
        max (maxNsExpr obj) (maxNsExpr key)
    | C.EJsNewObject props ->
        props |> List.fold (fun acc (_, v) -> max acc (maxNsExpr v)) 0
    | C.EFuncAddr f -> Ident.ns f
    | C.EEnvGet _ -> 0

let private maxNsStmt (s: C.Stmt) : int =
    match s with
    | C.SLet(v, e) | C.SSet(v, e) -> max (Ident.ns v) (maxNsExpr e)
    | C.SDo e -> maxNsExpr e
    | C.SStore(_, a, b) | C.SJsPropSet(a, _, b) | C.SStoreBox(a, b) ->
        max (maxNsExpr a) (maxNsExpr b)
    | C.SJsPropSetDyn(a, b, c) | C.SJsArraySet(a, b, c) ->
        max (maxNsExpr a) (max (maxNsExpr b) (maxNsExpr c))

let rec private maxNsTerm (t: C.Term) : int =
    match t with
    | C.TSeq(stmts, term) ->
        max (stmts |> List.fold (fun acc s -> max acc (maxNsStmt s)) 0) (maxNsTerm term)
    | C.TSeqTerm(t1, t2) -> max (maxNsTerm t1) (maxNsTerm t2)
    | C.TIfJsBool(c, thn, els)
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
    | C.TAwait(e, site, r, k) ->
        max (maxNsExpr e) (max (Ident.ns site.AsyncPromise) (max (Ident.ns r) (maxNsTerm k)))
    | C.TYield(e, gs, r, k) ->
        max (maxNsExpr e) (max (Ident.ns gs) (max (Ident.ns r) (maxNsTerm k)))

let rec private rewriteExpr (gen: FreshGen) (env: Env) (e: C.Expr) : C.Expr =
    match e with
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined -> e
    | C.EVar v -> C.EVar(lookup env v)
    | C.EPrim(op, args) -> C.EPrim(op, args |> List.map (rewriteExpr gen env))
    | C.EJsPrim(op, args) -> C.EJsPrim(op, args |> List.map (rewriteExpr gen env))
    | C.ELoad(w, ptr) -> C.ELoad(w, rewriteExpr gen env ptr)
    | C.EJsPropGet(obj, prop) -> C.EJsPropGet(rewriteExpr gen env obj, prop)
    | C.EJsPropGetDyn(obj, key) -> C.EJsPropGetDyn(rewriteExpr gen env obj, rewriteExpr gen env key)
    | C.EJsArrayGet(arr, idx) -> C.EJsArrayGet(rewriteExpr gen env arr, rewriteExpr gen env idx)
    | C.EJsNewArray elems -> C.EJsNewArray(elems |> List.map (rewriteExpr gen env))
    | C.EJsNewObject props -> C.EJsNewObject(props |> List.map (fun (k, v) -> k, rewriteExpr gen env v))
    | C.EFuncAddr f -> C.EFuncAddr(lookup env f)
    | C.EICGet(obj, h, ic) -> C.EICGet(rewriteExpr gen env obj, h, ic)
    | C.ECall(f, args) -> C.ECall(rewriteExpr gen env f, args |> List.map (rewriteExpr gen env))
    | C.ERuntimeCall(f, args) -> C.ERuntimeCall(rewriteExpr gen env f, args |> List.map (rewriteExpr gen env))
    | C.EJsCall(f, args) -> C.EJsCall(rewriteExpr gen env f, args |> List.map (rewriteExpr gen env))
    | C.EJsClosureCall(f, args) -> C.EJsClosureCall(rewriteExpr gen env f, args |> List.map (rewriteExpr gen env))
    | C.EInternalClosureCall(f, args) -> C.EInternalClosureCall(rewriteExpr gen env f, args |> List.map (rewriteExpr gen env))
    | C.EFSharpClosureCall(f, args) -> C.EFSharpClosureCall(rewriteExpr gen env f, args |> List.map (rewriteExpr gen env))
    | C.EBuiltin(name, _) -> legacyBuiltinError "CoreUniquify" name
    | C.ESemanticBuiltin(builtin, args) -> C.ESemanticBuiltin(builtin, args |> List.map (rewriteExpr gen env))
    | C.EIntrinsic(intr, args) -> C.EIntrinsic(intr, args |> List.map (rewriteExpr gen env))
    | C.EMakeClosure(f, caps) -> C.EMakeClosure(lookup env f, caps |> List.map (rewriteExpr gen env))
    | C.EEnvGet _ -> e
    | C.EAllocBox init -> C.EAllocBox(rewriteExpr gen env init)
    | C.ELoadBox box -> C.ELoadBox(rewriteExpr gen env box)

let private rewriteStmt (gen: FreshGen) (env: Env) (s: C.Stmt) : C.Stmt * Env =
    match s with
    | C.SLet(v, e) ->
        let e' = rewriteExpr gen env e
        let v', env' = bindFresh gen env v
        C.SLet(v', e'), env'
    | C.SSet(v, e) -> C.SSet(lookup env v, rewriteExpr gen env e), env
    | C.SDo e -> C.SDo(rewriteExpr gen env e), env
    | C.SStore(w, a, b) -> C.SStore(w, rewriteExpr gen env a, rewriteExpr gen env b), env
    | C.SJsPropSet(a, p, b) -> C.SJsPropSet(rewriteExpr gen env a, p, rewriteExpr gen env b), env
    | C.SJsPropSetDyn(a, b, c) ->
        C.SJsPropSetDyn(rewriteExpr gen env a, rewriteExpr gen env b, rewriteExpr gen env c), env
    | C.SJsArraySet(a, b, c) ->
        C.SJsArraySet(rewriteExpr gen env a, rewriteExpr gen env b, rewriteExpr gen env c), env
    | C.SStoreBox(a, b) -> C.SStoreBox(rewriteExpr gen env a, rewriteExpr gen env b), env

let rec private rewriteTerm (gen: FreshGen) (env: Env) (t: C.Term) : C.Term =
    match t with
    | C.TSeq(stmts, term) ->
        let stmts', env' =
            (([], env), stmts)
            ||> List.fold (fun (acc, envCur) s ->
                let s', envNext = rewriteStmt gen envCur s
                (s' :: acc, envNext))
        C.TSeq(List.rev stmts', rewriteTerm gen env' term)
    | C.TSeqTerm(t1, t2) -> C.TSeqTerm(rewriteTerm gen env t1, rewriteTerm gen env t2)
    | C.TIfJsBool(c, thn, els) -> C.TIfJsBool(rewriteExpr gen env c, rewriteTerm gen env thn, rewriteTerm gen env els)
    | C.TIfRawBool(c, thn, els) -> C.TIfRawBool(rewriteExpr gen env c, rewriteTerm gen env thn, rewriteTerm gen env els)
    | C.TBlock body -> C.TBlock(rewriteTerm gen env body)
    | C.TLoop body -> C.TLoop(rewriteTerm gen env body)
    | C.TBreak(n, vs) -> C.TBreak(n, vs |> List.map (rewriteExpr gen env))
    | C.TContinue(n, vs) -> C.TContinue(n, vs |> List.map (rewriteExpr gen env))
    | C.TReturn vs -> C.TReturn(vs |> List.map (rewriteExpr gen env))
    | C.TLetRec(funs, body) ->
        let funInfo, envWithNames =
            (([], env), funs)
            ||> List.fold (fun (acc, envCur) f ->
                let name', envNext = bindFresh gen envCur f.Name
                ((f, name') :: acc, envNext))
        let funs' =
            funInfo |> List.rev |> List.map (fun (f, name') ->
                let params', envBody =
                    (([], envWithNames), f.Params)
                    ||> List.fold (fun (acc, envCur) p ->
                        let p', envNext = bindFresh gen envCur p
                        (p' :: acc, envNext))
                let rest', envBody =
                    match f.Rest with
                    | Some r ->
                        let r', envNext = bindFresh gen envBody r
                        Some r', envNext
                    | None -> None, envBody
                { f with
                    Name = name'
                    Params = List.rev params'
                    Rest = rest'
                    Body = rewriteTerm gen envBody f.Body })
        C.TLetRec(funs', rewriteTerm gen envWithNames body)
    | C.TTry(body, exn, handler) ->
        let exn', envHandler = bindFresh gen env exn
        C.TTry(rewriteTerm gen env body, exn', rewriteTerm gen envHandler handler)
    | C.TThrow(tag, vs) -> C.TThrow(tag, vs |> List.map (rewriteExpr gen env))
    | C.THalt e -> C.THalt(rewriteExpr gen env e)
    | C.TAwait(e, site, r, k) ->
        let r', envK = bindFresh gen env r
        C.TAwait(rewriteExpr gen env e, { site with AsyncPromise = lookup env site.AsyncPromise }, r', rewriteTerm gen envK k)
    | C.TYield(e, gs, r, k) ->
        let r', envK = bindFresh gen env r
        C.TYield(rewriteExpr gen env e, lookup env gs, r', rewriteTerm gen envK k)

let convert (m: C.Module) : C.Module =
    let gen = FreshGen(maxNsTerm m.Main + 1)
    { C.Module.Main = rewriteTerm gen Map.empty m.Main }
