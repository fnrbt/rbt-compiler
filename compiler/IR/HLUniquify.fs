/// HighLang binder uniquification.
/// Makes every source-level binder occurrence globally unique while preserving
/// free/global identifiers and compiler-generated names.
module Js.IR.HLUniquify

open Js.IR.Ident
open System.Threading

module HL = Js.IR.HighLang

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
    | Some [] -> v
    | None -> v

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
    fresh, push env oldId fresh

let private collectSeq (e: HL.Expr) : HL.Expr list * HL.Expr =
    let rec loop acc cur =
        match cur with
        | HL.Seq(a, b) -> loop (a :: acc) b
        | _ -> List.rev acc, cur
    loop [] e

let private rebuildSeq (prefix: HL.Expr list) (tail: HL.Expr) : HL.Expr =
    (tail, List.rev prefix) ||> List.fold (fun acc part -> HL.Seq(part, acc))

let rec private maxNs (e: HL.Expr) : int =
    let maxExprs xs = xs |> List.fold (fun acc x -> max acc (maxNs x)) 0
    match e with
    | HL.Lit _ -> 0
    | HL.Var v -> Ident.ns v
    | HL.Let(names, value, body) ->
        max (names |> List.fold (fun acc n -> max acc (Ident.ns n)) 0) (max (maxNs value) (maxNs body))
    | HL.Set(name, value) -> max (Ident.ns name) (maxNs value)
    | HL.LetRec(bindings, body) ->
        let bindMax =
            bindings |> List.fold (fun acc (n, ps, rest, b) ->
                let psMax = ps |> List.fold (fun pacc p -> max pacc (Ident.ns p)) 0
                let restMax = rest |> Option.map Ident.ns |> Option.defaultValue 0
                max acc (max (Ident.ns n) (max psMax (max restMax (maxNs b))))
            ) 0
        max bindMax (maxNs body)
    | HL.Lambda(parms, rest, body) ->
        let psMax = parms |> List.fold (fun acc p -> max acc (Ident.ns p)) 0
        let restMax = rest |> Option.map Ident.ns |> Option.defaultValue 0
        max (max psMax restMax) (maxNs body)
    | HL.Seq _ ->
        let prefix, tail = collectSeq e
        prefix |> List.fold (fun acc part -> max acc (maxNs part)) (maxNs tail)
    | HL.IfJsBool(c, t, e2)
    | HL.IfFSharpBool(c, t, e2)
    | HL.IfRawBool(c, t, e2)
    | HL.IfJsTruthy(c, t, e2) -> max (maxNs c) (max (maxNs t) (maxNs e2))
    | HL.Block body | HL.Loop body -> maxNs body
    | HL.Break(_, vs) | HL.Return vs -> maxExprs vs
    | HL.Continue _ | HL.Rethrow _ -> 0
    | HL.Op(_, args) | HL.FSharpOp(_, args) | HL.JsOp(_, args) | HL.JsNewArray args
    | HL.SemanticBuiltin(_, args) | HL.Intrinsic(_, args) ->
        maxExprs args
    | HL.FSharpFieldGet(_, receiver, slot) -> max (maxNs receiver) (maxNs slot)
    | HL.FSharpFieldSet(_, receiver, slot, value) -> max (maxNs receiver) (max (maxNs slot) (maxNs value))
    | HL.Load(_, ptr) -> maxNs ptr
    | HL.Store(_, ptr, v) -> max (maxNs ptr) (maxNs v)
    | HL.JsPropGet(obj, _) | HL.ICGet(obj, _, _) -> maxNs obj
    | HL.JsPropSet(obj, _, v) -> max (maxNs obj) (maxNs v)
    | HL.JsPropGetDyn(obj, key) | HL.JsArrayGet(obj, key) -> max (maxNs obj) (maxNs key)
    | HL.JsPropSetDyn(obj, key, v) | HL.JsArraySet(obj, key, v) ->
        max (maxNs obj) (max (maxNs key) (maxNs v))
    | HL.JsNewObject props ->
        props |> List.fold (fun acc (_, v) -> max acc (maxNs v)) 0
    | HL.RuntimeCall(f, args)
    | HL.JsCall(f, args)
    | HL.FSharpCall(f, args)
    | HL.WasmCall(f, args) -> max (maxNs f) (maxExprs args)
    | HL.Throw(_, payload) -> maxExprs payload
    | HL.Try(body, catches, catchAll) ->
        let catchMax =
            catches |> List.fold (fun acc (_, binds, handler) ->
                let bindMax = binds |> List.fold (fun bacc b -> max bacc (Ident.ns b)) 0
                max acc (max bindMax (maxNs handler))
            ) 0
        let catchAllMax = catchAll |> Option.map maxNs |> Option.defaultValue 0
        max (maxNs body) (max catchMax catchAllMax)
    | HL.Await(promise, site) -> max (maxNs promise) (Ident.ns site.AsyncPromise)
    | HL.Yield(value, genState) -> max (maxNs value) (Ident.ns genState)

let rec private rewrite (gen: FreshGen) (env: Env) (e: HL.Expr) : HL.Expr =
    match e with
    | HL.Lit _ -> e
    | HL.Var v -> HL.Var(lookup env v)
    | HL.Let(names, value, body) ->
        let value' = rewrite gen env value
        let freshNames, env' =
            (([], env), names)
            ||> List.fold (fun (acc, envCur) name ->
                let fresh, envNext = bindFresh gen envCur name
                (fresh :: acc, envNext))
        HL.Let(List.rev freshNames, value', rewrite gen env' body)
    | HL.Set(name, value) -> HL.Set(lookup env name, rewrite gen env value)
    | HL.LetRec(bindings, body) ->
        let freshNames, envWithNames =
            (([], env), bindings)
            ||> List.fold (fun (acc, envCur) (name, parms, rest, b) ->
                let fresh, envNext = bindFresh gen envCur name
                ((name, fresh, parms, rest, b) :: acc, envNext))
        let bindings' =
            freshNames |> List.rev |> List.map (fun (_, freshName, parms, rest, b) ->
                let freshParams, envForBody =
                    (([], envWithNames), parms)
                    ||> List.fold (fun (acc, envCur) p ->
                        let p', envNext = bindFresh gen envCur p
                        (p' :: acc, envNext))
                let freshRest, envForBody =
                    match rest with
                    | Some r ->
                        let r', envNext = bindFresh gen envForBody r
                        Some r', envNext
                    | None -> None, envForBody
                (freshName, List.rev freshParams, freshRest, rewrite gen envForBody b))
        HL.LetRec(bindings', rewrite gen envWithNames body)
    | HL.Lambda(parms, rest, body) ->
        let freshParams, envBody =
            (([], env), parms)
            ||> List.fold (fun (acc, envCur) p ->
                let p', envNext = bindFresh gen envCur p
                (p' :: acc, envNext))
        let freshRest, envBody =
            match rest with
            | Some r ->
                let r', envNext = bindFresh gen envBody r
                Some r', envNext
            | None -> None, envBody
        HL.Lambda(List.rev freshParams, freshRest, rewrite gen envBody body)
    | HL.Seq _ ->
        let prefix, tail = collectSeq e
        let prefix' = prefix |> List.map (rewrite gen env)
        let tail' = rewrite gen env tail
        rebuildSeq prefix' tail'
    | HL.IfJsBool(c, t, e2) -> HL.IfJsBool(rewrite gen env c, rewrite gen env t, rewrite gen env e2)
    | HL.IfFSharpBool(c, t, e2) -> HL.IfFSharpBool(rewrite gen env c, rewrite gen env t, rewrite gen env e2)
    | HL.IfRawBool(c, t, e2) -> HL.IfRawBool(rewrite gen env c, rewrite gen env t, rewrite gen env e2)
    | HL.IfJsTruthy(c, t, e2) -> HL.IfJsTruthy(rewrite gen env c, rewrite gen env t, rewrite gen env e2)
    | HL.Block body -> HL.Block(rewrite gen env body)
    | HL.Loop body -> HL.Loop(rewrite gen env body)
    | HL.Break(d, vs) -> HL.Break(d, vs |> List.map (rewrite gen env))
    | HL.Continue _ -> e
    | HL.Return vs -> HL.Return(vs |> List.map (rewrite gen env))
    | HL.Op(op, args) -> HL.Op(op, args |> List.map (rewrite gen env))
    | HL.FSharpOp(op, args) -> HL.FSharpOp(op, args |> List.map (rewrite gen env))
    | HL.FSharpFieldGet(op, receiver, slot) -> HL.FSharpFieldGet(op, rewrite gen env receiver, rewrite gen env slot)
    | HL.FSharpFieldSet(op, receiver, slot, value) -> HL.FSharpFieldSet(op, rewrite gen env receiver, rewrite gen env slot, rewrite gen env value)
    | HL.Load(w, ptr) -> HL.Load(w, rewrite gen env ptr)
    | HL.Store(w, ptr, v) -> HL.Store(w, rewrite gen env ptr, rewrite gen env v)
    | HL.JsOp(op, args) -> HL.JsOp(op, args |> List.map (rewrite gen env))
    | HL.JsPropGet(obj, prop) -> HL.JsPropGet(rewrite gen env obj, prop)
    | HL.JsPropSet(obj, prop, v) -> HL.JsPropSet(rewrite gen env obj, prop, rewrite gen env v)
    | HL.JsPropGetDyn(obj, key) -> HL.JsPropGetDyn(rewrite gen env obj, rewrite gen env key)
    | HL.JsPropSetDyn(obj, key, v) -> HL.JsPropSetDyn(rewrite gen env obj, rewrite gen env key, rewrite gen env v)
    | HL.JsArrayGet(arr, idx) -> HL.JsArrayGet(rewrite gen env arr, rewrite gen env idx)
    | HL.JsArraySet(arr, idx, v) -> HL.JsArraySet(rewrite gen env arr, rewrite gen env idx, rewrite gen env v)
    | HL.JsNewArray elems -> HL.JsNewArray(elems |> List.map (rewrite gen env))
    | HL.JsNewObject props -> HL.JsNewObject(props |> List.map (fun (k, v) -> k, rewrite gen env v))
    | HL.RuntimeCall(f, args) -> HL.RuntimeCall(rewrite gen env f, args |> List.map (rewrite gen env))
    | HL.JsCall(f, args) -> HL.JsCall(rewrite gen env f, args |> List.map (rewrite gen env))
    | HL.FSharpCall(f, args) -> HL.FSharpCall(rewrite gen env f, args |> List.map (rewrite gen env))
    | HL.WasmCall(f, args) -> HL.WasmCall(rewrite gen env f, args |> List.map (rewrite gen env))
    | HL.SemanticBuiltin(builtin, args) -> HL.SemanticBuiltin(builtin, args |> List.map (rewrite gen env))
    | HL.Intrinsic(intr, args) -> HL.Intrinsic(intr, args |> List.map (rewrite gen env))
    | HL.Throw(tag, payload) -> HL.Throw(tag, payload |> List.map (rewrite gen env))
    | HL.Try(body, catches, catchAll) ->
        let catches' =
            catches |> List.map (fun (tag, binds, handler) ->
                let freshBinds, envHandler =
                    (([], env), binds)
                    ||> List.fold (fun (acc, envCur) b ->
                        let b', envNext = bindFresh gen envCur b
                        (b' :: acc, envNext))
                (tag, List.rev freshBinds, rewrite gen envHandler handler))
        HL.Try(rewrite gen env body, catches', catchAll |> Option.map (rewrite gen env))
    | HL.Rethrow _ -> e
    | HL.ICGet(obj, propHash, icDataAddr) -> HL.ICGet(rewrite gen env obj, propHash, icDataAddr)
    | HL.Await(promise, site) ->
        HL.Await(rewrite gen env promise, { site with AsyncPromise = lookup env site.AsyncPromise })
    | HL.Yield(value, genState) -> HL.Yield(rewrite gen env value, lookup env genState)

let private convertDirect (m: HL.Module) : HL.Module =
    let gen = FreshGen(maxNs m.Main + 1)
    { HL.Module.Main = rewrite gen Map.empty m.Main }

let convert (m: HL.Module) : HL.Module =
    let mutable result = Unchecked.defaultof<HL.Module>
    let mutable error: exn option = None
    let worker =
        Thread(ThreadStart(fun () ->
            try
                result <- convertDirect m
            with ex ->
                error <- Some ex
        ), 64 * 1024 * 1024)
    worker.Start()
    worker.Join()
    match error with
    | Some ex -> raise ex
    | None -> result
