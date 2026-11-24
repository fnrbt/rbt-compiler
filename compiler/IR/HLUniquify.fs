/// HighLang binder uniquification.
/// Makes every source-level binder occurrence globally unique while preserving
/// free/global identifiers and compiler-generated names.
module Js.IR.HLUniquify

open Js.IR.Ident
open System.Collections.Generic

module HL = Js.IR.HighLang

type private Env = Map<Ident, Ident>

type private FreshGen(startNs: int) =
    let mutable nextNs = startNs
    member _.FreshSourceLike(v: Ident) : Ident =
        let fresh = Ident.renamed v (Ident.name v) nextNs
        nextNs <- nextNs + 1
        fresh

let private lookup (env: Env) (v: Ident) : Ident =
    match Map.tryFind v env with Some u -> u | None -> v

let private bindFresh (gen: FreshGen) (env: Env) (oldId: Ident) : Ident * Env =
    let fresh =
        if Ident.isSource oldId then gen.FreshSourceLike oldId
        else oldId
    fresh, Map.add oldId fresh env

let private maxNs root =
    let mutable highest = 0
    let note v = highest <- max highest (Ident.ns v)
    let params ps rest = List.iter note (HL.Params.all ps); Option.iter note rest
    HL.iterNodes (function
        | HL.Var v | HL.Set(v, _) -> note v
        | HL.Let(ns, _, _) -> List.iter note ns
        | HL.LetRec(fs, _) -> for n, ps, rest, _ in fs do note n; params ps rest
        | HL.Lambda(ps, rest, _) -> params ps rest
        | HL.Try(_, cs, _) -> for _, ns, _ in cs do List.iter note ns
        | _ -> ()) root
    highest

type private Binding = Ident * HL.Params * Ident option * HL.Expr
type private Handler = int * Ident list * HL.Expr
type private Frame =
    | Visit of Env * HL.Expr
    | Rebuild of HL.Expr * first:int
    | BindBody of Env * Ident list * HL.Expr
    | FinishLet of Ident list
    | FinishSet of Ident
    | FinishLambda of HL.Params * Ident option
    | BindFun of Env * Binding * ResizeArray<Binding>
    | FinishFun of Ident * HL.Params * Ident option * ResizeArray<Binding>
    | FinishGroup of ResizeArray<Binding>
    | BindHandler of Env * Handler * ResizeArray<Handler>
    | FinishHandler of int * Ident list * ResizeArray<Handler>
    | FinishTry of ResizeArray<Handler> * hasFallback:bool

let private rewrite gen env root =
    let work = Stack<Frame>()
    let values = ResizeArray<HL.Expr>()
    let pop () =
        let i = values.Count - 1
        let v = values.[i]
        values.RemoveAt i
        v
    let bindList env names =
        List.mapFold (fun env name -> bindFresh gen env name) env names
    let bindParams env ps rest =
        let args, env = bindList env (HL.Params.all ps)
        match rest with
        | None -> HL.Params.ofAll ps args, None, env
        | Some r ->
            let r, env = bindFresh gen env r
            HL.Params.ofAll ps args, Some r, env
    let visit env e = work.Push(Visit(env, e))
    visit env root
    while work.Count <> 0 do
        match work.Pop() with
        | Visit(env, e) ->
            match e with
            | HL.Lit _ | HL.Continue _ -> values.Add e
            | HL.Var v -> values.Add(HL.Var(lookup env v))
            | HL.Let(ns, rhs, body) ->
                work.Push(BindBody(env, ns, body)); visit env rhs
            | HL.Set(n, rhs) -> work.Push(FinishSet(lookup env n)); visit env rhs
            | HL.Lambda(ps, rest, b) ->
                let ps, rest, env = bindParams env ps rest
                work.Push(FinishLambda(ps, rest)); visit env b
            | HL.LetRec(fs, body) ->
                let defs = ResizeArray<Binding>()
                let bindEntry env (n, ps, r, b) =
                    let n, next = bindFresh gen env n
                    (n, ps, r, b), next
                let entries, groupEnv = List.mapFold bindEntry env fs
                work.Push(FinishGroup defs)
                visit groupEnv body
                for entry in List.rev entries do work.Push(BindFun(groupEnv, entry, defs))
            | HL.Try(b, cs, fallback) ->
                // Historically binder namespaces are assigned to the catch arms
                // before the protected body (unlike HLToCore's evaluation order).
                let handlers = ResizeArray<Handler>()
                work.Push(FinishTry(handlers, Option.isSome fallback))
                Option.iter (visit env) fallback
                visit env b
                for h in List.rev cs do work.Push(BindHandler(env, h, handlers))
            | _ ->
                work.Push(Rebuild(e, values.Count))
                HL.pushChildrenReverse (visit env) e
        | Rebuild(e, first) ->
            let mutable i = first
            let next _ =
                let v = values.[i]
                i <- i + 1
                v
            let rebuilt = HL.mapImmediate next e
            values.RemoveRange(first, values.Count - first)
            values.Add rebuilt
        | BindBody(env, ns, body) ->
            let ns, env = bindList env ns
            work.Push(FinishLet ns); visit env body
        | FinishLet ns ->
            let b = pop()
            values.Add(HL.Let(ns, pop(), b))
        | FinishSet n -> values.Add(HL.Set(n, pop()))
        | FinishLambda(ps, rest) -> values.Add(HL.Lambda(ps, rest, pop()))
        | BindFun(env, (n, ps, rest, b), defs) ->
            let ps, rest, env = bindParams env ps rest
            work.Push(FinishFun(n, ps, rest, defs)); visit env b
        | FinishFun(n, ps, rest, defs) -> defs.Add(n, ps, rest, pop())
        | FinishGroup defs -> values.Add(HL.LetRec(List.ofSeq defs, pop()))
        | BindHandler(env, (tag, ns, h), handlers) ->
            let ns, env = bindList env ns
            work.Push(FinishHandler(tag, ns, handlers)); visit env h
        | FinishHandler(tag, ns, handlers) -> handlers.Add(tag, ns, pop())
        | FinishTry(handlers, hasFallback) ->
            let fallback = if hasFallback then Some(pop()) else None
            values.Add(HL.Try(pop(), List.ofSeq handlers, fallback))
    pop()

let convert (m: HL.Module) : HL.Module =
    let gen = FreshGen(maxNs m.Main + 1)
    { HL.Module.Main = rewrite gen Map.empty m.Main }
