/// Small, source-independent HighLang simplifications.
module Js.IR.HighLangOptimize

open Js.IR
open Js.IR.Types

module HL = Js.IR.HighLang

let private isNoop =
    function
    | HL.Lit(HL.LInt 0L) -> true
    | _ -> false

let private boolOfInt =
    function
    | 0L -> false
    | _ -> true

let private evalCmp op a b =
    match op with
    | Eq -> a = b
    | Ne -> a <> b
    | Lt -> a < b
    | Le -> a <= b
    | Gt -> a > b
    | Ge -> a >= b

let private evalOp op args =
    match op, args with
    | IAdd W64, [a; b] -> Some(a + b)
    | ISub W64, [a; b] -> Some(a - b)
    | IMul W64, [a; b] -> Some(a * b)
    | IDiv W64, [a; b] when b <> 0L -> Some(a / b)
    | IRem W64, [a; b] when b <> 0L -> Some(a % b)
    | IAnd W64, [a; b] -> Some(a &&& b)
    | IOr W64, [a; b] -> Some(a ||| b)
    | IXor W64, [a; b] -> Some(a ^^^ b)
    | IShl W64, [a; b] -> Some(a <<< int b)
    | IShr W64, [a; b] -> Some(a >>> int b)
    | IShrU W64, [a; b] -> Some(int64 (uint64 a >>> int b))
    | ICmp(W64, cmp), [a; b] -> Some(if evalCmp cmp a b then 1L else 0L)
    | ICmpU(W64, cmp), [a; b] ->
        let a' = uint64 a
        let b' = uint64 b
        let res =
            match cmp with
            | Eq -> a' = b'
            | Ne -> a' <> b'
            | Lt -> a' < b'
            | Le -> a' <= b'
            | Gt -> a' > b'
            | Ge -> a' >= b'
        Some(if res then 1L else 0L)
    | _ -> None

let rec private freeVars expr =
    let many xs =
        xs |> List.fold (fun acc e -> Set.union acc (freeVars e)) Set.empty

    match expr with
    | HL.Lit _ -> Set.empty
    | HL.Var v -> Set.singleton v
    | HL.Let(names, value, body) ->
        Set.union (freeVars value) (Set.difference (freeVars body) (Set.ofList names))
    | HL.Set(name, value) ->
        Set.add name (freeVars value)
    | HL.LetRec(bindings, body) ->
        let names = bindings |> List.map (fun (name, _, _, _) -> name) |> Set.ofList
        let bindingVars =
            bindings
            |> List.fold (fun acc (_, ps, rest, b) ->
                let bound = Set.ofList ps |> fun s -> rest |> Option.map (fun r -> Set.add r s) |> Option.defaultValue s
                Set.union acc (Set.difference (freeVars b) bound)) Set.empty
        Set.difference (Set.union bindingVars (freeVars body)) names
    | HL.Lambda(ps, rest, body) ->
        let bound = Set.ofList ps |> fun s -> rest |> Option.map (fun r -> Set.add r s) |> Option.defaultValue s
        Set.difference (freeVars body) bound
    | HL.Seq(a, b) -> Set.union (freeVars a) (freeVars b)
    | HL.If(c, t, e) -> Set.unionMany [freeVars c; freeVars t; freeVars e]
    | HL.Block body | HL.Loop body -> freeVars body
    | HL.Break(_, values) | HL.Return values -> many values
    | HL.Continue _ -> Set.empty
    | HL.Op(_, args)
    | HL.JsOp(_, args)
    | HL.Builtin(_, args)
    | HL.Intrinsic(_, args)
    | HL.Call(_, args) -> many args
    | HL.Load(_, ptr) -> freeVars ptr
    | HL.Store(_, ptr, value) -> Set.union (freeVars ptr) (freeVars value)
    | HL.JsPropGet(obj, _) -> freeVars obj
    | HL.JsPropSet(obj, _, value) -> Set.union (freeVars obj) (freeVars value)
    | HL.JsPropGetDyn(obj, key)
    | HL.JsArrayGet(obj, key) -> Set.union (freeVars obj) (freeVars key)
    | HL.JsPropSetDyn(obj, key, value)
    | HL.JsArraySet(obj, key, value) -> Set.unionMany [freeVars obj; freeVars key; freeVars value]
    | HL.JsNewArray elems -> many elems
    | HL.JsNewObject props -> props |> List.map snd |> many
    | HL.Throw(_, payload) -> many payload
    | HL.Try(body, catches, catchAll) ->
        let catchVars =
            catches
            |> List.fold (fun acc (_, names, handler) ->
                Set.union acc (Set.difference (freeVars handler) (Set.ofList names))) Set.empty
        Set.unionMany [freeVars body; catchVars; catchAll |> Option.map freeVars |> Option.defaultValue Set.empty]
    | HL.Rethrow _ -> Set.empty
    | HL.ICGet(obj, _, _) -> freeVars obj
    | HL.Await(promise, asyncPromise) -> Set.add asyncPromise (freeVars promise)
    | HL.Yield(value, generatorState) -> Set.add generatorState (freeVars value)

let rec private isPure expr =
    match expr with
    | HL.Lit _ | HL.Var _ -> true
    | HL.Op(_, args)
    | HL.JsOp(_, args)
    | HL.Intrinsic(_, args) -> List.forall isPure args
    | HL.Load(_, ptr) -> isPure ptr
    | HL.Lambda _ -> true
    | _ -> false

let rec optimizeExpr expr =
    let go = optimizeExpr
    match expr with
    | HL.Lit _ | HL.Var _ | HL.Continue _ | HL.Rethrow _ -> expr
    | HL.Let(names, value, body) ->
        let value' = go value
        let body' = go body
        let live = freeVars body'
        if List.forall (fun n -> not (Set.contains n live)) names && isPure value' then
            body'
        else
            HL.Let(names, value', body')
    | HL.Set(name, value) -> HL.Set(name, go value)
    | HL.LetRec(bindings, body) ->
        let bindings' =
            bindings
            |> List.map (fun (name, ps, rest, body) -> name, ps, rest, go body)
        HL.LetRec(bindings', go body)
    | HL.Lambda(ps, rest, body) -> HL.Lambda(ps, rest, go body)
    | HL.Seq(a, b) ->
        let a' = go a
        let b' = go b
        if isNoop a' then b'
        elif isNoop b' && isPure a' then a'
        else HL.Seq(a', b')
    | HL.If(cond, thn, els) ->
        match go cond with
        | HL.Lit(HL.LBool true) -> go thn
        | HL.Lit(HL.LBool false) -> go els
        | HL.Lit(HL.LInt n) -> if boolOfInt n then go thn else go els
        | cond' -> HL.If(cond', go thn, go els)
    | HL.Block body -> HL.Block(go body)
    | HL.Loop body -> HL.Loop(go body)
    | HL.Break(depth, values) -> HL.Break(depth, List.map go values)
    | HL.Return values -> HL.Return(List.map go values)
    | HL.Op(op, args) ->
        let args' = List.map go args
        let litArgs =
            args'
            |> List.map (function HL.Lit(HL.LInt n) -> Some n | _ -> None)
        if List.forall Option.isSome litArgs then
            let nums = litArgs |> List.map Option.get
            match evalOp op nums with
            | Some n -> HL.Lit(HL.LInt n)
            | None -> HL.Op(op, args')
        else
            match op, args' with
            | IAdd W64, [x; HL.Lit(HL.LInt 0L)]
            | IAdd W64, [HL.Lit(HL.LInt 0L); x]
            | ISub W64, [x; HL.Lit(HL.LInt 0L)] -> x
            | IMul W64, [x; HL.Lit(HL.LInt 1L)]
            | IMul W64, [HL.Lit(HL.LInt 1L); x] -> x
            | _ -> HL.Op(op, args')
    | HL.Load(w, ptr) -> HL.Load(w, go ptr)
    | HL.Store(w, ptr, value) -> HL.Store(w, go ptr, go value)
    | HL.JsOp(op, args) -> HL.JsOp(op, List.map go args)
    | HL.JsPropGet(obj, prop) -> HL.JsPropGet(go obj, prop)
    | HL.JsPropSet(obj, prop, value) -> HL.JsPropSet(go obj, prop, go value)
    | HL.JsPropGetDyn(obj, key) -> HL.JsPropGetDyn(go obj, go key)
    | HL.JsPropSetDyn(obj, key, value) -> HL.JsPropSetDyn(go obj, go key, go value)
    | HL.JsArrayGet(arr, idx) -> HL.JsArrayGet(go arr, go idx)
    | HL.JsArraySet(arr, idx, value) -> HL.JsArraySet(go arr, go idx, go value)
    | HL.JsNewArray elems -> HL.JsNewArray(List.map go elems)
    | HL.JsNewObject props -> HL.JsNewObject(props |> List.map (fun (k, v) -> k, go v))
    | HL.Call(func, args) -> HL.Call(go func, List.map go args)
    | HL.Builtin(name, args) -> HL.Builtin(name, List.map go args)
    | HL.Intrinsic(intrinsic, args) -> HL.Intrinsic(intrinsic, List.map go args)
    | HL.Throw(tag, payload) -> HL.Throw(tag, List.map go payload)
    | HL.Try(body, catches, catchAll) ->
        HL.Try(go body, catches |> List.map (fun (tag, names, handler) -> tag, names, go handler), Option.map go catchAll)
    | HL.ICGet(obj, propHash, icDataAddr) -> HL.ICGet(go obj, propHash, icDataAddr)
    | HL.Await(promise, asyncPromise) -> HL.Await(go promise, asyncPromise)
    | HL.Yield(value, generatorState) -> HL.Yield(go value, generatorState)

let optimizeModule (m: HL.Module) : HL.Module =
    { Main = optimizeExpr m.Main }
