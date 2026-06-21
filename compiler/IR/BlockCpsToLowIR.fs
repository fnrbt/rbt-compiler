module Js.IR.BlockCpsToLowIR

open System.Collections.Generic
open Js.IR.Ident
open Js.IR.Linearity
open Js.IR.Types

module B = Js.IR.BlockCps
module Low = Js.IR.LowIR

type private CoreLowerState = {
    mutable NextVReg: Low.VReg
    Vars: Dictionary<Ident, Low.VReg>
    Joins: Dictionary<Ident, string * Low.VReg list>
}

let private newCoreLowerState () =
    {
        NextVReg = 0
        Vars = Dictionary<Ident, Low.VReg>()
        Joins = Dictionary<Ident, string * Low.VReg list>()
    }

let private freshVReg state =
    let value = state.NextVReg
    state.NextVReg <- value + 1
    value

let private bindVReg state ident =
    let value = freshVReg state
    state.Vars.[ident] <- value
    value

let private bindParamVReg state ident value =
    state.Vars.[ident] <- value

let private snapshotDictionary (dict: Dictionary<'K, 'V>) =
    dict
    |> Seq.map (fun kvp -> kvp.Key, kvp.Value)
    |> Seq.toList

let private restoreDictionary (dict: Dictionary<'K, 'V>) saved =
    dict.Clear()
    for key, value in saved do
        dict.[key] <- value

let private withLexicalScope state work =
    let vars = snapshotDictionary state.Vars
    let joins = snapshotDictionary state.Joins
    try
        work()
    finally
        restoreDictionary state.Vars vars
        restoreDictionary state.Joins joins

let private lowValue state =
    function
    | LConst value -> Low.Lit value
    | LVar ident ->
        match state.Vars.TryGetValue ident with
        | true, value -> Low.Vreg value
        | false, _ -> failwithf "BlockCps core lowering found unbound value '%s'" (Ident.toLabel ident)

let private lowValues state values =
    values |> List.map (lowValue state)

let private lowPrim =
    function
    | LOp op -> Low.LowOp op
    | LJsOp op -> Low.LowJsOp op
    | LBuiltin name -> Low.LowBuiltin name
    | LIntrinsic intrinsic -> Low.LowIntrinsic intrinsic

let private lowJoinTarget state ident =
    match state.Joins.TryGetValue ident with
    | true, (label, _) -> label
    | false, _ -> Ident.toLabel ident

let rec private lowerCoreExpr state expr =
    let unsupported name =
        failwithf "BlockCps core lowering does not support %s yet" name

    match expr with
    | B.LetVal(var, value, body) ->
        let vreg = bindVReg state var
        Low.LetAtom(vreg, lowValue state value, lowerCoreExpr state body)
    | B.LetPrim(var, prim, args, body) ->
        let vreg = bindVReg state var
        Low.LetPrim(vreg, lowPrim prim, lowValues state args, lowerCoreExpr state body)
    | B.LetLoad(var, width, ptr, body) ->
        let vreg = bindVReg state var
        Low.LetLoad(vreg, width, lowValue state ptr, lowerCoreExpr state body)
    | B.Store(width, ptr, value, body) ->
        Low.Store(width, lowValue state ptr, lowValue state value, lowerCoreExpr state body)
    | B.LetJsPropGet(var, obj, prop, body) ->
        let vreg = bindVReg state var
        Low.LetJsPropGet(vreg, lowValue state obj, prop, lowerCoreExpr state body)
    | B.JsPropSet(obj, prop, value, body) ->
        Low.JsPropSet(lowValue state obj, prop, lowValue state value, lowerCoreExpr state body)
    | B.LetJsPropGetDyn(var, obj, key, body) ->
        let vreg = bindVReg state var
        Low.LetJsPropGetDyn(vreg, lowValue state obj, lowValue state key, lowerCoreExpr state body)
    | B.JsPropSetDyn(obj, key, value, body) ->
        Low.JsPropSetDyn(lowValue state obj, lowValue state key, lowValue state value, lowerCoreExpr state body)
    | B.LetJsArrayGet(var, arr, idx, body) ->
        let vreg = bindVReg state var
        Low.LetJsArrayGet(vreg, lowValue state arr, lowValue state idx, lowerCoreExpr state body)
    | B.JsArraySet(arr, idx, value, body) ->
        Low.JsArraySet(lowValue state arr, lowValue state idx, lowValue state value, lowerCoreExpr state body)
    | B.LetJsNewArray(var, elems, body) ->
        let vreg = bindVReg state var
        Low.LetJsNewArray(vreg, lowValues state elems, lowerCoreExpr state body)
    | B.LetJsNewObject(var, props, body) ->
        let vreg = bindVReg state var
        Low.LetJsNewObject(vreg, props |> List.map (fun (name, value) -> name, lowValue state value), lowerCoreExpr state body)
    | B.LetFuncAddr(var, funcName, body) ->
        let vreg = bindVReg state var
        Low.LetFuncAddr(vreg, Ident.toLabel funcName, lowerCoreExpr state body)
    | B.LetICGet(var, obj, propHash, icDataAddr, body) ->
        let vreg = bindVReg state var
        Low.LetICGet(vreg, lowValue state obj, propHash, icDataAddr, lowerCoreExpr state body)
    | B.LetJoin(name, parameters, _kind, joinBody, body) ->
        let joinLabel = "join_" + Ident.toLabel name
        let entryLabel = "__body_" + Ident.toLabel name
        let parameterVRegs = parameters |> List.map (fun _ -> freshVReg state)

        let lowerWithJoin work =
            withLexicalScope state (fun () ->
                state.Joins.[name] <- (joinLabel, parameterVRegs)
                work())

        let bodyLow =
            lowerWithJoin (fun () -> lowerCoreExpr state body)
        let joinLow =
            lowerWithJoin (fun () ->
                (parameters, parameterVRegs)
                ||> List.iter2 (bindParamVReg state)
                lowerCoreExpr state joinBody)
        Low.MultiLabel [
            entryLabel, [], bodyLow
            joinLabel, parameterVRegs, joinLow
        ]
    | B.Jump(target, args) ->
        match state.Joins.TryGetValue target with
        | true, (label, parameters) ->
            if parameters.Length <> args.Length then
                failwithf
                    "BlockCps jump to '%s' has arity %d, expected %d"
                    (Ident.toLabel target)
                    args.Length
                    parameters.Length
            Low.GotoArgs(label, lowValues state args)
        | false, _ ->
            failwithf "BlockCps jump references unknown join '%s'" (Ident.toLabel target)
    | B.IfJsBool(cond, thn, els) ->
        Low.CaseJsBool(
            lowValue state cond,
            withLexicalScope state (fun () -> lowerCoreExpr state thn),
            withLexicalScope state (fun () -> lowerCoreExpr state els))
    | B.IfRawBool(cond, thn, els) ->
        Low.CaseRawBool(
            lowValue state cond,
            withLexicalScope state (fun () -> lowerCoreExpr state thn),
            withLexicalScope state (fun () -> lowerCoreExpr state els))
    | B.IfRawPrim(prim, args, thn, els) ->
        let condVReg = freshVReg state
        Low.LetPrim(
            condVReg,
            lowPrim prim,
            lowValues state args,
                Low.CaseRawBool(
                    Low.Vreg condVReg,
                    withLexicalScope state (fun () -> lowerCoreExpr state thn),
                    withLexicalScope state (fun () -> lowerCoreExpr state els)))
    | B.Call(var, func, args, body) ->
        let vreg = bindVReg state var
        Low.Call(vreg, Ident.toLabel func, lowValues state args, lowerCoreExpr state body)
    | B.CallIndirect(var, addr, args, body) ->
        let vreg = bindVReg state var
        Low.CallIndirect(vreg, lowValue state addr, lowValues state args, lowerCoreExpr state body)
    | B.PushCatch(handler, body) ->
        Low.PushCatch(lowJoinTarget state handler, lowerCoreExpr state body)
    | B.PopCatch body ->
        Low.PopCatch(lowerCoreExpr state body)
    | B.Halt value ->
        Low.Return(lowValue state value)
    | B.LetAllocBox _ -> unsupported "LetAllocBox"
    | B.LetLoadBox _ -> unsupported "LetLoadBox"
    | B.StoreBox _ -> unsupported "StoreBox"
    | B.LetMakeClosure _ -> unsupported "LetMakeClosure"
    | B.LetEnvGet _ -> unsupported "LetEnvGet"
    | B.LetAwait _ -> unsupported "LetAwait"
    | B.ClosureCall _ -> unsupported "ClosureCall"
    | B.Try _ -> unsupported "Try"
    | B.Throw _ -> unsupported "Throw"
    | B.Rethrow _ -> unsupported "Rethrow"

let toLowCoreExpr expr =
    lowerCoreExpr (newCoreLowerState()) expr

let private lowerCoreFunction (func: B.FunDef) : Low.FunDef =
    let state = newCoreLowerState()
    func.Params
    |> List.iteri (fun index param -> bindParamVReg state param index)
    state.NextVReg <- max state.NextVReg func.Params.Length
    {
        Name = Ident.toLabel func.Name
        Params = func.Params.Length
        Body = lowerCoreExpr state func.Body
        ThisParam = func.HasThisParam
        EnvParam = func.HasEnvParam
        DirectCallAbi = false
    }

let toLowCoreProgram (program: B.Program) : Low.Program =
    {
        Functions = program.Functions |> List.map lowerCoreFunction
        Main = toLowCoreExpr program.Main
    }
