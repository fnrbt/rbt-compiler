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
    | B.Halt value ->
        Low.Return(lowValue state value)
    | B.LetAllocBox _ -> unsupported "LetAllocBox"
    | B.LetLoadBox _ -> unsupported "LetLoadBox"
    | B.StoreBox _ -> unsupported "StoreBox"
    | B.LetMakeClosure _ -> unsupported "LetMakeClosure"
    | B.LetEnvGet _ -> unsupported "LetEnvGet"
    | B.LetJsPropGet _ -> unsupported "LetJsPropGet"
    | B.JsPropSet _ -> unsupported "JsPropSet"
    | B.LetJsPropGetDyn _ -> unsupported "LetJsPropGetDyn"
    | B.JsPropSetDyn _ -> unsupported "JsPropSetDyn"
    | B.LetJsArrayGet _ -> unsupported "LetJsArrayGet"
    | B.JsArraySet _ -> unsupported "JsArraySet"
    | B.LetJsNewArray _ -> unsupported "LetJsNewArray"
    | B.LetJsNewObject _ -> unsupported "LetJsNewObject"
    | B.LetFuncAddr _ -> unsupported "LetFuncAddr"
    | B.LetICGet _ -> unsupported "LetICGet"
    | B.LetAwait _ -> unsupported "LetAwait"
    | B.Call _ -> unsupported "Call"
    | B.CallIndirect _ -> unsupported "CallIndirect"
    | B.ClosureCall _ -> unsupported "ClosureCall"
    | B.PushCatch _ -> unsupported "PushCatch"
    | B.PopCatch _ -> unsupported "PopCatch"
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
