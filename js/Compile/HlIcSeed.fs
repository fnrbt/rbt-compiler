module Js.Compile.HlIcSeed

open System
open System.Runtime.InteropServices
open Js.IR.Ident
module HL = Js.IR.HighLang

let private icNameMagic = 0x344E4943

let private permanentStringOffsets =
    System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)

let private getPermanentStringOffset (name: string) =
    match permanentStringOffsets.TryGetValue name with
    | true, offset -> offset
    | false, _ ->
        let ptr = Js.Runtime.Heap.get().AllocPermanentString(name)
        let offset = int64 ptr - int64 Js.Value.Tagged.heapBase
        permanentStringOffsets.[name] <- offset
        offset

let private writeICMetadata (name: string) (addr: int64) =
    let propHash = Js.Runtime.Builtins.hashPropertyName name
    let nameStr = getPermanentStringOffset name
    Marshal.WriteInt32(nativeint addr + nativeint Js.Runtime.Context.ICDataNameStrOffset, int32 nameStr)
    Marshal.WriteInt32(nativeint addr + nativeint Js.Runtime.Context.ICDataNameMagicOffset, icNameMagic)
    Marshal.WriteInt64(nativeint addr + nativeint Js.Runtime.Context.ICDataPropHashOffset, propHash)
    propHash

let private allocNamedICSlot (name: string) =
    let addr = int64 (Js.Compile.IcSlots.allocICSlot())
    let propHash = writeICMetadata name addr
    propHash, addr

let private registerShape (shapeRegistry: Js.Object.Shape.ShapeRegistry) (names: string list) =
    if not names.IsEmpty then
        let layout =
            names
            |> List.mapi (fun i name -> name, i)
            |> Map.ofList
        let propNames =
            layout
            |> Map.toList
            |> List.sortBy snd
            |> List.map fst
        shapeRegistry.GetOrCreateShape(propNames) |> ignore

let private flattenSeq expr =
    let rec loop acc = function
        | HL.Seq(a, b) -> loop (a :: acc) b
        | last -> List.rev (last :: acc)
    loop [] expr

let private tryRegisterStaticObjectSeq (shapeRegistry: Js.Object.Shape.ShapeRegistry) (objId: Ident) (body: HL.Expr) =
    let items = flattenSeq body
    match List.rev items with
    | HL.Var ret :: writesRev when ret = objId ->
        let writes = List.rev writesRev
        let names =
            writes
            |> List.choose (function
                | HL.JsPropSet(HL.Var target, name, _) when target = objId -> Some name
                | _ -> None)
        if names.Length = writes.Length then
            registerShape shapeRegistry names
    | _ -> ()

let seedModule (shapeRegistry: Js.Object.Shape.ShapeRegistry) (module': HL.Module) : HL.Module =
    let rec go allowRewrite inLoop expr =
        match expr with
        | HL.Lit _
        | HL.Var _
        | HL.Continue _
        | HL.Rethrow _ ->
            expr
        | HL.Let(names, value, body) ->
            match names, value with
            | [objId], HL.SemanticBuiltin(builtin, [HL.Lit HL.LNull]) when builtin.Name = "obj_create" ->
                tryRegisterStaticObjectSeq shapeRegistry objId body
            | _ -> ()
            HL.Let(names, go allowRewrite inLoop value, go allowRewrite inLoop body)
        | HL.Set(name, value) ->
            HL.Set(name, go allowRewrite inLoop value)
        | HL.LetRec(bindings, body) ->
            let bindings' =
                bindings
                |> List.map (fun (name, parms, rest, body) -> name, parms, rest, go false false body)
            HL.LetRec(bindings', go allowRewrite inLoop body)
        | HL.Lambda(parms, rest, body) ->
            HL.Lambda(parms, rest, go false false body)
        | HL.Seq(a, b) ->
            HL.Seq(go allowRewrite inLoop a, go allowRewrite inLoop b)
        | HL.IfJsBool(c, t, e) ->
            HL.IfJsBool(go allowRewrite inLoop c, go allowRewrite inLoop t, go allowRewrite inLoop e)
        | HL.IfFSharpBool(c, t, e) ->
            HL.IfFSharpBool(go allowRewrite inLoop c, go allowRewrite inLoop t, go allowRewrite inLoop e)
        | HL.IfRawBool(c, t, e) ->
            HL.IfRawBool(go allowRewrite inLoop c, go allowRewrite inLoop t, go allowRewrite inLoop e)
        | HL.IfJsTruthy(c, t, e) ->
            HL.IfJsTruthy(go allowRewrite inLoop c, go allowRewrite inLoop t, go allowRewrite inLoop e)
        | HL.Block body ->
            HL.Block(go allowRewrite inLoop body)
        | HL.Loop body ->
            HL.Loop(go allowRewrite true body)
        | HL.Break(depth, values) ->
            HL.Break(depth, List.map (go allowRewrite inLoop) values)
        | HL.Return values ->
            HL.Return(List.map (go allowRewrite inLoop) values)
        | HL.Op(op, args) ->
            HL.Op(op, List.map (go allowRewrite inLoop) args)
        | HL.Load(width, ptr) ->
            HL.Load(width, go allowRewrite inLoop ptr)
        | HL.Store(width, ptr, value) ->
            HL.Store(width, go allowRewrite inLoop ptr, go allowRewrite inLoop value)
        | HL.JsOp(op, args) ->
            HL.JsOp(op, List.map (go allowRewrite inLoop) args)
        | HL.FSharpOp(op, args) ->
            HL.FSharpOp(op, List.map (go allowRewrite inLoop) args)
        | HL.FSharpFieldGet(op, receiver, slot) ->
            HL.FSharpFieldGet(op, go allowRewrite inLoop receiver, go allowRewrite inLoop slot)
        | HL.FSharpFieldSet(op, receiver, slot, value) ->
            HL.FSharpFieldSet(op, go allowRewrite inLoop receiver, go allowRewrite inLoop slot, go allowRewrite inLoop value)
        | HL.JsPropGet(obj, name) when allowRewrite && inLoop ->
            Js.Runtime.StructuredClone.registerPropertyName name
            let propHash, icDataAddr = allocNamedICSlot name
            HL.ICGet(go allowRewrite inLoop obj, propHash, icDataAddr)
        | HL.JsPropGet(obj, name) ->
            HL.JsPropGet(go allowRewrite inLoop obj, name)
        | HL.JsPropSet(obj, name, value) ->
            HL.JsPropSet(go allowRewrite inLoop obj, name, go allowRewrite inLoop value)
        | HL.JsPropGetDyn(obj, key) ->
            HL.JsPropGetDyn(go allowRewrite inLoop obj, go allowRewrite inLoop key)
        | HL.JsPropSetDyn(obj, key, value) ->
            HL.JsPropSetDyn(go allowRewrite inLoop obj, go allowRewrite inLoop key, go allowRewrite inLoop value)
        | HL.JsArrayGet(arr, idx) ->
            HL.JsArrayGet(go allowRewrite inLoop arr, go allowRewrite inLoop idx)
        | HL.JsArraySet(arr, idx, value) ->
            HL.JsArraySet(go allowRewrite inLoop arr, go allowRewrite inLoop idx, go allowRewrite inLoop value)
        | HL.JsNewArray elems ->
            HL.JsNewArray(List.map (go allowRewrite inLoop) elems)
        | HL.JsNewObject props ->
            registerShape shapeRegistry (props |> List.map fst)
            HL.JsNewObject(props |> List.map (fun (name, value) -> name, go allowRewrite inLoop value))
        | HL.RuntimeCall(func, args) ->
            HL.RuntimeCall(go allowRewrite inLoop func, List.map (go allowRewrite inLoop) args)
        | HL.JsCall(func, args) ->
            HL.JsCall(go allowRewrite inLoop func, List.map (go allowRewrite inLoop) args)
        | HL.FSharpCall(func, args) ->
            HL.FSharpCall(go allowRewrite inLoop func, List.map (go allowRewrite inLoop) args)
        | HL.WasmCall(func, args) ->
            HL.WasmCall(go allowRewrite inLoop func, List.map (go allowRewrite inLoop) args)
        | HL.SemanticBuiltin(builtin, args) ->
            HL.SemanticBuiltin(builtin, List.map (go allowRewrite inLoop) args)
        | HL.Intrinsic(intrinsic, args) ->
            HL.Intrinsic(intrinsic, List.map (go allowRewrite inLoop) args)
        | HL.Throw(tag, payload) ->
            HL.Throw(tag, List.map (go allowRewrite inLoop) payload)
        | HL.Try(body, catches, catchAll) ->
            let catches' =
                catches
                |> List.map (fun (tag, bindings, handler) -> tag, bindings, go allowRewrite inLoop handler)
            HL.Try(go allowRewrite inLoop body, catches', Option.map (go allowRewrite inLoop) catchAll)
        | HL.ICGet(obj, propHash, icDataAddr) ->
            HL.ICGet(go allowRewrite inLoop obj, propHash, icDataAddr)
        | HL.Await(promise, asyncPromise) ->
            HL.Await(go allowRewrite inLoop promise, asyncPromise)
        | HL.Yield(value, generatorState) ->
            HL.Yield(go allowRewrite inLoop value, generatorState)
    { module' with Main = go true false module'.Main }

let resetProcessLocalStateForTesting () =
    permanentStringOffsets.Clear()
