module Js.Compile.HlIcSeed

open System
open System.Runtime.InteropServices
open Js.IR.Ident
module HL = Js.IR.HighLang

let private icNameMagic = 0x344E4943

let private cacheLock = obj()

let private permanentStringOffsets =
    System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)

let private getPermanentStringOffset (name: string) =
    lock cacheLock (fun () ->
        match permanentStringOffsets.TryGetValue name with
        | true, offset -> offset
        | false, _ ->
            let ptr = Js.Runtime.Heap.get().AllocPermanentString(name)
            let offset = int64 ptr - int64 Js.Value.Tagged.heapBase
            permanentStringOffsets.[name] <- offset
            offset)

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

let private seedModuleCore (seedAll: bool) (shapeRegistry: Js.Object.Shape.ShapeRegistry) (module': HL.Module) : HL.Module =
    // Register shapes and allocate ICs on entry, in the original visit order.
    // On exit only rebuild paths on which a property read actually changed.
    let work = ResizeArray<struct (HL.Expr * bool * bool * int)>()
    let results = ResizeArray<struct (HL.Expr * bool)>()
    let push allow inLoop expr = work.Add(struct (expr, allow, inLoop, -1))
    let mutable cursor = 0
    let take _ =
        let struct (e, _) = results.[cursor]
        cursor <- cursor + 1
        e
    push true seedAll module'.Main
    while work.Count > 0 do
        let i = work.Count - 1
        let struct (original, allow, inLoop, start) = work.[i]
        work.RemoveAt i
        if start < 0 then
            let e, changed =
                match original with
                | HL.Let([objId], HL.SemanticBuiltin(b, [HL.Lit HL.LNull]), body) when b.Name = "obj_create" ->
                    tryRegisterStaticObjectSeq shapeRegistry objId body
                    original, false
                | HL.JsPropGet(obj, name) when allow && inLoop ->
                    Js.Runtime.StructuredClone.registerPropertyName name
                    let hash, addr = allocNamedICSlot name
                    HL.ICGet(obj, hash, addr), true
                | _ -> original, false
            work.Add(struct (e, changed, false, results.Count))
            let child = push allow inLoop
            match e with
            | HL.Lit _ | HL.Var _ | HL.Continue _ -> ()
            | HL.Let(_, a, b) | HL.Seq(a, b) | HL.Store(_, a, b) | HL.JsPropSet(a, _, b)
            | HL.JsPropGetDyn(a, b) -> child a; child b
            | HL.Set(_, v) | HL.Block v | HL.Load(_, _, v) | HL.JsPropGet(v, _) | HL.ICGet(v, _, _) -> child v
            | HL.Loop v -> push allow true v
            | HL.LetRec(bs, b) ->
                for _, _, _, v in bs do push allow seedAll v
                child b
            | HL.Lambda(_, _, v) -> push allow seedAll v
            | HL.IfRawBool(a,b,c) | HL.IfTaggedBool(a,b,c) | HL.JsPropSetDyn(a,b,c) -> child a; child b; child c
            | HL.Break(_, vs) | HL.Return vs | HL.Op(_, vs) | HL.JsOp(_, vs) | HL.JsNewArray vs
            | HL.SemanticBuiltin(_, vs) | HL.Intrinsic(_, vs) | HL.Throw(_, vs) -> List.iter child vs
            | HL.RuntimeCall(f, vs) | HL.JsCall(f, vs) | HL.PlainClosureCall(f, vs) | HL.WasmCall(f, vs) ->
                child f; List.iter child vs
            | HL.Try(b, catches, all) ->
                for _, _, h in catches do child h
                child b; Option.iter child all
            if work.Count > i + 2 then work.Reverse(i + 1, work.Count - i - 1)
        else
            let mutable changedChild = false
            for j = start to results.Count - 1 do
                let struct (_, changed) = results.[j]
                changedChild <- changedChild || changed
            cursor <- start
            let e =
                if not changedChild then original else
                match original with
                | HL.Lit _ | HL.Var _ | HL.Continue _ -> original
                | HL.Let(ns,a,b) -> HL.Let(ns,take a,take b)
                | HL.Set(n,v) -> HL.Set(n,take v)
                | HL.LetRec(bs,b) -> HL.LetRec(bs |> List.map (fun (n,p,r,v) -> n,p,r,take v), take b)
                | HL.Lambda(p,r,v) -> HL.Lambda(p,r,take v)
                | HL.Seq(a,b) -> HL.Seq(take a,take b)
                | HL.IfTaggedBool(a,b,c) -> HL.IfTaggedBool(take a,take b,take c)
                | HL.IfRawBool(a,b,c) -> HL.IfRawBool(take a,take b,take c)
                | HL.Block v -> HL.Block(take v)
                | HL.Loop v -> HL.Loop(take v)
                | HL.Break(d,vs) -> HL.Break(d,List.map take vs)
                | HL.Return vs -> HL.Return(List.map take vs)
                | HL.Op(op,vs) -> HL.Op(op,List.map take vs)
                | HL.Load(w,k,v) -> HL.Load(w,k,take v)
                | HL.Store(w,a,b) -> HL.Store(w,take a,take b)
                | HL.JsOp(op,vs) -> HL.JsOp(op,List.map take vs)
                | HL.JsPropGet(v,n) -> HL.JsPropGet(take v,n)
                | HL.JsPropSet(a,n,b) -> HL.JsPropSet(take a,n,take b)
                | HL.JsPropGetDyn(a,b) -> HL.JsPropGetDyn(take a,take b)
                | HL.JsPropSetDyn(a,b,c) -> HL.JsPropSetDyn(take a,take b,take c)
                | HL.JsNewArray vs -> HL.JsNewArray(List.map take vs)
                | HL.RuntimeCall(f,vs) -> HL.RuntimeCall(take f,List.map take vs)
                | HL.JsCall(f,vs) -> HL.JsCall(take f,List.map take vs)
                | HL.PlainClosureCall(f,vs) -> HL.PlainClosureCall(take f,List.map take vs)
                | HL.WasmCall(f,vs) -> HL.WasmCall(take f,List.map take vs)
                | HL.SemanticBuiltin(op,vs) -> HL.SemanticBuiltin(op,List.map take vs)
                | HL.Intrinsic(op,vs) -> HL.Intrinsic(op,List.map take vs)
                | HL.Throw(tag,vs) -> HL.Throw(tag,List.map take vs)
                | HL.Try(b,cs,all) ->
                    let cs = cs |> List.map (fun (tag,ns,h) -> tag,ns,take h)
                    HL.Try(take b,cs,Option.map take all)
                | HL.ICGet(v,h,a) -> HL.ICGet(take v,h,a)
            results.RemoveRange(start, results.Count - start)
            results.Add(struct (e, allow || changedChild))
    let struct (main, _) = results.[0]
    { module' with Main = main }

let seedModule (shapeRegistry: Js.Object.Shape.ShapeRegistry) (module': HL.Module) : HL.Module =
    seedModuleCore false shapeRegistry module'

let seedHotModule (shapeRegistry: Js.Object.Shape.ShapeRegistry) (module': HL.Module) : HL.Module =
    seedModuleCore true shapeRegistry module'

let clearPerWorldCaches () =
    lock cacheLock (fun () ->
        permanentStringOffsets.Clear())
