module Js.Compile.HlIcSeed

open System
open System.Runtime.InteropServices
open Js.IR.Ident
module HL = Js.IR.HighLang

let private icNameMagic = 0x344E4943

let private lengthHash = Js.Runtime.Builtins.hashPropertyName "length"
let private prototypeHash = Js.Runtime.Builtins.hashPropertyName "prototype"
let private nameHash = Js.Runtime.Builtins.hashPropertyName "name"
let private funcProtoCompanionShapeId = int64 (Js.Object.Shape.registry.FuncProtoCompanionShape.Id)

type private SeedTmpCounter =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private counter : int
    static member Next () =
        SeedTmpCounter.counter <- SeedTmpCounter.counter + 1
        SeedTmpCounter.counter

let private freshSeed (prefix: string) (kind: Js.IR.Types.ValueKind) =
    genStated (sprintf "icseed_%s_%d" prefix (SeedTmpCounter.Next ())) kind

let private wrapHotNonOrdinaryICGet (objExpr: HL.Expr) (propHash: int64) (icSlotAddr: int64) : HL.Expr =
    if propHash <> lengthHash && propHash <> prototypeHash && propHash <> nameHash then
        HL.ICGet(objExpr, propHash, icSlotAddr)
    else
        let w64 = Js.IR.Types.W64
        let w32 = Js.IR.Types.W32
        let intLoad = Js.IR.Types.LoadKind Js.IR.Types.ValueKind.Int
        let valLoad = Js.IR.Types.LoadKind Js.IR.Types.ValueKind.Value
        let recvId = freshSeed "recv" Js.IR.Types.ValueKind.Value
        let absId = freshSeed "abs" Js.IR.Types.ValueKind.RawAddr
        let hdrId = freshSeed "hdr" Js.IR.Types.ValueKind.Int
        let tagId = freshSeed "tag" Js.IR.Types.ValueKind.Int
        let fallback () = HL.ICGet(HL.Var recvId, propHash, icSlotAddr)
        let isHeapRef (v: Ident) =
            HL.Op(
                Js.IR.Types.IAnd w64,
                [ HL.Op(Js.IR.Types.ICmp(w64, Js.IR.Types.Eq),
                      [ HL.Op(Js.IR.Types.IAnd w64, [HL.Var v; HL.Lit(HL.LInt 7L)]); HL.Lit(HL.LInt 0L) ])
                  HL.Op(Js.IR.Types.ICmp(w64, Js.IR.Types.Ne),
                      [ HL.Op(Js.IR.Types.IAnd w64, [HL.Var v; HL.Lit(HL.LInt 0xFFFFFFFFL)]); HL.Lit(HL.LInt 0L) ]) ])
        let smiOf (raw: HL.Expr) =
            let res = freshSeed "smi" Js.IR.Types.ValueKind.Value
            HL.Let([res], HL.Op(Js.IR.Types.IOr w64, [HL.Op(Js.IR.Types.IShl w64, [raw; HL.Lit(HL.LInt 3L)]); HL.Lit(HL.LInt 1L)]), HL.Var res)
        let fnFast (propName: string) =
            let fnRes = freshSeed "fnProp" Js.IR.Types.ValueKind.Value
            HL.Let(
                [fnRes],
                HL.javaScriptBuiltin "objGetFunctionByName" [HL.Var recvId; HL.Lit(HL.LString propName)],
                HL.IfRawBool(
                    HL.Op(Js.IR.Types.ICmp(w64, Js.IR.Types.Ne),
                        [ HL.Op(Js.IR.Types.IAnd w64, [HL.Var fnRes; HL.Lit(HL.LInt 0xFFFFFFFFL)]); HL.Lit(HL.LInt 7L) ]),
                    HL.Var fnRes,
                    fallback ()))
        let innerDispatch =
            if propHash = lengthHash then
                let lenFieldId = freshSeed "lenField" Js.IR.Types.ValueKind.Int
                let len32Id = freshSeed "len32" Js.IR.Types.ValueKind.Int
                let arrayLenExpr =
                    HL.Let(
                        [lenFieldId],
                        HL.Op(Js.IR.Types.IAnd w64,
                            [ HL.Op(Js.IR.Types.IShrU w64, [HL.Var hdrId; HL.Lit(HL.LInt 16L)])
                              HL.Lit(HL.LInt 0xFFFFL) ]),
                        HL.IfRawBool(
                            HL.Op(Js.IR.Types.ICmp(w64, Js.IR.Types.Ne), [HL.Var lenFieldId; HL.Lit(HL.LInt 0xFFFFL)]),
                            smiOf (HL.Var lenFieldId),
                            HL.Let(
                                [len32Id],
                                HL.Load(w32, intLoad, HL.Op(Js.IR.Types.IAdd w64, [HL.Var absId; HL.Lit(HL.LInt 4L)])),
                                HL.IfRawBool(
                                    HL.Op(Js.IR.Types.ICmpU(w64, Js.IR.Types.Le), [HL.Var len32Id; HL.Lit(HL.LInt 0x0FFFFFFFL)]),
                                    smiOf (HL.Var len32Id),
                                    fallback ()))))
                let stringLenExpr =
                    smiOf (
                        HL.Op(Js.IR.Types.IAnd w64,
                            [ HL.Op(Js.IR.Types.IShrU w64, [HL.Var hdrId; HL.Lit(HL.LInt 8L)])
                              HL.Lit(HL.LInt 0xFFFFFFL) ]))
                HL.IfRawBool(
                    HL.Op(Js.IR.Types.ICmp(w64, Js.IR.Types.Eq), [HL.Var tagId; HL.Lit(HL.LInt 4L)]),
                    arrayLenExpr,
                    HL.IfRawBool(
                        HL.Op(Js.IR.Types.ICmp(w64, Js.IR.Types.Eq), [HL.Var tagId; HL.Lit(HL.LInt 1L)]),
                        stringLenExpr,
                        HL.IfRawBool(
                            HL.Op(Js.IR.Types.ICmp(w64, Js.IR.Types.Eq), [HL.Var tagId; HL.Lit(HL.LInt 3L)]),
                            fnFast "length",
                            fallback ())))
            elif propHash = prototypeHash then
                let compId = freshSeed "comp" Js.IR.Types.ValueKind.Value
                let compAbsId = freshSeed "compAbs" Js.IR.Types.ValueKind.RawAddr
                let compHdrId = freshSeed "compHdr" Js.IR.Types.ValueKind.Int
                let compShapeId = freshSeed "compShape" Js.IR.Types.ValueKind.Int
                let propsId = freshSeed "props" Js.IR.Types.ValueKind.Value
                let protoValId = freshSeed "protoVal" Js.IR.Types.ValueKind.Value
                let readCompProto =
                    HL.Let(
                        [compId],
                        HL.Load(w32, valLoad, HL.Op(Js.IR.Types.IAdd w64, [HL.Var absId; HL.Lit(HL.LInt 8L)])),
                        HL.IfRawBool(
                            isHeapRef compId,
                            HL.Let(
                                [compAbsId],
                                HL.runtimeBuiltin "heap_abs_from_ref" [HL.Var compId],
                                HL.Let(
                                    [compHdrId],
                                    HL.Load(w32, intLoad, HL.Var compAbsId),
                                    HL.IfRawBool(
                                        HL.Op(Js.IR.Types.ICmp(w64, Js.IR.Types.Eq),
                                            [ HL.Op(Js.IR.Types.IAnd w64, [HL.Var compHdrId; HL.Lit(HL.LInt 0xFFL)]); HL.Lit(HL.LInt 2L) ]),
                                        HL.Let(
                                            [compShapeId],
                                            HL.Load(w32, intLoad, HL.Op(Js.IR.Types.IAdd w64, [HL.Var compAbsId; HL.Lit(HL.LInt 4L)])),
                                            HL.IfRawBool(
                                                HL.Op(Js.IR.Types.ICmp(w64, Js.IR.Types.Eq), [HL.Var compShapeId; HL.Lit(HL.LInt funcProtoCompanionShapeId)]),
                                                HL.Let(
                                                    [propsId],
                                                    HL.Load(w32, valLoad, HL.Op(Js.IR.Types.IAdd w64, [HL.Var compAbsId; HL.Lit(HL.LInt 8L)])),
                                                    HL.IfRawBool(
                                                        isHeapRef propsId,
                                                        HL.Let(
                                                            [protoValId],
                                                            HL.Load(w32, valLoad, HL.Op(Js.IR.Types.IAdd w64, [HL.runtimeBuiltin "heap_abs_from_ref" [HL.Var propsId]; HL.Lit(HL.LInt 4L)])),
                                                            HL.IfRawBool(
                                                                HL.Op(Js.IR.Types.ICmp(w64, Js.IR.Types.Ne),
                                                                    [ HL.Op(Js.IR.Types.IAnd w64, [HL.Var protoValId; HL.Lit(HL.LInt 0xFFFFFFFFL)]); HL.Lit(HL.LInt 7L) ]),
                                                                HL.Var protoValId,
                                                                fallback ())),
                                                        fallback ())),
                                                fallback ())),
                                        fallback ()))),
                            fallback ()))
                HL.IfRawBool(
                    HL.Op(Js.IR.Types.ICmp(w64, Js.IR.Types.Eq), [HL.Var tagId; HL.Lit(HL.LInt 3L)]),
                    readCompProto,
                    fallback ())
            else
                HL.IfRawBool(
                    HL.Op(Js.IR.Types.ICmp(w64, Js.IR.Types.Eq), [HL.Var tagId; HL.Lit(HL.LInt 3L)]),
                    fnFast "name",
                    fallback ())
        HL.Let(
            [recvId],
            objExpr,
            HL.IfRawBool(
                isHeapRef recvId,
                HL.Let(
                    [absId],
                    HL.runtimeBuiltin "heap_abs_from_ref" [HL.Var recvId],
                    HL.Let(
                        [hdrId],
                        HL.Load(w32, intLoad, HL.Var absId),
                        HL.Let(
                            [tagId],
                            HL.Op(Js.IR.Types.IAnd w64, [HL.Var hdrId; HL.Lit(HL.LInt 0xFFL)]),
                            innerDispatch))),
                fallback ()))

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
            let needsHotWrap =
                seedAll
                && match original with
                   | HL.ICGet _ -> true
                   | _ -> false
            let e =
                if not changedChild && not needsHotWrap then original else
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
                | HL.ICGet(v,h,a) ->
                    let recv = take v
                    if seedAll then wrapHotNonOrdinaryICGet recv h a else HL.ICGet(recv,h,a)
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
