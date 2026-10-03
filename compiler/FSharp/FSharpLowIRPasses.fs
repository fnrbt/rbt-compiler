/// F#-front-end LowIR passes.
///
/// These are whole-function peepholes over shapes only the F# front-end emits
/// (its int32 Smi normalisation, its private-field and byte-array builtins).
/// They are supplied to the generic optimizer through the F# language pack
/// (FSharpPack.fs); the JS engine does not run them.
module Js.FSharpBackend.LowIRPasses

open Js.IR
open Js.IR.Types
open Js.IR.LowIR
open Js.IR.LowIROptimize

let private smiFieldUpdateFoldEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_SMI_FIELD_UPDATE") <> "0"

let private smiRepackFoldEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_SMI_REPACK") <> "0"

let private byteArrayLaneFoldEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_BYTE_ARRAY_LANES") <> "0"

let private tryTaggedSmiDelta op left right =
    match op, left, right with
    | IAdd W64, Vreg raw, Lit delta
    | IAdd W64, Lit delta, Vreg raw ->
        Some(raw, delta)
    | ISub W64, Vreg raw, Lit delta ->
        Some(raw, -delta)
    | _ ->
        None

let private isByteWideningMask =
    function
    | 0xFFL
    | 0xFFFFL
    | 0xFFFFFFFFL -> true
    | _ -> false

let private tryMaskedByteOperand source body =
    match body with
    | LetPrim(masked, LowOp(IAnd W64), [Vreg source'; Lit mask], rest)
    | LetPrim(masked, LowOp(IAnd W64), [Lit mask; Vreg source'], rest)
        when source' = source && isByteWideningMask mask ->
        Some(masked, [masked], rest)
    | _ ->
        Some(source, [], body)

let private isAtomPlusOffset baseAtom offset =
    function
    | [left; Lit offset']
    | [Lit offset'; left] -> offset' = offset && atomsEqual left baseAtom
    | _ -> false

let private isAtomPlusOne baseAtom =
    isAtomPlusOffset baseAtom 1L

let private isW32OrW64 =
    function
    | W32
    | W64 -> true
    | W8
    | W16 -> false

let private isOrOfVRegs left right =
    function
    | [Vreg a; Vreg b] ->
        (a = left && b = right) || (a = right && b = left)
    | _ ->
        false

let private tryShiftedMaskedByteOperand shiftBits source body =
    match tryMaskedByteOperand source body with
    | Some(operand, maskTemps, LetPrim(shifted, LowOp(IShl width), [Vreg operand'; Lit shiftBits'], rest))
        when operand' = operand
             && shiftBits' = shiftBits
             && isW32OrW64 width ->
        Some(shifted, shifted :: maskTemps, rest)
    | _ ->
        None

let private tryUnshiftedMaskedByteOperand source body =
    match tryMaskedByteOperand source body with
    | Some(operand, maskTemps, rest) ->
        Some(operand, maskTemps, rest)
    | _ ->
        None

let private tryFoldByteArrayU32BELane arr index firstByte body =
    match tryShiftedMaskedByteOperand 24L firstByte body with
    | Some(firstShifted, firstTemps, LetPrim(index1, LowOp(IAdd width1), addArgs1,
        LetPrim(secondByte, secondPrim, [arr1; Vreg index1'], afterSecond)))
        when isW32OrW64 width1
             && index1' = index1
             && atomsEqual arr arr1
             && (primopBuiltinName secondPrim |> Option.exists BuiltinMetadata.isFSharpByteArrayGetU8UncheckedBuiltinName)
             && isAtomPlusOffset index 1L addArgs1 ->
        match tryShiftedMaskedByteOperand 16L secondByte afterSecond with
        | Some(secondShifted, secondTemps, LetPrim(highPair, LowOp(IOr orWidth1), orArgs1, afterHighPair))
            when isW32OrW64 orWidth1
                 && isOrOfVRegs firstShifted secondShifted orArgs1 ->
            match afterHighPair with
            | LetPrim(index2, LowOp(IAdd width2), addArgs2,
                LetPrim(thirdByte, thirdPrim, [arr2; Vreg index2'], afterThird))
                when isW32OrW64 width2
                     && index2' = index2
                     && atomsEqual arr arr2
                     && (primopBuiltinName thirdPrim |> Option.exists BuiltinMetadata.isFSharpByteArrayGetU8UncheckedBuiltinName)
                     && isAtomPlusOffset index 2L addArgs2 ->
                match tryShiftedMaskedByteOperand 8L thirdByte afterThird with
                | Some(thirdShifted, thirdTemps, LetPrim(highThree, LowOp(IOr orWidth2), orArgs2, afterHighThree))
                    when isW32OrW64 orWidth2
                         && isOrOfVRegs highPair thirdShifted orArgs2 ->
                    match afterHighThree with
                    | LetPrim(index3, LowOp(IAdd width3), addArgs3,
                        LetPrim(fourthByte, fourthPrim, [arr3; Vreg index3'], afterFourth))
                        when isW32OrW64 width3
                             && index3' = index3
                             && atomsEqual arr arr3
                             && (primopBuiltinName fourthPrim |> Option.exists BuiltinMetadata.isFSharpByteArrayGetU8UncheckedBuiltinName)
                             && isAtomPlusOffset index 3L addArgs3 ->
                        match tryUnshiftedMaskedByteOperand fourthByte afterFourth with
                        | Some(fourthOperand, fourthTemps, LetPrim(result, LowOp(IOr orWidth3), orArgs3, rest))
                            when isW32OrW64 orWidth3
                                 && isOrOfVRegs highThree fourthOperand orArgs3 ->
                            let removed =
                                [ firstByte; index1; secondByte; highPair; index2; thirdByte; highThree; index3; fourthByte ]
                                @ firstTemps
                                @ secondTemps
                                @ thirdTemps
                                @ fourthTemps
                            if removed |> List.exists (fun v -> smiFoldExprUsesVReg v rest) then
                                None
                            else
                                Some(result, rest)
                        | _ ->
                            None
                    | _ ->
                        None
                | _ ->
                    None
            | _ ->
                None
        | _ ->
            None
    | _ ->
        None

let private tryFoldByteArrayU16BELane arr index highByte body =
    match tryMaskedByteOperand highByte body with
    | Some(highOperand, highMaskTemps, LetPrim(highShifted, LowOp(IShl W16), [Vreg highOperand'; Lit 8L], afterShift))
        when highOperand' = highOperand ->
        match afterShift with
        | LetPrim(nextIndex, LowOp(IAdd width), addArgs,
            LetPrim(lowByte, lowPrim, [arr'; Vreg nextIndex'], afterLow))
            when isW32OrW64 width
                 && nextIndex' = nextIndex
                 && atomsEqual arr arr'
                 && (primopBuiltinName lowPrim |> Option.exists BuiltinMetadata.isFSharpByteArrayGetU8UncheckedBuiltinName)
                 && isAtomPlusOne index addArgs ->
            match tryMaskedByteOperand lowByte afterLow with
            | Some(lowOperand, lowMaskTemps, LetPrim(result, LowOp(IOr W16), orArgs, rest))
                when isOrOfVRegs highShifted lowOperand orArgs ->
                let removed =
                    [ highByte; highShifted; nextIndex; lowByte ]
                    @ highMaskTemps
                    @ lowMaskTemps
                if removed |> List.exists (fun v -> smiFoldExprUsesVReg v rest) then
                    None
                else
                    Some(result, rest)
            | _ ->
                None
        | _ ->
            None
    | _ ->
        None

let private foldByteArrayLaneReads expr =
    let mutable folded = 0L
    let rec go e =
        match e with
        | LetPrim(highByte, prim, ([arr; index] as args), body)
            when primopBuiltinName prim |> Option.exists BuiltinMetadata.isFSharpByteArrayGetU8UncheckedBuiltinName ->
            match tryFoldByteArrayU32BELane arr index highByte body with
            | Some(result, rest) ->
                folded <- folded + 1L
                LetPrim(
                    result,
                    lowBuiltinLike prim (fsharpByteArrayReadBuiltinName BuiltinMetadata.ByteArrayReadU32BE BuiltinMetadata.ByteArrayUncheckedBounds),
                    args,
                    go rest)
            | None ->
                match tryFoldByteArrayU16BELane arr index highByte body with
                | Some(result, rest) ->
                    folded <- folded + 1L
                    LetPrim(
                        result,
                        lowBuiltinLike prim (fsharpByteArrayReadBuiltinName BuiltinMetadata.ByteArrayReadU16BE BuiltinMetadata.ByteArrayUncheckedBounds),
                        args,
                        go rest)
                | None ->
                    LetPrim(highByte, prim, args, go body)
        | LetAtom(v, atom, body) -> LetAtom(v, atom, go body)
        | LetPrim(v, prim, args, body) -> LetPrim(v, prim, args, go body)
        | LetLoad(v, width, ptr, body) -> LetLoad(v, width, ptr, go body)
        | Store(width, ptr, value, body) -> Store(width, ptr, value, go body)
        | LetPtrAdd(v, ptr, offset, body) -> LetPtrAdd(v, ptr, offset, go body)
        | LetHeapLoad(v, width, ptr, offset, body) -> LetHeapLoad(v, width, ptr, offset, go body)
        | HeapStore(width, ptr, offset, value, body) -> HeapStore(width, ptr, offset, value, go body)
        | LetAllocPtr(v, body) -> LetAllocPtr(v, go body)
        | SetAllocPtr(atom, body) -> SetAllocPtr(atom, go body)
        | LetFuncAddr(v, funcName, body) -> LetFuncAddr(v, funcName, go body)
        | LetJsArgCount(v, body) -> LetJsArgCount(v, go body)
        | LetJsArgsBase(v, body) -> LetJsArgsBase(v, go body)
        | LetICGet(v, obj, propHash, icDataAddr, body) -> LetICGet(v, obj, propHash, icDataAddr, go body)
        | Call(v, func, args, body) -> Call(v, func, args, go body)
        | CallIndirect(v, addr, args, body) -> CallIndirect(v, addr, args, go body)
        | CallDirect(v, addr, args, body) -> CallDirect(v, addr, args, go body)
        | JsCall(v, func, thisArg, args, body) -> JsCall(v, func, thisArg, args, go body)
        | JsCallIndirect(v, addr, thisArg, args, body) -> JsCallIndirect(v, addr, thisArg, args, go body)
        | CaseJsBool(cond, thn, els) -> CaseJsBool(cond, go thn, go els)
        | CaseRawBool(cond, thn, els) -> CaseRawBool(cond, go thn, go els)
        | Label(name, body) -> Label(name, go body)
        | PushCatch(handlerLabel, body) -> PushCatch(handlerLabel, go body)
        | PopCatch body -> PopCatch(go body)
        | MultiLabel blocks -> MultiLabel(blocks |> List.map (fun (name, pars, body) -> name, pars, go body))
        | Loop(loopVars, initValues, condition, body, after) -> Loop(loopVars, initValues, condition, go body, go after)
        | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) -> PushCatchFrame(ctxAddr, handlerLabel, go body, go afterBody)
        | LetJsPropGet(v, obj, prop, body) -> LetJsPropGet(v, obj, prop, go body)
        | LetJsPropGetDyn(v, obj, key, body) -> LetJsPropGetDyn(v, obj, key, go body)
        | JsPropSet(obj, prop, value, body) -> JsPropSet(obj, prop, value, go body)
        | JsPropSetDyn(obj, key, value, body) -> JsPropSetDyn(obj, key, value, go body)
        | LetJsArrayGet(v, arr, idx, body) -> LetJsArrayGet(v, arr, idx, go body)
        | JsArraySet(arr, idx, value, body) -> JsArraySet(arr, idx, value, go body)
        | LetJsNewArray(v, elems, body) -> LetJsNewArray(v, elems, go body)
        | LetFSharpPackedAggregate(v, ctorName, elems, body) -> LetFSharpPackedAggregate(v, ctorName, elems, go body)
        | LetJsNewObject(v, props, body) -> LetJsNewObject(v, props, go body)
        | Return _
        | Goto _
        | GotoArgs _
        | Throw _
        | ThrowWithUnwind _ -> e
    go expr, { emptyStats with ByteArrayLaneReadsFolded = folded }

let private trySmiRetagOperand shifted =
    function
    | [Vreg shifted'; Lit 1L]
    | [Lit 1L; Vreg shifted'] when shifted' = shifted -> true
    | _ -> false

let private tryFoldSmiRepack tagged body =
    match body with
    | LetPrim(raw, LowOp(IShr W64), [Vreg tagged'; Lit 3L],
        LetPrim(signShifted, LowOp(IShl W64), [Vreg raw'; Lit 32L],
            LetPrim(signExtended, LowOp(IShr W64), [Vreg signShifted'; Lit 32L],
                LetPrim(retagShifted, LowOp(IShl W64), [Vreg signExtended'; Lit 3L],
                    LetPrim(retagged, LowOp(IOr W64), retagArgs, rest)))))
        when tagged' = tagged
             && raw' = raw
             && signShifted' = signShifted
             && signExtended' = signExtended
             && trySmiRetagOperand retagShifted retagArgs
             && not (smiFoldExprUsesVReg raw rest)
             && not (smiFoldExprUsesVReg signShifted rest)
             && not (smiFoldExprUsesVReg signExtended rest)
             && not (smiFoldExprUsesVReg retagShifted rest) ->
        Some(retagged, rest)
    | _ ->
        None

let private foldSmiRepacks expr =
    let mutable folded = 0L
    let rec go e =
        let frames = ResizeArray<Expr -> Expr>()
        let mutable cur = e
        let mutable linear = true

        while linear do
            match cur with
            | LetPrim(tagged, prim, args, body)
                when primopBuiltinName prim |> Option.exists BuiltinMetadata.isSmiProducingBuiltinName ->
                match tryFoldSmiRepack tagged body with
                | Some(retagged, rest) ->
                    folded <- folded + 1L
                    frames.Add(fun b -> LetPrim(tagged, prim, args, LetAtom(retagged, Vreg tagged, b)))
                    cur <- rest
                | None ->
                    frames.Add(fun b -> LetPrim(tagged, prim, args, b))
                    cur <- body
            | LetAtom(v, atom, body) ->
                frames.Add(fun b -> LetAtom(v, atom, b))
                cur <- body
            | LetPrim(v, prim, args, body) ->
                frames.Add(fun b -> LetPrim(v, prim, args, b))
                cur <- body
            | LetLoad(v, width, ptr, body) ->
                frames.Add(fun b -> LetLoad(v, width, ptr, b))
                cur <- body
            | Store(width, ptr, value, body) ->
                frames.Add(fun b -> Store(width, ptr, value, b))
                cur <- body
            | LetPtrAdd(v, ptr, offset, body) ->
                frames.Add(fun b -> LetPtrAdd(v, ptr, offset, b))
                cur <- body
            | LetHeapLoad(v, width, ptr, offset, body) ->
                frames.Add(fun b -> LetHeapLoad(v, width, ptr, offset, b))
                cur <- body
            | HeapStore(width, ptr, offset, value, body) ->
                frames.Add(fun b -> HeapStore(width, ptr, offset, value, b))
                cur <- body
            | LetAllocPtr(v, body) ->
                frames.Add(fun b -> LetAllocPtr(v, b))
                cur <- body
            | SetAllocPtr(atom, body) ->
                frames.Add(fun b -> SetAllocPtr(atom, b))
                cur <- body
            | LetFuncAddr(v, funcName, body) ->
                frames.Add(fun b -> LetFuncAddr(v, funcName, b))
                cur <- body
            | LetJsArgCount(v, body) ->
                frames.Add(fun b -> LetJsArgCount(v, b))
                cur <- body
            | LetJsArgsBase(v, body) ->
                frames.Add(fun b -> LetJsArgsBase(v, b))
                cur <- body
            | LetICGet(v, obj, propHash, icDataAddr, body) ->
                frames.Add(fun b -> LetICGet(v, obj, propHash, icDataAddr, b))
                cur <- body
            | Call(v, func, args, body) ->
                frames.Add(fun b -> Call(v, func, args, b))
                cur <- body
            | CallIndirect(v, addr, args, body) ->
                frames.Add(fun b -> CallIndirect(v, addr, args, b))
                cur <- body
            | CallDirect(v, addr, args, body) ->
                frames.Add(fun b -> CallDirect(v, addr, args, b))
                cur <- body
            | JsCall(v, func, thisArg, args, body) ->
                frames.Add(fun b -> JsCall(v, func, thisArg, args, b))
                cur <- body
            | JsCallIndirect(v, addr, thisArg, args, body) ->
                frames.Add(fun b -> JsCallIndirect(v, addr, thisArg, args, b))
                cur <- body
            | Label(name, body) ->
                frames.Add(fun b -> Label(name, b))
                cur <- body
            | PushCatch(handlerLabel, body) ->
                frames.Add(fun b -> PushCatch(handlerLabel, b))
                cur <- body
            | PopCatch body ->
                frames.Add(fun b -> PopCatch b)
                cur <- body
            | LetJsPropGet(v, obj, prop, body) ->
                frames.Add(fun b -> LetJsPropGet(v, obj, prop, b))
                cur <- body
            | LetJsPropGetDyn(v, obj, key, body) ->
                frames.Add(fun b -> LetJsPropGetDyn(v, obj, key, b))
                cur <- body
            | JsPropSet(obj, prop, value, body) ->
                frames.Add(fun b -> JsPropSet(obj, prop, value, b))
                cur <- body
            | JsPropSetDyn(obj, key, value, body) ->
                frames.Add(fun b -> JsPropSetDyn(obj, key, value, b))
                cur <- body
            | LetJsArrayGet(v, arr, idx, body) ->
                frames.Add(fun b -> LetJsArrayGet(v, arr, idx, b))
                cur <- body
            | JsArraySet(arr, idx, value, body) ->
                frames.Add(fun b -> JsArraySet(arr, idx, value, b))
                cur <- body
            | LetJsNewArray(v, elems, body) ->
                frames.Add(fun b -> LetJsNewArray(v, elems, b))
                cur <- body
            | LetFSharpPackedAggregate(v, ctorName, elems, body) ->
                frames.Add(fun b -> LetFSharpPackedAggregate(v, ctorName, elems, b))
                cur <- body
            | LetJsNewObject(v, props, body) ->
                frames.Add(fun b -> LetJsNewObject(v, props, b))
                cur <- body
            | _ ->
                linear <- false

        let mutable result =
            match cur with
            | CaseJsBool(cond, thn, els) -> CaseJsBool(cond, go thn, go els)
            | CaseRawBool(cond, thn, els) -> CaseRawBool(cond, go thn, go els)
            | MultiLabel blocks -> MultiLabel(blocks |> List.map (fun (name, pars, body) -> name, pars, go body))
            | Loop(loopVars, initValues, condition, body, after) -> Loop(loopVars, initValues, condition, go body, go after)
            | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) -> PushCatchFrame(ctxAddr, handlerLabel, go body, go afterBody)
            | Return _
            | Goto _
            | GotoArgs _
            | Throw _
            | ThrowWithUnwind _ ->
                cur
            | _ ->
                cur

        for i = frames.Count - 1 downto 0 do
            result <- frames.[i] result

        result
    go expr, { emptyStats with SmiRepacksFolded = folded }

let private tryFoldSmiFieldUpdateDelta getTagged body =
    match body with
    | LetPrim(raw, LowOp(IShr W64), [Vreg tagged; Lit 3L],
        LetPrim(updated, LowOp op, [left; right],
            LetPrim(retagged, LowOp(IShl W64), [Vreg updated'; Lit 3L],
                LetPrim(stored, LowOp(IOr W64), [Vreg retagged'; Lit 1L],
                    LetPrim(ignoreResult, setPrim, [storeObj; storeSlot; Vreg stored'], rest)))))
        when tagged = getTagged
             && updated' = updated
             && retagged' = retagged
             && stored' = stored
             && (primopBuiltinName setPrim |> Option.exists BuiltinMetadata.isFSharpPrivateFieldSetSmiUncheckedBuiltinName) ->
        match tryTaggedSmiDelta op left right with
        | Some(raw', delta)
            when raw' = raw
                 && delta >= int64 System.Int32.MinValue
                 && delta <= int64 System.Int32.MaxValue
                 && not (smiFoldExprUsesVReg raw rest)
                 && not (smiFoldExprUsesVReg updated rest)
                 && not (smiFoldExprUsesVReg retagged rest)
                 && not (smiFoldExprUsesVReg stored rest) ->
            Some(ignoreResult, storeObj, storeSlot, int32 delta, rest)
        | _ ->
            None
    | _ ->
        None

let private foldSmiFieldUpdates expr =
    let mutable folded = 0L
    let rec go e =
        let frames = ResizeArray<Expr -> Expr>()
        let mutable cur = e
        let mutable linear = true

        while linear do
            match cur with
            | LetPrim(getTagged, getPrim, [obj; slot], body)
                when primopBuiltinName getPrim |> Option.exists BuiltinMetadata.isFSharpPrivateFieldGetSmiUncheckedBuiltinName ->
                match tryFoldSmiFieldUpdateDelta getTagged body with
                | Some(ignoreResult, storeObj, storeSlot, delta, rest)
                    when atomsEqual obj storeObj && atomsEqual slot storeSlot ->
                    folded <- folded + 1L
                    frames.Add(fun b ->
                        LetPrim(
                            ignoreResult,
                            lowBuiltinLike
                                getPrim
                                (BuiltinMetadata.fSharpPrivateFieldSmiBuiltinName BuiltinMetadata.PrivateFieldAddSmiUnchecked),
                            [obj; slot; Lit(int64 delta)],
                            b))
                    cur <- rest
                | _ ->
                    frames.Add(fun b -> LetPrim(getTagged, getPrim, [obj; slot], b))
                    cur <- body
            | LetAtom(v, atom, body) ->
                frames.Add(fun b -> LetAtom(v, atom, b))
                cur <- body
            | LetPrim(v, prim, args, body) ->
                frames.Add(fun b -> LetPrim(v, prim, args, b))
                cur <- body
            | LetLoad(v, width, ptr, body) ->
                frames.Add(fun b -> LetLoad(v, width, ptr, b))
                cur <- body
            | Store(width, ptr, value, body) ->
                frames.Add(fun b -> Store(width, ptr, value, b))
                cur <- body
            | LetPtrAdd(v, ptr, offset, body) ->
                frames.Add(fun b -> LetPtrAdd(v, ptr, offset, b))
                cur <- body
            | LetHeapLoad(v, width, ptr, offset, body) ->
                frames.Add(fun b -> LetHeapLoad(v, width, ptr, offset, b))
                cur <- body
            | HeapStore(width, ptr, offset, value, body) ->
                frames.Add(fun b -> HeapStore(width, ptr, offset, value, b))
                cur <- body
            | LetAllocPtr(v, body) ->
                frames.Add(fun b -> LetAllocPtr(v, b))
                cur <- body
            | SetAllocPtr(atom, body) ->
                frames.Add(fun b -> SetAllocPtr(atom, b))
                cur <- body
            | LetFuncAddr(v, funcName, body) ->
                frames.Add(fun b -> LetFuncAddr(v, funcName, b))
                cur <- body
            | LetJsArgCount(v, body) ->
                frames.Add(fun b -> LetJsArgCount(v, b))
                cur <- body
            | LetJsArgsBase(v, body) ->
                frames.Add(fun b -> LetJsArgsBase(v, b))
                cur <- body
            | LetICGet(v, obj, propHash, icDataAddr, body) ->
                frames.Add(fun b -> LetICGet(v, obj, propHash, icDataAddr, b))
                cur <- body
            | Call(v, func, args, body) ->
                frames.Add(fun b -> Call(v, func, args, b))
                cur <- body
            | CallIndirect(v, addr, args, body) ->
                frames.Add(fun b -> CallIndirect(v, addr, args, b))
                cur <- body
            | CallDirect(v, addr, args, body) ->
                frames.Add(fun b -> CallDirect(v, addr, args, b))
                cur <- body
            | JsCall(v, func, thisArg, args, body) ->
                frames.Add(fun b -> JsCall(v, func, thisArg, args, b))
                cur <- body
            | JsCallIndirect(v, addr, thisArg, args, body) ->
                frames.Add(fun b -> JsCallIndirect(v, addr, thisArg, args, b))
                cur <- body
            | Label(name, body) ->
                frames.Add(fun b -> Label(name, b))
                cur <- body
            | PushCatch(handlerLabel, body) ->
                frames.Add(fun b -> PushCatch(handlerLabel, b))
                cur <- body
            | PopCatch body ->
                frames.Add(fun b -> PopCatch b)
                cur <- body
            | LetJsPropGet(v, obj, prop, body) ->
                frames.Add(fun b -> LetJsPropGet(v, obj, prop, b))
                cur <- body
            | LetJsPropGetDyn(v, obj, key, body) ->
                frames.Add(fun b -> LetJsPropGetDyn(v, obj, key, b))
                cur <- body
            | JsPropSet(obj, prop, value, body) ->
                frames.Add(fun b -> JsPropSet(obj, prop, value, b))
                cur <- body
            | JsPropSetDyn(obj, key, value, body) ->
                frames.Add(fun b -> JsPropSetDyn(obj, key, value, b))
                cur <- body
            | LetJsArrayGet(v, arr, idx, body) ->
                frames.Add(fun b -> LetJsArrayGet(v, arr, idx, b))
                cur <- body
            | JsArraySet(arr, idx, value, body) ->
                frames.Add(fun b -> JsArraySet(arr, idx, value, b))
                cur <- body
            | LetJsNewArray(v, elems, body) ->
                frames.Add(fun b -> LetJsNewArray(v, elems, b))
                cur <- body
            | LetFSharpPackedAggregate(v, ctorName, elems, body) ->
                frames.Add(fun b -> LetFSharpPackedAggregate(v, ctorName, elems, b))
                cur <- body
            | LetJsNewObject(v, props, body) ->
                frames.Add(fun b -> LetJsNewObject(v, props, b))
                cur <- body
            | _ ->
                linear <- false

        let mutable result =
            match cur with
            | CaseJsBool(cond, thn, els) -> CaseJsBool(cond, go thn, go els)
            | CaseRawBool(cond, thn, els) -> CaseRawBool(cond, go thn, go els)
            | MultiLabel blocks -> MultiLabel(blocks |> List.map (fun (name, pars, body) -> name, pars, go body))
            | Loop(loopVars, initValues, condition, body, after) -> Loop(loopVars, initValues, condition, go body, go after)
            | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) -> PushCatchFrame(ctxAddr, handlerLabel, go body, go afterBody)
            | Return _
            | Goto _
            | GotoArgs _
            | Throw _
            | ThrowWithUnwind _ ->
                cur
            | _ ->
                cur

        for i = frames.Count - 1 downto 0 do
            result <- frames.[i] result

        result
    go expr, { emptyStats with SmiFieldUpdatesFolded = folded }

/// Run before the generic CSE, in this order.
let beforeCse : FunctionPass list =
    [ { Name = "fsharp-smi-field-update-fold"
        Run = fun body -> if smiFieldUpdateFoldEnabled() then foldSmiFieldUpdates body else body, emptyStats }
      { Name = "fsharp-smi-repack-fold"
        Run = fun body -> if smiRepackFoldEnabled() then foldSmiRepacks body else body, emptyStats } ]

/// Run right after the generic CSE.
let afterCse : FunctionPass list =
    [ { Name = "fsharp-byte-array-lane-fold"
        Run = fun body -> if byteArrayLaneFoldEnabled() then foldByteArrayLaneReads body else body, emptyStats } ]
