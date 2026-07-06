/// Conservative cleanup over LowIR after CPS has been lowered.
module Js.IR.LowIROptimize

open Js.IR.Types
open Js.IR.LowIR

type OptimizeStats = {
    LetAtomsRemoved: int64
    LiteralBindingsForwarded: int64
    AliasBindingsForwarded: int64
    PrimitiveBindingsRemoved: int64
    PrimitiveCseReuses: int64
    PointerBindingsRemoved: int64
    FuncAddrBindingsRemoved: int64
    BranchesFolded: int64
    CompareBranchesExposed: int64
    MultiLabelParamsRemoved: int64
    LabelConstParamsSpecialized: int64
    LabelBoolParamsSpecialized: int64
    JumpLabelsRemoved: int64
    GotosRetargeted: int64
    DirectCallsInlined: int64
    DirectFunctionsRemoved: int64
    ByteArrayLaneReadsFolded: int64
    SignCleansFolded: int64
    SmiRepacksFolded: int64
    SmiFieldUpdatesFolded: int64
    FSharpAggregateFieldsForwarded: int64
    FSharpAggregateLengthsForwarded: int64
    FSharpArrayReadsUnchecked: int64
    FSharpArrayReadsKnownLength: int64
    DeadFSharpAggregatesRemoved: int64
}

let private emptyStats = {
    LetAtomsRemoved = 0L
    LiteralBindingsForwarded = 0L
    AliasBindingsForwarded = 0L
    PrimitiveBindingsRemoved = 0L
    PrimitiveCseReuses = 0L
    PointerBindingsRemoved = 0L
    FuncAddrBindingsRemoved = 0L
    BranchesFolded = 0L
    CompareBranchesExposed = 0L
    MultiLabelParamsRemoved = 0L
    LabelConstParamsSpecialized = 0L
    LabelBoolParamsSpecialized = 0L
    JumpLabelsRemoved = 0L
    GotosRetargeted = 0L
    DirectCallsInlined = 0L
    DirectFunctionsRemoved = 0L
    ByteArrayLaneReadsFolded = 0L
    SignCleansFolded = 0L
    SmiRepacksFolded = 0L
    SmiFieldUpdatesFolded = 0L
    FSharpAggregateFieldsForwarded = 0L
    FSharpAggregateLengthsForwarded = 0L
    FSharpArrayReadsUnchecked = 0L
    FSharpArrayReadsKnownLength = 0L
    DeadFSharpAggregatesRemoved = 0L
}

let private addStats a b = {
    LetAtomsRemoved = a.LetAtomsRemoved + b.LetAtomsRemoved
    LiteralBindingsForwarded = a.LiteralBindingsForwarded + b.LiteralBindingsForwarded
    AliasBindingsForwarded = a.AliasBindingsForwarded + b.AliasBindingsForwarded
    PrimitiveBindingsRemoved = a.PrimitiveBindingsRemoved + b.PrimitiveBindingsRemoved
    PrimitiveCseReuses = a.PrimitiveCseReuses + b.PrimitiveCseReuses
    PointerBindingsRemoved = a.PointerBindingsRemoved + b.PointerBindingsRemoved
    FuncAddrBindingsRemoved = a.FuncAddrBindingsRemoved + b.FuncAddrBindingsRemoved
    BranchesFolded = a.BranchesFolded + b.BranchesFolded
    CompareBranchesExposed = a.CompareBranchesExposed + b.CompareBranchesExposed
    MultiLabelParamsRemoved = a.MultiLabelParamsRemoved + b.MultiLabelParamsRemoved
    LabelConstParamsSpecialized = a.LabelConstParamsSpecialized + b.LabelConstParamsSpecialized
    LabelBoolParamsSpecialized = a.LabelBoolParamsSpecialized + b.LabelBoolParamsSpecialized
    JumpLabelsRemoved = a.JumpLabelsRemoved + b.JumpLabelsRemoved
    GotosRetargeted = a.GotosRetargeted + b.GotosRetargeted
    DirectCallsInlined = a.DirectCallsInlined + b.DirectCallsInlined
    DirectFunctionsRemoved = a.DirectFunctionsRemoved + b.DirectFunctionsRemoved
    ByteArrayLaneReadsFolded = a.ByteArrayLaneReadsFolded + b.ByteArrayLaneReadsFolded
    SignCleansFolded = a.SignCleansFolded + b.SignCleansFolded
    SmiRepacksFolded = a.SmiRepacksFolded + b.SmiRepacksFolded
    SmiFieldUpdatesFolded = a.SmiFieldUpdatesFolded + b.SmiFieldUpdatesFolded
    FSharpAggregateFieldsForwarded = a.FSharpAggregateFieldsForwarded + b.FSharpAggregateFieldsForwarded
    FSharpAggregateLengthsForwarded = a.FSharpAggregateLengthsForwarded + b.FSharpAggregateLengthsForwarded
    FSharpArrayReadsUnchecked = a.FSharpArrayReadsUnchecked + b.FSharpArrayReadsUnchecked
    FSharpArrayReadsKnownLength = a.FSharpArrayReadsKnownLength + b.FSharpArrayReadsKnownLength
    DeadFSharpAggregatesRemoved = a.DeadFSharpAggregatesRemoved + b.DeadFSharpAggregatesRemoved
}

let private atomUses = function
    | Lit _ -> Set.empty
    | Vreg v -> Set.singleton v

let private tryRawBoolLiteral =
    function
    | 0L -> Some false
    | 1L -> Some true
    | _ -> None

let private tryJsBoolLiteral =
    function
    | n when n = Tag.False -> Some false
    | n when n = Tag.True -> Some true
    | _ -> None

let private rebuildCase raw cond thn els =
    if raw then CaseRawBool(cond, thn, els) else CaseJsBool(cond, thn, els)

let private atomsUse atoms =
    atoms |> List.fold (fun acc atom -> Set.union acc (atomUses atom)) Set.empty

let private replaceAtom target replacement atom =
    match atom with
    | Vreg v when v = target -> replacement
    | _ -> atom

let rec private exprBindsVReg target expr =
    match expr with
    | LetAtom(v, _, body)
    | LetPrim(v, _, _, body)
    | LetLoad(v, _, _, body)
    | LetPtrAdd(v, _, _, body)
    | LetHeapLoad(v, _, _, _, body)
    | LetAllocPtr(v, body)
    | LetFuncAddr(v, _, body)
    | LetJsArgCount(v, body)
    | LetJsArgsBase(v, body)
    | LetICGet(v, _, _, _, body)
    | Call(v, _, _, body)
    | CallIndirect(v, _, _, body)
    | CallDirect(v, _, _, body)
    | JsCall(v, _, _, _, body)
    | JsCallIndirect(v, _, _, _, body)
    | LetJsPropGet(v, _, _, body)
    | LetJsPropGetDyn(v, _, _, body)
    | LetJsArrayGet(v, _, _, body)
    | LetJsNewArray(v, _, body)
    | LetFSharpPackedAggregate(v, _, _, body)
    | LetJsNewObject(v, _, body) ->
        v = target || exprBindsVReg target body
    | Store(_, _, _, body)
    | HeapStore(_, _, _, _, body)
    | SetAllocPtr(_, body)
    | PushCatch(_, body)
    | PopCatch body
    | Label(_, body)
    | JsPropSet(_, _, _, body)
    | JsPropSetDyn(_, _, _, body)
    | JsArraySet(_, _, _, body) ->
        exprBindsVReg target body
    | CaseJsBool(_, thn, els)
    | CaseRawBool(_, thn, els) ->
        exprBindsVReg target thn || exprBindsVReg target els
    | MultiLabel blocks ->
        blocks |> List.exists (fun (_, pars, body) -> List.contains target pars || exprBindsVReg target body)
    | Loop(loopVars, _, _, body, after) ->
        List.contains target loopVars || exprBindsVReg target body || exprBindsVReg target after
    | PushCatchFrame(_, _, body, afterBody) ->
        exprBindsVReg target body || exprBindsVReg target afterBody
    | Return _
    | Goto _
    | GotoArgs _
    | Throw _
    | ThrowWithUnwind _ ->
        false

let private substituteVReg target replacement expr =
    let rec go e =
        match e with
        | LetAtom(v, atom, body) ->
            let atom' = replaceAtom target replacement atom
            if v = target then LetAtom(v, atom', body) else LetAtom(v, atom', go body)
        | LetPrim(v, prim, args, body) ->
            let args' = args |> List.map (replaceAtom target replacement)
            if v = target then LetPrim(v, prim, args', body) else LetPrim(v, prim, args', go body)
        | LetLoad(v, width, ptr, body) ->
            let ptr' = replaceAtom target replacement ptr
            if v = target then LetLoad(v, width, ptr', body) else LetLoad(v, width, ptr', go body)
        | Store(width, ptr, value, body) ->
            Store(width, replaceAtom target replacement ptr, replaceAtom target replacement value, go body)
        | LetPtrAdd(v, ptr, offset, body) ->
            let ptr' = replaceAtom target replacement ptr
            let offset' = replaceAtom target replacement offset
            if v = target then LetPtrAdd(v, ptr', offset', body) else LetPtrAdd(v, ptr', offset', go body)
        | LetHeapLoad(v, width, ptr, offset, body) ->
            let ptr' = replaceAtom target replacement ptr
            if v = target then LetHeapLoad(v, width, ptr', offset, body) else LetHeapLoad(v, width, ptr', offset, go body)
        | HeapStore(width, ptr, offset, value, body) ->
            HeapStore(width, replaceAtom target replacement ptr, offset, replaceAtom target replacement value, go body)
        | LetAllocPtr(v, body) ->
            if v = target then e else LetAllocPtr(v, go body)
        | SetAllocPtr(atom, body) ->
            SetAllocPtr(replaceAtom target replacement atom, go body)
        | LetFuncAddr(v, funcName, body) ->
            if v = target then e else LetFuncAddr(v, funcName, go body)
        | LetJsArgCount(v, body) ->
            if v = target then e else LetJsArgCount(v, go body)
        | LetJsArgsBase(v, body) ->
            if v = target then e else LetJsArgsBase(v, go body)
        | LetICGet(v, obj, propHash, icDataAddr, body) ->
            let obj' = replaceAtom target replacement obj
            if v = target then LetICGet(v, obj', propHash, icDataAddr, body) else LetICGet(v, obj', propHash, icDataAddr, go body)
        | Call(v, func, args, body) ->
            let args' = args |> List.map (replaceAtom target replacement)
            if v = target then Call(v, func, args', body) else Call(v, func, args', go body)
        | CallIndirect(v, addr, args, body) ->
            let addr' = replaceAtom target replacement addr
            let args' = args |> List.map (replaceAtom target replacement)
            if v = target then CallIndirect(v, addr', args', body) else CallIndirect(v, addr', args', go body)
        | CallDirect(v, addr, args, body) ->
            let args' = args |> List.map (replaceAtom target replacement)
            if v = target then CallDirect(v, addr, args', body) else CallDirect(v, addr, args', go body)
        | JsCall(v, func, thisArg, args, body) ->
            let thisArg' = replaceAtom target replacement thisArg
            let args' = args |> List.map (replaceAtom target replacement)
            if v = target then JsCall(v, func, thisArg', args', body) else JsCall(v, func, thisArg', args', go body)
        | JsCallIndirect(v, addr, thisArg, args, body) ->
            let addr' = replaceAtom target replacement addr
            let thisArg' = replaceAtom target replacement thisArg
            let args' = args |> List.map (replaceAtom target replacement)
            if v = target then JsCallIndirect(v, addr', thisArg', args', body) else JsCallIndirect(v, addr', thisArg', args', go body)
        | CaseJsBool(cond, thn, els) ->
            CaseJsBool(replaceAtom target replacement cond, go thn, go els)
        | CaseRawBool(cond, thn, els) ->
            CaseRawBool(replaceAtom target replacement cond, go thn, go els)
        | Return atom ->
            Return(replaceAtom target replacement atom)
        | Label(name, body) ->
            Label(name, go body)
        | Goto _ ->
            e
        | GotoArgs(name, args) ->
            GotoArgs(name, args |> List.map (replaceAtom target replacement))
        | MultiLabel blocks ->
            MultiLabel(
                blocks
                |> List.map (fun (name, pars, body) ->
                    if List.contains target pars then name, pars, body else name, pars, go body))
        | Loop(loopVars, initValues, condition, body, after) ->
            let initValues' = initValues |> List.map (replaceAtom target replacement)
            let condition' = replaceAtom target replacement condition
            let body' = if List.contains target loopVars then body else go body
            Loop(loopVars, initValues', condition', body', go after)
        | Throw(contLabel, value) ->
            Throw(contLabel, replaceAtom target replacement value)
        | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) ->
            PushCatchFrame(replaceAtom target replacement ctxAddr, handlerLabel, go body, go afterBody)
        | PushCatch(handlerLabel, body) ->
            PushCatch(handlerLabel, go body)
        | PopCatch body ->
            PopCatch(go body)
        | ThrowWithUnwind(ctxAddr, value) ->
            ThrowWithUnwind(replaceAtom target replacement ctxAddr, replaceAtom target replacement value)
        | LetJsPropGet(v, obj, prop, body) ->
            let obj' = replaceAtom target replacement obj
            if v = target then LetJsPropGet(v, obj', prop, body) else LetJsPropGet(v, obj', prop, go body)
        | LetJsPropGetDyn(v, obj, key, body) ->
            let obj' = replaceAtom target replacement obj
            let key' = replaceAtom target replacement key
            if v = target then LetJsPropGetDyn(v, obj', key', body) else LetJsPropGetDyn(v, obj', key', go body)
        | JsPropSet(obj, prop, value, body) ->
            JsPropSet(replaceAtom target replacement obj, prop, replaceAtom target replacement value, go body)
        | JsPropSetDyn(obj, key, value, body) ->
            JsPropSetDyn(replaceAtom target replacement obj, replaceAtom target replacement key, replaceAtom target replacement value, go body)
        | LetJsArrayGet(v, arr, idx, body) ->
            let arr' = replaceAtom target replacement arr
            let idx' = replaceAtom target replacement idx
            if v = target then LetJsArrayGet(v, arr', idx', body) else LetJsArrayGet(v, arr', idx', go body)
        | JsArraySet(arr, idx, value, body) ->
            JsArraySet(replaceAtom target replacement arr, replaceAtom target replacement idx, replaceAtom target replacement value, go body)
        | LetJsNewArray(v, elems, body) ->
            let elems' = elems |> List.map (replaceAtom target replacement)
            if v = target then LetJsNewArray(v, elems', body) else LetJsNewArray(v, elems', go body)
        | LetFSharpPackedAggregate(v, ctorName, elems, body) ->
            let elems' = elems |> List.map (replaceAtom target replacement)
            if v = target then LetFSharpPackedAggregate(v, ctorName, elems', body) else LetFSharpPackedAggregate(v, ctorName, elems', go body)
        | LetJsNewObject(v, props, body) ->
            let props' = props |> List.map (fun (name, value) -> name, replaceAtom target replacement value)
            if v = target then LetJsNewObject(v, props', body) else LetJsNewObject(v, props', go body)
    go expr

let private purePrimitiveCanDrop = function
    | LowOp op ->
        match op with
        | IAdd _
        | ISub _
        | IMul _
        | IAnd _
        | IOr _
        | IXor _
        | IShl _
        | IShr _
        | IShrU _
        | ICmp _
        | ICmpU _ -> true
        | IDiv _
        | IDivU _
        | IRem _
        | IRemU _ -> false
    | _ ->
        false

let private pureCseBuiltin (name: string) =
    BuiltinMetadata.isLowIrCseBuiltinName name

let private fsharpArrayReadBuiltinName valueMode bounds =
    BuiltinMetadata.fSharpArrayReadBuiltinName {
        ValueMode = valueMode
        Bounds = bounds
    }
    |> Option.defaultWith (fun () -> failwith "unsupported F# array read semantics")

let private hasFSharpArrayReadSemantics valueMode bounds name =
    match BuiltinMetadata.tryFSharpArrayReadBuiltinName name with
    | Some semantics ->
        semantics.ValueMode = valueMode && semantics.Bounds = bounds
    | None ->
        false

let private fsharpByteArrayReadBuiltinName width bounds =
    BuiltinMetadata.fSharpByteArrayReadBuiltinName {
        Width = width
        Bounds = bounds
    }
    |> Option.defaultWith (fun () -> failwith "unsupported F# byte-array read semantics")

let private hasFSharpByteArrayReadSemantics width bounds name =
    match BuiltinMetadata.tryFSharpByteArrayReadBuiltinName name with
    | Some semantics ->
        semantics.Width = width && semantics.Bounds = bounds
    | None ->
        false

let private tryFSharpByteArrayLiteralByte (fields: Atom array) index =
    if index >= 0L && index < int64 fields.Length then
        match fields.[int index] with
        | Lit value -> Some(value &&& 0xFFL)
        | _ -> None
    else
        None

let private tryFSharpByteArrayLiteralU16BE fields index =
    match tryFSharpByteArrayLiteralByte fields index, tryFSharpByteArrayLiteralByte fields (index + 1L) with
    | Some b0, Some b1 -> Some((b0 <<< 8) ||| b1)
    | _ -> None

let private tryFSharpByteArrayLiteralU32BE fields index =
    match
        tryFSharpByteArrayLiteralByte fields index,
        tryFSharpByteArrayLiteralByte fields (index + 1L),
        tryFSharpByteArrayLiteralByte fields (index + 2L),
        tryFSharpByteArrayLiteralByte fields (index + 3L) with
    | Some b0, Some b1, Some b2, Some b3 ->
        Some((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
    | _ ->
        None

let private purePrimitiveCanCse = function
    | LowOp _ as prim -> purePrimitiveCanDrop prim
    | LowIntrinsic _
    | LowJsOp _ -> false
    | prim ->
        match primopBuiltinName prim with
        | Some name -> pureCseBuiltin name
        | None -> false

let private primitivePreservesLocalFacts = function
    | LowOp _ -> true
    | _ -> false

let rec private exprPreservesLocalFacts =
    function
    | LetAtom(_, _, body) ->
        exprPreservesLocalFacts body
    | LetPrim(_, prim, _, body) ->
        (purePrimitiveCanCse prim || primitivePreservesLocalFacts prim)
        && exprPreservesLocalFacts body
    | CaseJsBool(_, thn, els)
    | CaseRawBool(_, thn, els) ->
        exprPreservesLocalFacts thn && exprPreservesLocalFacts els
    | Label(_, body)
    | PushCatch(_, body)
    | PopCatch body ->
        exprPreservesLocalFacts body
    | MultiLabel blocks ->
        blocks |> List.forall (fun (_, _, body) -> exprPreservesLocalFacts body)
    | Return _
    | Goto _ ->
        true
    | GotoArgs _ ->
        true
    | LetLoad _
    | Store _
    | LetPtrAdd _
    | LetHeapLoad _
    | HeapStore _
    | LetAllocPtr _
    | SetAllocPtr _
    | LetFuncAddr _
    | LetJsArgCount _
    | LetJsArgsBase _
    | LetICGet _
    | Call _
    | CallIndirect _
    | CallDirect _
    | JsCall _
    | JsCallIndirect _
    | LetJsPropGet _
    | LetJsPropGetDyn _
    | JsPropSet _
    | JsPropSetDyn _
    | LetJsArrayGet _
    | JsArraySet _
    | LetJsNewArray _
    | LetFSharpPackedAggregate _
    | LetJsNewObject _
    | Loop _
    | Throw _
    | PushCatchFrame _
    | ThrowWithUnwind _ ->
        false

type private PrimitiveCseKey = {
    Prim: Primop
    Args: Atom list
}

type private IntRange = {
    Min: int64
    Max: int64
}

let private exactRange n = { Min = n; Max = n }

let private rangeIsWithin lower upper range =
    range.Min >= lower && range.Max < upper

let private checkedAdd a b =
    try Some(Checked.(+) a b) with :? System.OverflowException -> None

let private checkedMul a b =
    try Some(Checked.(*) a b) with :? System.OverflowException -> None

let private int32Range =
    { Min = int64 System.Int32.MinValue
      Max = int64 System.Int32.MaxValue }

let private nonNegativeInt32Range =
    { Min = 0L
      Max = int64 System.Int32.MaxValue }

let private rangeWithin bounds range =
    range.Min >= bounds.Min && range.Max <= bounds.Max

let private copyRanges (ranges: System.Collections.Generic.Dictionary<VReg, IntRange>) =
    System.Collections.Generic.Dictionary<VReg, IntRange>(ranges)

let private atomRange (ranges: System.Collections.Generic.Dictionary<VReg, IntRange>) =
    function
    | Lit n -> Some(exactRange n)
    | Vreg v ->
        match ranges.TryGetValue v with
        | true, range -> Some range
        | false, _ -> None

let private tryFSharpByteArrayForwardedU8 ranges (fields: Atom array) index =
    if index >= 0L && index < int64 fields.Length then
        match fields.[int index] with
        | Lit value ->
            Some(Lit(value &&& 0xFFL))
        | Vreg _ as atom ->
            match atomRange ranges atom with
            | Some range when rangeIsWithin 0L 0x100L range -> Some atom
            | _ -> None
    else
        None

let private bindRange
    (ranges: System.Collections.Generic.Dictionary<VReg, IntRange>)
    v
    range
    =
    match range with
    | Some r -> ranges.[v] <- r
    | None -> ranges.Remove v |> ignore

let private tryInferLowOpRange ranges op args =
    let argRanges = args |> List.map (atomRange ranges)
    let exactAtom =
        function
        | Some { Min = min; Max = max } when min = max -> Some min
        | _ -> None
    let exacts = argRanges |> List.map exactAtom
    let exactBinary f =
        match exacts with
        | [Some a; Some b] -> f a b |> Option.map exactRange
        | _ -> None
    let w32BinaryFromBounds f a b =
        match f a.Min b.Min, f a.Min b.Max, f a.Max b.Min, f a.Max b.Max with
        | Some p1, Some p2, Some p3, Some p4 ->
            let values = [p1; p2; p3; p4]
            let range = { Min = List.min values; Max = List.max values }
            if rangeWithin int32Range range then Some range else None
        | _ ->
            None
    match op, argRanges, exacts with
    | IAdd W64, [Some a; Some b], _ ->
        match checkedAdd a.Min b.Min, checkedAdd a.Max b.Max with
        | Some min, Some max -> Some { Min = min; Max = max }
        | _ -> None
    | IAdd W32, [Some a; Some b], _ ->
        w32BinaryFromBounds checkedAdd a b
    | ISub W64, _, _ ->
        exactBinary (fun a b -> checkedAdd a (-b))
    | IMul W64, [Some a; Some b], _ ->
        match checkedMul a.Min b.Min, checkedMul a.Min b.Max, checkedMul a.Max b.Min, checkedMul a.Max b.Max with
        | Some p1, Some p2, Some p3, Some p4 ->
            let values = [p1; p2; p3; p4]
            Some { Min = List.min values; Max = List.max values }
        | _ -> None
    | IMul W32, [Some a; Some b], _ ->
        w32BinaryFromBounds checkedMul a b
    | IAnd W64, [Some a; Some b], _ when a.Min >= 0L && b.Min = b.Max && b.Min >= 0L ->
        Some { Min = 0L; Max = min a.Max b.Max }
    | IAnd W64, [Some a; Some b], _ when b.Min >= 0L && a.Min = a.Max && a.Min >= 0L ->
        Some { Min = 0L; Max = min a.Max b.Max }
    | IAnd W32, [_; Some b], _ when b.Min = b.Max && b.Min >= 0L && b.Min <= int64 System.Int32.MaxValue ->
        Some { Min = 0L; Max = b.Min }
    | IAnd W32, [Some a; _], _ when a.Min = a.Max && a.Min >= 0L && a.Min <= int64 System.Int32.MaxValue ->
        Some { Min = 0L; Max = a.Min }
    | IShl W64, _, _ ->
        exactBinary (fun a b ->
            if b >= 0L && b < 64L then Some(a <<< int b) else None)
    | IShr W64, _, _ ->
        exactBinary (fun a b ->
            if b >= 0L && b < 64L then Some(a >>> int b) else None)
    | IShrU W64, _, _ ->
        exactBinary (fun a b ->
            if b >= 0L && b < 64L then Some(int64 (uint64 a >>> int b)) else None)
    | IRem W64, [Some dividend; _], [_; Some divisor]
    | IRemU W64, [Some dividend; _], [_; Some divisor] when divisor > 0L && dividend.Min >= 0L ->
        Some { Min = 0L; Max = divisor - 1L }
    | IRem W32, [Some dividend; _], [_; Some divisor] when
        divisor > 0L
        && divisor <= int64 System.Int32.MaxValue
        && dividend.Min >= 0L
        && dividend.Max <= int64 System.Int32.MaxValue ->
        Some { Min = 0L; Max = divisor - 1L }
    | IRemU W32, [Some dividend; _], [_; Some divisor] when
        divisor > 0L
        && divisor <= int64 System.Int32.MaxValue
        && dividend.Min >= 0L
        && dividend.Max <= int64 System.Int32.MaxValue ->
        Some { Min = 0L; Max = divisor - 1L }
    | _ ->
        None

let private tryInferBuiltinIntegerResultRange name =
    match BuiltinMetadata.tryIntegerResultRange name with
    | Some (BuiltinMetadata.UnsignedIntegerResult bitWidth) when bitWidth > 0 && bitWidth < 63 ->
        Some { Min = 0L; Max = (1L <<< bitWidth) - 1L }
    | _ ->
        None

let private tryInferRange ranges prim args =
    match prim with
    | LowOp op -> tryInferLowOpRange ranges op args
    | _ ->
        match primopBuiltinName prim with
        | Some name -> tryInferBuiltinIntegerResultRange name
        | None -> None

let private signClean32IdentitySafe ranges atom =
    match atom with
    | Lit n ->
        n >= int64 System.Int32.MinValue && n <= int64 System.Int32.MaxValue
    | _ ->
        match atomRange ranges atom with
        | Some range when range.Min >= 0L && range.Max <= int64 System.Int32.MaxValue -> true
        | _ -> false

let private isPositivePowerOfTwo n =
    n > 0L && (n &&& (n - 1L)) = 0L

let private canMaskPowerOfTwoRemainder width divisor =
    isPositivePowerOfTwo divisor
    && match width with
       | W32 -> divisor <= int64 System.Int32.MaxValue
       | W64 -> true
       | W8
       | W16 -> false

let private signedRemainderMaskIsSafe
    (ranges: System.Collections.Generic.Dictionary<VReg, IntRange>)
    width
    dividend
    =
    match atomRange ranges dividend with
    | Some range when range.Min >= 0L ->
        match width with
        | W32 -> range.Max <= int64 System.Int32.MaxValue
        | W64 -> true
        | W8
        | W16 -> false
    | _ ->
        false

let private tryRewriteLowOpWithRanges ranges op args =
    match op, args with
    | IRem width, [dividend; Lit divisor]
        when canMaskPowerOfTwoRemainder width divisor
             && signedRemainderMaskIsSafe ranges width dividend ->
        Some(LowOp(IAnd width), [dividend; Lit(divisor - 1L)])
    | IRemU width, [dividend; Lit divisor]
        when canMaskPowerOfTwoRemainder width divisor ->
        Some(LowOp(IAnd width), [dividend; Lit(divisor - 1L)])
    | _ ->
        None

type private SimpleDef =
    | SimpleAlias of Atom
    | SimplePrim of Primop * Atom list

let private copySimpleDefs (defs: System.Collections.Generic.Dictionary<VReg, SimpleDef>) =
    System.Collections.Generic.Dictionary<VReg, SimpleDef>(defs)

let private inferMultiLabelParamRanges blocks =
    let labelParams: Map<string, VReg list> =
        blocks
        |> List.map (fun (name, pars, _) -> name, pars)
        |> Map.ofList
    let targetLabels =
        labelParams |> Map.toSeq |> Seq.map fst |> Set.ofSeq

    let protectedLabels = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
    let incoming =
        System.Collections.Generic.Dictionary<string, ResizeArray<System.Collections.Generic.Dictionary<VReg, SimpleDef> * Set<VReg>>>(System.StringComparer.Ordinal)

    let addIncoming label defs guards =
        if Set.contains label targetLabels then
            match incoming.TryGetValue label with
            | true, entries -> entries.Add(copySimpleDefs defs, guards)
            | false, _ ->
                let entries = ResizeArray()
                entries.Add(copySimpleDefs defs, guards)
                incoming.[label] <- entries

    let rec collectSites (defs: System.Collections.Generic.Dictionary<VReg, SimpleDef>) guards e =
        let bindAlias v atom =
            let defs' = copySimpleDefs defs
            defs'.[v] <- SimpleAlias atom
            defs'
        let bindPrim v prim args =
            let defs' = copySimpleDefs defs
            defs'.[v] <- SimplePrim(prim, args)
            defs'
        match e with
        | LetAtom(v, atom, body) ->
            collectSites (bindAlias v atom) guards body
        | LetPrim(cond, (LowOp(ICmp(W32, Lt)) as prim), ([Vreg param; _] as args), CaseRawBool(Vreg cond', thn, els))
            when cond = cond' ->
            let defs' = bindPrim cond prim args
            collectSites defs' (Set.add param guards) thn
            collectSites defs' guards els
        | LetPrim(v, prim, args, body)
            when purePrimitiveCanCse prim || primitivePreservesLocalFacts prim ->
            collectSites (bindPrim v prim args) guards body
        | CaseJsBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            collectSites (copySimpleDefs defs) guards thn
            collectSites (copySimpleDefs defs) guards els
        | Label(_, body)
        | PopCatch body ->
            collectSites defs guards body
        | PushCatch(handlerLabel, body) ->
            protectedLabels.Add handlerLabel |> ignore
            collectSites defs guards body
        | PushCatchFrame(_, handlerLabel, _, _) ->
            protectedLabels.Add handlerLabel |> ignore
        | Throw(contLabel, _) ->
            protectedLabels.Add contLabel |> ignore
        | Goto label ->
            addIncoming label defs guards
        | GotoArgs(label, args) ->
            match Map.tryFind label labelParams with
            | Some pars when pars.Length = args.Length ->
                let defs' = copySimpleDefs defs
                (pars, args)
                ||> List.iter2 (fun p atom -> defs'.[p] <- SimpleAlias atom)
                addIncoming label defs' guards
            | _ ->
                addIncoming label defs guards
        | MultiLabel _
        | LetPrim _
        | LetLoad _
        | Store _
        | LetPtrAdd _
        | LetHeapLoad _
        | HeapStore _
        | LetAllocPtr _
        | SetAllocPtr _
        | LetFuncAddr _
        | LetJsArgCount _
        | LetJsArgsBase _
        | LetICGet _
        | Call _
        | CallIndirect _
        | CallDirect _
        | JsCall _
        | JsCallIndirect _
        | LetJsPropGet _
        | LetJsPropGetDyn _
        | JsPropSet _
        | JsPropSetDyn _
        | LetJsArrayGet _
        | JsArraySet _
        | LetJsNewArray _
        | LetFSharpPackedAggregate _
        | LetJsNewObject _
        | Loop _
        | Return _
        | ThrowWithUnwind _ ->
            ()

    blocks
    |> List.iter (fun (_, _, body) ->
        collectSites (System.Collections.Generic.Dictionary<VReg, SimpleDef>()) Set.empty body)

    let rec isNonNegativeAssignment param (defs: System.Collections.Generic.Dictionary<VReg, SimpleDef>) guards atom =
        let rec go seen current =
            match current with
            | Lit n ->
                n >= 0L && n <= int64 System.Int32.MaxValue
            | Vreg v when Set.contains v seen ->
                false
            | Vreg v ->
                match defs.TryGetValue v with
                | true, SimpleAlias atom' ->
                    go (Set.add v seen) atom'
                | true, SimplePrim(LowOp(IAdd W32), [Vreg p; Lit 1L])
                | true, SimplePrim(LowOp(IAdd W32), [Lit 1L; Vreg p]) ->
                    p = param && Set.contains param guards
                | _ ->
                    false
        go Set.empty atom

    labelParams
    |> Map.toList
    |> List.choose (fun (label, pars) ->
        if List.isEmpty pars || protectedLabels.Contains label then
            None
        else
            match incoming.TryGetValue label with
            | false, _ -> None
            | true, entries when entries.Count = 0 -> None
            | true, entries ->
                let ranges =
                    pars
                    |> List.choose (fun p ->
                        let ok =
                            entries
                            |> Seq.forall (fun (defs, guards) ->
                                match defs.TryGetValue p with
                                | true, SimpleAlias atom -> isNonNegativeAssignment p defs guards atom
                                | _ -> false)
                        if ok then Some(p, nonNegativeInt32Range) else None)
                match ranges with
                | [] -> None
                | _ -> Some(label, Map.ofList ranges))
    |> Map.ofList

let private primitiveCseEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_CSE") <> "0"

let private smiFieldUpdateFoldEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_SMI_FIELD_UPDATE") <> "0"

let private smiRepackFoldEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_SMI_REPACK") <> "0"

let private byteArrayLaneFoldEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_BYTE_ARRAY_LANES") <> "0"

let private signCleanFoldEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_SIGN_CLEAN") <> "0"

let private fsharpAggregateFieldForwardEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_FSHARP_AGG_FIELD_FORWARD") <> "0"

let private deadFSharpAggregateDceEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_DEAD_FSHARP_AGG") <> "0"

let private fsharpAggregateRootMask (ctorName: string) =
    let marker = ":gc="
    let idx = ctorName.LastIndexOf(marker, System.StringComparison.Ordinal)
    if idx < 0 then
        None
    else
        let raw = ctorName.Substring(idx + marker.Length)
        let mutable mask = 0L
        let parsed =
            System.Int64.TryParse(
                raw,
                System.Globalization.NumberStyles.HexNumber,
                System.Globalization.CultureInfo.InvariantCulture,
                &mask)
        if parsed then
            Some mask
        else
            None

let private canRemoveDeadFSharpAggregate (ctorName: string) =
    if isFSharpByteArrayConstructorName ctorName then
        true
    else
        match fsharpAggregateRootMask ctorName with
        | Some 0L -> true
        | _ -> false

let private atomMentionsVReg target = function
    | Lit _ -> false
    | Vreg v -> v = target

let private keyMentionsVReg target key =
    key.Args |> List.exists (atomMentionsVReg target)

let private substAtom (aliases: System.Collections.Generic.Dictionary<VReg, Atom>) atom =
    let rec go seen current =
        match current with
        | Lit _ -> current
        | Vreg v ->
            if Set.contains v seen then
                current
            else
                match aliases.TryGetValue v with
                | true, replacement when replacement <> current ->
                    go (Set.add v seen) replacement
                | _ ->
                    current
    go Set.empty atom

let private substAtoms aliases atoms =
    atoms |> List.map (substAtom aliases)

let private atomsEqual a b =
    match a, b with
    | Lit x, Lit y -> x = y
    | Vreg x, Vreg y -> x = y
    | _ -> false

let private evalCmp op a b =
    match op with
    | Eq -> a = b
    | Ne -> a <> b
    | Lt -> a < b
    | Le -> a <= b
    | Gt -> a > b
    | Ge -> a >= b

let private tryInt32 value =
    if value >= int64 System.Int32.MinValue && value <= int64 System.Int32.MaxValue then
        Some(int32 value)
    else
        None

let private tryEvalLiteralLowOp op args =
    let boolLit value = if value then 1L else 0L
    let tryW32Binary f a b =
        match tryInt32 a, tryInt32 b with
        | Some a', Some b' ->
            let result = int64 (f a' b')
            if result >= int64 System.Int32.MinValue && result <= int64 System.Int32.MaxValue then
                Some result
            else
                None
        | _ ->
            None
    match op, args with
    | IAdd W64, [Lit a; Lit b] -> Some(a + b)
    | ISub W64, [Lit a; Lit b] -> Some(a - b)
    | IMul W64, [Lit a; Lit b] -> Some(a * b)
    | IAnd W64, [Lit a; Lit b] -> Some(a &&& b)
    | IOr W64, [Lit a; Lit b] -> Some(a ||| b)
    | IXor W64, [Lit a; Lit b] -> Some(a ^^^ b)
    | IShl W64, [Lit a; Lit b] when b >= 0L && b < 64L -> Some(a <<< int b)
    | IShr W64, [Lit a; Lit b] when b >= 0L && b < 64L -> Some(a >>> int b)
    | IShrU W64, [Lit a; Lit b] when b >= 0L && b < 64L -> Some(int64 (uint64 a >>> int b))
    | ICmp(W64, cmp), [Lit a; Lit b] -> Some(boolLit (evalCmp cmp a b))
    | ICmpU(W64, cmp), [Lit a; Lit b] -> Some(boolLit (evalCmp cmp (uint64 a) (uint64 b)))

    | IAdd W32, [Lit a; Lit b] -> tryW32Binary (+) a b
    | ISub W32, [Lit a; Lit b] -> tryW32Binary (-) a b
    | IMul W32, [Lit a; Lit b] -> tryW32Binary (*) a b
    | IAnd W32, [Lit a; Lit b] -> tryW32Binary (&&&) a b
    | IOr W32, [Lit a; Lit b] -> tryW32Binary (|||) a b
    | IXor W32, [Lit a; Lit b] -> tryW32Binary (^^^) a b
    | IShl W32, [Lit a; Lit b] when b >= 0L && b < 32L ->
        tryInt32 a |> Option.map (fun a' -> int64 (a' <<< int b))
    | IShr W32, [Lit a; Lit b] when b >= 0L && b < 32L ->
        tryInt32 a |> Option.map (fun a' -> int64 (a' >>> int b))
    | IShrU W32, [Lit a; Lit b] when b >= 0L && b < 32L ->
        match tryInt32 a with
        | Some a' -> Some(int64 (uint32 a' >>> int b))
        | None -> None
    | ICmp(W32, cmp), [Lit a; Lit b] ->
        match tryInt32 a, tryInt32 b with
        | Some a', Some b' -> Some(boolLit (evalCmp cmp a' b'))
        | _ -> None
    | ICmpU(W32, cmp), [Lit a; Lit b] ->
        match tryInt32 a, tryInt32 b with
        | Some a', Some b' -> Some(boolLit (evalCmp cmp (uint32 a') (uint32 b')))
        | _ -> None
    | _ ->
        None

let private tryTaggedSmiDelta op left right =
    match op, left, right with
    | IAdd W64, Vreg raw, Lit delta
    | IAdd W64, Lit delta, Vreg raw ->
        Some(raw, delta)
    | ISub W64, Vreg raw, Lit delta ->
        Some(raw, -delta)
    | _ ->
        None

let rec private smiFoldExprUsesVReg target expr =
    let atomUsesTarget =
        function
        | Lit _ -> false
        | Vreg v -> v = target
    let atomsUseTarget atoms = atoms |> List.exists atomUsesTarget
    match expr with
    | LetAtom(v, atom, body) ->
        atomUsesTarget atom || (v <> target && smiFoldExprUsesVReg target body)
    | LetPrim(v, _, args, body) ->
        atomsUseTarget args || (v <> target && smiFoldExprUsesVReg target body)
    | LetLoad(v, _, ptr, body) ->
        atomUsesTarget ptr || (v <> target && smiFoldExprUsesVReg target body)
    | Store(_, ptr, value, body) ->
        atomUsesTarget ptr || atomUsesTarget value || smiFoldExprUsesVReg target body
    | LetPtrAdd(v, ptr, offset, body) ->
        atomUsesTarget ptr || atomUsesTarget offset || (v <> target && smiFoldExprUsesVReg target body)
    | LetHeapLoad(v, _, ptr, _, body) ->
        atomUsesTarget ptr || (v <> target && smiFoldExprUsesVReg target body)
    | HeapStore(_, ptr, _, value, body) ->
        atomUsesTarget ptr || atomUsesTarget value || smiFoldExprUsesVReg target body
    | LetAllocPtr(v, body)
    | LetFuncAddr(v, _, body)
    | LetJsArgCount(v, body)
    | LetJsArgsBase(v, body) ->
        v <> target && smiFoldExprUsesVReg target body
    | SetAllocPtr(atom, body) ->
        atomUsesTarget atom || smiFoldExprUsesVReg target body
    | LetICGet(v, obj, _, _, body) ->
        atomUsesTarget obj || (v <> target && smiFoldExprUsesVReg target body)
    | Call(v, _, args, body)
    | CallDirect(v, _, args, body) ->
        atomsUseTarget args || (v <> target && smiFoldExprUsesVReg target body)
    | CallIndirect(v, addr, args, body) ->
        atomUsesTarget addr || atomsUseTarget args || (v <> target && smiFoldExprUsesVReg target body)
    | JsCall(v, _, thisArg, args, body) ->
        atomUsesTarget thisArg || atomsUseTarget args || (v <> target && smiFoldExprUsesVReg target body)
    | JsCallIndirect(v, addr, thisArg, args, body) ->
        atomUsesTarget addr || atomUsesTarget thisArg || atomsUseTarget args || (v <> target && smiFoldExprUsesVReg target body)
    | CaseJsBool(cond, thn, els)
    | CaseRawBool(cond, thn, els) ->
        atomUsesTarget cond || smiFoldExprUsesVReg target thn || smiFoldExprUsesVReg target els
    | Return atom ->
        atomUsesTarget atom
    | Label(_, body)
    | PushCatch(_, body)
    | PopCatch body ->
        smiFoldExprUsesVReg target body
    | Goto _ ->
        false
    | GotoArgs(_, args) ->
        atomsUseTarget args
    | MultiLabel blocks ->
        blocks |> List.exists (fun (_, pars, body) -> List.contains target pars || smiFoldExprUsesVReg target body)
    | Loop(loopVars, initValues, condition, body, after) ->
        atomsUseTarget initValues
        || atomUsesTarget condition
        || (not (List.contains target loopVars) && smiFoldExprUsesVReg target body)
        || smiFoldExprUsesVReg target after
    | Throw(_, value) ->
        atomUsesTarget value
    | PushCatchFrame(ctxAddr, _, body, afterBody) ->
        atomUsesTarget ctxAddr || smiFoldExprUsesVReg target body || smiFoldExprUsesVReg target afterBody
    | ThrowWithUnwind(ctxAddr, value) ->
        atomUsesTarget ctxAddr || atomUsesTarget value
    | LetJsPropGet(v, obj, _, body) ->
        atomUsesTarget obj || (v <> target && smiFoldExprUsesVReg target body)
    | LetJsPropGetDyn(v, obj, key, body) ->
        atomUsesTarget obj || atomUsesTarget key || (v <> target && smiFoldExprUsesVReg target body)
    | JsPropSet(obj, _, value, body) ->
        atomUsesTarget obj || atomUsesTarget value || smiFoldExprUsesVReg target body
    | JsPropSetDyn(obj, key, value, body) ->
        atomUsesTarget obj || atomUsesTarget key || atomUsesTarget value || smiFoldExprUsesVReg target body
    | LetJsArrayGet(v, arr, idx, body) ->
        atomUsesTarget arr || atomUsesTarget idx || (v <> target && smiFoldExprUsesVReg target body)
    | JsArraySet(arr, idx, value, body) ->
        atomUsesTarget arr || atomUsesTarget idx || atomUsesTarget value || smiFoldExprUsesVReg target body
    | LetJsNewArray(v, elems, body) ->
        atomsUseTarget elems || (v <> target && smiFoldExprUsesVReg target body)
    | LetFSharpPackedAggregate(v, _, elems, body) ->
        atomsUseTarget elems || (v <> target && smiFoldExprUsesVReg target body)
    | LetJsNewObject(v, props, body) ->
        (props |> List.exists (fun (_, value) -> atomUsesTarget value))
        || (v <> target && smiFoldExprUsesVReg target body)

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

let private copyAliases (aliases: System.Collections.Generic.Dictionary<VReg, Atom>) =
    System.Collections.Generic.Dictionary<VReg, Atom>(aliases)

let private copyCse (cse: System.Collections.Generic.Dictionary<PrimitiveCseKey, VReg>) =
    System.Collections.Generic.Dictionary<PrimitiveCseKey, VReg>(cse)

let private copyAggregateFields (fields: System.Collections.Generic.Dictionary<VReg, Atom array>) =
    System.Collections.Generic.Dictionary<VReg, Atom array>(fields)

let private clearCse (cse: System.Collections.Generic.Dictionary<PrimitiveCseKey, VReg>) =
    if cse.Count <> 0 then
        cse.Clear()

let private clearAggregateFields (fields: System.Collections.Generic.Dictionary<VReg, Atom array>) =
    if fields.Count <> 0 then
        fields.Clear()

let private atomArrayMentionsVReg target (fields: Atom array) =
    fields |> Array.exists (atomMentionsVReg target)

let private invalidateVReg
    target
    (aliases: System.Collections.Generic.Dictionary<VReg, Atom>)
    (cse: System.Collections.Generic.Dictionary<PrimitiveCseKey, VReg>)
    (aggregateFields: System.Collections.Generic.Dictionary<VReg, Atom array>)
    =
    if aliases.Count <> 0 then
        let aliasKeys = ResizeArray<VReg>()
        for kv in aliases do
            if kv.Key = target || atomMentionsVReg target kv.Value then
                aliasKeys.Add kv.Key
        for key in aliasKeys do
            aliases.Remove key |> ignore

    if cse.Count <> 0 then
        let cseKeys = ResizeArray<PrimitiveCseKey>()
        for kv in cse do
            if kv.Value = target || keyMentionsVReg target kv.Key then
                cseKeys.Add kv.Key
        for key in cseKeys do
            cse.Remove key |> ignore

    if aggregateFields.Count <> 0 then
        let aggregateKeys = ResizeArray<VReg>()
        for kv in aggregateFields do
            if kv.Key = target || atomArrayMentionsVReg target kv.Value then
                aggregateKeys.Add kv.Key
        for key in aggregateKeys do
            aggregateFields.Remove key |> ignore

let private dropAliasesFor
    (vars: VReg list)
    (aliases: System.Collections.Generic.Dictionary<VReg, Atom>)
    (cse: System.Collections.Generic.Dictionary<PrimitiveCseKey, VReg>)
    (aggregateFields: System.Collections.Generic.Dictionary<VReg, Atom array>)
    =
    vars |> List.iter (fun v -> invalidateVReg v aliases cse aggregateFields)

let private cseExpr expr =
    let mutable stats = emptyStats
    let forwardFSharpAggregateFields = fsharpAggregateFieldForwardEnabled()
    let foldSignClean = signCleanFoldEnabled()

    let rebuildFrames (frames: ResizeArray<Expr -> Expr>) terminal =
        let mutable result = terminal
        for i = frames.Count - 1 downto 0 do
            result <- frames.[i] result
        result

    let rec go
        (aliases: System.Collections.Generic.Dictionary<VReg, Atom>)
        (cse: System.Collections.Generic.Dictionary<PrimitiveCseKey, VReg>)
        (aggregateFields: System.Collections.Generic.Dictionary<VReg, Atom array>)
        (ranges: System.Collections.Generic.Dictionary<VReg, IntRange>)
        expr
        =
        let subst = substAtom aliases
        let substList = substAtoms aliases
        let bind v =
            invalidateVReg v aliases cse aggregateFields
            ranges.Remove v |> ignore
        let bindInferredRange v prim args =
            bindRange ranges v (tryInferRange ranges prim args)
        let clearEffectFacts () =
            clearCse cse
            clearAggregateFields aggregateFields

        let frames = ResizeArray<Expr -> Expr>()
        let mutable current = expr
        let mutable scanning = true

        while scanning do
            match current with
            | LetAtom(v, atom, body) ->
                let atom' = subst atom
                bind v
                bindRange ranges v (atomRange ranges atom')
                frames.Add(fun b -> LetAtom(v, atom', b))
                current <- body

            | LetPrim(shifted, LowOp(IShl W64), [source; Lit 32L],
                LetPrim(cleaned, LowOp(IShr W64), [Vreg shifted'; Lit 32L], rest))
                when foldSignClean
                     && shifted' = shifted
                     && signClean32IdentitySafe ranges (subst source)
                     && not (smiFoldExprUsesVReg shifted rest) ->
                let source' = subst source
                bind shifted
                bind cleaned
                stats <- { stats with SignCleansFolded = stats.SignCleansFolded + 1L }
                aliases.[cleaned] <- source'
                bindRange ranges cleaned (atomRange ranges source')
                frames.Add(fun b -> LetAtom(cleaned, source', b))
                current <- rest

            | LetPrim(v, prim, args, body) ->
                let args' = substList args
                bind v
                let prim, args' =
                    match prim with
                    | LowOp op ->
                        match tryRewriteLowOpWithRanges ranges op args' with
                        | Some(prim', args'') -> prim', args''
                        | None -> prim, args'
                    | _ ->
                        prim, args'
                let continueWithLetPrim prim' args'' =
                    bindInferredRange v prim' args''
                    if purePrimitiveCanCse prim' then
                        let key = { Prim = prim'; Args = args'' }
                        match cse.TryGetValue key with
                        | true, existing ->
                            stats <- { stats with PrimitiveCseReuses = stats.PrimitiveCseReuses + 1L }
                            bindRange ranges v (atomRange ranges (Vreg existing))
                            frames.Add(fun b -> LetAtom(v, Vreg existing, b))
                        | false, _ ->
                            cse.[key] <- v
                            frames.Add(fun b -> LetPrim(v, prim', args'', b))
                    else
                        if not (primitivePreservesLocalFacts prim') then
                            clearEffectFacts()
                        frames.Add(fun b -> LetPrim(v, prim', args'', b))
                    current <- body
                let forwardAtom replacement fieldStat =
                    stats <- fieldStat stats
                    aliases.[v] <- replacement
                    bindRange ranges v (atomRange ranges replacement)
                    frames.Add(fun b -> LetAtom(v, replacement, b))
                    current <- body
                match primopBuiltinName prim, args' with
                | Some "fsharp_array_len_smi", [Vreg aggregate]
                    when forwardFSharpAggregateFields ->
                    match aggregateFields.TryGetValue aggregate with
                    | true, fields ->
                        let replacement = Lit((int64 fields.Length <<< 3) ||| Tag.Smi)
                        forwardAtom replacement (fun s -> { s with FSharpAggregateLengthsForwarded = s.FSharpAggregateLengthsForwarded + 1L })
                    | _ ->
                        continueWithLetPrim prim args'
                | Some "fsharp_byte_array_len_smi", [Vreg aggregate]
                    when forwardFSharpAggregateFields ->
                    match aggregateFields.TryGetValue aggregate with
                    | true, fields ->
                        let replacement = Lit((int64 fields.Length <<< 3) ||| Tag.Smi)
                        forwardAtom replacement (fun s -> { s with FSharpAggregateLengthsForwarded = s.FSharpAggregateLengthsForwarded + 1L })
                    | _ ->
                        continueWithLetPrim prim args'
                | Some name, [Vreg aggregate; Lit index]
                    when forwardFSharpAggregateFields
                         && BuiltinMetadata.isFSharpImmutableFieldGetBuiltinName name
                         && index >= 0L ->
                    match aggregateFields.TryGetValue aggregate with
                    | true, fields when index < int64 fields.Length ->
                        let replacement = fields.[int index]
                        forwardAtom replacement (fun s -> { s with FSharpAggregateFieldsForwarded = s.FSharpAggregateFieldsForwarded + 1L })
                    | _ ->
                        continueWithLetPrim prim args'
                | Some name, [Vreg aggregate; Lit index]
                    when forwardFSharpAggregateFields
                         && BuiltinMetadata.isFSharpByteArrayGetU8RawOrUncheckedBuiltinName name
                         && index >= 0L ->
                    match aggregateFields.TryGetValue aggregate with
                    | true, fields ->
                        match tryFSharpByteArrayForwardedU8 ranges fields index with
                        | Some replacement ->
                            forwardAtom replacement (fun s -> { s with FSharpAggregateFieldsForwarded = s.FSharpAggregateFieldsForwarded + 1L })
                        | None ->
                            continueWithLetPrim prim args'
                    | _ ->
                        continueWithLetPrim prim args'
                | Some name, [Vreg aggregate; Lit index; Lit length]
                    when forwardFSharpAggregateFields
                         && BuiltinMetadata.isFSharpByteArrayGetU8KnownLengthBuiltinName name
                         && index >= 0L
                         && length >= 0L ->
                    match aggregateFields.TryGetValue aggregate with
                    | true, fields when length = int64 fields.Length ->
                        match tryFSharpByteArrayForwardedU8 ranges fields index with
                        | Some replacement ->
                            forwardAtom replacement (fun s -> { s with FSharpAggregateFieldsForwarded = s.FSharpAggregateFieldsForwarded + 1L })
                        | None ->
                            continueWithLetPrim prim args'
                    | _ ->
                        continueWithLetPrim prim args'
                | Some name, [Vreg aggregate; Lit index]
                    when forwardFSharpAggregateFields
                         && hasFSharpByteArrayReadSemantics
                             BuiltinMetadata.ByteArrayReadU16BE
                             BuiltinMetadata.ByteArrayUncheckedBounds
                             name ->
                    match aggregateFields.TryGetValue aggregate with
                    | true, fields ->
                        match tryFSharpByteArrayLiteralU16BE fields index with
                        | Some replacement ->
                            forwardAtom (Lit replacement) (fun s -> { s with FSharpAggregateFieldsForwarded = s.FSharpAggregateFieldsForwarded + 1L })
                        | None ->
                            continueWithLetPrim prim args'
                    | _ ->
                        continueWithLetPrim prim args'
                | Some name, [Vreg aggregate; Lit index]
                    when forwardFSharpAggregateFields
                         && hasFSharpByteArrayReadSemantics
                             BuiltinMetadata.ByteArrayReadU32BE
                             BuiltinMetadata.ByteArrayUncheckedBounds
                             name ->
                    match aggregateFields.TryGetValue aggregate with
                    | true, fields ->
                        match tryFSharpByteArrayLiteralU32BE fields index with
                        | Some replacement ->
                            forwardAtom (Lit replacement) (fun s -> { s with FSharpAggregateFieldsForwarded = s.FSharpAggregateFieldsForwarded + 1L })
                        | None ->
                            continueWithLetPrim prim args'
                    | _ ->
                        continueWithLetPrim prim args'
                | Some name, [Vreg aggregate; index]
                    when forwardFSharpAggregateFields
                         && hasFSharpArrayReadSemantics
                             BuiltinMetadata.ArrayReadRawValue
                             BuiltinMetadata.ArrayRawBounds
                             name ->
                    match aggregateFields.TryGetValue aggregate with
                    | true, fields ->
                        let length = int64 fields.Length
                        match atomRange ranges index with
                        | Some range when rangeIsWithin 0L length range ->
                            stats <- { stats with FSharpArrayReadsUnchecked = stats.FSharpArrayReadsUnchecked + 1L }
                            continueWithLetPrim
                                (lowBuiltinLike
                                    prim
                                    (fsharpArrayReadBuiltinName BuiltinMetadata.ArrayReadRawValue BuiltinMetadata.ArrayUncheckedBounds))
                                [Vreg aggregate; index]
                        | _ ->
                            stats <- { stats with FSharpArrayReadsKnownLength = stats.FSharpArrayReadsKnownLength + 1L }
                            continueWithLetPrim
                                (lowBuiltinLike
                                    prim
                                    (fsharpArrayReadBuiltinName BuiltinMetadata.ArrayReadRawValue BuiltinMetadata.ArrayKnownLengthBounds))
                                [Vreg aggregate; index; Lit length]
                    | _ ->
                        continueWithLetPrim prim args'
                | Some name, [Vreg aggregate; index; Lit length]
                    when forwardFSharpAggregateFields
                         && length >= 0L
                         && hasFSharpArrayReadSemantics
                             BuiltinMetadata.ArrayReadRawValue
                             BuiltinMetadata.ArrayKnownLengthBounds
                             name ->
                    match aggregateFields.TryGetValue aggregate, atomRange ranges index with
                    | (true, fields), Some range
                        when int64 fields.Length = length
                             && rangeIsWithin 0L length range ->
                        stats <- { stats with FSharpArrayReadsUnchecked = stats.FSharpArrayReadsUnchecked + 1L }
                        continueWithLetPrim
                            (lowBuiltinLike
                                prim
                                (fsharpArrayReadBuiltinName BuiltinMetadata.ArrayReadRawValue BuiltinMetadata.ArrayUncheckedBounds))
                            [Vreg aggregate; index]
                    | _ ->
                        continueWithLetPrim prim args'
                | Some name, [Vreg aggregate; index]
                    when forwardFSharpAggregateFields
                         && hasFSharpByteArrayReadSemantics
                             BuiltinMetadata.ByteArrayReadU8
                             BuiltinMetadata.ByteArrayRawBounds
                             name ->
                    match aggregateFields.TryGetValue aggregate with
                    | true, fields ->
                        let length = int64 fields.Length
                        match atomRange ranges index with
                        | Some range when rangeIsWithin 0L length range ->
                            stats <- { stats with FSharpArrayReadsUnchecked = stats.FSharpArrayReadsUnchecked + 1L }
                            continueWithLetPrim
                                (lowBuiltinLike
                                    prim
                                    (fsharpByteArrayReadBuiltinName BuiltinMetadata.ByteArrayReadU8 BuiltinMetadata.ByteArrayUncheckedBounds))
                                [Vreg aggregate; index]
                        | _ ->
                            stats <- { stats with FSharpArrayReadsKnownLength = stats.FSharpArrayReadsKnownLength + 1L }
                            continueWithLetPrim
                                (lowBuiltinLike
                                    prim
                                    (fsharpByteArrayReadBuiltinName BuiltinMetadata.ByteArrayReadU8 BuiltinMetadata.ByteArrayKnownLengthBounds))
                                [Vreg aggregate; index; Lit length]
                    | _ ->
                        continueWithLetPrim prim args'
                | Some name, [Vreg aggregate; index; Lit length]
                    when forwardFSharpAggregateFields
                         && length >= 0L
                         && hasFSharpByteArrayReadSemantics
                             BuiltinMetadata.ByteArrayReadU8
                             BuiltinMetadata.ByteArrayKnownLengthBounds
                             name ->
                    match aggregateFields.TryGetValue aggregate, atomRange ranges index with
                    | (true, fields), Some range
                        when int64 fields.Length = length
                             && rangeIsWithin 0L length range ->
                        stats <- { stats with FSharpArrayReadsUnchecked = stats.FSharpArrayReadsUnchecked + 1L }
                        continueWithLetPrim
                            (lowBuiltinLike
                                prim
                                (fsharpByteArrayReadBuiltinName BuiltinMetadata.ByteArrayReadU8 BuiltinMetadata.ByteArrayUncheckedBounds))
                            [Vreg aggregate; index]
                    | _ ->
                        continueWithLetPrim prim args'
                | _ ->
                    continueWithLetPrim prim args'

            | LetPtrAdd(v, ptr, offset, body) ->
                let ptr' = subst ptr
                let offset' = subst offset
                bind v
                frames.Add(fun b -> LetPtrAdd(v, ptr', offset', b))
                current <- body

            | LetLoad(v, width, ptr, body) ->
                let ptr' = subst ptr
                bind v
                frames.Add(fun b -> LetLoad(v, width, ptr', b))
                current <- body

            | LetHeapLoad(v, width, ptr, offset, body) ->
                let ptr' = subst ptr
                bind v
                frames.Add(fun b -> LetHeapLoad(v, width, ptr', offset, b))
                current <- body

            | LetFuncAddr(v, funcName, body) ->
                bind v
                frames.Add(fun b -> LetFuncAddr(v, funcName, b))
                current <- body

            | LetJsArgCount(v, body) ->
                bind v
                clearEffectFacts()
                frames.Add(fun b -> LetJsArgCount(v, b))
                current <- body

            | LetJsArgsBase(v, body) ->
                bind v
                clearEffectFacts()
                frames.Add(fun b -> LetJsArgsBase(v, b))
                current <- body

            | LetAllocPtr(v, body) ->
                bind v
                clearEffectFacts()
                frames.Add(fun b -> LetAllocPtr(v, b))
                current <- body

            | SetAllocPtr(atom, body) ->
                let atom' = subst atom
                clearEffectFacts()
                frames.Add(fun b -> SetAllocPtr(atom', b))
                current <- body

            | Store(width, ptr, value, body) ->
                let ptr' = subst ptr
                let value' = subst value
                clearEffectFacts()
                frames.Add(fun b -> Store(width, ptr', value', b))
                current <- body

            | HeapStore(width, ptr, offset, value, body) ->
                let ptr' = subst ptr
                let value' = subst value
                clearEffectFacts()
                frames.Add(fun b -> HeapStore(width, ptr', offset, value', b))
                current <- body

            | Call(v, func, args, body) ->
                let args' = substList args
                bind v
                clearEffectFacts()
                frames.Add(fun b -> Call(v, func, args', b))
                current <- body

            | CallIndirect(v, addr, args, body) ->
                let addr' = subst addr
                let args' = substList args
                bind v
                clearEffectFacts()
                frames.Add(fun b -> CallIndirect(v, addr', args', b))
                current <- body

            | CallDirect(v, addr, args, body) ->
                let args' = substList args
                bind v
                clearEffectFacts()
                frames.Add(fun b -> CallDirect(v, addr, args', b))
                current <- body

            | JsCall(v, func, thisArg, args, body) ->
                let thisArg' = subst thisArg
                let args' = substList args
                bind v
                clearEffectFacts()
                frames.Add(fun b -> JsCall(v, func, thisArg', args', b))
                current <- body

            | JsCallIndirect(v, addr, thisArg, args, body) ->
                let addr' = subst addr
                let thisArg' = subst thisArg
                let args' = substList args
                bind v
                clearEffectFacts()
                frames.Add(fun b -> JsCallIndirect(v, addr', thisArg', args', b))
                current <- body

            | LetICGet(v, obj, propHash, icDataAddr, body) ->
                let obj' = subst obj
                bind v
                clearEffectFacts()
                frames.Add(fun b -> LetICGet(v, obj', propHash, icDataAddr, b))
                current <- body

            | LetJsPropGet(v, obj, prop, body) ->
                let obj' = subst obj
                bind v
                clearEffectFacts()
                frames.Add(fun b -> LetJsPropGet(v, obj', prop, b))
                current <- body

            | LetJsPropGetDyn(v, obj, key, body) ->
                let obj' = subst obj
                let key' = subst key
                bind v
                clearEffectFacts()
                frames.Add(fun b -> LetJsPropGetDyn(v, obj', key', b))
                current <- body

            | JsPropSet(obj, prop, value, body) ->
                let obj' = subst obj
                let value' = subst value
                clearEffectFacts()
                frames.Add(fun b -> JsPropSet(obj', prop, value', b))
                current <- body

            | JsPropSetDyn(obj, key, value, body) ->
                let obj' = subst obj
                let key' = subst key
                let value' = subst value
                clearEffectFacts()
                frames.Add(fun b -> JsPropSetDyn(obj', key', value', b))
                current <- body

            | LetJsArrayGet(v, arr, idx, body) ->
                let arr' = subst arr
                let idx' = subst idx
                bind v
                clearEffectFacts()
                frames.Add(fun b -> LetJsArrayGet(v, arr', idx', b))
                current <- body

            | JsArraySet(arr, idx, value, body) ->
                let arr' = subst arr
                let idx' = subst idx
                let value' = subst value
                clearEffectFacts()
                frames.Add(fun b -> JsArraySet(arr', idx', value', b))
                current <- body

            | LetJsNewArray(v, elems, body) ->
                let elems' = substList elems
                bind v
                clearEffectFacts()
                frames.Add(fun b -> LetJsNewArray(v, elems', b))
                current <- body

            | LetFSharpPackedAggregate(v, ctorName, elems, body) ->
                let elems' = substList elems
                clearEffectFacts()
                bind v
                if forwardFSharpAggregateFields
                   && (isFSharpPackedAggregateConstructorName ctorName
                       || isFSharpByteArrayConstructorName ctorName) then
                    aggregateFields.[v] <- elems' |> List.toArray
                frames.Add(fun b -> LetFSharpPackedAggregate(v, ctorName, elems', b))
                current <- body

            | LetJsNewObject(v, props, body) ->
                let props' = props |> List.map (fun (name, value) -> name, subst value)
                bind v
                clearEffectFacts()
                frames.Add(fun b -> LetJsNewObject(v, props', b))
                current <- body

            | PushCatch(handlerLabel, body) ->
                clearEffectFacts()
                frames.Add(fun b -> PushCatch(handlerLabel, b))
                current <- body

            | PopCatch body ->
                clearEffectFacts()
                frames.Add(fun b -> PopCatch b)
                current <- body

            | _ ->
                scanning <- false

        let terminal =
            match current with
            | CaseJsBool(cond, thn, els)
            | CaseRawBool(cond, thn, els) ->
                let raw = match current with CaseRawBool _ -> true | _ -> false
                let cond' = subst cond
                rebuildCase
                    raw
                    cond'
                    (go (copyAliases aliases) (copyCse cse) (copyAggregateFields aggregateFields) (copyRanges ranges) thn)
                    (go (copyAliases aliases) (copyCse cse) (copyAggregateFields aggregateFields) (copyRanges ranges) els)

            | Label(name, body) ->
                Label(
                    name,
                    go
                        (System.Collections.Generic.Dictionary<VReg, Atom>())
                        (System.Collections.Generic.Dictionary<PrimitiveCseKey, VReg>())
                        (System.Collections.Generic.Dictionary<VReg, Atom array>())
                        (System.Collections.Generic.Dictionary<VReg, IntRange>())
                        body)

            | MultiLabel blocks ->
                let carryAggregateFields =
                    blocks |> List.forall (fun (_, _, body) -> exprPreservesLocalFacts body)
                let labelParamRanges =
                    if carryAggregateFields then
                        inferMultiLabelParamRanges blocks
                    else
                        Map.empty
                let blocks' =
                    blocks
                    |> List.map (fun (name, pars, body) ->
                        let aliases' = System.Collections.Generic.Dictionary<VReg, Atom>()
                        let cse' = System.Collections.Generic.Dictionary<PrimitiveCseKey, VReg>()
                        let aggregateFields' =
                            if carryAggregateFields then
                                copyAggregateFields aggregateFields
                            else
                                System.Collections.Generic.Dictionary<VReg, Atom array>()
                        let ranges' = System.Collections.Generic.Dictionary<VReg, IntRange>()
                        match Map.tryFind name labelParamRanges with
                        | Some paramRanges ->
                            paramRanges
                            |> Map.iter (fun p range ->
                                if List.contains p pars then
                                    ranges'.[p] <- range)
                        | None ->
                            ()
                        dropAliasesFor pars aliases' cse' aggregateFields'
                        name, pars, go aliases' cse' aggregateFields' ranges' body)
                MultiLabel blocks'

            | Loop(loopVars, initValues, condition, body, after) ->
                let initValues' = substList initValues
                let condition' = subst condition
                let emptyAliases () = System.Collections.Generic.Dictionary<VReg, Atom>()
                let emptyCse () = System.Collections.Generic.Dictionary<PrimitiveCseKey, VReg>()
                let emptyAggregateFields () = System.Collections.Generic.Dictionary<VReg, Atom array>()
                let emptyRanges () = System.Collections.Generic.Dictionary<VReg, IntRange>()
                Loop(
                    loopVars,
                    initValues',
                    condition',
                    go (emptyAliases()) (emptyCse()) (emptyAggregateFields()) (emptyRanges()) body,
                    go (emptyAliases()) (emptyCse()) (emptyAggregateFields()) (emptyRanges()) after)

            | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) ->
                let ctxAddr' = subst ctxAddr
                let emptyAliases () = System.Collections.Generic.Dictionary<VReg, Atom>()
                let emptyCse () = System.Collections.Generic.Dictionary<PrimitiveCseKey, VReg>()
                let emptyAggregateFields () = System.Collections.Generic.Dictionary<VReg, Atom array>()
                let emptyRanges () = System.Collections.Generic.Dictionary<VReg, IntRange>()
                PushCatchFrame(
                    ctxAddr',
                    handlerLabel,
                    go (emptyAliases()) (emptyCse()) (emptyAggregateFields()) (emptyRanges()) body,
                    go (emptyAliases()) (emptyCse()) (emptyAggregateFields()) (emptyRanges()) afterBody)

            | Return atom ->
                Return(subst atom)

            | Goto _ ->
                current
            | GotoArgs(name, args) ->
                GotoArgs(name, args |> List.map subst)

            | Throw(contLabel, value) ->
                Throw(contLabel, subst value)

            | ThrowWithUnwind(ctxAddr, value) ->
                ThrowWithUnwind(subst ctxAddr, subst value)

            | _ ->
                current

        rebuildFrames frames terminal

    go
        (System.Collections.Generic.Dictionary<VReg, Atom>())
        (System.Collections.Generic.Dictionary<PrimitiveCseKey, VReg>())
        (System.Collections.Generic.Dictionary<VReg, Atom array>())
        (System.Collections.Generic.Dictionary<VReg, IntRange>())
        expr,
    stats

let private jumpLabelCleanupEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_JUMP_LABELS") <> "0"

let private collectProtectedLabels expr =
    let labels = System.Collections.Generic.HashSet<string>()
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push expr
    while work.Count > 0 do
        match work.Pop() with
        | LetAtom(_, _, body)
        | LetPrim(_, _, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | LetHeapLoad(_, _, _, _, body)
        | HeapStore(_, _, _, _, body)
        | LetAllocPtr(_, body)
        | SetAllocPtr(_, body)
        | LetFuncAddr(_, _, body)
        | LetJsArgCount(_, body)
        | LetJsArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | CallDirect(_, _, _, body)
        | JsCall(_, _, _, _, body)
        | JsCallIndirect(_, _, _, _, body)
        | Label(_, body)
        | PopCatch body
        | LetJsPropGet(_, _, _, body)
        | LetJsPropGetDyn(_, _, _, body)
        | JsPropSet(_, _, _, body)
        | JsPropSetDyn(_, _, _, body)
        | LetJsArrayGet(_, _, _, body)
        | JsArraySet(_, _, _, body)
        | LetJsNewArray(_, _, body)
        | LetFSharpPackedAggregate(_, _, _, body)
        | LetJsNewObject(_, _, body) ->
            work.Push body
        | PushCatch(handlerLabel, body) ->
            labels.Add handlerLabel |> ignore
            work.Push body
        | PushCatchFrame(_, handlerLabel, body, afterBody) ->
            labels.Add handlerLabel |> ignore
            work.Push afterBody
            work.Push body
        | Throw(contLabel, _) ->
            labels.Add contLabel |> ignore
        | CaseJsBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            work.Push els
            work.Push thn
        | MultiLabel blocks ->
            blocks |> List.iter (fun (_, _, body) -> work.Push body)
        | Loop(_, _, _, body, after) ->
            work.Push after
            work.Push body
        | Return _
        | Goto _
        | GotoArgs _
        | ThrowWithUnwind _ ->
            ()
    labels

let private simplifyJumpLabels expr =
    let protectedLabels = collectProtectedLabels expr
    let mutable stats = emptyStats

    let rec go e =
        match e with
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
        | Return _ -> e
        | Label(name, body) -> Label(name, go body)
        | Goto _ -> e
        | GotoArgs _ -> e
        | MultiLabel blocks -> simplifyMultiLabel (blocks |> List.map (fun (name, pars, body) -> name, pars, go body))
        | Loop(loopVars, initValues, condition, body, after) -> Loop(loopVars, initValues, condition, go body, go after)
        | Throw _ -> e
        | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) -> PushCatchFrame(ctxAddr, handlerLabel, go body, go afterBody)
        | PushCatch(handlerLabel, body) -> PushCatch(handlerLabel, go body)
        | PopCatch body -> PopCatch(go body)
        | ThrowWithUnwind _ -> e
        | LetJsPropGet(v, obj, prop, body) -> LetJsPropGet(v, obj, prop, go body)
        | LetJsPropGetDyn(v, obj, key, body) -> LetJsPropGetDyn(v, obj, key, go body)
        | JsPropSet(obj, prop, value, body) -> JsPropSet(obj, prop, value, go body)
        | JsPropSetDyn(obj, key, value, body) -> JsPropSetDyn(obj, key, value, go body)
        | LetJsArrayGet(v, arr, idx, body) -> LetJsArrayGet(v, arr, idx, go body)
        | JsArraySet(arr, idx, value, body) -> JsArraySet(arr, idx, value, go body)
        | LetJsNewArray(v, elems, body) -> LetJsNewArray(v, elems, go body)
        | LetFSharpPackedAggregate(v, ctorName, elems, body) -> LetFSharpPackedAggregate(v, ctorName, elems, go body)
        | LetJsNewObject(v, props, body) -> LetJsNewObject(v, props, go body)

    and simplifyMultiLabel blocks =
        match blocks with
        | [] -> MultiLabel []
        | (entryName, _, _) :: _ ->
            let noParamLabels =
                blocks
                |> List.choose (fun (name, pars, _) -> if List.isEmpty pars then Some name else None)
                |> Set.ofList
            let directJumps = System.Collections.Generic.Dictionary<string, string>()
            for (name, pars, body) in blocks do
                match pars, body with
                | [], Goto target
                    when name <> target
                         && Set.contains target noParamLabels
                         && not (protectedLabels.Contains name) ->
                    directJumps.[name] <- target
                | _ ->
                    ()

            if directJumps.Count = 0 then
                MultiLabel blocks
            else
                let rec resolve seen name =
                    if Set.contains name seen then
                        None
                    else
                        match directJumps.TryGetValue name with
                        | true, target -> resolve (Set.add name seen) target
                        | false, _ -> Some name

                let retargets = System.Collections.Generic.Dictionary<string, string>()
                for name in directJumps.Keys do
                    match resolve Set.empty name with
                    | Some target when target <> name ->
                        retargets.[name] <- target
                    | _ ->
                        ()

                if retargets.Count = 0 then
                    MultiLabel blocks
                else
                    let removable =
                        retargets.Keys
                        |> Seq.filter (fun name -> name <> entryName)
                        |> Set.ofSeq

                    let rec retargetGotos e =
                        match e with
                        | LetAtom(v, atom, body) -> LetAtom(v, atom, retargetGotos body)
                        | LetPrim(v, prim, args, body) -> LetPrim(v, prim, args, retargetGotos body)
                        | LetLoad(v, width, ptr, body) -> LetLoad(v, width, ptr, retargetGotos body)
                        | Store(width, ptr, value, body) -> Store(width, ptr, value, retargetGotos body)
                        | LetPtrAdd(v, ptr, offset, body) -> LetPtrAdd(v, ptr, offset, retargetGotos body)
                        | LetHeapLoad(v, width, ptr, offset, body) -> LetHeapLoad(v, width, ptr, offset, retargetGotos body)
                        | HeapStore(width, ptr, offset, value, body) -> HeapStore(width, ptr, offset, value, retargetGotos body)
                        | LetAllocPtr(v, body) -> LetAllocPtr(v, retargetGotos body)
                        | SetAllocPtr(atom, body) -> SetAllocPtr(atom, retargetGotos body)
                        | LetFuncAddr(v, funcName, body) -> LetFuncAddr(v, funcName, retargetGotos body)
                        | LetJsArgCount(v, body) -> LetJsArgCount(v, retargetGotos body)
                        | LetJsArgsBase(v, body) -> LetJsArgsBase(v, retargetGotos body)
                        | LetICGet(v, obj, propHash, icDataAddr, body) -> LetICGet(v, obj, propHash, icDataAddr, retargetGotos body)
                        | Call(v, func, args, body) -> Call(v, func, args, retargetGotos body)
                        | CallIndirect(v, addr, args, body) -> CallIndirect(v, addr, args, retargetGotos body)
                        | CallDirect(v, addr, args, body) -> CallDirect(v, addr, args, retargetGotos body)
                        | JsCall(v, func, thisArg, args, body) -> JsCall(v, func, thisArg, args, retargetGotos body)
                        | JsCallIndirect(v, addr, thisArg, args, body) -> JsCallIndirect(v, addr, thisArg, args, retargetGotos body)
                        | CaseJsBool(cond, thn, els) -> CaseJsBool(cond, retargetGotos thn, retargetGotos els)
                        | CaseRawBool(cond, thn, els) -> CaseRawBool(cond, retargetGotos thn, retargetGotos els)
                        | Return _ -> e
                        | Label(name, body) -> Label(name, retargetGotos body)
                        | Goto name ->
                            match retargets.TryGetValue name with
                            | true, target when target <> name ->
                                stats <- { stats with GotosRetargeted = stats.GotosRetargeted + 1L }
                                Goto target
                            | _ ->
                                e
                        | GotoArgs(name, args) ->
                            match retargets.TryGetValue name with
                            | true, target when target <> name ->
                                stats <- { stats with GotosRetargeted = stats.GotosRetargeted + 1L }
                                GotoArgs(target, args)
                            | _ ->
                                e
                        | MultiLabel nested -> MultiLabel(nested |> List.map (fun (name, pars, body) -> name, pars, retargetGotos body))
                        | Loop(loopVars, initValues, condition, body, after) -> Loop(loopVars, initValues, condition, retargetGotos body, retargetGotos after)
                        | Throw _ -> e
                        | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) -> PushCatchFrame(ctxAddr, handlerLabel, retargetGotos body, retargetGotos afterBody)
                        | PushCatch(handlerLabel, body) -> PushCatch(handlerLabel, retargetGotos body)
                        | PopCatch body -> PopCatch(retargetGotos body)
                        | ThrowWithUnwind _ -> e
                        | LetJsPropGet(v, obj, prop, body) -> LetJsPropGet(v, obj, prop, retargetGotos body)
                        | LetJsPropGetDyn(v, obj, key, body) -> LetJsPropGetDyn(v, obj, key, retargetGotos body)
                        | JsPropSet(obj, prop, value, body) -> JsPropSet(obj, prop, value, retargetGotos body)
                        | JsPropSetDyn(obj, key, value, body) -> JsPropSetDyn(obj, key, value, retargetGotos body)
                        | LetJsArrayGet(v, arr, idx, body) -> LetJsArrayGet(v, arr, idx, retargetGotos body)
                        | JsArraySet(arr, idx, value, body) -> JsArraySet(arr, idx, value, retargetGotos body)
                        | LetJsNewArray(v, elems, body) -> LetJsNewArray(v, elems, retargetGotos body)
                        | LetFSharpPackedAggregate(v, ctorName, elems, body) -> LetFSharpPackedAggregate(v, ctorName, elems, retargetGotos body)
                        | LetJsNewObject(v, props, body) -> LetJsNewObject(v, props, retargetGotos body)

                    let blocks' =
                        blocks
                        |> List.choose (fun (name, pars, body) ->
                            if Set.contains name removable then
                                None
                            else
                                Some(name, pars, retargetGotos body))
                    let blocks'' =
                        match retargets.TryGetValue entryName with
                        | true, entryTarget
                            when entryTarget <> entryName
                                 && not (protectedLabels.Contains entryName)
                                 && not (protectedLabels.Contains entryTarget) ->
                            match blocks' |> List.tryFind (fun (name, _, _) -> name = entryTarget) with
                            | Some targetBlock ->
                                targetBlock :: (blocks' |> List.filter (fun (name, _, _) -> name <> entryName && name <> entryTarget))
                            | None ->
                                blocks'
                        | _ ->
                            blocks'
                    let removed = blocks.Length - blocks''.Length
                    if removed > 0 then
                        stats <- { stats with JumpLabelsRemoved = stats.JumpLabelsRemoved + int64 removed }
                    MultiLabel blocks''

    go expr, stats

let private compareBranchExposureEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_EXPOSE_COMPARE_BRANCH") <> "0"

let private isDirectBranchComparePrim = function
    | LowOp(ICmp(W64, _))
    | LowOp(ICmpU(W64, _)) -> true
    | _ -> false

let private computeLabelRefCounts expr =
    let counts = System.Collections.Generic.Dictionary<string, int>(System.StringComparer.Ordinal)
    let add name =
        match counts.TryGetValue name with
        | true, count -> counts.[name] <- count + 1
        | false, _ -> counts.[name] <- 1

    let work = System.Collections.Generic.Stack<Expr>()
    work.Push expr
    while work.Count > 0 do
        match work.Pop() with
        | LetAtom(_, _, body)
        | LetPrim(_, _, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | LetHeapLoad(_, _, _, _, body)
        | HeapStore(_, _, _, _, body)
        | LetAllocPtr(_, body)
        | SetAllocPtr(_, body)
        | LetFuncAddr(_, _, body)
        | LetJsArgCount(_, body)
        | LetJsArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | CallDirect(_, _, _, body)
        | JsCall(_, _, _, _, body)
        | JsCallIndirect(_, _, _, _, body)
        | Label(_, body)
        | PopCatch body
        | LetJsPropGet(_, _, _, body)
        | LetJsPropGetDyn(_, _, _, body)
        | JsPropSet(_, _, _, body)
        | JsPropSetDyn(_, _, _, body)
        | LetJsArrayGet(_, _, _, body)
        | JsArraySet(_, _, _, body)
        | LetJsNewArray(_, _, body)
        | LetFSharpPackedAggregate(_, _, _, body)
        | LetJsNewObject(_, _, body) ->
            work.Push body
        | PushCatch(handlerLabel, body) ->
            add handlerLabel
            work.Push body
        | PushCatchFrame(_, handlerLabel, body, afterBody) ->
            add handlerLabel
            work.Push afterBody
            work.Push body
        | Throw(contLabel, _) ->
            add contLabel
        | Goto name ->
            add name
        | GotoArgs(name, _) ->
            add name
        | CaseJsBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            work.Push els
            work.Push thn
        | MultiLabel blocks ->
            blocks |> List.iter (fun (_, _, body) -> work.Push body)
        | Loop(_, _, _, body, after) ->
            work.Push after
            work.Push body
        | Return _
        | ThrowWithUnwind _ ->
            ()

    counts
    |> Seq.map (fun kv -> kv.Key, kv.Value)
    |> Map.ofSeq

let private labelConstParamSpecializationEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_LABEL_CONST_PARAMS") <> "0"

let private specializeConstantLabelParams expr =
    if not (labelConstParamSpecializationEnabled()) then
        expr, emptyStats
    else
        let protectedLabels = collectProtectedLabels expr
        let mutable specialized = 0L

        let rec go e =
            match e with
            | MultiLabel blocks ->
                let blocks0 = blocks |> List.map (fun (name, pars, body) -> name, pars, go body)
                specializeMultiLabel blocks0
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
            | Loop(loopVars, initValues, condition, body, after) -> Loop(loopVars, initValues, condition, go body, go after)
            | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) -> PushCatchFrame(ctxAddr, handlerLabel, go body, go afterBody)
            | PushCatch(handlerLabel, body) -> PushCatch(handlerLabel, go body)
            | PopCatch body -> PopCatch(go body)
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
            | ThrowWithUnwind _ ->
                e

        and specializeMultiLabel blocks =
            let sites = System.Collections.Generic.Dictionary<string, ResizeArray<Map<VReg, Atom>>>(System.StringComparer.Ordinal)
            let blockParams =
                blocks
                |> List.map (fun (name, pars, _) -> name, pars)
                |> Map.ofList

            let addSite label assignments =
                let map =
                    (Map.empty, assignments)
                    ||> List.fold (fun acc (v, atom) -> Map.add v atom acc)
                match sites.TryGetValue label with
                | true, entries -> entries.Add map
                | false, _ ->
                    let entries = ResizeArray()
                    entries.Add map
                    sites.[label] <- entries

            let rec collectChain assignmentsRev e =
                match e with
                | LetAtom(v, atom, body) ->
                    collectChain ((v, atom) :: assignmentsRev) body
                | Goto label ->
                    addSite label (List.rev assignmentsRev)
                | GotoArgs(label, args) ->
                    match Map.tryFind label blockParams with
                    | Some pars when pars.Length = args.Length ->
                        addSite label ((List.rev assignmentsRev) @ (List.zip pars args))
                    | _ ->
                        addSite label (List.rev assignmentsRev)
                | other ->
                    collectSites other

            and collectSites e =
                match e with
                | LetAtom(v, atom, body) ->
                    collectChain [v, atom] body
                | Goto label ->
                    addSite label []
                | GotoArgs(label, args) ->
                    match Map.tryFind label blockParams with
                    | Some pars when pars.Length = args.Length -> addSite label (List.zip pars args)
                    | _ -> addSite label []
                | LetPrim(_, _, _, body)
                | LetLoad(_, _, _, body)
                | Store(_, _, _, body)
                | LetPtrAdd(_, _, _, body)
                | LetHeapLoad(_, _, _, _, body)
                | HeapStore(_, _, _, _, body)
                | LetAllocPtr(_, body)
                | SetAllocPtr(_, body)
                | LetFuncAddr(_, _, body)
                | LetJsArgCount(_, body)
                | LetJsArgsBase(_, body)
                | LetICGet(_, _, _, _, body)
                | Call(_, _, _, body)
                | CallIndirect(_, _, _, body)
                | CallDirect(_, _, _, body)
                | JsCall(_, _, _, _, body)
                | JsCallIndirect(_, _, _, _, body)
                | Label(_, body)
                | PushCatch(_, body)
                | PopCatch body
                | LetJsPropGet(_, _, _, body)
                | LetJsPropGetDyn(_, _, _, body)
                | JsPropSet(_, _, _, body)
                | JsPropSetDyn(_, _, _, body)
                | LetJsArrayGet(_, _, _, body)
                | JsArraySet(_, _, _, body)
                | LetJsNewArray(_, _, body)
                | LetFSharpPackedAggregate(_, _, _, body)
                | LetJsNewObject(_, _, body) ->
                    collectSites body
                | CaseJsBool(_, thn, els)
                | CaseRawBool(_, thn, els) ->
                    collectSites thn
                    collectSites els
                | MultiLabel nested ->
                    nested |> List.iter (fun (_, _, body) -> collectSites body)
                | Loop(_, _, _, body, after) ->
                    collectSites body
                    collectSites after
                | PushCatchFrame(_, _, body, afterBody) ->
                    collectSites body
                    collectSites afterBody
                | Return _
                | Throw _
                | ThrowWithUnwind _ ->
                    ()

            blocks |> List.iter (fun (_, _, body) -> collectSites body)

            let labelSpecs =
                blocks
                |> List.choose (fun (name, pars, _) ->
                    if pars.IsEmpty || protectedLabels.Contains name then
                        None
                    else
                        match sites.TryGetValue name with
                        | false, _ -> None
                        | true, entries when entries.Count = 0 -> None
                        | true, entries ->
                            let specs =
                                pars
                                |> List.choose (fun p ->
                                    let mutable value: int64 option = None
                                    let mutable ok = true
                                    let mutable i = 0
                                    while ok && i < entries.Count do
                                        match Map.tryFind p entries.[i] with
                                        | Some(Lit lit) ->
                                            match value with
                                            | None -> value <- Some lit
                                            | Some existing when existing = lit -> ()
                                            | Some _ -> ok <- false
                                        | _ ->
                                            ok <- false
                                        i <- i + 1
                                    if ok then value |> Option.map (fun lit -> p, lit) else None)
                            match specs with
                            | [] -> None
                            | _ -> Some(name, Map.ofList specs))
                |> Map.ofList

            if labelSpecs.IsEmpty then
                MultiLabel blocks
            else
                let atomWithSpecs specs atom =
                    match atom with
                    | Vreg v ->
                        match Map.tryFind v specs with
                        | Some lit -> Lit lit
                        | None -> atom
                    | Lit _ -> atom

                let rec rewriteChain assignmentsRev e =
                    match e with
                    | LetAtom(v, atom, body) ->
                        rewriteChain ((v, atom) :: assignmentsRev) body
                    | Goto label ->
                        match Map.tryFind label labelSpecs with
                        | Some specs ->
                            let assignments =
                                assignmentsRev
                                |> List.rev
                                |> List.choose (fun (v, atom) ->
                                    if Map.containsKey v specs then
                                        None
                                    else
                                        Some(v, atomWithSpecs specs atom))
                            List.foldBack (fun (v, atom) body -> LetAtom(v, atom, body)) assignments (Goto label)
                        | None ->
                            List.foldBack (fun (v, atom) body -> LetAtom(v, atom, body)) (List.rev assignmentsRev) (Goto label)
                    | GotoArgs(label, args) ->
                        let edge =
                            match Map.tryFind label labelSpecs, Map.tryFind label blockParams with
                            | Some specs, Some pars when pars.Length = args.Length ->
                                let args' =
                                    List.zip pars args
                                    |> List.choose (fun (p, atom) ->
                                        if Map.containsKey p specs then None
                                        else Some(atomWithSpecs specs atom))
                                GotoArgs(label, args')
                            | Some specs, _ ->
                                GotoArgs(label, args |> List.map (atomWithSpecs specs))
                            | None, _ ->
                                GotoArgs(label, args)
                        List.foldBack (fun (v, atom) body -> LetAtom(v, atom, body)) (List.rev assignmentsRev) edge
                    | other ->
                        List.foldBack (fun (v, atom) body -> LetAtom(v, atom, body)) (List.rev assignmentsRev) (rewriteSites other)

                and rewriteSites e =
                    match e with
                    | LetAtom(v, atom, body) ->
                        rewriteChain [v, atom] body
                    | LetPrim(v, prim, args, body) -> LetPrim(v, prim, args, rewriteSites body)
                    | LetLoad(v, width, ptr, body) -> LetLoad(v, width, ptr, rewriteSites body)
                    | Store(width, ptr, value, body) -> Store(width, ptr, value, rewriteSites body)
                    | LetPtrAdd(v, ptr, offset, body) -> LetPtrAdd(v, ptr, offset, rewriteSites body)
                    | LetHeapLoad(v, width, ptr, offset, body) -> LetHeapLoad(v, width, ptr, offset, rewriteSites body)
                    | HeapStore(width, ptr, offset, value, body) -> HeapStore(width, ptr, offset, value, rewriteSites body)
                    | LetAllocPtr(v, body) -> LetAllocPtr(v, rewriteSites body)
                    | SetAllocPtr(atom, body) -> SetAllocPtr(atom, rewriteSites body)
                    | LetFuncAddr(v, funcName, body) -> LetFuncAddr(v, funcName, rewriteSites body)
                    | LetJsArgCount(v, body) -> LetJsArgCount(v, rewriteSites body)
                    | LetJsArgsBase(v, body) -> LetJsArgsBase(v, rewriteSites body)
                    | LetICGet(v, obj, propHash, icDataAddr, body) -> LetICGet(v, obj, propHash, icDataAddr, rewriteSites body)
                    | Call(v, func, args, body) -> Call(v, func, args, rewriteSites body)
                    | CallIndirect(v, addr, args, body) -> CallIndirect(v, addr, args, rewriteSites body)
                    | CallDirect(v, addr, args, body) -> CallDirect(v, addr, args, rewriteSites body)
                    | JsCall(v, func, thisArg, args, body) -> JsCall(v, func, thisArg, args, rewriteSites body)
                    | JsCallIndirect(v, addr, thisArg, args, body) -> JsCallIndirect(v, addr, thisArg, args, rewriteSites body)
                    | CaseJsBool(cond, thn, els) -> CaseJsBool(cond, rewriteSites thn, rewriteSites els)
                    | CaseRawBool(cond, thn, els) -> CaseRawBool(cond, rewriteSites thn, rewriteSites els)
                    | Label(name, body) -> Label(name, rewriteSites body)
                    | MultiLabel nested -> MultiLabel(nested |> List.map (fun (name, pars, body) -> name, pars, rewriteSites body))
                    | Loop(loopVars, initValues, condition, body, after) -> Loop(loopVars, initValues, condition, rewriteSites body, rewriteSites after)
                    | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) -> PushCatchFrame(ctxAddr, handlerLabel, rewriteSites body, rewriteSites afterBody)
                    | PushCatch(handlerLabel, body) -> PushCatch(handlerLabel, rewriteSites body)
                    | PopCatch body -> PopCatch(rewriteSites body)
                    | LetJsPropGet(v, obj, prop, body) -> LetJsPropGet(v, obj, prop, rewriteSites body)
                    | LetJsPropGetDyn(v, obj, key, body) -> LetJsPropGetDyn(v, obj, key, rewriteSites body)
                    | JsPropSet(obj, prop, value, body) -> JsPropSet(obj, prop, value, rewriteSites body)
                    | JsPropSetDyn(obj, key, value, body) -> JsPropSetDyn(obj, key, value, rewriteSites body)
                    | LetJsArrayGet(v, arr, idx, body) -> LetJsArrayGet(v, arr, idx, rewriteSites body)
                    | JsArraySet(arr, idx, value, body) -> JsArraySet(arr, idx, value, rewriteSites body)
                    | LetJsNewArray(v, elems, body) -> LetJsNewArray(v, elems, rewriteSites body)
                    | LetFSharpPackedAggregate(v, ctorName, elems, body) -> LetFSharpPackedAggregate(v, ctorName, elems, rewriteSites body)
                    | LetJsNewObject(v, props, body) -> LetJsNewObject(v, props, rewriteSites body)
                    | Goto _
                    | GotoArgs _ ->
                        rewriteChain [] e
                    | Return _
                    | Throw _
                    | ThrowWithUnwind _ ->
                        e

                let blocks' =
                    blocks
                    |> List.map (fun (name, pars, body) ->
                        match Map.tryFind name labelSpecs with
                        | Some specs ->
                            specialized <- specialized + int64 specs.Count
                            let body' =
                                (body, specs)
                                ||> Map.fold (fun acc p lit -> substituteVReg p (Lit lit) acc)
                            let pars' = pars |> List.filter (fun p -> not (Map.containsKey p specs))
                            name, pars', rewriteSites body'
                        | None ->
                            name, pars, rewriteSites body)
                MultiLabel blocks'

        go expr, { emptyStats with LabelConstParamsSpecialized = specialized }

let private atomUsesVReg target = function
    | Lit _ -> false
    | Vreg v -> v = target

let private atomsUseVReg target atoms =
    atoms |> List.exists (atomUsesVReg target)

let private exprUsesVReg target expr =
    let rec go e =
        match e with
        | LetAtom(v, atom, body) ->
            atomUsesVReg target atom || (v <> target && go body)
        | LetPrim(v, _, args, body) ->
            atomsUseVReg target args || (v <> target && go body)
        | LetLoad(v, _, ptr, body) ->
            atomUsesVReg target ptr || (v <> target && go body)
        | Store(_, ptr, value, body) ->
            atomUsesVReg target ptr || atomUsesVReg target value || go body
        | LetPtrAdd(v, ptr, offset, body) ->
            atomUsesVReg target ptr || atomUsesVReg target offset || (v <> target && go body)
        | LetHeapLoad(v, _, ptr, _, body) ->
            atomUsesVReg target ptr || (v <> target && go body)
        | HeapStore(_, ptr, _, value, body) ->
            atomUsesVReg target ptr || atomUsesVReg target value || go body
        | LetAllocPtr(v, body)
        | LetFuncAddr(v, _, body)
        | LetJsArgCount(v, body)
        | LetJsArgsBase(v, body) ->
            v <> target && go body
        | SetAllocPtr(atom, body) ->
            atomUsesVReg target atom || go body
        | LetICGet(v, obj, _, _, body) ->
            atomUsesVReg target obj || (v <> target && go body)
        | Call(v, _, args, body)
        | CallDirect(v, _, args, body) ->
            atomsUseVReg target args || (v <> target && go body)
        | CallIndirect(v, addr, args, body) ->
            atomUsesVReg target addr || atomsUseVReg target args || (v <> target && go body)
        | JsCall(v, _, thisArg, args, body) ->
            atomUsesVReg target thisArg || atomsUseVReg target args || (v <> target && go body)
        | JsCallIndirect(v, addr, thisArg, args, body) ->
            atomUsesVReg target addr || atomUsesVReg target thisArg || atomsUseVReg target args || (v <> target && go body)
        | CaseJsBool(cond, thn, els)
        | CaseRawBool(cond, thn, els) ->
            atomUsesVReg target cond || go thn || go els
        | Return atom ->
            atomUsesVReg target atom
        | Label(_, body)
        | PushCatch(_, body)
        | PopCatch body ->
            go body
        | Goto _ ->
            false
        | GotoArgs(_, args) ->
            atomsUseVReg target args
        | MultiLabel blocks ->
            blocks |> List.exists (fun (_, pars, body) -> List.contains target pars || go body)
        | Loop(loopVars, initValues, condition, body, after) ->
            atomsUseVReg target initValues
            || atomUsesVReg target condition
            || (not (List.contains target loopVars) && go body)
            || go after
        | Throw(_, value) ->
            atomUsesVReg target value
        | PushCatchFrame(ctxAddr, _, body, afterBody) ->
            atomUsesVReg target ctxAddr || go body || go afterBody
        | ThrowWithUnwind(ctxAddr, value) ->
            atomUsesVReg target ctxAddr || atomUsesVReg target value
        | LetJsPropGet(v, obj, _, body) ->
            atomUsesVReg target obj || (v <> target && go body)
        | LetJsPropGetDyn(v, obj, key, body) ->
            atomUsesVReg target obj || atomUsesVReg target key || (v <> target && go body)
        | JsPropSet(obj, _, value, body) ->
            atomUsesVReg target obj || atomUsesVReg target value || go body
        | JsPropSetDyn(obj, key, value, body) ->
            atomUsesVReg target obj || atomUsesVReg target key || atomUsesVReg target value || go body
        | LetJsArrayGet(v, arr, idx, body) ->
            atomUsesVReg target arr || atomUsesVReg target idx || (v <> target && go body)
        | JsArraySet(arr, idx, value, body) ->
            atomUsesVReg target arr || atomUsesVReg target idx || atomUsesVReg target value || go body
        | LetJsNewArray(v, elems, body) ->
            atomsUseVReg target elems || (v <> target && go body)
        | LetFSharpPackedAggregate(v, _, elems, body) ->
            atomsUseVReg target elems || (v <> target && go body)
        | LetJsNewObject(v, props, body) ->
            (props |> List.exists (fun (_, value) -> atomUsesVReg target value))
            || (v <> target && go body)
    go expr

let private labelBoolParamSpecializationEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_BOOL_LABEL_PARAMS") <> "0"

type private BoolLabelSpec = {
    Param: VReg
    TrueLabel: string
    FalseLabel: string
    Raw: bool
}

let private specializeBoolLabelParams expr =
    if not (labelBoolParamSpecializationEnabled()) then
        expr, emptyStats
    else
        let protectedLabels = collectProtectedLabels expr
        let mutable specialized = 0L

        let rec go e =
            match e with
            | MultiLabel blocks ->
                let blocks0 = blocks |> List.map (fun (name, pars, body) -> name, pars, go body)
                specializeMultiLabel blocks0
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
            | Loop(loopVars, initValues, condition, body, after) -> Loop(loopVars, initValues, condition, go body, go after)
            | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) -> PushCatchFrame(ctxAddr, handlerLabel, go body, go afterBody)
            | PushCatch(handlerLabel, body) -> PushCatch(handlerLabel, go body)
            | PopCatch body -> PopCatch(go body)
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
            | ThrowWithUnwind _ ->
                e

        and specializeMultiLabel blocks =
            match blocks with
            | [] -> MultiLabel []
            | (entryName, _, _) :: _ ->
                let blockNames =
                    blocks
                    |> List.map (fun (name, _, _) -> name)
                    |> Set.ofList

                let tryFreshPair name =
                    let trueName = name + "$bool_true"
                    let falseName = name + "$bool_false"
                    if Set.contains trueName blockNames || Set.contains falseName blockNames then
                        None
                    else
                        Some(trueName, falseName)

                let candidates =
                    blocks
                    |> List.choose (fun (name, pars, body) ->
                        match pars, body, tryFreshPair name with
                        | [p], CaseJsBool(Vreg cond, thn, els), Some(trueName, falseName)
                            when cond = p
                                 && name <> entryName
                                 && not (protectedLabels.Contains name)
                                 && not (exprUsesVReg p thn)
                                 && not (exprUsesVReg p els) ->
                            Some(name, { Param = p; TrueLabel = trueName; FalseLabel = falseName; Raw = false })
                        | [p], CaseRawBool(Vreg cond, thn, els), Some(trueName, falseName)
                            when cond = p
                                 && name <> entryName
                                 && not (protectedLabels.Contains name)
                                 && not (exprUsesVReg p thn)
                                 && not (exprUsesVReg p els) ->
                            Some(name, { Param = p; TrueLabel = trueName; FalseLabel = falseName; Raw = true })
                        | _ ->
                            None)
                    |> Map.ofList

                if candidates.IsEmpty then
                    MultiLabel blocks
                else
                    let sites =
                        System.Collections.Generic.Dictionary<string, ResizeArray<(VReg * Atom) list>>(System.StringComparer.Ordinal)
                    let blockParams =
                        blocks
                        |> List.map (fun (name, pars, _) -> name, pars)
                        |> Map.ofList

                    let addSite label assignments =
                        match sites.TryGetValue label with
                        | true, entries -> entries.Add assignments
                        | false, _ ->
                            let entries = ResizeArray()
                            entries.Add assignments
                            sites.[label] <- entries

                    let rec collectChain assignmentsRev e =
                        match e with
                        | LetAtom(v, atom, body) ->
                            collectChain ((v, atom) :: assignmentsRev) body
                        | Goto label ->
                            addSite label (List.rev assignmentsRev)
                        | GotoArgs(label, args) ->
                            match Map.tryFind label blockParams with
                            | Some pars when pars.Length = args.Length ->
                                addSite label ((List.rev assignmentsRev) @ (List.zip pars args))
                            | _ ->
                                addSite label (List.rev assignmentsRev)
                        | other ->
                            collectSites other

                    and collectSites e =
                        match e with
                        | LetAtom(v, atom, body) ->
                            collectChain [v, atom] body
                        | Goto label ->
                            addSite label []
                        | GotoArgs(label, args) ->
                            match Map.tryFind label blockParams with
                            | Some pars when pars.Length = args.Length -> addSite label (List.zip pars args)
                            | _ -> addSite label []
                        | LetPrim(_, _, _, body)
                        | LetLoad(_, _, _, body)
                        | Store(_, _, _, body)
                        | LetPtrAdd(_, _, _, body)
                        | LetHeapLoad(_, _, _, _, body)
                        | HeapStore(_, _, _, _, body)
                        | LetAllocPtr(_, body)
                        | SetAllocPtr(_, body)
                        | LetFuncAddr(_, _, body)
                        | LetJsArgCount(_, body)
                        | LetJsArgsBase(_, body)
                        | LetICGet(_, _, _, _, body)
                        | Call(_, _, _, body)
                        | CallIndirect(_, _, _, body)
                        | CallDirect(_, _, _, body)
                        | JsCall(_, _, _, _, body)
                        | JsCallIndirect(_, _, _, _, body)
                        | Label(_, body)
                        | PushCatch(_, body)
                        | PopCatch body
                        | LetJsPropGet(_, _, _, body)
                        | LetJsPropGetDyn(_, _, _, body)
                        | JsPropSet(_, _, _, body)
                        | JsPropSetDyn(_, _, _, body)
                        | LetJsArrayGet(_, _, _, body)
                        | JsArraySet(_, _, _, body)
                        | LetJsNewArray(_, _, body)
                        | LetFSharpPackedAggregate(_, _, _, body)
                        | LetJsNewObject(_, _, body) ->
                            collectSites body
                        | CaseJsBool(_, thn, els)
                        | CaseRawBool(_, thn, els) ->
                            collectSites thn
                            collectSites els
                        | MultiLabel nested ->
                            nested |> List.iter (fun (_, _, body) -> collectSites body)
                        | Loop(_, _, _, body, after) ->
                            collectSites body
                            collectSites after
                        | PushCatchFrame(_, _, body, afterBody) ->
                            collectSites body
                            collectSites afterBody
                        | Return _
                        | Throw _
                        | ThrowWithUnwind _ ->
                            ()

                    blocks |> List.iter (fun (_, _, body) -> collectSites body)

                    let splitAssignments spec assignments =
                        match List.rev assignments with
                        | (v, atom) :: prefixRev when v = spec.Param && atom <> Vreg spec.Param ->
                            Some(List.rev prefixRev, atom)
                        | _ ->
                            None

                    let specs =
                        candidates
                        |> Map.filter (fun label spec ->
                            match sites.TryGetValue label with
                            | true, entries when entries.Count > 0 ->
                                entries
                                |> Seq.forall (fun assignments ->
                                    splitAssignments spec assignments |> Option.isSome)
                            | _ ->
                                false)

                    if specs.IsEmpty then
                        MultiLabel blocks
                    else
                        let branchToSpec spec atom =
                            match atom with
                            | Lit lit ->
                                let literalBool =
                                    if spec.Raw then tryRawBoolLiteral lit else tryJsBoolLiteral lit
                                match literalBool with
                                | Some true -> Goto spec.TrueLabel
                                | Some false -> Goto spec.FalseLabel
                                | None -> rebuildCase spec.Raw atom (Goto spec.TrueLabel) (Goto spec.FalseLabel)
                            | Vreg _ ->
                                rebuildCase spec.Raw atom (Goto spec.TrueLabel) (Goto spec.FalseLabel)

                        let rec rewriteChain assignmentsRev e =
                            match e with
                            | LetAtom(v, atom, body) ->
                                rewriteChain ((v, atom) :: assignmentsRev) body
                            | Goto label ->
                                match Map.tryFind label specs with
                                | Some spec ->
                                    match splitAssignments spec (List.rev assignmentsRev) with
                                    | Some(prefix, atom) ->
                                        let target = branchToSpec spec atom
                                        List.foldBack (fun (v, atom) body -> LetAtom(v, atom, body)) prefix target
                                    | None ->
                                        List.foldBack (fun (v, atom) body -> LetAtom(v, atom, body)) (List.rev assignmentsRev) (Goto label)
                                | None ->
                                    List.foldBack (fun (v, atom) body -> LetAtom(v, atom, body)) (List.rev assignmentsRev) (Goto label)
                            | GotoArgs(label, args) ->
                                let edge =
                                    match Map.tryFind label specs, Map.tryFind label blockParams with
                                    | Some spec, Some [p] when p = spec.Param && args.Length = 1 ->
                                        branchToSpec spec args.Head
                                    | _ ->
                                        GotoArgs(label, args)
                                List.foldBack (fun (v, atom) body -> LetAtom(v, atom, body)) (List.rev assignmentsRev) edge
                            | other ->
                                List.foldBack (fun (v, atom) body -> LetAtom(v, atom, body)) (List.rev assignmentsRev) (rewriteSites other)

                        and rewriteSites e =
                            match e with
                            | LetAtom(v, atom, body) -> rewriteChain [v, atom] body
                            | LetPrim(v, prim, args, body) -> LetPrim(v, prim, args, rewriteSites body)
                            | LetLoad(v, width, ptr, body) -> LetLoad(v, width, ptr, rewriteSites body)
                            | Store(width, ptr, value, body) -> Store(width, ptr, value, rewriteSites body)
                            | LetPtrAdd(v, ptr, offset, body) -> LetPtrAdd(v, ptr, offset, rewriteSites body)
                            | LetHeapLoad(v, width, ptr, offset, body) -> LetHeapLoad(v, width, ptr, offset, rewriteSites body)
                            | HeapStore(width, ptr, offset, value, body) -> HeapStore(width, ptr, offset, value, rewriteSites body)
                            | LetAllocPtr(v, body) -> LetAllocPtr(v, rewriteSites body)
                            | SetAllocPtr(atom, body) -> SetAllocPtr(atom, rewriteSites body)
                            | LetFuncAddr(v, funcName, body) -> LetFuncAddr(v, funcName, rewriteSites body)
                            | LetJsArgCount(v, body) -> LetJsArgCount(v, rewriteSites body)
                            | LetJsArgsBase(v, body) -> LetJsArgsBase(v, rewriteSites body)
                            | LetICGet(v, obj, propHash, icDataAddr, body) -> LetICGet(v, obj, propHash, icDataAddr, rewriteSites body)
                            | Call(v, func, args, body) -> Call(v, func, args, rewriteSites body)
                            | CallIndirect(v, addr, args, body) -> CallIndirect(v, addr, args, rewriteSites body)
                            | CallDirect(v, addr, args, body) -> CallDirect(v, addr, args, rewriteSites body)
                            | JsCall(v, func, thisArg, args, body) -> JsCall(v, func, thisArg, args, rewriteSites body)
                            | JsCallIndirect(v, addr, thisArg, args, body) -> JsCallIndirect(v, addr, thisArg, args, rewriteSites body)
                            | CaseJsBool(cond, thn, els) -> CaseJsBool(cond, rewriteSites thn, rewriteSites els)
                            | CaseRawBool(cond, thn, els) -> CaseRawBool(cond, rewriteSites thn, rewriteSites els)
                            | Label(name, body) -> Label(name, rewriteSites body)
                            | MultiLabel nested -> MultiLabel(nested |> List.map (fun (name, pars, body) -> name, pars, rewriteSites body))
                            | Loop(loopVars, initValues, condition, body, after) -> Loop(loopVars, initValues, condition, rewriteSites body, rewriteSites after)
                            | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) -> PushCatchFrame(ctxAddr, handlerLabel, rewriteSites body, rewriteSites afterBody)
                            | PushCatch(handlerLabel, body) -> PushCatch(handlerLabel, rewriteSites body)
                            | PopCatch body -> PopCatch(rewriteSites body)
                            | LetJsPropGet(v, obj, prop, body) -> LetJsPropGet(v, obj, prop, rewriteSites body)
                            | LetJsPropGetDyn(v, obj, key, body) -> LetJsPropGetDyn(v, obj, key, rewriteSites body)
                            | JsPropSet(obj, prop, value, body) -> JsPropSet(obj, prop, value, rewriteSites body)
                            | JsPropSetDyn(obj, key, value, body) -> JsPropSetDyn(obj, key, value, rewriteSites body)
                            | LetJsArrayGet(v, arr, idx, body) -> LetJsArrayGet(v, arr, idx, rewriteSites body)
                            | JsArraySet(arr, idx, value, body) -> JsArraySet(arr, idx, value, rewriteSites body)
                            | LetJsNewArray(v, elems, body) -> LetJsNewArray(v, elems, rewriteSites body)
                            | LetFSharpPackedAggregate(v, ctorName, elems, body) -> LetFSharpPackedAggregate(v, ctorName, elems, rewriteSites body)
                            | LetJsNewObject(v, props, body) -> LetJsNewObject(v, props, rewriteSites body)
                            | Goto _
                            | GotoArgs _ ->
                                rewriteChain [] e
                            | Return _
                            | Throw _
                            | ThrowWithUnwind _ ->
                                e

                        let blocks' =
                            blocks
                            |> List.collect (fun (name, pars, body) ->
                                match Map.tryFind name specs with
                                | Some spec ->
                                    match body with
                                    | CaseJsBool(Vreg _, thn, els)
                                    | CaseRawBool(Vreg _, thn, els) ->
                                        specialized <- specialized + 1L
                                        [
                                            spec.TrueLabel, [], rewriteSites thn
                                            spec.FalseLabel, [], rewriteSites els
                                        ]
                                    | _ ->
                                        [name, pars, rewriteSites body]
                                | None ->
                                    [name, pars, rewriteSites body])
                        MultiLabel blocks'

        go expr, { emptyStats with LabelBoolParamsSpecialized = specialized }

let private exposeCompareBranches expr =
    if not (compareBranchExposureEnabled()) then
        expr, emptyStats
    else
        let labelRefs = computeLabelRefCounts expr
        let labelRefCount name = Map.tryFind name labelRefs |> Option.defaultValue 0
        let mutable exposed = 0L
        let mutable folded = 0L

        let rec go e =
            match e with
            | CaseJsBool(Lit cond, thn, els) ->
                match tryJsBoolLiteral cond with
                | Some true ->
                    folded <- folded + 1L
                    go thn
                | Some false ->
                    folded <- folded + 1L
                    go els
                | None ->
                    CaseJsBool(Lit cond, go thn, go els)
            | CaseRawBool(Lit cond, thn, els) ->
                match tryRawBoolLiteral cond with
                | Some true ->
                    folded <- folded + 1L
                    go thn
                | Some false ->
                    folded <- folded + 1L
                    go els
                | None ->
                    CaseRawBool(Lit cond, go thn, go els)
            | LetPrim(v, prim, args, CaseRawBool(Vreg cond, thn, els))
                when cond = v && isDirectBranchComparePrim prim ->
                exposed <- exposed + 1L
                LetPrim(
                    v,
                    prim,
                    args,
                    CaseRawBool(
                        Vreg v,
                        substituteVReg v (Lit 1L) thn |> go,
                        substituteVReg v (Lit 0L) els |> go))
            | LetPrim(v, prim, args, MultiLabel((entryName, entryParams, CaseRawBool(Vreg cond, thn, els)) :: rest))
                when cond = v
                     && isDirectBranchComparePrim prim
                     && labelRefCount entryName = 0
                     && not (List.contains v entryParams)
                     && not (exprUsesVReg v thn)
                     && not (exprUsesVReg v els)
                     && not (rest |> List.exists (fun (_, pars, body) -> List.contains v pars || exprUsesVReg v body)) ->
                exposed <- exposed + 1L
                MultiLabel(
                    (entryName, entryParams,
                     LetPrim(
                         v,
                         prim,
                         args,
                         CaseRawBool(
                             Vreg v,
                             substituteVReg v (Lit 1L) thn |> go,
                             substituteVReg v (Lit 0L) els |> go)))
                    :: (rest |> List.map (fun (name, pars, body) -> name, pars, go body)))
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
            | Return _ -> e
            | Label(name, body) -> Label(name, go body)
            | Goto _ -> e
            | GotoArgs _ -> e
            | MultiLabel blocks -> MultiLabel(blocks |> List.map (fun (name, pars, body) -> name, pars, go body))
            | Loop(loopVars, initValues, condition, body, after) -> Loop(loopVars, initValues, condition, go body, go after)
            | Throw _ -> e
            | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) -> PushCatchFrame(ctxAddr, handlerLabel, go body, go afterBody)
            | PushCatch(handlerLabel, body) -> PushCatch(handlerLabel, go body)
            | PopCatch body -> PopCatch(go body)
            | ThrowWithUnwind _ -> e
            | LetJsPropGet(v, obj, prop, body) -> LetJsPropGet(v, obj, prop, go body)
            | LetJsPropGetDyn(v, obj, key, body) -> LetJsPropGetDyn(v, obj, key, go body)
            | JsPropSet(obj, prop, value, body) -> JsPropSet(obj, prop, value, go body)
            | JsPropSetDyn(obj, key, value, body) -> JsPropSetDyn(obj, key, value, go body)
            | LetJsArrayGet(v, arr, idx, body) -> LetJsArrayGet(v, arr, idx, go body)
            | JsArraySet(arr, idx, value, body) -> JsArraySet(arr, idx, value, go body)
            | LetJsNewArray(v, elems, body) -> LetJsNewArray(v, elems, go body)
            | LetFSharpPackedAggregate(v, ctorName, elems, body) -> LetFSharpPackedAggregate(v, ctorName, elems, go body)
            | LetJsNewObject(v, props, body) -> LetJsNewObject(v, props, go body)

        go expr, { emptyStats with CompareBranchesExposed = exposed; BranchesFolded = folded }

let rec private exprSize expr =
    match expr with
    | LetAtom(_, _, body)
    | LetPrim(_, _, _, body)
    | LetLoad(_, _, _, body)
    | Store(_, _, _, body)
    | LetPtrAdd(_, _, _, body)
    | LetHeapLoad(_, _, _, _, body)
    | HeapStore(_, _, _, _, body)
    | LetAllocPtr(_, body)
    | SetAllocPtr(_, body)
    | LetFuncAddr(_, _, body)
    | LetJsArgCount(_, body)
    | LetJsArgsBase(_, body)
    | LetICGet(_, _, _, _, body)
    | Call(_, _, _, body)
    | CallIndirect(_, _, _, body)
    | CallDirect(_, _, _, body)
    | JsCall(_, _, _, _, body)
    | JsCallIndirect(_, _, _, _, body)
    | LetJsPropGet(_, _, _, body)
    | LetJsPropGetDyn(_, _, _, body)
    | JsPropSet(_, _, _, body)
    | JsPropSetDyn(_, _, _, body)
    | LetJsArrayGet(_, _, _, body)
    | JsArraySet(_, _, _, body)
    | LetJsNewArray(_, _, body)
    | LetFSharpPackedAggregate(_, _, _, body)
    | LetJsNewObject(_, _, body)
    | PushCatch(_, body)
    | PopCatch body
    | Label(_, body) ->
        1 + exprSize body
    | CaseJsBool(_, thn, els)
    | CaseRawBool(_, thn, els) ->
        1 + exprSize thn + exprSize els
    | MultiLabel blocks ->
        1 + (blocks |> List.sumBy (fun (_, _, body) -> exprSize body))
    | Loop(_, _, _, body, after) ->
        1 + exprSize body + exprSize after
    | PushCatchFrame(_, _, body, afterBody) ->
        1 + exprSize body + exprSize afterBody
    | Return _
    | Goto _
    | GotoArgs _
    | Throw _
    | ThrowWithUnwind _ ->
        1

let rec private exprMaxVReg expr =
    let atomMax = function
        | Lit _ -> -1
        | Vreg v -> v
    let atomsMax atoms =
        atoms |> List.fold (fun acc atom -> max acc (atomMax atom)) -1
    match expr with
    | LetAtom(v, atom, body) ->
        max v (max (atomMax atom) (exprMaxVReg body))
    | LetPrim(v, _, args, body) ->
        max v (max (atomsMax args) (exprMaxVReg body))
    | LetLoad(v, _, ptr, body) ->
        max v (max (atomMax ptr) (exprMaxVReg body))
    | Store(_, ptr, value, body) ->
        max (atomMax ptr) (max (atomMax value) (exprMaxVReg body))
    | LetPtrAdd(v, ptr, offset, body) ->
        max v (max (atomMax ptr) (max (atomMax offset) (exprMaxVReg body)))
    | LetHeapLoad(v, _, ptr, _, body) ->
        max v (max (atomMax ptr) (exprMaxVReg body))
    | HeapStore(_, ptr, _, value, body) ->
        max (atomMax ptr) (max (atomMax value) (exprMaxVReg body))
    | LetAllocPtr(v, body)
    | LetFuncAddr(v, _, body)
    | LetJsArgCount(v, body)
    | LetJsArgsBase(v, body) ->
        max v (exprMaxVReg body)
    | SetAllocPtr(atom, body) ->
        max (atomMax atom) (exprMaxVReg body)
    | LetICGet(v, obj, _, _, body) ->
        max v (max (atomMax obj) (exprMaxVReg body))
    | Call(v, _, args, body)
    | CallDirect(v, _, args, body) ->
        max v (max (atomsMax args) (exprMaxVReg body))
    | CallIndirect(v, addr, args, body) ->
        max v (max (atomMax addr) (max (atomsMax args) (exprMaxVReg body)))
    | JsCall(v, _, thisArg, args, body) ->
        max v (max (atomMax thisArg) (max (atomsMax args) (exprMaxVReg body)))
    | JsCallIndirect(v, addr, thisArg, args, body) ->
        max v (max (atomMax addr) (max (atomMax thisArg) (max (atomsMax args) (exprMaxVReg body))))
    | CaseJsBool(cond, thn, els)
    | CaseRawBool(cond, thn, els) ->
        max (atomMax cond) (max (exprMaxVReg thn) (exprMaxVReg els))
    | Return atom ->
        atomMax atom
    | Goto _ ->
        -1
    | GotoArgs(_, args) ->
        atomsMax args
    | Label(_, body)
    | PushCatch(_, body)
    | PopCatch body ->
        exprMaxVReg body
    | MultiLabel blocks ->
        blocks |> List.fold (fun acc (_, pars, body) -> max acc (max (List.fold max -1 pars) (exprMaxVReg body))) -1
    | Loop(loopVars, initValues, condition, body, after) ->
        max (List.fold max -1 loopVars) (max (atomsMax initValues) (max (atomMax condition) (max (exprMaxVReg body) (exprMaxVReg after))))
    | Throw(_, value) ->
        atomMax value
    | PushCatchFrame(ctxAddr, _, body, afterBody) ->
        max (atomMax ctxAddr) (max (exprMaxVReg body) (exprMaxVReg afterBody))
    | ThrowWithUnwind(ctxAddr, value) ->
        max (atomMax ctxAddr) (atomMax value)
    | LetJsPropGet(v, obj, _, body) ->
        max v (max (atomMax obj) (exprMaxVReg body))
    | LetJsPropGetDyn(v, obj, key, body) ->
        max v (max (atomMax obj) (max (atomMax key) (exprMaxVReg body)))
    | JsPropSet(obj, _, value, body) ->
        max (atomMax obj) (max (atomMax value) (exprMaxVReg body))
    | JsPropSetDyn(obj, key, value, body) ->
        max (atomMax obj) (max (atomMax key) (max (atomMax value) (exprMaxVReg body)))
    | LetJsArrayGet(v, arr, idx, body) ->
        max v (max (atomMax arr) (max (atomMax idx) (exprMaxVReg body)))
    | JsArraySet(arr, idx, value, body) ->
        max (atomMax arr) (max (atomMax idx) (max (atomMax value) (exprMaxVReg body)))
    | LetJsNewArray(v, elems, body) ->
        max v (max (atomsMax elems) (exprMaxVReg body))
    | LetFSharpPackedAggregate(v, _, elems, body) ->
        max v (max (atomsMax elems) (exprMaxVReg body))
    | LetJsNewObject(v, props, body) ->
        let propMax = props |> List.fold (fun acc (_, value) -> max acc (atomMax value)) -1
        max v (max propMax (exprMaxVReg body))

let rec private pureInlineableBody expr =
    match expr with
    | LetAtom(_, _, body) ->
        pureInlineableBody body
    | LetPrim(_, prim, _, body) when purePrimitiveCanDrop prim ->
        pureInlineableBody body
    | CaseJsBool(_, thn, els)
    | CaseRawBool(_, thn, els) ->
        pureInlineableBody thn && pureInlineableBody els
    | Return _ ->
        true
    | _ ->
        false

let private simpleDirectInlineBuiltin = function
    | name when pureCseBuiltin name -> true
    | name when BuiltinMetadata.isSimpleDirectInlineEffectBuiltinName name -> true
    | _ -> false

let private simpleDirectInlinePrim = function
    | LowOp _ as prim -> purePrimitiveCanDrop prim
    | LowIntrinsic _
    | LowJsOp _ -> false
    | prim ->
        match primopBuiltinName prim with
        | Some name -> simpleDirectInlineBuiltin name
        | None -> false

let rec private simpleDirectInlineableBody expr =
    match expr with
    | LetAtom(_, _, body) ->
        simpleDirectInlineableBody body
    | LetPrim(_, prim, _, body) when simpleDirectInlinePrim prim ->
        simpleDirectInlineableBody body
    | CaseJsBool(_, thn, els)
    | CaseRawBool(_, thn, els) ->
        simpleDirectInlineableBody thn && simpleDirectInlineableBody els
    | Return _ ->
        true
    | _ ->
        false

let private simpleDirectInliningEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_LOWIR_INLINE_SIMPLE_DIRECT") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let private inlineSmallDirectCalls (contract: ProgramOptimizationContract) (program: Program) : Program * OptimizeStats =
    let inlineThreshold =
        match System.Environment.GetEnvironmentVariable("JS_LOWIR_INLINE_DIRECT_MAX_NODES") with
        | null | "" -> 24
        | raw ->
            match System.Int32.TryParse raw with
            | true, value when value >= 0 -> value
            | _ -> 24
    let allowSimpleOpenWorld = simpleDirectInliningEnabled()
    let inlineables =
        program.Functions
        |> List.choose (fun f ->
            let inlineableBody =
                if contract.WholeProgram then
                    pureInlineableBody f.Body || simpleDirectInlineableBody f.Body
                else
                    allowSimpleOpenWorld && simpleDirectInlineableBody f.Body
            if f.DirectCallAbi
               && f.Params <= 4
               && not (contract.IsPinnedFunction f.Name)
               && not (contract.IsPinnedRuntimeContract f.Name)
               && exprSize f.Body <= inlineThreshold
               && inlineableBody then
                Some(f.Name, f)
            else
                None)
        |> Map.ofList
    if inlineables.IsEmpty then
        program, emptyStats
    else
        let mutable inlined = 0L
        let inlineBody (next: unit -> VReg) (callee: FunDef) (args: Atom list) (result: VReg) (cont: Expr) =
            let subst = System.Collections.Generic.Dictionary<VReg, Atom>()
            for i = 0 to callee.Params - 1 do
                subst.[i] <- args.[i]
            let substAtom atom =
                match atom with
                | Lit _ -> atom
                | Vreg v ->
                    match subst.TryGetValue v with
                    | true, replacement -> replacement
                    | false, _ -> atom
            let bind v =
                let v' = next()
                subst.[v] <- Vreg v'
                v'
            let rec clone e =
                match e with
                | LetAtom(v, atom, body) ->
                    let v' = bind v
                    LetAtom(v', substAtom atom, clone body)
                | LetPrim(v, prim, args, body) ->
                    let v' = bind v
                    LetPrim(v', prim, args |> List.map substAtom, clone body)
                | CaseJsBool(cond, thn, els) ->
                    CaseJsBool(substAtom cond, clone thn, clone els)
                | CaseRawBool(cond, thn, els) ->
                    CaseRawBool(substAtom cond, clone thn, clone els)
                | Return atom ->
                    LetAtom(result, substAtom atom, cont)
                | _ ->
                    failwithf "non-inlineable body reached in LowIR direct-call inliner: %A" (e.GetType().Name)
            clone callee.Body
        let rec rewriteExpr (next: unit -> VReg) expr =
            match expr with
            | Call(v, func, args, body) ->
                let body' = rewriteExpr next body
                match inlineables.TryFind func with
                | Some callee when args.Length = callee.Params ->
                    inlined <- inlined + 1L
                    inlineBody next callee args v body'
                | _ ->
                    Call(v, func, args, body')
            | LetAtom(v, atom, body) -> LetAtom(v, atom, rewriteExpr next body)
            | LetPrim(v, prim, args, body) -> LetPrim(v, prim, args, rewriteExpr next body)
            | LetLoad(v, width, ptr, body) -> LetLoad(v, width, ptr, rewriteExpr next body)
            | Store(width, ptr, value, body) -> Store(width, ptr, value, rewriteExpr next body)
            | LetPtrAdd(v, ptr, offset, body) -> LetPtrAdd(v, ptr, offset, rewriteExpr next body)
            | LetHeapLoad(v, width, ptr, offset, body) -> LetHeapLoad(v, width, ptr, offset, rewriteExpr next body)
            | HeapStore(width, ptr, offset, value, body) -> HeapStore(width, ptr, offset, value, rewriteExpr next body)
            | LetAllocPtr(v, body) -> LetAllocPtr(v, rewriteExpr next body)
            | SetAllocPtr(atom, body) -> SetAllocPtr(atom, rewriteExpr next body)
            | LetFuncAddr(v, funcName, body) -> LetFuncAddr(v, funcName, rewriteExpr next body)
            | LetJsArgCount(v, body) -> LetJsArgCount(v, rewriteExpr next body)
            | LetJsArgsBase(v, body) -> LetJsArgsBase(v, rewriteExpr next body)
            | LetICGet(v, obj, propHash, icDataAddr, body) -> LetICGet(v, obj, propHash, icDataAddr, rewriteExpr next body)
            | CallIndirect(v, addr, args, body) -> CallIndirect(v, addr, args, rewriteExpr next body)
            | CallDirect(v, addr, args, body) -> CallDirect(v, addr, args, rewriteExpr next body)
            | JsCall(v, func, thisArg, args, body) -> JsCall(v, func, thisArg, args, rewriteExpr next body)
            | JsCallIndirect(v, addr, thisArg, args, body) -> JsCallIndirect(v, addr, thisArg, args, rewriteExpr next body)
            | CaseJsBool(cond, thn, els) -> CaseJsBool(cond, rewriteExpr next thn, rewriteExpr next els)
            | CaseRawBool(cond, thn, els) -> CaseRawBool(cond, rewriteExpr next thn, rewriteExpr next els)
            | Label(name, body) -> Label(name, rewriteExpr next body)
            | MultiLabel blocks ->
                MultiLabel(blocks |> List.map (fun (name, pars, body) -> name, pars, rewriteExpr next body))
            | Loop(loopVars, initValues, condition, body, after) ->
                Loop(loopVars, initValues, condition, rewriteExpr next body, rewriteExpr next after)
            | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) ->
                PushCatchFrame(ctxAddr, handlerLabel, rewriteExpr next body, rewriteExpr next afterBody)
            | PushCatch(handlerLabel, body) -> PushCatch(handlerLabel, rewriteExpr next body)
            | PopCatch body -> PopCatch(rewriteExpr next body)
            | LetJsPropGet(v, obj, prop, body) -> LetJsPropGet(v, obj, prop, rewriteExpr next body)
            | LetJsPropGetDyn(v, obj, key, body) -> LetJsPropGetDyn(v, obj, key, rewriteExpr next body)
            | JsPropSet(obj, prop, value, body) -> JsPropSet(obj, prop, value, rewriteExpr next body)
            | JsPropSetDyn(obj, key, value, body) -> JsPropSetDyn(obj, key, value, rewriteExpr next body)
            | LetJsArrayGet(v, arr, idx, body) -> LetJsArrayGet(v, arr, idx, rewriteExpr next body)
            | JsArraySet(arr, idx, value, body) -> JsArraySet(arr, idx, value, rewriteExpr next body)
            | LetJsNewArray(v, elems, body) -> LetJsNewArray(v, elems, rewriteExpr next body)
            | LetFSharpPackedAggregate(v, ctorName, elems, body) -> LetFSharpPackedAggregate(v, ctorName, elems, rewriteExpr next body)
            | LetJsNewObject(v, props, body) -> LetJsNewObject(v, props, rewriteExpr next body)
            | Return _
            | Goto _
            | GotoArgs _
            | Throw _
            | ThrowWithUnwind _ ->
                expr
        let rewriteFunction f =
            let mutable nextVReg = exprMaxVReg f.Body + 1
            let next () =
                let v = nextVReg
                nextVReg <- nextVReg + 1
                v
            { f with Body = rewriteExpr next f.Body }
        let mutable mainNext = exprMaxVReg program.Main + 1
        let mainFresh () =
            let v = mainNext
            mainNext <- mainNext + 1
            v
        let rewritten =
            { Functions = program.Functions |> List.map rewriteFunction
              Main = rewriteExpr mainFresh program.Main }

        let refs = System.Collections.Generic.HashSet<string>()
        let rec collectRefs expr =
            match expr with
            | Call(_, func, _, body)
            | JsCall(_, func, _, _, body) ->
                refs.Add func |> ignore
                collectRefs body
            | LetFuncAddr(_, func, body) ->
                refs.Add func |> ignore
                collectRefs body
            | LetAtom(_, _, body) | LetPrim(_, _, _, body) | LetLoad(_, _, _, body)
            | Store(_, _, _, body) | LetPtrAdd(_, _, _, body)
            | LetHeapLoad(_, _, _, _, body) | HeapStore(_, _, _, _, body)
            | LetAllocPtr(_, body) | SetAllocPtr(_, body) | LetJsArgCount(_, body)
            | LetJsArgsBase(_, body) | LetICGet(_, _, _, _, body)
            | CallIndirect(_, _, _, body) | CallDirect(_, _, _, body)
            | JsCallIndirect(_, _, _, _, body) | Label(_, body)
            | PushCatch(_, body) | PopCatch body | LetJsPropGet(_, _, _, body)
            | LetJsPropGetDyn(_, _, _, body) | JsPropSet(_, _, _, body)
            | JsPropSetDyn(_, _, _, body) | LetJsArrayGet(_, _, _, body)
            | JsArraySet(_, _, _, body) | LetJsNewArray(_, _, body)
            | LetFSharpPackedAggregate(_, _, _, body)
            | LetJsNewObject(_, _, body) ->
                collectRefs body
            | CaseJsBool(_, thn, els)
            | CaseRawBool(_, thn, els) ->
                collectRefs thn
                collectRefs els
            | MultiLabel blocks ->
                blocks |> List.iter (fun (_, _, body) -> collectRefs body)
            | Loop(_, _, _, body, after) ->
                collectRefs body
                collectRefs after
            | PushCatchFrame(_, _, body, afterBody) ->
                collectRefs body
                collectRefs afterBody
            | Return _ | Goto _ | GotoArgs _ | Throw _ | ThrowWithUnwind _ -> ()
        rewritten.Functions |> List.iter (fun f -> collectRefs f.Body)
        collectRefs rewritten.Main
        let functions' =
            rewritten.Functions
            |> List.filter (fun f -> refs.Contains f.Name || not f.DirectCallAbi || contract.IsPinnedFunction f.Name || contract.IsPinnedRuntimeContract f.Name)
        let removed = int64 (rewritten.Functions.Length - functions'.Length)
        { rewritten with Functions = functions' },
        { emptyStats with DirectCallsInlined = inlined; DirectFunctionsRemoved = removed }

let private collectProtectedVRegs expr =
    let protectedVRegs = System.Collections.Generic.HashSet<VReg>()
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push expr
    while work.Count > 0 do
        match work.Pop() with
        | MultiLabel blocks ->
            for (_, pars, body) in blocks do
                pars |> List.iter (protectedVRegs.Add >> ignore)
                work.Push body
        | Loop(loopVars, _, _, body, after) ->
            loopVars |> List.iter (protectedVRegs.Add >> ignore)
            work.Push after
            work.Push body
        | LetAtom(_, _, b)
        | LetPrim(_, _, _, b)
        | LetLoad(_, _, _, b)
        | Store(_, _, _, b)
        | LetPtrAdd(_, _, _, b)
        | LetHeapLoad(_, _, _, _, b)
        | HeapStore(_, _, _, _, b)
        | LetAllocPtr(_, b)
        | SetAllocPtr(_, b)
        | LetFuncAddr(_, _, b)
        | LetJsArgCount(_, b)
        | LetJsArgsBase(_, b)
        | PushCatch(_, b)
        | PopCatch b
        | Label(_, b)
        | LetICGet(_, _, _, _, b)
        | Call(_, _, _, b)
        | CallIndirect(_, _, _, b)
        | CallDirect(_, _, _, b)
        | JsCall(_, _, _, _, b)
        | JsCallIndirect(_, _, _, _, b)
        | LetJsPropGet(_, _, _, b)
        | LetJsPropGetDyn(_, _, _, b)
        | JsPropSet(_, _, _, b)
        | JsPropSetDyn(_, _, _, b)
        | LetJsArrayGet(_, _, _, b)
        | JsArraySet(_, _, _, b)
        | LetJsNewArray(_, _, b)
        | LetFSharpPackedAggregate(_, _, _, b)
        | LetJsNewObject(_, _, b) ->
            work.Push b
        | CaseJsBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            work.Push els
            work.Push thn
        | PushCatchFrame(_, _, body, afterBody) ->
            work.Push afterBody
            work.Push body
        | Return _
        | Goto _
        | GotoArgs _
        | Throw _
        | ThrowWithUnwind _ ->
            ()
    protectedVRegs

let private literalAtomForwardingEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_LITERAL_ATOMS") <> "0"

let private optimizeExpr foldBranches purePrimDce expr =
    let protectedVRegs = collectProtectedVRegs expr
    let mutable stats = emptyStats
    let forwardLiteralAtoms = literalAtomForwardingEnabled()
    let removeDeadFSharpAggregates = deadFSharpAggregateDceEnabled()

    let isProtected v = protectedVRegs.Contains v
    let bindingIsDead v free = not (isProtected v) && not (Set.contains v free)
    let copyAtomAliases (aliases: System.Collections.Generic.Dictionary<VReg, Atom>) =
        System.Collections.Generic.Dictionary<VReg, Atom>(aliases)
    let invalidateAtomAlias target (aliases: System.Collections.Generic.Dictionary<VReg, Atom>) =
        if aliases.Count <> 0 then
            let keys = ResizeArray<VReg>()
            for kv in aliases do
                if kv.Key = target || atomMentionsVReg target kv.Value then
                    keys.Add kv.Key
            for key in keys do
                aliases.Remove key |> ignore
    let dropAtomAliasesFor vars aliases =
        vars |> List.iter (fun v -> invalidateAtomAlias v aliases)

    let dropPrunedGotoArgs (keepByLabel: Map<string, bool list>) expr =
        let rec go e =
            match e with
            | GotoArgs(label, args) ->
                match Map.tryFind label keepByLabel with
                | Some keepMask when keepMask.Length = args.Length ->
                    let args' =
                        List.zip keepMask args
                        |> List.choose (fun (keep, atom) -> if keep then Some atom else None)
                    GotoArgs(label, args')
                | _ ->
                    e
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
            | MultiLabel blocks ->
                MultiLabel(blocks |> List.map (fun (name, pars, body) -> name, pars, go body))
            | Loop(loopVars, initValues, condition, body, after) ->
                Loop(loopVars, initValues, condition, go body, go after)
            | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) ->
                PushCatchFrame(ctxAddr, handlerLabel, go body, go afterBody)
            | PushCatch(handlerLabel, body) -> PushCatch(handlerLabel, go body)
            | PopCatch body -> PopCatch(go body)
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
            | Throw _
            | ThrowWithUnwind _ ->
                e
        go expr

    let rec goWithAliases (initialAliases: System.Collections.Generic.Dictionary<VReg, Atom>) expr =
        let aliases = copyAtomAliases initialAliases
        let subst = substAtom aliases
        let substList = substAtoms aliases
        let bind v = invalidateAtomAlias v aliases
        let frames = ResizeArray<(Expr * Set<VReg> -> Expr * Set<VReg>)>()
        let mutable current = expr
        let mutable scanning = true

        while scanning do
            match current with
            | LetAtom(v, atom, body) ->
                let atom' = subst atom
                bind v
                match atom' with
                | Lit lit when forwardLiteralAtoms && not (isProtected v) ->
                    stats <- { stats with LiteralBindingsForwarded = stats.LiteralBindingsForwarded + 1L }
                    aliases.[v] <- Lit lit
                | Vreg src when v <> src && not (isProtected v) ->
                    stats <- { stats with AliasBindingsForwarded = stats.AliasBindingsForwarded + 1L }
                    aliases.[v] <- Vreg src
                | _ ->
                    frames.Add(fun (body', bodyFree) ->
                        if bindingIsDead v bodyFree then
                            stats <- { stats with LetAtomsRemoved = stats.LetAtomsRemoved + 1L }
                            body', bodyFree
                        else
                            LetAtom(v, atom', body'), Set.union (atomUses atom') (Set.remove v bodyFree))
                current <- body
            | LetPrim(v, prim, args, body) ->
                let args' = substList args
                bind v
                match prim with
                | LowOp op ->
                    match tryEvalLiteralLowOp op args' with
                    | Some lit when forwardLiteralAtoms && not (isProtected v) ->
                        stats <- { stats with LiteralBindingsForwarded = stats.LiteralBindingsForwarded + 1L }
                        aliases.[v] <- Lit lit
                    | Some lit ->
                        frames.Add(fun (body', bodyFree) ->
                            if bindingIsDead v bodyFree then
                                stats <- { stats with PrimitiveBindingsRemoved = stats.PrimitiveBindingsRemoved + 1L }
                                body', bodyFree
                            else
                                LetAtom(v, Lit lit, body'), Set.remove v bodyFree)
                    | None ->
                        frames.Add(fun (body', bodyFree) ->
                            if purePrimDce && bindingIsDead v bodyFree && purePrimitiveCanDrop prim then
                                stats <- { stats with PrimitiveBindingsRemoved = stats.PrimitiveBindingsRemoved + 1L }
                                body', bodyFree
                            else
                                LetPrim(v, prim, args', body'), Set.union (atomsUse args') (Set.remove v bodyFree))
                | _ ->
                    frames.Add(fun (body', bodyFree) ->
                        if purePrimDce && bindingIsDead v bodyFree && purePrimitiveCanDrop prim then
                            stats <- { stats with PrimitiveBindingsRemoved = stats.PrimitiveBindingsRemoved + 1L }
                            body', bodyFree
                        else
                            LetPrim(v, prim, args', body'), Set.union (atomsUse args') (Set.remove v bodyFree))
                current <- body
            | LetPtrAdd(v, ptr, offset, body) ->
                let ptr' = subst ptr
                let offset' = subst offset
                bind v
                frames.Add(fun (body', bodyFree) ->
                    if bindingIsDead v bodyFree then
                        stats <- { stats with PointerBindingsRemoved = stats.PointerBindingsRemoved + 1L }
                        body', bodyFree
                    else
                        LetPtrAdd(v, ptr', offset', body'), Set.unionMany [ atomUses ptr'; atomUses offset'; Set.remove v bodyFree ])
                current <- body
            | LetFuncAddr(v, funcName, body) ->
                bind v
                frames.Add(fun (body', bodyFree) ->
                    if bindingIsDead v bodyFree then
                        stats <- { stats with FuncAddrBindingsRemoved = stats.FuncAddrBindingsRemoved + 1L }
                        body', bodyFree
                    else
                        LetFuncAddr(v, funcName, body'), Set.remove v bodyFree)
                current <- body
            | Call(v, func, args, body) ->
                let args' = substList args
                bind v
                frames.Add(fun (body', bodyFree) ->
                    Call(v, func, args', body'), Set.union (atomsUse args') (Set.remove v bodyFree))
                current <- body
            | CallIndirect(v, addr, args, body) ->
                let addr' = subst addr
                let args' = substList args
                bind v
                frames.Add(fun (body', bodyFree) ->
                    CallIndirect(v, addr', args', body'), Set.unionMany [ atomUses addr'; atomsUse args'; Set.remove v bodyFree ])
                current <- body
            | CallDirect(v, addr, args, body) ->
                let args' = substList args
                bind v
                frames.Add(fun (body', bodyFree) ->
                    CallDirect(v, addr, args', body'), Set.union (atomsUse args') (Set.remove v bodyFree))
                current <- body
            | JsCall(v, func, thisArg, args, body) ->
                let thisArg' = subst thisArg
                let args' = substList args
                bind v
                frames.Add(fun (body', bodyFree) ->
                    JsCall(v, func, thisArg', args', body'), Set.unionMany [ atomUses thisArg'; atomsUse args'; Set.remove v bodyFree ])
                current <- body
            | JsCallIndirect(v, addr, thisArg, args, body) ->
                let addr' = subst addr
                let thisArg' = subst thisArg
                let args' = substList args
                bind v
                frames.Add(fun (body', bodyFree) ->
                    JsCallIndirect(v, addr', thisArg', args', body'), Set.unionMany [ atomUses addr'; atomUses thisArg'; atomsUse args'; Set.remove v bodyFree ])
                current <- body
            | LetAllocPtr(v, body) ->
                bind v
                frames.Add(fun (body', bodyFree) -> LetAllocPtr(v, body'), Set.remove v bodyFree)
                current <- body
            | SetAllocPtr(atom, body) ->
                let atom' = subst atom
                frames.Add(fun (body', bodyFree) -> SetAllocPtr(atom', body'), Set.union (atomUses atom') bodyFree)
                current <- body
            | LetLoad(v, width, ptr, body) ->
                let ptr' = subst ptr
                bind v
                frames.Add(fun (body', bodyFree) -> LetLoad(v, width, ptr', body'), Set.union (atomUses ptr') (Set.remove v bodyFree))
                current <- body
            | Store(width, ptr, value, body) ->
                let ptr' = subst ptr
                let value' = subst value
                frames.Add(fun (body', bodyFree) -> Store(width, ptr', value', body'), Set.unionMany [ atomUses ptr'; atomUses value'; bodyFree ])
                current <- body
            | LetHeapLoad(v, width, ptr, offset, body) ->
                let ptr' = subst ptr
                bind v
                frames.Add(fun (body', bodyFree) -> LetHeapLoad(v, width, ptr', offset, body'), Set.union (atomUses ptr') (Set.remove v bodyFree))
                current <- body
            | HeapStore(width, ptr, offset, value, body) ->
                let ptr' = subst ptr
                let value' = subst value
                frames.Add(fun (body', bodyFree) -> HeapStore(width, ptr', offset, value', body'), Set.unionMany [ atomUses ptr'; atomUses value'; bodyFree ])
                current <- body
            | LetJsArgCount(v, body) ->
                bind v
                frames.Add(fun (body', bodyFree) -> LetJsArgCount(v, body'), Set.remove v bodyFree)
                current <- body
            | LetJsArgsBase(v, body) ->
                bind v
                frames.Add(fun (body', bodyFree) -> LetJsArgsBase(v, body'), Set.remove v bodyFree)
                current <- body
            | LetICGet(v, obj, propHash, icDataAddr, body) ->
                let obj' = subst obj
                bind v
                frames.Add(fun (body', bodyFree) -> LetICGet(v, obj', propHash, icDataAddr, body'), Set.union (atomUses obj') (Set.remove v bodyFree))
                current <- body
            | PushCatch(handlerLabel, body) ->
                frames.Add(fun (body', bodyFree) -> PushCatch(handlerLabel, body'), bodyFree)
                current <- body
            | PopCatch body ->
                frames.Add(fun (body', bodyFree) -> PopCatch body', bodyFree)
                current <- body
            | LetJsPropGet(v, obj, prop, body) ->
                let obj' = subst obj
                bind v
                frames.Add(fun (body', bodyFree) -> LetJsPropGet(v, obj', prop, body'), Set.union (atomUses obj') (Set.remove v bodyFree))
                current <- body
            | LetJsPropGetDyn(v, obj, key, body) ->
                let obj' = subst obj
                let key' = subst key
                bind v
                frames.Add(fun (body', bodyFree) -> LetJsPropGetDyn(v, obj', key', body'), Set.unionMany [ atomUses obj'; atomUses key'; Set.remove v bodyFree ])
                current <- body
            | JsPropSet(obj, prop, value, body) ->
                let obj' = subst obj
                let value' = subst value
                frames.Add(fun (body', bodyFree) -> JsPropSet(obj', prop, value', body'), Set.unionMany [ atomUses obj'; atomUses value'; bodyFree ])
                current <- body
            | JsPropSetDyn(obj, key, value, body) ->
                let obj' = subst obj
                let key' = subst key
                let value' = subst value
                frames.Add(fun (body', bodyFree) -> JsPropSetDyn(obj', key', value', body'), Set.unionMany [ atomUses obj'; atomUses key'; atomUses value'; bodyFree ])
                current <- body
            | LetJsArrayGet(v, arr, idx, body) ->
                let arr' = subst arr
                let idx' = subst idx
                bind v
                frames.Add(fun (body', bodyFree) -> LetJsArrayGet(v, arr', idx', body'), Set.unionMany [ atomUses arr'; atomUses idx'; Set.remove v bodyFree ])
                current <- body
            | JsArraySet(arr, idx, value, body) ->
                let arr' = subst arr
                let idx' = subst idx
                let value' = subst value
                frames.Add(fun (body', bodyFree) -> JsArraySet(arr', idx', value', body'), Set.unionMany [ atomUses arr'; atomUses idx'; atomUses value'; bodyFree ])
                current <- body
            | LetJsNewArray(v, elems, body) ->
                let elems' = substList elems
                bind v
                frames.Add(fun (body', bodyFree) -> LetJsNewArray(v, elems', body'), Set.union (atomsUse elems') (Set.remove v bodyFree))
                current <- body
            | LetFSharpPackedAggregate(v, ctorName, elems, body) ->
                let elems' = substList elems
                bind v
                frames.Add(fun (body', bodyFree) ->
                    if removeDeadFSharpAggregates && canRemoveDeadFSharpAggregate ctorName && bindingIsDead v bodyFree then
                        stats <- { stats with DeadFSharpAggregatesRemoved = stats.DeadFSharpAggregatesRemoved + 1L }
                        body', bodyFree
                    else
                        LetFSharpPackedAggregate(v, ctorName, elems', body'), Set.union (atomsUse elems') (Set.remove v bodyFree))
                current <- body
            | LetJsNewObject(v, props, body) ->
                let props' = props |> List.map (fun (name, value) -> name, subst value)
                bind v
                frames.Add(fun (body', bodyFree) ->
                    let propFree = props' |> List.fold (fun acc (_, value) -> Set.union acc (atomUses value)) Set.empty
                    LetJsNewObject(v, props', body'), Set.union propFree (Set.remove v bodyFree))
                current <- body
            | _ ->
                scanning <- false

        let mutable result =
            match current with
            | CaseJsBool(Lit cond, thn, els) when foldBranches ->
                match tryJsBoolLiteral cond with
                | Some true ->
                    stats <- { stats with BranchesFolded = stats.BranchesFolded + 1L }
                    goWithAliases aliases thn
                | Some false ->
                    stats <- { stats with BranchesFolded = stats.BranchesFolded + 1L }
                    goWithAliases aliases els
                | None ->
                    let thn', thnFree = goWithAliases aliases thn
                    let els', elsFree = goWithAliases aliases els
                    CaseJsBool(Lit cond, thn', els'), Set.union thnFree elsFree
            | CaseRawBool(Lit cond, thn, els) when foldBranches ->
                match tryRawBoolLiteral cond with
                | Some true ->
                    stats <- { stats with BranchesFolded = stats.BranchesFolded + 1L }
                    goWithAliases aliases thn
                | Some false ->
                    stats <- { stats with BranchesFolded = stats.BranchesFolded + 1L }
                    goWithAliases aliases els
                | None ->
                    let thn', thnFree = goWithAliases aliases thn
                    let els', elsFree = goWithAliases aliases els
                    CaseRawBool(Lit cond, thn', els'), Set.union thnFree elsFree
            | CaseJsBool(cond, thn, els)
            | CaseRawBool(cond, thn, els) ->
                let raw = match current with CaseRawBool _ -> true | _ -> false
                let cond' = subst cond
                let thn', thnFree = goWithAliases aliases thn
                let els', elsFree = goWithAliases aliases els
                rebuildCase raw cond' thn' els', Set.union (atomUses cond') (Set.union thnFree elsFree)
            | Return atom ->
                let atom' = subst atom
                Return atom', atomUses atom'
            | Label(name, body) ->
                let body', bodyFree = goWithAliases aliases body
                Label(name, body'), bodyFree
            | Goto _ ->
                current, Set.empty
            | GotoArgs(_, args) ->
                let args' = substList args
                match current with
                | GotoArgs(name, _) -> GotoArgs(name, args'), atomsUse args'
                | _ -> current, atomsUse args'
            | MultiLabel blocks ->
                let mutable free = Set.empty
                let analyzed =
                    blocks
                    |> List.map (fun (name, pars, body) ->
                        let blockAliases = copyAtomAliases aliases
                        dropAtomAliasesFor pars blockAliases
                        let body', bodyFree = goWithAliases blockAliases body
                        let keepMask = pars |> List.map (fun p -> Set.contains p bodyFree)
                        let pars' =
                            List.zip pars keepMask
                            |> List.choose (fun (p, keep) -> if keep then Some p else None)
                        let removed = pars.Length - pars'.Length
                        if removed > 0 then
                            stats <- { stats with MultiLabelParamsRemoved = stats.MultiLabelParamsRemoved + int64 removed }
                        free <- Set.union free (Set.difference bodyFree (Set.ofList pars'))
                        name, pars', keepMask, body')
                let keepByLabel =
                    analyzed
                    |> List.map (fun (name, _, keepMask, _) -> name, keepMask)
                    |> Map.ofList
                let blocks' =
                    analyzed
                    |> List.map (fun (name, pars, _, body) ->
                        name, pars, dropPrunedGotoArgs keepByLabel body)
                MultiLabel blocks', free
            | Loop(loopVars, initValues, condition, body, after) ->
                let initValues' = substList initValues
                let condition' = subst condition
                let bodyAliases = copyAtomAliases aliases
                dropAtomAliasesFor loopVars bodyAliases
                let body', bodyFree = goWithAliases bodyAliases body
                let after', afterFree = goWithAliases aliases after
                let loopBound = Set.ofList loopVars
                let free =
                    Set.unionMany [
                        atomsUse initValues'
                        atomUses condition'
                        Set.difference bodyFree loopBound
                        afterFree
                    ]
                Loop(loopVars, initValues', condition', body', after'), free
            | Throw(_, value) ->
                let value' = subst value
                match current with
                | Throw(contLabel, _) -> Throw(contLabel, value'), atomUses value'
                | _ -> current, atomUses value'
            | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) ->
                let ctxAddr' = subst ctxAddr
                let body', bodyFree = goWithAliases aliases body
                let afterBody', afterFree = goWithAliases aliases afterBody
                PushCatchFrame(ctxAddr', handlerLabel, body', afterBody'), Set.unionMany [ atomUses ctxAddr'; bodyFree; afterFree ]
            | ThrowWithUnwind(ctxAddr, value) ->
                let ctxAddr' = subst ctxAddr
                let value' = subst value
                ThrowWithUnwind(ctxAddr', value'), Set.union (atomUses ctxAddr') (atomUses value')
            | _ ->
                current, Set.empty

        for i = frames.Count - 1 downto 0 do
            result <- frames.[i] result

        result

    let go expr =
        goWithAliases (System.Collections.Generic.Dictionary<VReg, Atom>()) expr

    let optimized, _ = go expr
    optimized, stats

let optionsEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPTIMIZE") <> "0"

let traceEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_TRACE") = "1"

let private optimizeProgramOnce foldBranches purePrimDce (program: Program) : Program * OptimizeStats =
    let functions, funStats =
        (([], emptyStats), program.Functions)
        ||> List.fold (fun (acc, stats) f ->
            let foldedBody, foldStats =
                if smiFieldUpdateFoldEnabled() then
                    foldSmiFieldUpdates f.Body
                else
                    f.Body, emptyStats
            let repackedBody, repackStats =
                if smiRepackFoldEnabled() then
                    foldSmiRepacks foldedBody
                else
                    foldedBody, emptyStats
            let cseBody, cseStats =
                if primitiveCseEnabled() then
                    cseExpr repackedBody
                else
                    repackedBody, emptyStats
            let laneBody, laneStats =
                if byteArrayLaneFoldEnabled() then
                    foldByteArrayLaneReads cseBody
                else
                    cseBody, emptyStats
            let constParamBody, constParamStats = specializeConstantLabelParams laneBody
            let boolParamBody, boolParamStats = specializeBoolLabelParams constParamBody
            let body0, bodyStats = optimizeExpr foldBranches purePrimDce boolParamBody
            let body, exposeStats = exposeCompareBranches body0
            let body', jumpStats =
                if jumpLabelCleanupEnabled() then
                    simplifyJumpLabels body
                else
                    body, emptyStats
            ({ f with Body = body' } :: acc, addStats stats (addStats foldStats (addStats repackStats (addStats cseStats (addStats laneStats (addStats constParamStats (addStats boolParamStats (addStats bodyStats (addStats exposeStats jumpStats))))))))))
    let foldedMain, mainFoldStats =
        if smiFieldUpdateFoldEnabled() then
            foldSmiFieldUpdates program.Main
        else
            program.Main, emptyStats
    let repackedMain, mainRepackStats =
        if smiRepackFoldEnabled() then
            foldSmiRepacks foldedMain
        else
            foldedMain, emptyStats
    let cseMain, mainCseStats =
        if primitiveCseEnabled() then
            cseExpr repackedMain
        else
            repackedMain, emptyStats
    let laneMain, mainLaneStats =
        if byteArrayLaneFoldEnabled() then
            foldByteArrayLaneReads cseMain
        else
            cseMain, emptyStats
    let constParamMain, mainConstParamStats = specializeConstantLabelParams laneMain
    let boolParamMain, mainBoolParamStats = specializeBoolLabelParams constParamMain
    let main0, mainStats = optimizeExpr foldBranches purePrimDce boolParamMain
    let main1, mainExposeStats = exposeCompareBranches main0
    let main, mainJumpStats =
        if jumpLabelCleanupEnabled() then
            simplifyJumpLabels main1
        else
            main1, emptyStats
    { Functions = List.rev functions
      Main = main },
    addStats funStats (addStats mainFoldStats (addStats mainRepackStats (addStats mainCseStats (addStats mainLaneStats (addStats mainConstParamStats (addStats mainBoolParamStats (addStats mainStats (addStats mainExposeStats mainJumpStats))))))))

let optimizeProgramWithContractAndStats (contract: ProgramOptimizationContract) (program: Program) : Program * OptimizeStats =
    let foldBranches = System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_FOLD_BRANCHES") <> "0"
    let purePrimDce = System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_PRIM_DCE") <> "0"
    let inlined, inlineStats =
        if System.Environment.GetEnvironmentVariable("JS_LOWIR_INLINE_DIRECT") = "0"
           || (not contract.WholeProgram && not (simpleDirectInliningEnabled())) then
            program, emptyStats
        else
            inlineSmallDirectCalls contract program
    let pass1, stats1 = optimizeProgramOnce foldBranches purePrimDce inlined
    let pass2, stats2 = optimizeProgramOnce foldBranches purePrimDce pass1
    pass2, addStats inlineStats (addStats stats1 stats2)

let optimizeProgramWithStats (program: Program) : Program * OptimizeStats =
    optimizeProgramWithContractAndStats ProgramOptimizationContract.openWorld program

let optimizeProgramWithContract contract program =
    optimizeProgramWithContractAndStats contract program |> fst

let optimizeProgram program =
    optimizeProgramWithStats program |> fst
