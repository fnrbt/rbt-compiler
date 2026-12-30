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

let private fsharpAggregateFieldForwardEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_FSHARP_AGG_FIELD_FORWARD") <> "0"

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

let private tryFSharpByteArrayForwardedU8 atomRange (fields: Atom array) index =
    if index >= 0L && index < int64 fields.Length then
        match fields.[int index] with
        | Lit value ->
            Some(Lit(value &&& 0xFFL))
        | Vreg _ as atom ->
            match atomRange atom with
            | Some range when rangeIsWithin 0L 0x100L range -> Some atom
            | _ -> None
    else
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
             && (primopBuiltinName secondPrim |> Option.exists Js.FSharpBackend.BuiltinNames.isFSharpByteArrayGetU8UncheckedBuiltinName)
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
                     && (primopBuiltinName thirdPrim |> Option.exists Js.FSharpBackend.BuiltinNames.isFSharpByteArrayGetU8UncheckedBuiltinName)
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
                             && (primopBuiltinName fourthPrim |> Option.exists Js.FSharpBackend.BuiltinNames.isFSharpByteArrayGetU8UncheckedBuiltinName)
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
                 && (primopBuiltinName lowPrim |> Option.exists Js.FSharpBackend.BuiltinNames.isFSharpByteArrayGetU8UncheckedBuiltinName)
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

// Match a peephole before descending: its lookahead must see the original
// suffix. A successful match replaces the consumed prefix; continue with the
// replacement's children, not the children of the instructions it removed.
let private foldPrefixes rewrite expr =
    let work = System.Collections.Generic.Stack<struct (Expr * int * int64)>()
    let results = ResizeArray<Expr>()
    let visit e = work.Push(struct (e, -1, 0L))
    let mutable folds = 0L
    visit expr
    while work.Count > 0 do
        let struct (node, first, beforeChildren) = work.Pop()
        if first < 0 then
            let e =
                match rewrite node with
                | ValueSome replacement -> folds <- folds + 1L; replacement
                | ValueNone -> node
            match snd (exprStep e) with
            | [] -> results.Add e
            | children ->
                work.Push(struct (e, results.Count, folds))
                match children with
                | [a] -> visit a
                | [a; b] -> visit b; visit a
                | _ -> for c in List.rev children do visit c
        else
            let rebuilt =
                if beforeChildren = folds then node
                else
                    let mutable i = first
                    mapChildren (fun _ -> let c = results.[i] in i <- i + 1; c) node
            results.RemoveRange(first, results.Count - first)
            results.Add rebuilt
    results.[0], folds

let private foldByteArrayLaneReads expr =
    let rewrite = function
        | LetPrim(highByte, prim, ([arr; index] as args), body)
            when primopBuiltinName prim |> Option.exists Js.FSharpBackend.BuiltinNames.isFSharpByteArrayGetU8UncheckedBuiltinName ->
            let read kind result rest =
                let name = fsharpByteArrayReadBuiltinName kind BuiltinMetadata.ByteArrayUncheckedBounds
                ValueSome(LetPrim(result, lowBuiltinLike prim name, args, rest))
            match tryFoldByteArrayU32BELane arr index highByte body with
            | Some(result, rest) -> read BuiltinMetadata.ByteArrayReadU32BE result rest
            | None ->
                match tryFoldByteArrayU16BELane arr index highByte body with
                | Some(result, rest) -> read BuiltinMetadata.ByteArrayReadU16BE result rest
                | None -> ValueNone
        | _ -> ValueNone
    let body, folds = foldPrefixes rewrite expr
    body, { emptyStats with ByteArrayLaneReadsFolded = folds }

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
    let rewrite = function
        | LetPrim(tagged, prim, args, body)
            when primopBuiltinName prim |> Option.exists Js.FSharpBackend.BuiltinNames.isSmiProducingBuiltinName ->
            match tryFoldSmiRepack tagged body with
            | Some(retagged, rest) -> ValueSome(LetPrim(tagged, prim, args, LetAtom(retagged, Vreg tagged, rest)))
            | None -> ValueNone
        | _ -> ValueNone
    let body, folds = foldPrefixes rewrite expr
    body, { emptyStats with SmiRepacksFolded = folds }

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
             && (primopBuiltinName setPrim |> Option.exists Js.FSharpBackend.BuiltinNames.isFSharpPrivateFieldSetSmiUncheckedBuiltinName) ->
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
    let rewrite = function
        | LetPrim(getTagged, getPrim, [obj; slot], body)
            when primopBuiltinName getPrim |> Option.exists Js.FSharpBackend.BuiltinNames.isFSharpPrivateFieldGetSmiUncheckedBuiltinName ->
            match tryFoldSmiFieldUpdateDelta getTagged body with
            | Some(ignoreResult, storeObj, storeSlot, delta, rest)
                when atomsEqual obj storeObj && atomsEqual slot storeSlot ->
                let name = Js.FSharpBackend.BuiltinNames.fSharpPrivateFieldSmiBuiltinName Js.FSharpBackend.BuiltinNames.PrivateFieldAddSmiUnchecked
                ValueSome(LetPrim(ignoreResult, lowBuiltinLike getPrim name, [obj; slot; Lit(int64 delta)], rest))
            | _ -> ValueNone
        | _ -> ValueNone
    let body, folds = foldPrefixes rewrite expr
    body, { emptyStats with SmiFieldUpdatesFolded = folds }

/// Run before the generic CSE, in this order.
let beforeCse : FunctionPass list =
    [ { Name = "fsharp-smi-field-update-fold"
        Run = fun body -> if smiFieldUpdateFoldEnabled() then foldSmiFieldUpdates body else body, emptyStats }
      { Name = "fsharp-smi-repack-fold"
        Run = fun body -> if smiRepackFoldEnabled() then foldSmiRepacks body else body, emptyStats } ]

let private floatBoxUnboxFoldEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_FLOAT_BOX_UNBOX") <> "0"

let private isFloatBoxRawPrim prim =
    primopBuiltinName prim = Some "fsharp_float_box_raw"

let private isFloatUnboxRawPrim prim =
    primopBuiltinName prim = Some "fsharp_float_unbox_raw"

let private removeEnvBindings (names: VReg list) (env: Map<VReg, Atom>) =
    if env.IsEmpty || names.IsEmpty then env
    else
        let mutable next = env
        for v in names do
            if next.ContainsKey v then next <- Map.remove v next
        if next.IsEmpty then next
        else
            let bad = System.Collections.Generic.HashSet<VReg>(names)
            let mutable filtered = next
            for KeyValue(k, a) in next do
                match a with
                | Vreg rv when bad.Contains rv -> filtered <- Map.remove k filtered
                | _ -> ()
            filtered

/// Fold `fsharp_float_unbox_raw(fsharp_float_box_raw(bits)) -> bits` (bit-exact across
/// -0.0, ±Inf, and NaN payloads) and drop dead `fsharp_float_box_raw` bindings.
/// Runs iteratively on an explicit stack to handle very large EngineSnapshot functions.
let private foldFloatBoxUnbox (expr: Expr) =
    let work = System.Collections.Generic.Stack<struct (Expr * Map<VReg, Atom> * int * int64)>()
    let results = ResizeArray<Expr>()
    let mutable folds = 0L
    let visit e env = work.Push(struct (e, env, -1, 0L))
    visit expr Map.empty
    while work.Count > 0 do
        let struct (node, env, first, beforeFolds) = work.Pop()
        if first < 0 then
            let node', childEnvs =
                match node with
                | LetPrim(u, prim, [Vreg b], rest) when isFloatUnboxRawPrim prim ->
                    match Map.tryFind b env with
                    | Some bits ->
                        folds <- folds + 1L
                        LetAtom(u, bits, rest), [env]
                    | None ->
                        node, [env]
                | LetPrim(boxed, prim, [bits], _) when isFloatBoxRawPrim prim ->
                    let nextEnv = Map.add boxed bits env
                    node, [nextEnv]
                | LetPrim(dst, _, _, _) ->
                    let nextEnv = if env.ContainsKey dst then Map.remove dst env else env
                    node, [nextEnv]
                | LetAtom(alias, Vreg src, _) ->
                    let nextEnv =
                        match Map.tryFind src env with
                        | Some bits -> Map.add alias bits env
                        | None -> if env.ContainsKey alias then Map.remove alias env else env
                    node, [nextEnv]
                | LetAtom(dst, _, _) ->
                    let nextEnv = if env.ContainsKey dst then Map.remove dst env else env
                    node, [nextEnv]
                | Loop(loopVars, _, _, _, _) ->
                    let innerEnv = removeEnvBindings loopVars env
                    // initValues, condition, body, after (keep safe for any child count)
                    let children = snd (exprStep node)
                    node, (List.init children.Length (fun _ -> innerEnv))
                | Label _ | MultiLabel _ ->
                    // Conservative: clear tracked box map across arbitrary join/label boundaries
                    // except simple straight-line dead-box removal still works bottom-up.
                    let children = snd (exprStep node)
                    node, (List.init children.Length (fun _ -> Map.empty))
                | _ ->
                    let children = snd (exprStep node)
                    node, (List.init children.Length (fun _ -> env))
            let children = snd (exprStep node')
            match children with
            | [] -> results.Add node'
            | _ ->
                work.Push(struct (node', env, results.Count, folds))
                let arr = List.toArray children
                let envArr = List.toArray childEnvs
                for i = arr.Length - 1 downto 0 do
                    let ce = if i < envArr.Length then envArr.[i] else Map.empty
                    visit arr.[i] ce
        else
            let rebuilt =
                if beforeFolds = folds then node
                else
                    let mutable i = first
                    mapChildren (fun _ -> let c = results.[i] in i <- i + 1; c) node
            results.RemoveRange(first, results.Count - first)
            let finalNode =
                match rebuilt with
                | LetPrim(boxed, prim, [_], body')
                    when isFloatBoxRawPrim prim && not (smiFoldExprUsesVReg boxed body') ->
                    folds <- folds + 1L
                    body'
                | _ -> rebuilt
            results.Add finalNode
    results.[0], emptyStats

/// Run right after the generic CSE.
let afterCse : FunctionPass list =
    [ { Name = "fsharp-byte-array-lane-fold"
        Run = fun body -> if byteArrayLaneFoldEnabled() then foldByteArrayLaneReads body else body, emptyStats }
      { Name = "fsharp-float-box-unbox-fold"
        Run = fun body -> if floatBoxUnboxFoldEnabled() then foldFloatBoxUnbox body else body, emptyStats } ]

let private forwardFSharpAggregateCse (ctx: CseBuiltinContext) : CseBuiltinRewrite option =
    if not (fsharpAggregateFieldForwardEnabled ()) then
        None
    else
        match ctx.BuiltinName, ctx.Args with
        | "fsharp_array_len_smi", [Vreg aggregate]
        | "fsharp_byte_array_len_smi", [Vreg aggregate] ->
            match ctx.TryGetAggregate aggregate with
            | Some fields ->
                let replacement = Lit((int64 fields.Length <<< 3) ||| Tag.Smi)
                Some(ForwardAtom(replacement, fun s -> { s with FSharpAggregateLengthsForwarded = s.FSharpAggregateLengthsForwarded + 1L }))
            | None ->
                None
        | name, [Vreg aggregate; Lit index]
            when BuiltinMetadata.isFSharpImmutableFieldGetBuiltinName name && index >= 0L ->
            match ctx.TryGetAggregate aggregate with
            | Some fields when index < int64 fields.Length ->
                Some(ForwardAtom(fields.[int index], fun s -> { s with FSharpAggregateFieldsForwarded = s.FSharpAggregateFieldsForwarded + 1L }))
            | _ ->
                None
        | name, [Vreg aggregate; Lit index]
            when BuiltinMetadata.isFSharpByteArrayGetU8RawOrUncheckedBuiltinName name && index >= 0L ->
            match ctx.TryGetAggregate aggregate with
            | Some fields ->
                tryFSharpByteArrayForwardedU8 ctx.AtomRange fields index
                |> Option.map (fun replacement ->
                    ForwardAtom(replacement, fun s -> { s with FSharpAggregateFieldsForwarded = s.FSharpAggregateFieldsForwarded + 1L }))
            | None ->
                None
        | name, [Vreg aggregate; Lit index; Lit length]
            when BuiltinMetadata.isFSharpByteArrayGetU8KnownLengthBuiltinName name && index >= 0L && length >= 0L ->
            match ctx.TryGetAggregate aggregate with
            | Some fields when length = int64 fields.Length ->
                tryFSharpByteArrayForwardedU8 ctx.AtomRange fields index
                |> Option.map (fun replacement ->
                    ForwardAtom(replacement, fun s -> { s with FSharpAggregateFieldsForwarded = s.FSharpAggregateFieldsForwarded + 1L }))
            | _ ->
                None
        | name, [Vreg aggregate; Lit index]
            when hasFSharpByteArrayReadSemantics BuiltinMetadata.ByteArrayReadU16BE BuiltinMetadata.ByteArrayUncheckedBounds name ->
            match ctx.TryGetAggregate aggregate with
            | Some fields ->
                tryFSharpByteArrayLiteralU16BE fields index
                |> Option.map (fun replacement ->
                    ForwardAtom(Lit replacement, fun s -> { s with FSharpAggregateFieldsForwarded = s.FSharpAggregateFieldsForwarded + 1L }))
            | None ->
                None
        | name, [Vreg aggregate; Lit index]
            when hasFSharpByteArrayReadSemantics BuiltinMetadata.ByteArrayReadU32BE BuiltinMetadata.ByteArrayUncheckedBounds name ->
            match ctx.TryGetAggregate aggregate with
            | Some fields ->
                tryFSharpByteArrayLiteralU32BE fields index
                |> Option.map (fun replacement ->
                    ForwardAtom(Lit replacement, fun s -> { s with FSharpAggregateFieldsForwarded = s.FSharpAggregateFieldsForwarded + 1L }))
            | None ->
                None
        | name, [Vreg aggregate; index]
            when hasFSharpArrayReadSemantics BuiltinMetadata.ArrayReadRawValue BuiltinMetadata.ArrayRawBounds name ->
            match ctx.TryGetAggregate aggregate with
            | Some fields ->
                let length = int64 fields.Length
                match ctx.AtomRange index with
                | Some range when rangeIsWithin 0L length range ->
                    Some(RewritePrim(
                        lowBuiltinLike ctx.Prim (fsharpArrayReadBuiltinName BuiltinMetadata.ArrayReadRawValue BuiltinMetadata.ArrayUncheckedBounds),
                        [Vreg aggregate; index],
                        fun s -> { s with FSharpArrayReadsUnchecked = s.FSharpArrayReadsUnchecked + 1L }))
                | _ ->
                    Some(RewritePrim(
                        lowBuiltinLike ctx.Prim (fsharpArrayReadBuiltinName BuiltinMetadata.ArrayReadRawValue BuiltinMetadata.ArrayKnownLengthBounds),
                        [Vreg aggregate; index; Lit length],
                        fun s -> { s with FSharpArrayReadsKnownLength = s.FSharpArrayReadsKnownLength + 1L }))
            | None ->
                None
        | name, [Vreg aggregate; index; Lit length]
            when length >= 0L
                 && hasFSharpArrayReadSemantics BuiltinMetadata.ArrayReadRawValue BuiltinMetadata.ArrayKnownLengthBounds name ->
            match ctx.TryGetAggregate aggregate, ctx.AtomRange index with
            | Some fields, Some range when int64 fields.Length = length && rangeIsWithin 0L length range ->
                Some(RewritePrim(
                    lowBuiltinLike ctx.Prim (fsharpArrayReadBuiltinName BuiltinMetadata.ArrayReadRawValue BuiltinMetadata.ArrayUncheckedBounds),
                    [Vreg aggregate; index],
                    fun s -> { s with FSharpArrayReadsUnchecked = s.FSharpArrayReadsUnchecked + 1L }))
            | _ ->
                None
        | name, [Vreg aggregate; index]
            when hasFSharpByteArrayReadSemantics BuiltinMetadata.ByteArrayReadU8 BuiltinMetadata.ByteArrayRawBounds name ->
            match ctx.TryGetAggregate aggregate with
            | Some fields ->
                let length = int64 fields.Length
                match ctx.AtomRange index with
                | Some range when rangeIsWithin 0L length range ->
                    Some(RewritePrim(
                        lowBuiltinLike ctx.Prim (fsharpByteArrayReadBuiltinName BuiltinMetadata.ByteArrayReadU8 BuiltinMetadata.ByteArrayUncheckedBounds),
                        [Vreg aggregate; index],
                        fun s -> { s with FSharpArrayReadsUnchecked = s.FSharpArrayReadsUnchecked + 1L }))
                | _ ->
                    Some(RewritePrim(
                        lowBuiltinLike ctx.Prim (fsharpByteArrayReadBuiltinName BuiltinMetadata.ByteArrayReadU8 BuiltinMetadata.ByteArrayKnownLengthBounds),
                        [Vreg aggregate; index; Lit length],
                        fun s -> { s with FSharpArrayReadsKnownLength = s.FSharpArrayReadsKnownLength + 1L }))
            | None ->
                None
        | name, [Vreg aggregate; index; Lit length]
            when length >= 0L
                 && hasFSharpByteArrayReadSemantics BuiltinMetadata.ByteArrayReadU8 BuiltinMetadata.ByteArrayKnownLengthBounds name ->
            match ctx.TryGetAggregate aggregate, ctx.AtomRange index with
            | Some fields, Some range when int64 fields.Length = length && rangeIsWithin 0L length range ->
                Some(RewritePrim(
                    lowBuiltinLike ctx.Prim (fsharpByteArrayReadBuiltinName BuiltinMetadata.ByteArrayReadU8 BuiltinMetadata.ByteArrayUncheckedBounds),
                    [Vreg aggregate; index],
                    fun s -> { s with FSharpArrayReadsUnchecked = s.FSharpArrayReadsUnchecked + 1L }))
            | _ ->
                None
        | _ ->
            None

/// Builtin-specific rules consulted inside the generic LowIR CSE walk.
let cseBuiltinRules : CseBuiltinRule list =
    [ forwardFSharpAggregateCse ]
