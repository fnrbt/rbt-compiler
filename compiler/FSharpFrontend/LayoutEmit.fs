/// Shared HighLang emission for the typed FCS front-end (TypedLower.fs) and its emitters
/// (LayoutIntrinsics.fs). The point of keeping it in one place is the GC ROOT MASK:
/// aggregates are allocated by mask-carrying constructors (`fsharp_record_new:<N>:gc=<mask>`),
/// where bit i of the mask tells the collector to trace slot i. A wrong mask is not a wrong
/// answer, it is heap corruption that surfaces much later. Having exactly ONE derivation
/// (`aggregateSlotIsGcRoot` -> `fsharpAggregateRootMask` -> `fsharpAggregateCtorWithMask`)
/// makes it structurally impossible for two lowerings to drift apart on it.
module Rbt.Compiler.FSharpFrontend.LayoutEmit

open Js.IR
open Js.IR.Types
open Rbt.Compiler.FSharpFrontend.LayoutShapes

module HL = Js.IR.HighLang
module Ops = Js.FSharpBackend.Ops
module FieldOps = Js.FSharpBackend.FieldOps

// ---------------------------------------------------------------------------
// Literals and builtin wrappers
// ---------------------------------------------------------------------------

/// Tagged small integer.
let smi (value: int64) = (value <<< 3) ||| Js.IR.Types.Tag.Smi

let intLit value = HL.Lit(HL.LInt value)
let stringLit value = HL.Lit(HL.LString value)

let mutable private statedCounter = 0

/// `value` bound to a fresh identifier stating `kind`: for a call whose result its node does not
/// describe (a builtin that reads what its caller laid out, a closure or indirect call), the
/// front-end states what it knows the result is.
let statedAs (kind: ValueKind) (value: HL.Expr) : HL.Expr =
    statedCounter <- statedCounter + 1
    let id = Js.IR.Ident.src (sprintf "__stated_%d" statedCounter) |> Js.IR.Ident.withKind kind
    HL.Let([ id ], value, HL.Var id)

let call name args = HL.fsharpFrontendBuiltin name args
let fsharpBuiltin name args = HL.fsharpBuiltin name args
let javaScriptInteropBuiltin name args = HL.javaScriptFrontendBuiltin name args
/// A JS builtin called through the interop, whose result is a JS value (the JS calling convention)
/// that its metadata does not state: the front-end states it.
let javaScriptValueBuiltin name args = statedAs ValueKind.Value (javaScriptInteropBuiltin name args)
let sharedAbiBuiltin name args = HL.sharedAbiBuiltin name args
/// A call of a shared-ABI builtin whose result is a tagged value (a write's result, a Smi), bound to
/// an identifier stating so.
let sharedAbiValue name args = statedAs ValueKind.Value (HL.sharedAbiBuiltin name args)
let runtimeBuiltin name args = HL.runtimeBuiltin name args

let fsharpFieldGet op receiver index = FieldOps.fieldGet op receiver (intLit index)
let fsharpFieldSet op receiver index value = FieldOps.fieldSet op receiver (intLit index) value

// ---------------------------------------------------------------------------
// Hidden-slot access (inline-cache indices are allocated from one global counter)
// ---------------------------------------------------------------------------

let mutable hiddenSlotICNextIndex = -1L

let hiddenSlotGet obj slot =
    hiddenSlotICNextIndex <- hiddenSlotICNextIndex + 1L
    if hiddenSlotICNextIndex < 65536L then
        sharedAbiBuiltin "hidden_slot_get_ic" [ obj; intLit slot; intLit hiddenSlotICNextIndex ]
    else
        sharedAbiBuiltin "hidden_slot_get" [ obj; intLit slot ]

let hiddenSlotSet obj slot value =
    sharedAbiValue "hidden_slot_set" [ obj; intLit slot; value ]

// ---------------------------------------------------------------------------
// EXACT INTEGERS (typed front-end only).
//
// THE INVARIANT. The collector is a two-space copier; it rewrites every slot it scans whose
// value looks like a reference into the space being evacuated. So:
//
//   (1) a slot the collector SCANS holds only a heap reference, 0, or a value whose low three
//       bits are not 000 (an SMI / immediate, which the collector leaves alone);
//   (2) raw integer bits - an int of up to 32 bits, either half of an int64 or of an f64 - live
//       only in slots the collector SKIPS (mask bit clear), and a reference never does.
//
// Which slots are scanned: an aggregate slot whose mask bit is set (the mask is 32 bits wide, see
// `aggregateSlotOrder`); EVERY slot of a closure environment, of a ClosureConvert box and of a
// JS-array-backed collection (ResizeArray / Dictionary / HashSet / Stack); and anything typed
// `obj`.
//
// The representation that follows from it, per integer type and container:
//
//   <= 32 bits   record / union / class field, tuple / list / option / result / array element:
//                one RAW slot, mask bit clear. All 32 bits are the value; loads re-extend
//                (`narrowIntAfterRawLoad`).
//   64 bits      record / union / class field: TWO raw slots, low half first, mask bits clear
//                (the layout inline f64 fields already had).
//                tuple / list / option / result / array element: one SCANNED slot holding a
//                `scannedSlotInt` (below).
//   any width    ResizeArray / Dictionary / HashSet / Stack element: one scanned slot holding a
//                `scannedSlotInt`.
//   any width    closure capture, module-level value, `box`: the closure environment / module
//                record / `obj` slot holds a REFERENCE to a compact record with one of the
//                field layouts above (TypedLower: CAPTURES).
//
// `scannedSlotInt`: the SMI `(v <<< 3) ||| 1` when v fits in 29 signed bits, otherwise a
// reference to a two-slot aggregate with mask 0 holding the 64 bits raw. Either is something the
// collector may scan; small values cost no allocation. (`fsharp_float_box_raw` is NOT used for
// this: it turns the bit pattern of an integral double into an SMI, which a reader could not tell
// from a small integer.)
//
// HOW IT IS ENFORCED. There is one derivation of "is this slot a root" per aggregate, and the
// store / load conversions are written next to it and keyed on the same shape:
//
//   tuple / list / option / result / array   `aggregateSlotIsGcRoot` with
//                                             `aggregateSlotExprForShape` / `...LoadExprForShape`
//   record / union case / class / cell        `compactRecordFieldSlotRoots` with
//                                             `compactRecordFieldStoredValue` / `...FieldGet`,
//                                             the two-slot accessors, `aggregateSlotOrder`
//   every mask                                `fsharpAggregateRootMask`, which REFUSES a slot
//                                             list the 32-bit mask cannot express
//   JS-array-backed collections               `jsArrayStoreValue` / `jsArrayLoadValue`
//                                             (LayoutIntrinsics)
//
// A front-end that builds its aggregates through these cannot store a raw integer in a scanned
// slot or a reference in a skipped one. What they do not cover is the STACK: whether a value
// that is live across a safepoint is in the frame's root set is the backend's decision. Raw
// integer slots are therefore read with the field getters whose results the backend never roots
// (`rawIntSlotRead`), so an integer loaded from the heap does not become a root candidate.
// ---------------------------------------------------------------------------

let mutable private exactCounter = 0

let private exactIdent (prefix: string) =
    exactCounter <- exactCounter + 1
    Js.IR.Ident.src (sprintf "__exact_%s_%d" prefix exactCounter)

/// Is this a 64-bit integer shape?
let isInt64Shape shape =
    match shape with
    | IntValue(W64, _) -> true
    | _ -> false

/// Is a value of this shape raw integer bits (no heap reference, no tag)?
let isRawIntegerShape shape =
    match shape with
    | IntValue _
    | EnumValue _
    | CharValue -> true
    | _ -> false

let private signExtend32Expr expr = HL.Op(IShr W64, [ HL.Op(IShl W64, [ expr; intLit 32L ]); intLit 32L ])

/// A value read back from a raw 32-bit slot, in the representation locals use: 8- and 16-bit
/// integers are kept canonical (sign- or zero-extended to the register), 32-bit ones are only
/// ever read through their low 32 bits, and a load may have extended either way.
let narrowIntAfterRawLoad shape (raw: HL.Expr) =
    match shape with
    | IntValue(W8, Unsigned) -> HL.Op(IAnd W64, [ raw; intLit 0xFFL ])
    | IntValue(W8, Signed) -> HL.Op(IShr W64, [ HL.Op(IShl W64, [ raw; intLit 56L ]); intLit 56L ])
    | IntValue(W16, Unsigned)
    | CharValue -> HL.Op(IAnd W64, [ raw; intLit 0xFFFFL ])
    | IntValue(W16, Signed) -> HL.Op(IShr W64, [ HL.Op(IShl W64, [ raw; intLit 48L ]); intLit 48L ])
    | _ -> raw

/// The 64-bit pattern a `scannedSlotInt` carries for a value of this shape. 32-bit and narrower
/// values are sign-extended from 32 bits first, so that every value whose low 32 bits are a
/// small signed number takes the SMI path whatever the high half of its register held.
let private scannedSlotIntBits shape (value: HL.Expr) =
    match shape with
    | IntValue(W64, _) -> value
    | _ -> signExtend32Expr value

/// Raw integer -> the one word a SCANNED slot may hold for it (see the invariant above).
let scannedSlotIntStore shape (value: HL.Expr) : HL.Expr =
    let smiOf bits = HL.Op(IOr W64, [ HL.Op(IShl W64, [ bits; intLit 3L ]); intLit Js.IR.Types.Tag.Smi ])
    match shape with
    | CharValue
    | IntValue((W8 | W16), _) ->
        // Always fits: 16 bits of payload in a 29-bit SMI.
        smiOf (scannedSlotIntBits shape value)
    | _ ->
        let bitsId = exactIdent "int_bits"
        let bits = HL.Var bitsId
        HL.Let(
            [ bitsId ],
            scannedSlotIntBits shape value,
            HL.IfRawBool(
                // -2^28 <= bits < 2^28, as one unsigned comparison.
                HL.Op(ICmpU(W64, Lt), [ HL.Op(IAdd W64, [ bits; intLit 0x10000000L ]); intLit 0x20000000L ]),
                smiOf bits,
                HL.fsharpBuiltin "fsharp_tuple_new:gc=0" [ bits; HL.Op(IShrU W64, [ bits; intLit 32L ]) ]))

/// The inverse of `scannedSlotIntStore`.
let scannedSlotIntLoad shape (slotValue: HL.Expr) : HL.Expr =
    let smiValue word = HL.Op(IShr W64, [ signExtend32Expr word; intLit 3L ])
    // The slot is scanned: its word is a tagged value (a Smi or a reference to the halves).
    let wordId = exactIdent "int_word" |> Js.IR.Ident.withKind ValueKind.Value
    let word = HL.Var wordId
    match shape with
    | CharValue
    | IntValue((W8 | W16), _) -> HL.Let([ wordId ], slotValue, narrowIntAfterRawLoad shape (smiValue word))
    | _ ->
        // The halves are raw bits: read them with the getter whose result is never a root.
        let half index = FieldOps.fieldGet FieldOps.FSharpPrivateImmutableFieldGetSmi word (intLit index)
        HL.Let(
            [ wordId ],
            slotValue,
            HL.IfRawBool(
                HL.Op(ICmp(W64, Eq), [ HL.Op(IAnd W64, [ word; intLit 7L ]); intLit Js.IR.Types.Tag.Smi ]),
                smiValue word,
                HL.IfRawBool(
                    // A slot nobody has written yet (a freshly allocated array) holds 0.
                    HL.Op(ICmp(W64, Eq), [ word; intLit 0L ]),
                    intLit 0L,
                    HL.Op(
                        IOr W64,
                        [ HL.Op(IAnd W64, [ half 0L; intLit 0xFFFFFFFFL ])
                          HL.Op(IShl W64, [ half 1L; intLit 32L ]) ]))))

// ---------------------------------------------------------------------------
// THE GC ROOT MASK. One derivation, used by both front-ends.
// ---------------------------------------------------------------------------

/// Does a value of this shape need to be traced by the collector?
/// Scalars stored unboxed (ints, enums, chars, raw float bits) do not; everything that is a
/// heap reference does.
let shapeIsGcRoot =
    function
    | IntValue _
    | EnumValue _
    | CharValue
    | RawFloat64Value -> false
    | UnknownValue
    | FloatValue
    | StringValue
    | RecordValue _
    | GenericRecordValue _
    | AnonRecordValue _
    | UnionValue _
    | OptionValue _
    | ValueOptionValue _
    | ResultValue _
    | ChoiceValue _
    | LazyValue _
    | TupleValue _
    | ArrayValue _
    | Array2DValue _
    | SpanValue _
    | ReadOnlySpanValue _
    | MemoryValue _
    | ReadOnlyMemoryValue _
    | JsArrayValue _
    | ResizeArrayValue _
    | DictionaryValue _
    | HashSetValue _
    | StackValue _
    | StringBuilderValue
    | AssemblyValue
    | MemoryStreamValue
    | CompressionStreamValue
    | ResourceStreamValue
    | ClassValue _
    | ArrayBackedListValue _
    | ListValue _
    | MapValue
    | TypedMapValue _
    | TypedSetValue _
    | StaticStringMapValue _
    | FunctionValue _
    | RegexMatchCollectionValue
    | RegexGroupCollectionValue
    | RegexMatchValue
    | RegexGroupValue -> true

/// The kind of value (Js.IR.Types.ValueKind) a binder of this shape holds: a tagged value that may
/// be a heap reference, raw integer bits, or raw f64 bits. A binder (a parameter, a let, a
/// function definition's name for what it returns) states it where the front-end makes it.
let shapeValueKind shape =
    match shape with
    | RawFloat64Value -> ValueKind.Float
    | _ when shapeIsGcRoot shape -> ValueKind.Value
    | _ -> ValueKind.Int

/// `value` bound to a fresh identifier stating the kind of `shape` (`shapeValueKind`).
let statedShape shape (value: HL.Expr) : HL.Expr = statedAs (shapeValueKind shape) value

/// The shared-ABI string operations: a string, or for `str_eq` a tagged boolean - a JS value. The
/// runtime's tables do not state their results, so the F# code that calls them does.
let strConcat (left: HL.Expr) (right: HL.Expr) = statedAs ValueKind.Value (sharedAbiBuiltin "str_concat" [ left; right ])
let strFromCharCode (taggedCode: HL.Expr) = statedAs ValueKind.Value (sharedAbiBuiltin "str_fromCharCode" [ taggedCode ])
let strEq (left: HL.Expr) (right: HL.Expr) = statedAs ValueKind.Value (sharedAbiBuiltin "str_eq" [ left; right ])

/// Root-ness of a value once it is STORED IN AN AGGREGATE SLOT.
/// Note the RawFloat64Value case: raw float bits are not a root as a bare value, but they are
/// BOXED on the way into an aggregate slot, so the slot does hold a traceable reference.
let aggregateSlotIsGcRoot shape =
    match shape with
    | RawFloat64Value -> true
    // An int64 does not fit the 32-bit slot: the slot holds a `scannedSlotInt`.
    | IntValue(W64, _) -> true
    | _ -> shapeIsGcRoot shape

/// The kind of a binder that holds the BITS of an aggregate slot of this shape, copied from one
/// aggregate into another without being read as a value (a tree node's key and value slots): a
/// scanned slot holds a tagged value, a raw one raw integer bits. A binder of the value read from
/// a slot states `shapeValueKind`.
let aggregateSlotBitsKind shape =
    if aggregateSlotIsGcRoot shape then ValueKind.Value else ValueKind.Int

/// Pack per-field root flags into the mask: bit i is set iff slot i must be traced.
///
/// The mask the collector reads is 32 bits: slots 32 and up are scanned only when it is all
/// ones, which scans every slot. A slot list that cannot be said in those terms -
/// a reference at index 32 or above next to a raw slot, or 32 references followed by raw slots -
/// is an error HERE, in the one derivation, rather than a raw integer the collector rewrites or
/// a reference it never updates.
let fsharpAggregateRootMask (fieldIsRoot: bool list) =
    if fieldIsRoot.Length >= 32 then
        if List.forall id fieldIsRoot then 0xFFFFFFFFL
        else
            let low = fieldIsRoot |> List.truncate 32
            let high = fieldIsRoot |> List.skip 32
            if List.exists id high || List.forall id low then
                failwithf
                    "typed-lower: an aggregate of %d slots mixes references and raw scalars in a way the collector's 32-bit root mask cannot describe"
                    fieldIsRoot.Length
            low |> List.mapi (fun i isRoot -> if isRoot then 1L <<< i else 0L) |> List.fold (|||) 0L
    else
    fieldIsRoot
    |> List.mapi (fun i isRoot -> if isRoot then 1L <<< i else 0L)
    |> List.fold (|||) 0L

/// Append the mask to the constructor name, e.g. "fsharp_record_new:Box:gc=5".
let fsharpAggregateCtorWithMask ctorName fieldIsRoot =
    sprintf "%s:gc=%X" ctorName (fsharpAggregateRootMask fieldIsRoot)

// ---------------------------------------------------------------------------
// Aggregate constructors, keyed by NAME so both front-ends can reach them.
// (Program.fs keeps thin wrappers that pull the name/fields out of its syntax-derived
//  RecordShape/UnionShape; TypedLower gets them from FSharpEntity.)
// ---------------------------------------------------------------------------

let fsharpTupleNewWithMask elems fieldIsRoot =
    fsharpBuiltin (fsharpAggregateCtorWithMask "fsharp_tuple_new" fieldIsRoot) elems

let fsharpListConsWithMask head tail headIsRoot =
    fsharpBuiltin (fsharpAggregateCtorWithMask "fsharp_list_cons" [ headIsRoot; true ]) [ head; tail ]

let fsharpArrayNewWithMask elems fieldIsRoot =
    fsharpBuiltin (fsharpAggregateCtorWithMask "fsharp_array_new" fieldIsRoot) elems

/// Record allocation. `elems` are in declaration order; `fieldIsRoot` must line up with them.
let fsharpRecordNewNamed (recordName: string) elems fieldIsRoot =
    fsharpBuiltin (fsharpAggregateCtorWithMask (sprintf "fsharp_record_new:%s" recordName) fieldIsRoot) elems

/// A weak-key record (BuiltinMetadata.WeakKeyRecord): the first field is weak (0 once its referent
/// died at a collection) and the last belongs to the collector. Read and written as a record.
let fsharpWeakRecordNewNamed (recordName: string) elems fieldIsRoot =
    fsharpBuiltin (fsharpAggregateCtorWithMask (sprintf "fsharp_weak_record_new:%s" recordName) fieldIsRoot) elems

/// Union allocation. Slot 0 is ALWAYS the tag (never a root), case fields follow.
/// `elems` must already be (tag :: fields); `fieldIsRoot` is the per-FIELD list, without the tag.
let fsharpUnionNewNamed (unionName: string) (caseName: string) elems fieldIsRoot =
    fsharpBuiltin
        (fsharpAggregateCtorWithMask (sprintf "fsharp_union_new:%s:%s" unionName caseName) (false :: fieldIsRoot))
        elems

/// Packed (index-addressed) field read - how tuple elements are projected.
let fsharpPackedFieldGetUnchecked value index =
    fsharpFieldGet FieldOps.FSharpPrivateImmutableFieldGetUnchecked value index

// ---------------------------------------------------------------------------
// SLOT REPRESENTATION.
//
// A packed aggregate slot is a 32-bit JS value. Getting a value INTO a slot and back OUT
// again is a per-shape pair of transforms, and the two halves must agree or the value is
// silently corrupted:
//
//   int (signed)   SMI-tagged   (v <<< 3) ||| Tag.Smi     <-> arithmetic shift right 3
//   int (unsigned) raw          (compact records only)    <-> read back as-is
//   char / enum    raw                                    <-> raw
//   float (boxed)  heap ref                               <-> heap ref
//   float (raw)    boxed on the way in                    <-> unboxed on the way out
//   everything else                                       <-> heap ref, unchanged
//
// Tuples / lists / options / results / choices are the exception: their slots hold RAW ints
// (aggregateSlotExprForShape), because that is the representation the runtime builtins
// (fsharp_list_head, ...) and the intrinsic emitters already assume.
//
// Fields are in exact-integer form (see EXACT INTEGERS at the top of this file): no integer is
// SMI-tagged into a 29-bit field and no int64 is cut to a 32-bit slot.
// ---------------------------------------------------------------------------

let signExtend32 expr = HL.Op(IShr W64, [ HL.Op(IShl W64, [ expr; intLit 32L ]); intLit 32L ])
let signExtend16 expr = HL.Op(IShr W64, [ HL.Op(IShl W64, [ expr; intLit 48L ]); intLit 48L ])
let signExtend8 expr = HL.Op(IShr W64, [ HL.Op(IShl W64, [ expr; intLit 56L ]); intLit 56L ])
let zeroExtend32 expr = HL.Op(IAnd W64, [ expr; intLit 0xFFFFFFFFL ])
let zeroExtend16 expr = HL.Op(IAnd W64, [ expr; intLit 0xFFFFL ])
let zeroExtend8 expr = HL.Op(IAnd W64, [ expr; intLit 0xFFL ])

let coerceIntExpr targetWidth (value: HL.Expr) shape =
    match targetWidth, shape with
    | W64, IntValue(W32, Signed) -> signExtend32 value
    | W64, IntValue(W32, Unsigned) -> zeroExtend32 value
    | _ -> value

/// Narrow a W64 raw integer back into the representation of `targetShape`.
let convertIntegerRawToShape targetShape raw =
    match targetShape with
    | IntValue(W8, Unsigned) -> zeroExtend8 raw
    | IntValue(W8, Signed) -> signExtend8 raw
    | IntValue(W16, Unsigned) -> zeroExtend16 raw
    | IntValue(W16, Signed) -> signExtend16 raw
    | IntValue(W32, Unsigned) -> zeroExtend32 raw
    | IntValue(W32, Signed) -> signExtend32 raw
    | _ -> raw

let boxRawFloat64Bits expr = fsharpBuiltin "fsharp_float_box_raw" [ expr ]
let unboxRawFloat64Bits expr = fsharpBuiltin "fsharp_float_unbox_raw" [ expr ]

let fsharpIntToRawFloat64BitsExpr width sign expr =
    match width, sign with
    | W64, Unsigned ->
        // The conversion instruction is signed. A uint64 with its top bit set is converted as
        // 2 * float ((v >>> 1) ||| (v &&& 1)): halving keeps it in signed range, and or-ing the
        // lost bit back in keeps the rounding of the final doubling correct.
        let valueId = exactIdent "u64_to_float"
        let v = HL.Var valueId
        let toFloat bits = Ops.op(Ops.FSharpIntToFloat64(W64, false), [ bits ])
        let half = toFloat (HL.Op(IOr W64, [ HL.Op(IShrU W64, [ v; intLit 1L ]); HL.Op(IAnd W64, [ v; intLit 1L ]) ]))
        HL.Let(
            [ valueId ],
            expr,
            HL.IfRawBool(
                HL.Op(ICmp(W64, Ge), [ v; intLit 0L ]),
                toFloat v,
                Ops.op(Ops.FSharpFloatBinary Ops.FloatAdd, [ half; half ])))
    | _ ->
    Ops.op(Ops.FSharpIntToFloat64(width, sign = Unsigned), [ coerceIntExpr W64 expr (IntValue(width, sign)) ])

let fsharpValueToRawFloat64BitsExpr value = fsharpBuiltin "fsharp_float_from_value_raw" [ value ]

let rawFloat64BitsExprForShape shape expr =
    match shape with
    | RawFloat64Value -> expr
    | FloatValue -> unboxRawFloat64Bits expr
    | IntValue(width, sign) -> fsharpIntToRawFloat64BitsExpr width sign expr
    | CharValue -> Ops.op(Ops.FSharpIntToFloat64(W16, true), [ coerceIntExpr W64 expr CharValue ])
    | EnumValue _ -> Ops.op(Ops.FSharpIntToFloat64(W32, false), [ coerceIntExpr W64 expr shape ])
    | _ -> fsharpValueToRawFloat64BitsExpr expr

/// Value -> aggregate slot, for the RAW-int aggregates (tuple / list / option / result).
let aggregateSlotExprForShape shape expr =
    match shape with
    | RawFloat64Value -> boxRawFloat64Bits expr
    | IntValue(W64, _) -> scannedSlotIntStore shape expr
    | _ -> expr

/// A raw integer slot is read with the getter whose RESULT the backend never treats as a root
/// (`fsharp_private_immutable_field_get_smi`: a sign-extending 32-bit load). The shape-blind
/// packed getter the emitters use (`..._get_unchecked`) leaves the root question open, and a raw
/// integer that is live across a safepoint in a root slot is rewritten by the collector whenever
/// it happens to equal the offset of a young object. The getter is swapped HERE because this is
/// the one place every tuple / list / option slot read meets its shape.
let private rawIntSlotRead (slotRead: HL.Expr) =
    match slotRead with
    | FieldOps.FieldGet(FieldOps.FSharpPrivateImmutableFieldGetUnchecked, receiver, slot) ->
        FieldOps.fieldGet FieldOps.FSharpPrivateImmutableFieldGetSmi receiver slot
    | other -> other

/// A slot the collector scans holds a tagged value. The shape-blind packed getter does not say
/// so (it also reads raw slots), so its result is stated here, where the read meets its shape.
let scannedSlotRead (slotRead: HL.Expr) =
    match slotRead with
    | FieldOps.FieldGet(FieldOps.FSharpPrivateImmutableFieldGetUnchecked, _, _) -> statedAs ValueKind.Value slotRead
    | other -> other

/// Aggregate slot -> value, for the same family.
let aggregateSlotLoadExprForShape shape expr =
    match shape with
    | RawFloat64Value -> unboxRawFloat64Bits (scannedSlotRead expr)
    | IntValue(W64, _) -> scannedSlotIntLoad shape expr
    | IntValue _
    | CharValue
    | EnumValue _ -> narrowIntAfterRawLoad shape (rawIntSlotRead expr)
    | _ -> scannedSlotRead expr

let tagIntForHiddenSlot width sign value =
    let raw = coerceIntExpr W64 value (IntValue(width, sign))
    HL.Op(IOr W64, [ HL.Op(IShl W64, [ raw; intLit 3L ]); intLit Js.IR.Types.Tag.Smi ])

let untagIntFromHiddenSlot width sign value =
    let raw =
        match sign with
        | Signed -> HL.Op(IShr W64, [ value; intLit 3L ])
        | Unsigned -> HL.Op(IShrU W64, [ value; intLit 3L ])
    coerceIntExpr width raw (IntValue(width, sign))

/// The int64-index tagging used by the array/resize-array builtins.
let tagInt64ForHiddenSlot value = tagIntForHiddenSlot W64 Signed value

// ---------------------------------------------------------------------------
// Feature flags that select the packed-field instruction family. Default ON.
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// Packed (index-addressed) field access
// ---------------------------------------------------------------------------

// A JS-array-backed value the F# code holds (a String.Split result, a ResizeArray) is read and
// written through the F# names of the array operations, which are F#-domain builtins: the
// JavaScript-domain ones are refused by the F# semantic validation.
let arrayGetRaw arrayExpr indexExpr =
    call "fsharp_resize_array_get_index" [ arrayExpr; indexExpr ]

let arraySetRaw arrayExpr indexExpr valueExpr =
    call "fsharp_resize_array_set" [ arrayExpr; tagInt64ForHiddenSlot indexExpr; valueExpr ]

let fsharpPackedFieldGet value index =
    fsharpFieldGet FieldOps.FSharpPrivateImmutableFieldGetUnchecked value index

let fsharpPackedFieldGetSmi value index =
    fsharpFieldGet FieldOps.FSharpPrivateImmutableFieldGetSmi value index

let fsharpPackedFieldSet value index storedValue =
    fsharpFieldSet FieldOps.FSharpPrivateFieldSetUnchecked value index storedValue

// ---------------------------------------------------------------------------
// Compact unions (every ordinary F# DU) and F# lists.
// Slot 0 is the tag; case field i lives at packed slot i+1.
// ---------------------------------------------------------------------------

let compactUnionTag value =
    call "fsharp_private_union_tag" [ value ]

let compactUnionField value index = fsharpPackedFieldGet value (int64 index + 1L)

/// The empty list is the immediate 0, not a heap cell.
let listNilValue = intLit 0L

/// Cons from a head VALUE: applies the store-side slot conversion, and derives the mask bit from
/// the same shape. This is the form to use everywhere a real value is being pushed onto a list.
let listConsWithHeadShape head tail headShape =
    fsharpListConsWithMask (aggregateSlotExprForShape headShape head) tail (aggregateSlotIsGcRoot headShape)

/// Cons from head SLOT BITS that are ALREADY in slot representation -- e.g. bits read straight out
/// of another cons cell by `listHeadSlotForShape` and copied across without ever being inspected
/// (List.rev, @, List.concat...). The store-side conversion MUST NOT be applied a second time:
/// `aggregateSlotExprForShape RawFloat64Value` BOXES, so re-applying it would box an already-boxed
/// reference and hand back a "float" whose payload is a pointer. Root-ness still comes from the
/// one derivation, so the mask stays correct.
let listConsSlotBitsWithHeadShape headSlotBits tail headShape =
    fsharpListConsWithMask headSlotBits tail (aggregateSlotIsGcRoot headShape)

/// READ THE HEAD SLOT. The head slot's REPRESENTATION is chosen by `aggregateSlotIsGcRoot
/// headShape` -- the same derivation that builds the cons cell's GC mask -- so the read must be
/// chosen from that same bit, or the two silently drift apart:
///
///   root slot (heap reference)  -> `fsharp_list_head`. It validates the cell and chases
///       forwarding pointers on the LOADED VALUE, which a moved heap reference needs.
///
///   raw slot (int / char / enum) -> a plain packed load. `fsharp_list_head` MUST NOT be used
///       here: it interprets the loaded payload as a tagged JS value, so
///         * a raw payload of exactly 7 aliases `HeapTagI64.Forwarded` and is reported as an
///           invalid cell -- the getter then hands back its sentinel, 3; and
///         * a raw payload that is a nonzero multiple of 8 looks like an aligned heap pointer
///           and gets DEREFERENCED (heapBase + payload) to test for forwarding.
///       `[7]` read back as `3` is exactly the bug this pairing fixes.
///
/// `fsharp_private_immutable_field_get_unchecked` still chases forwarding on the CONS CELL
/// itself; it only omits the value-side interpretation, which is what a raw slot requires.
/// It is the same primitive record/tuple/union fields already use for their raw slots.
let private listHeadSlotRead headShape listValue =
    if aggregateSlotIsGcRoot headShape then call "fsharp_list_head" [ listValue ]
    else fsharpPackedFieldGetUnchecked listValue 0L

/// The head slot's bits, to copy into another cons cell as they are: what the slot holds is
/// stated (`aggregateSlotBitsKind`), as the packed getter of a raw slot does not say.
let listHeadSlotForShape headShape listValue =
    if aggregateSlotIsGcRoot headShape then listHeadSlotRead headShape listValue
    else statedAs (aggregateSlotBitsKind headShape) (listHeadSlotRead headShape listValue)

/// Head slot -> value, for a known element shape. Pairs the head slot read (the getter picked as
/// above) with `aggregateSlotLoadExprForShape` (which undoes the store-side conversion).
let listHeadValueForShape headShape listValue =
    aggregateSlotLoadExprForShape headShape (listHeadSlotRead headShape listValue)

/// Shape-unknown head read. `UnknownValue` is a GC root, so this is the checked getter --
/// i.e. exactly `listHeadSlotForShape UnknownValue`.
let listHeadUnchecked listValue = listHeadSlotForShape UnknownValue listValue

let listTailUnchecked listValue = call "fsharp_list_tail" [ listValue ]
let listIsEmptyRaw listValue = HL.Op(ICmp(W64, Eq), [ listValue; listNilValue ])
let listIsConsRaw listValue = HL.Op(ICmp(W64, Ne), [ listValue; listNilValue ])

// ---------------------------------------------------------------------------
// Length. Both front-ends need these and neither should own a private copy.
// ---------------------------------------------------------------------------

let fsharpStringScalarBoundsMode () = Js.FSharpBackend.BuiltinNames.StringUncheckedBounds

let fsharpStringLengthBuiltinName () =
    Js.FSharpBackend.BuiltinNames.fSharpStringLengthBuiltinName (fsharpStringScalarBoundsMode ())

let fsharpStringLengthValue value =
    call (fsharpStringLengthBuiltinName ()) [ value ]

let mutable private lengthCounter = 0

let private lengthIdent (prefix: string) =
    lengthCounter <- lengthCounter + 1
    Js.IR.Ident.src (sprintf "__layout_%s_%d" prefix lengthCounter)

/// The length of a cons list: walk the spine.
let lowerListLengthValue listValue =
    let sourceId = lengthIdent "list_len_source"
    let curId = lengthIdent "list_len_cur"
    let lenId = lengthIdent "list_len"
    let cur = HL.Var curId
    HL.Let(
        [ sourceId ],
        listValue,
        HL.Let(
            [ curId ],
            HL.Var sourceId,
            HL.Let(
                [ lenId ],
                intLit 0L,
                HL.Seq(
                    HL.rawBoolWhileLoop
                        (listIsConsRaw cur)
                        (HL.Seq(
                            HL.Set(lenId, HL.Op(IAdd W64, [ HL.Var lenId; intLit 1L ])),
                            HL.Set(curId, listTailUnchecked cur))),
                    HL.Var lenId))))

// ---------------------------------------------------------------------------
// Compact records (every ordinary F# record; the shared DomNode is the sole exception and
// stays on hidden slots). Fields are INDEX-addressed, in declaration order.
// ---------------------------------------------------------------------------

/// Unsigned int fields of a compact record are stored unboxed and untagged.
let compactRecordFieldStoresRaw fieldShape =
    match fieldShape with
    | IntValue(_, Unsigned) -> true
    | _ -> false

/// Every integer / enum / char field of a compact record, union case or class is ONE
/// raw 32-bit slot (a 64-bit integer is two - see `compactRecordFieldIsTwoSlot`), written with
/// the plain 32-bit store and read with a getter whose result the backend never roots.
let private exactRawIntField fieldShape = isRawIntegerShape fieldShape

/// Coerce a value of `valueShape` into the slot representation of a field of `fieldShape`.
let compactRecordFieldStoredValue fieldShape valueShape (valueExpr: HL.Expr) =
    if exactRawIntField fieldShape then valueExpr else
    match fieldShape with
    | FloatValue
    | RawFloat64Value ->
        match valueShape with
        | FloatValue -> valueExpr
        | _ -> boxRawFloat64Bits (rawFloat64BitsExprForShape valueShape valueExpr)
    | IntValue(width, Unsigned) -> coerceIntExpr W64 valueExpr (IntValue(width, Unsigned))
    | IntValue(width, sign) -> tagIntForHiddenSlot width sign valueExpr
    | _ -> valueExpr

/// The inverse of compactRecordFieldStoredValue.
let compactRecordFieldLoadedValue fieldShape (raw: HL.Expr) =
    match fieldShape with
    | IntValue(_, Unsigned) -> raw
    | IntValue(width, sign) -> untagIntFromHiddenSlot width sign raw
    | FloatValue
    | RawFloat64Value -> aggregateSlotLoadExprForShape fieldShape raw
    | _ -> raw

let compactRecordFieldGet fieldShape fieldIsMutable receiver index =
    if exactRawIntField fieldShape then
        let op =
            if fieldIsMutable then FieldOps.FSharpPrivateFieldGetSmiUnchecked
            else FieldOps.FSharpPrivateImmutableFieldGetSmi
        narrowIntAfterRawLoad fieldShape (fsharpFieldGet op receiver index)
    else
    let op =
        if compactRecordFieldStoresRaw fieldShape then
            FieldOps.FSharpPrivateImmutableFieldGet
        else
            match fieldShape with
            | IntValue _ ->
                if not fieldIsMutable then FieldOps.FSharpPrivateImmutableFieldGetSmi
                else FieldOps.FSharpPrivateFieldGetSmiUnchecked
            | _ ->
                if aggregateSlotIsGcRoot fieldShape then FieldOps.FSharpPrivateImmutableFieldGet
                else FieldOps.FSharpPrivateImmutableFieldGetUnchecked
    compactRecordFieldLoadedValue fieldShape (fsharpFieldGet op receiver index)

let compactRecordFieldSet fieldShape receiver index storedValue =
    if exactRawIntField fieldShape then
        fsharpFieldSet FieldOps.FSharpPrivateFieldSetSmiUnchecked receiver index storedValue
    else
    let op =
        if compactRecordFieldStoresRaw fieldShape then
            FieldOps.FSharpPrivateFieldSetUnchecked
        else
            match fieldShape with
            | IntValue _ ->
                FieldOps.FSharpPrivateFieldSetSmiUnchecked
            | _ -> FieldOps.FSharpPrivateFieldSetUnchecked
    fsharpFieldSet op receiver index storedValue

// ---------------------------------------------------------------------------
// INLINE f64 record slots (TYPED front-end only).
//
// A RawFloat64Value record field is stored as its 64 raw bits SPLIT across two adjacent 32-bit
// slots -- low half at slot i, high half at slot i+1 -- with NO heap number. The construction
// box alloc disappears, and every read becomes two raw slot loads + a recombine instead of a
// checked heap-reference load + a pointer-chase + an unbox.
//
// This is TYPED-ONLY by construction: only TypedLower.fs calls these helpers, and it has the
// exact per-monomorphisation field types, so the slot index of every field AFTER an inline
// float is computed from the concrete instantiation (Sides<float> lays Top at 0/1, Right at
// 2/3, ...; Sides<Border> lays Top at 0, Right at 1, ...) rather than guessed.
//
// Only RawFloat64Value is inlined. A tagged FloatValue field's consumers expect a heap-number
// reference, so inlining it would force a box on every read -- the opposite of the point.
// RawFloat64Value therefore also requires the raw-float intrinsics (already default-on).
// ---------------------------------------------------------------------------

/// Does a field of this shape take the inline two-slot raw-f64 representation?
let compactRecordFieldIsInlineFloat fieldShape =
    match fieldShape with
    | RawFloat64Value -> true
    | _ -> false

/// Does a field of this shape occupy TWO raw slots (low half, then high half)? An inline f64,
/// and a 64-bit integer.
let compactRecordFieldIsTwoSlot fieldShape =
    compactRecordFieldIsInlineFloat fieldShape || isInt64Shape fieldShape

/// The 64 bits a two-slot field stores for a value of `valueShape`.
let twoSlotFieldBits fieldShape valueShape (valueExpr: HL.Expr) =
    match fieldShape with
    | IntValue(W64, _) -> coerceIntExpr W64 valueExpr valueShape
    | _ -> rawFloat64BitsExprForShape valueShape valueExpr

/// Number of 32-bit slots a field of this shape occupies. Two-slot = 2, everything else = 1.
let compactRecordFieldSlotCount fieldShape =
    if compactRecordFieldIsTwoSlot fieldShape then 2 else 1

/// THE GC MASK, per slot, for one field -- in slot order. This is the ONE place the inline-f64
/// mask contribution is derived: an inline float contributes its TWO raw, NON-root slots; every
/// other shape contributes its single slot's root-ness from `aggregateSlotIsGcRoot`. A wrong bit
/// here would trace half a double as a pointer, so it stays welded to the store/load layout.
/// For a non-inline field this is exactly `[ aggregateSlotIsGcRoot fieldShape ]`, so a record
/// with no inline float produces a byte-for-byte identical mask.
let compactRecordFieldSlotRoots fieldShape =
    if compactRecordFieldIsTwoSlot fieldShape then [ false; false ]
    else [ aggregateSlotIsGcRoot fieldShape ]

let mutable private inlineF64Counter = 0

let private inlineF64Ident (prefix: string) =
    inlineF64Counter <- inlineF64Counter + 1
    Js.IR.Ident.src (sprintf "__inlf64_%s_%d" prefix inlineF64Counter)

/// Split raw f64 bits (a W64 value) into the two 32-bit slot values, low half first. The 32-bit
/// aggregate store truncates each register to its low half, so the low slot receives bits[0..31]
/// and the high slot receives bits[32..63]. `bitsExpr` MUST be duplication-safe (a Var/Lit) --
/// it is referenced twice -- which the callers guarantee by binding it first.
let inlineFloat64StoreSlots (bitsExpr: HL.Expr) : HL.Expr list =
    [ bitsExpr; HL.Op(IShrU W64, [ bitsExpr; intLit 32L ]) ]

/// Read an inline-f64 field back into raw f64 bits. `slot` is the LOW slot; the high half is at
/// slot+1. The unchecked getter zero-extends its 32-bit load into the register, so
/// `low ||| (high <<< 32)` reconstructs the 64 bits exactly (pairs with inlineFloat64StoreSlots).
/// The receiver is bound once so a compound receiver expression is not evaluated twice.
let compactRecordInlineFloatGet (receiver: HL.Expr) (slot: int64) =
    let recvId = inlineF64Ident "get_recv"
    let recv = HL.Var recvId
    // Each half is raw bits.
    let half slot = statedAs ValueKind.Int (fsharpPackedFieldGetUnchecked recv slot)
    HL.Let(
        [ recvId ],
        receiver,
        HL.Op(
            IOr W64,
            [ half slot
              HL.Op(IShl W64, [ half (slot + 1L); intLit 32L ]) ]))

// ---------------------------------------------------------------------------
// TWO-SLOT FIELDS in exact mode: an int64 field, and a `mutable` inline f64 field.
//
// The halves are raw bits, so in exact mode they are written with the plain 32-bit store (no
// write barrier: there is no reference to remember) and read with the getters whose result is
// never a root. A MUTABLE field must not be read with an "immutable" getter: the optimizer
// forwards an immutable read of a freshly built aggregate to the constructor's argument, whatever
// was stored since.
// ---------------------------------------------------------------------------

/// Read a two-slot field: `slot` is the low half.
let compactRecordTwoSlotGet fieldShape (fieldIsMutable: bool) (receiver: HL.Expr) (slot: int64) =
    if not fieldIsMutable && not (isInt64Shape fieldShape) then
        compactRecordInlineFloatGet receiver slot
    else
        let op =
            if fieldIsMutable then FieldOps.FSharpPrivateFieldGetSmiUnchecked
            else FieldOps.FSharpPrivateImmutableFieldGetSmi
        let recvId = inlineF64Ident "get2_recv"
        let recv = HL.Var recvId
        HL.Let(
            [ recvId ],
            receiver,
            HL.Op(
                IOr W64,
                [ HL.Op(IAnd W64, [ fsharpFieldGet op recv slot; intLit 0xFFFFFFFFL ])
                  HL.Op(IShl W64, [ fsharpFieldGet op recv (slot + 1L); intLit 32L ]) ]))

/// Write a two-slot field.
let compactRecordTwoSlotSet (receiver: HL.Expr) (slot: int64) (bitsExpr: HL.Expr) =
    let recvId = inlineF64Ident "set2_recv"
    let bitsId = inlineF64Ident "set2_bits" |> Js.IR.Ident.withKind ValueKind.Int
    let recv = HL.Var recvId
    let bits = HL.Var bitsId
    HL.Let(
        [ recvId ],
        receiver,
        HL.Let(
            [ bitsId ],
            bitsExpr,
            HL.Seq(
                fsharpFieldSet FieldOps.FSharpPrivateFieldSetSmiUnchecked recv slot bits,
                fsharpFieldSet FieldOps.FSharpPrivateFieldSetSmiUnchecked recv (slot + 1L) (HL.Op(IShrU W64, [ bits; intLit 32L ])))))

// ---------------------------------------------------------------------------
// SLOT ORDER, and the 32-bit mask.
//
// The collector's root mask is ONE 32-bit word per aggregate: bit i says "scan slot i", for
// slots 0..31 only. A slot at index 32 or above is never scanned - unless the mask is exactly
// 0xFFFFFFFF, which means "scan EVERY slot". So an aggregate of more than 32 slots is described
// exactly only if all of its reference slots sit below index 32 and the mask is not all ones.
// Declaration order does not guarantee that, so a wide aggregate is laid out one of two ways:
//
//   references first   when it has at most 31 of them: they take the low slots, the raw scalars
//                      follow, and the mask says exactly which is which;
//   every slot scanned otherwise (`Browser.Style.Style`: 154 references and 4 scalars). The
//                      mask is all ones, each field takes ONE slot, and a scalar field holds what
//                      a scanned slot may hold: a `scannedSlotInt` for an integer / enum / char,
//                      a boxed number for a float (`scannedField*` below).
//
// Before this, a record of more than 32 fields got whatever `1L <<< i` produced for its mask:
// past 64 fields the shift wraps, the text no longer parses as 32 bits, and the allocator fell
// back to "scan everything" - over raw integers.
// ---------------------------------------------------------------------------

/// Assign slots to `fields` (each with its shape), starting at `firstSlot` (1 for a union case:
/// slot 0 is the tag). Returns each field with its first slot, in the order given; the per-slot
/// root flags in SLOT order (from `firstSlot` on); and whether the aggregate is in the
/// every-slot-scanned layout.
let aggregateSlotOrder (firstSlot: int) (fields: ('F * ValueShape) list) : (int * 'F * ValueShape) list * bool list * bool =
    let roots shape = compactRecordFieldSlotRoots shape
    let total = firstSlot + (fields |> List.sumBy (fun (_, s) -> compactRecordFieldSlotCount s))
    let inOrder (order: ('F * ValueShape) list) =
        let placed, _ =
            order |> List.mapFold (fun slot (f, shape) -> (slot, f, shape), slot + compactRecordFieldSlotCount shape) firstSlot
        placed, (order |> List.collect (fun (_, s) -> roots s))
    if total <= 32 then
        let placed, slotRoots = inOrder fields
        placed, slotRoots, false
    else
        let isRef (_, shape) = roots shape = [ true ]
        let indexed = fields |> List.mapi (fun i field -> i, field)
        let refs, raws = indexed |> List.partition (fun (_, field) -> isRef field)
        if raws.IsEmpty then
            // Every slot is a reference: the all-ones mask says exactly that.
            let placed, slotRoots = inOrder fields
            placed, slotRoots, false
        elif firstSlot + refs.Length > 31 then
            let placed = fields |> List.mapi (fun i (f, shape) -> firstSlot + i, f, shape)
            placed, List.replicate fields.Length true, true
        else
            let order = refs @ raws
            let placed, slotRoots = inOrder (order |> List.map snd)
            // Hand the fields back in the caller's order.
            let slotOfIndex = List.zip (order |> List.map fst) placed |> Map.ofList
            (fields |> List.mapi (fun i _ -> slotOfIndex[i])), slotRoots, false

/// A field value as its slot holds it in the every-slot-scanned layout.
let scannedFieldStoredValue fieldShape valueShape (valueExpr: HL.Expr) =
    if isRawIntegerShape fieldShape then scannedSlotIntStore fieldShape valueExpr
    else compactRecordFieldStoredValue fieldShape valueShape valueExpr

/// Read a field in the every-slot-scanned layout.
let scannedFieldGet fieldShape (receiver: HL.Expr) (slot: int64) =
    let word = fsharpFieldGet FieldOps.FSharpPrivateImmutableFieldGet receiver slot
    if isRawIntegerShape fieldShape then scannedSlotIntLoad fieldShape word
    else compactRecordFieldLoadedValue fieldShape word

/// Write a field in the every-slot-scanned layout (`storedValue` from `scannedFieldStoredValue`).
/// The store carries the write barrier: the slot may now hold a reference.
let scannedFieldSet (receiver: HL.Expr) (slot: int64) (storedValue: HL.Expr) =
    fsharpFieldSet FieldOps.FSharpPrivateFieldSetUnchecked receiver slot storedValue

// ---------------------------------------------------------------------------
// SLOTTED TUPLES, ANONYMOUS RECORDS, OPTIONS, AND COLLECTION NODES
//
// Tuples, anonymous records, options and value options inline 2-slot `RawFloat64Value` and
// `IntValue(W64, _)` across two adjacent 32-bit raw slots (low half, then high half) using the
// same `aggregateSlotOrder` and `compactRecordTwoSlotGet` primitives as records and unions.
// ---------------------------------------------------------------------------

let private isVarOrLit = function
    | HL.Var _ | HL.Lit _ -> true
    | _ -> false

/// Construct a tuple / anonymous record from elements in declaration order, inlining 2-slot
/// `RawFloat64Value` and `IntValue(W64, _)` across two raw slots unless the aggregate exceeds
/// the 32-bit mask capacity and falls back to the every-slot-scanned layout.
let slottedTupleNew (elemShapes: ValueShape list) (elems: HL.Expr list) : HL.Expr =
    if elemShapes.Length <> elems.Length then
        failwithf "typed-lower: tuple slot count mismatch (%d shapes vs %d elems)" elemShapes.Length elems.Length
    let fields = elemShapes |> List.mapi (fun i shape -> i, shape)
    let placed, slotRoots, scanned = aggregateSlotOrder 0 fields
    let reordered =
        placed
        |> List.map (fun (slot, _, _) -> slot)
        |> fun slots -> slots <> List.sort slots
    if not scanned && not reordered && not (List.exists compactRecordFieldIsTwoSlot elemShapes) then
        fsharpTupleNewWithMask (List.map2 aggregateSlotExprForShape elemShapes elems) slotRoots
    else
        let boundElems =
            List.map2 (fun elemShape elem ->
                let needsBind =
                    if reordered then
                        match elem with HL.Lit _ -> false | _ -> true
                    elif not scanned && compactRecordFieldIsTwoSlot elemShape then
                        not (isVarOrLit elem)
                    else
                        false
                if needsBind then
                    let id = inlineF64Ident "tup" |> Js.IR.Ident.withKind (shapeValueKind elemShape)
                    Some id, HL.Var id, elem
                else
                    None, elem, elem) elemShapes elems
            |> Array.ofList
        let slotArgs =
            placed
            |> List.sortBy (fun (slot, _, _) -> slot)
            |> List.collect (fun (_, i, elemShape) ->
                let _, expr, _ = boundElems[i]
                if scanned then
                    [ scannedFieldStoredValue elemShape elemShape expr ]
                elif compactRecordFieldIsTwoSlot elemShape then
                    inlineFloat64StoreSlots (twoSlotFieldBits elemShape elemShape expr)
                else
                    [ aggregateSlotExprForShape elemShape expr ])
        let ctor = fsharpTupleNewWithMask slotArgs slotRoots
        Array.foldBack (fun (idOpt, _, rhs) acc ->
            match idOpt with
            | Some id -> HL.Let([ id ], rhs, acc)
            | None -> acc) boundElems ctor

/// Read element `index` of a tuple / anonymous record built by `slottedTupleNew`.
let slottedTupleGet (elemShapes: ValueShape list) (receiver: HL.Expr) (index: int) : HL.Expr =
    let fields = elemShapes |> List.mapi (fun i shape -> i, shape)
    let placed, _, scanned = aggregateSlotOrder 0 fields
    let slot, _, elemShape = placed[index]
    if scanned then
        scannedFieldGet elemShape receiver (int64 slot)
    elif compactRecordFieldIsTwoSlot elemShape then
        compactRecordTwoSlotGet elemShape false receiver (int64 slot)
    else
        aggregateSlotLoadExprForShape elemShape (fsharpPackedFieldGetUnchecked receiver (int64 slot))

/// Construct `Some value` / `ValueSome value`, inlining 2-slot `RawFloat64Value` and
/// `IntValue(W64, _)` across slots 1 and 2 with mask `gc=0`.
let slottedOptionSome (elemShape: ValueShape) (value: HL.Expr) : HL.Expr =
    if compactRecordFieldIsTwoSlot elemShape then
        let build bitsExpr =
            fsharpUnionNewNamed
                "__FSharpOption"
                "Some"
                (intLit (smi 1L) :: inlineFloat64StoreSlots (twoSlotFieldBits elemShape elemShape bitsExpr))
                [ false; false ]
        if isVarOrLit value then
            build value
        else
            let id = inlineF64Ident "opt" |> Js.IR.Ident.withKind (shapeValueKind elemShape)
            HL.Let([ id ], value, build (HL.Var id))
    else
        fsharpUnionNewNamed
            "__FSharpOption"
            "Some"
            [ intLit (smi 1L); aggregateSlotExprForShape elemShape value ]
            [ aggregateSlotIsGcRoot elemShape ]

/// Read the payload of a `Some` / `ValueSome` value built by `slottedOptionSome`.
let slottedOptionGet (elemShape: ValueShape) (receiver: HL.Expr) : HL.Expr =
    if compactRecordFieldIsTwoSlot elemShape then
        compactRecordTwoSlotGet elemShape false receiver 1L
    elif not (aggregateSlotIsGcRoot elemShape) then
        let raw = fsharpFieldGet FieldOps.FSharpPrivateImmutableFieldGetSmi receiver 1L
        match elemShape with
        | IntValue(W32, Unsigned) -> HL.Op(IAnd W64, [ raw; intLit 0xFFFFFFFFL ])
        | _ -> narrowIntAfterRawLoad elemShape raw
    else
        aggregateSlotLoadExprForShape elemShape (compactUnionField receiver 0)

/// AVL node layout: [key (1-2); value (1-2); left; right; height; size], matching TupleValue [keyShape; valueShape].
let avlNodePayloadSlots keyShape valueShape =
    compactRecordFieldSlotCount keyShape + compactRecordFieldSlotCount valueShape
let avlNodeLeftSlot keyShape valueShape = int64 (avlNodePayloadSlots keyShape valueShape)
let avlNodeRightSlot keyShape valueShape = avlNodeLeftSlot keyShape valueShape + 1L
let avlNodeHeightSlot keyShape valueShape = avlNodeLeftSlot keyShape valueShape + 2L
let avlNodeSizeSlot keyShape valueShape = avlNodeLeftSlot keyShape valueShape + 3L

/// Hash-table entry layout: [key (1-2); value (1-2); hash; next; index], matching TupleValue [keyShape; valueShape].
let hashEntryPayloadSlots keyShape valueShape =
    compactRecordFieldSlotCount keyShape + compactRecordFieldSlotCount valueShape
let hashEntryHashSlot keyShape valueShape = int64 (hashEntryPayloadSlots keyShape valueShape)
let hashEntryNextSlot keyShape valueShape = hashEntryHashSlot keyShape valueShape + 1L
let hashEntryIndexSlot keyShape valueShape = hashEntryHashSlot keyShape valueShape + 2L

// ---------------------------------------------------------------------------
// Runtime errors as exception values (exact mode).
// ---------------------------------------------------------------------------

/// The value an emitter in LayoutIntrinsics throws for a runtime error. The typed front-end's
/// exceptions are a two-field record [type chain; message] (TypedLower: EXCEPTION VALUES), so
/// that a handler can test the type and read the message; a runtime error is the same thing.
let runtimeExceptionValue (typeChain: string) (message: string) : HL.Expr =
    fsharpRecordNewNamed "__FSharpExn" [ stringLit typeChain; stringLit message ] [ true; true ]
