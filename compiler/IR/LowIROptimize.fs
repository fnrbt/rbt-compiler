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

let emptyStats = {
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

let addStats a b = {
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

// ============================================================================
// Language-pack extension points
//
// The generic optimizer below knows nothing about any front-end. A front-end
// that wants more supplies it through Js.IR.Backend.install (compiler/Backend.fs),
// which fills these in. With nothing installed the lists are empty and the
// rule switches are off: that is the configuration the JS engine runs.
// ============================================================================

/// A whole-function LowIR pass supplied by a language pack.
type FunctionPass = {
    Name: string
    Run: Expr -> Expr * OptimizeStats
}

/// Pack passes run, in list order, on each function body before the generic CSE.
let mutable packPassesBeforeCse : FunctionPass list = []

/// Pack passes run, in list order, on each function body right after the generic CSE.
let mutable packPassesAfterCse : FunctionPass list = []

/// Inclusive integer interval tracked by CSE range propagation and pack CSE rules.
type IntRange = {
    Min: int64
    Max: int64
}

let rangeIsWithin lower upper (range: IntRange) =
    range.Min >= lower && range.Max < upper

type CseBuiltinRewrite =
    | ForwardAtom of replacement: Atom * updateStats: (OptimizeStats -> OptimizeStats)
    | RewritePrim of prim: Primop * args: Atom list * updateStats: (OptimizeStats -> OptimizeStats)

type CseBuiltinContext = {
    BuiltinName: string
    Prim: Primop
    Args: Atom list
    TryGetAggregate: VReg -> Atom array option
    AtomRange: Atom -> IntRange option
}

type CseBuiltinRule = CseBuiltinContext -> CseBuiltinRewrite option

/// Rewrite rules that live inside the generic CSE walk (they share its alias,
/// range and effect state) and so cannot be lifted out as whole passes. They
/// only act on pack-specific IR, and are supplied by the pack that emits it.
type PackRules = {
    /// Rules consulted on `LetPrim` builtin calls during the generic CSE walk.
    CseBuiltinRules: CseBuiltinRule list
}

let mutable packRules : PackRules = { CseBuiltinRules = [] }

[<Struct>]
type private ScopedChange<'K, 'V when 'K: equality> =
    | Entry of key: 'K * previous: 'V voption
    | Reset of entries: System.Collections.Generic.Dictionary<'K, 'V>
             * reverse: System.Collections.Generic.Dictionary<VReg, System.Collections.Generic.HashSet<'K>>

/// A clear inside a branch with at most this many entries records them
/// one by one instead of swapping in fresh tables.
[<Literal>]
let private scopedClearRecordLimit = 16

// A branch reads its parent's facts and records only writes made in that arm.
// Rolling the arm back restores exactly the incoming environment; no dictionary
// is cloned just because a branch was encountered.
type private ScopedDictionary<'K, 'V when 'K: equality>
    (dependencies: 'K -> 'V -> (VReg -> unit) -> unit) as this =
    let mutable data = System.Collections.Generic.Dictionary<'K, 'V>()
    let mutable reverse = System.Collections.Generic.Dictionary<VReg, System.Collections.Generic.HashSet<'K>>()
    let changes = ResizeArray<ScopedChange<'K, 'V>>()
    let mutable depth = 0
    // Emptied reverse sets are kept for reuse: facts are added and dropped at
    // every binding, and a scoped clear and its rollback re-add them.
    // Both made on first use: most instances (one per label body) never need them.
    let mutable spareKeySets : System.Collections.Generic.Stack<System.Collections.Generic.HashSet<'K>> = null
    let mutable invalidateScratch : System.Collections.Generic.List<'K> = null
    let spare (keys: System.Collections.Generic.HashSet<'K>) =
        if isNull spareKeySets then spareKeySets <- System.Collections.Generic.Stack()
        spareKeySets.Push keys
    let addDependency key v =
        match reverse.TryGetValue v with
        | true, keys -> keys.Add key |> ignore
        | false, _ ->
            let keys =
                if not (isNull spareKeySets) && spareKeySets.Count <> 0 then spareKeySets.Pop()
                else System.Collections.Generic.HashSet<'K>()
            keys.Add key |> ignore
            reverse.[v] <- keys
    let removeDependency key v =
        match reverse.TryGetValue v with
        | true, keys ->
            keys.Remove key |> ignore
            if keys.Count = 0 then
                reverse.Remove v |> ignore
                spare keys
        | false, _ -> ()
    // The key the dependency visitors below act for; `dependencies` calls them
    // synchronously, so one pair of visitors serves every key (no closure per fact).
    let mutable dependencyKey = Unchecked.defaultof<'K>
    let addDependencyOfKey = fun v -> addDependency dependencyKey v
    let removeDependencyOfKey = fun v -> removeDependency dependencyKey v
    let setRaw key value =
        dependencyKey <- key
        match data.TryGetValue key with
        | true, old -> dependencies key old removeDependencyOfKey
        | false, _ -> ()
        data.[key] <- value
        dependencies key value addDependencyOfKey
        dependencyKey <- Unchecked.defaultof<'K>
    let removeRaw key =
        match data.TryGetValue key with
        | true, old ->
            dependencyKey <- key
            dependencies key old removeDependencyOfKey
            dependencyKey <- Unchecked.defaultof<'K>
            data.Remove key |> ignore
        | false, _ -> ()
    member _.Data = data
    member _.Checkpoint() =
        depth <- depth + 1
        changes.Count
    member _.Rollback(mark) =
        for i = changes.Count - 1 downto mark do
            match changes.[i] with
            | Entry(key, previous) ->
                match previous with
                | ValueSome value -> setRaw key value
                | ValueNone -> removeRaw key
            | Reset(previousData, previousReverse) ->
                data <- previousData
                reverse <- previousReverse
        changes.RemoveRange(mark, changes.Count - mark)
        depth <- depth - 1
    member _.Set(key, value) =
        if depth <> 0 then
            let previous =
                match data.TryGetValue key with true, old -> ValueSome old | false, _ -> ValueNone
            changes.Add(Entry(key, previous))
        setRaw key value
    member _.Remove(key) =
        match data.TryGetValue key with
        | true, old ->
            if depth <> 0 then changes.Add(Entry(key, ValueSome old))
            removeRaw key
        | false, _ -> ()
    member _.Clear() =
        if depth <> 0 && data.Count = 0 then
            // Nothing to restore and nothing to clear: effects in a branch mostly
            // find the effect facts already empty.
            ()
        elif depth <> 0 && data.Count <= scopedClearRecordLimit then
            // Record the few live entries; rollback re-adds them. Cheaper than
            // two fresh tables per clear.
            for entry in data do
                changes.Add(Entry(entry.Key, ValueSome entry.Value))
            for keys in reverse.Values do
                keys.Clear()
                spare keys
            data.Clear()
            reverse.Clear()
        elif depth <> 0 then
            changes.Add(Reset(data, reverse))
            data <- System.Collections.Generic.Dictionary<'K, 'V>()
            reverse <- System.Collections.Generic.Dictionary<VReg, System.Collections.Generic.HashSet<'K>>()
        else
            data.Clear()
            reverse.Clear()
    member _.Invalidate(v) =
        match reverse.TryGetValue v with
        | true, keys ->
            // Removing a fact edits its reverse set. Snapshot only the affected
            // keys, never the entire live fact table.
            if isNull invalidateScratch then invalidateScratch <- System.Collections.Generic.List()
            invalidateScratch.Clear()
            invalidateScratch.AddRange keys
            for key in invalidateScratch do this.Remove key
            invalidateScratch.Clear()
        | false, _ -> ()

let private atomUses = function
    | Lit _ -> Set.empty
    | Vreg v -> Set.singleton v.Id

let private tryRawBoolLiteral =
    function
    | 0L -> Some false
    | 1L -> Some true
    | _ -> None

let private tryTaggedBoolLiteral =
    function
    | n when n = Tag.False -> Some false
    | n when n = Tag.True -> Some true
    | _ -> None

let private rebuildCase raw cond thn els =
    if raw then CaseRawBool(cond, thn, els) else CaseTaggedBool(cond, thn, els)

// Equal to the union of atomUses, without a singleton set and a union per atom.
let private atomsUse atoms =
    atoms |> List.fold (fun (acc: Set<int>) atom ->
        match atom with
        | Lit _ -> acc
        | Vreg v -> if acc.Contains v.Id then acc else acc.Add v.Id) Set.empty

let private purePrimitiveCanDrop = function
    | LowOp op -> Op.isTotal op
    | LowIntrinsic(IClz _ | ICtz _ | IPopcnt _ | IRotl _ | IRotr _) -> true
    | _ ->
        false

let private pureCseBuiltin (name: string) =
    BuiltinMetadata.isLowIrCseBuiltinName name

// Strictly immutable, non-root reads whose value never changes across effects or moving GC.
// Kept local to LowIROptimize.fs so BuiltinMetadata.PackBuiltinFacts stays unchanged.
// CRITICAL:
// - Excludes "fsharp_private_immutable_field_get*" (LayoutEmit.fs ignores fieldIsMutable
//   and TypedLower.fs slotBitsOf reads GC-cleared weak slots with them).
// - Excludes "fsharp_list_head" / "fsharp_list_tail" (ResultIsRoot: avoid extending
//   heap-reference live ranges across GC safepoints).
// - Excludes all LowOp _ (QuoteLang lowers toAbsolute/absPtr = offset + heapBase and
//   zext32To64 to LowOp; keeping them across GC safepoints or MultiLabel reuses stale
//   from-space pointers under JS_GC_POISON=2 -> SIGSEGV RC=139).
let private pureImmutableCseBuiltin (name: string) =
    match name with
    | "str_eq"
    | "fsharp_array_len_smi"
    | "fsharp_byte_array_len_smi"
    | "fsharp_char_is_css_ident_char_ascii"
    | "fsharp_char_is_css_ident_start_ascii"
    | "fsharp_char_is_digit_ascii"
    | "fsharp_char_is_hex_digit_ascii"
    | "fsharp_char_is_html_attr_name_ascii"
    | "fsharp_char_is_html_ident_char_ascii"
    | "fsharp_char_is_html_ident_start_ascii"
    | "fsharp_char_is_letter_ascii"
    | "fsharp_char_is_letter_or_digit_ascii"
    | "fsharp_char_is_whitespace_ascii"
    | "fsharp_private_union_tag"
    | "fsharp_string_ends_with_lit"
    | "fsharp_string_ends_with_lower_lit"
    | "fsharp_string_eq_lit"
    | "fsharp_string_eq_lit_value"
    | "fsharp_string_eq_lower_lit"
    | "fsharp_string_index_of_char"
    | "fsharp_string_length_unchecked_value"
    | "fsharp_string_length_value"
    | "fsharp_string_starts_with_lit"
    | "fsharp_string_starts_with_lower_lit"
    | "fsharp_union_tag"
    | "fsharp_string_char_code_at"
    | "fsharp_string_char_code_at_unchecked"
    | "fsharp_string_hash"
    | "fsharp_string_compare_ordinal"
    | "fsharp_string_equals"
    | "fsharp_string_ends_with"
    | "fsharp_string_starts_with"
    | "fsharp_ucd_data_length" -> true
    | _ -> false

let private purePrimitiveCanCse = function
    | LowOp _ as prim -> purePrimitiveCanDrop prim
    | LowIntrinsic _
    | LowJsOp _ -> false
    | prim ->
        match primopBuiltinName prim with
        | Some name -> pureCseBuiltin name
        | None -> false

let private purePrimitiveIsImmutable = function
    | LowOp _
    | LowIntrinsic _
    | LowJsOp _ -> false
    | prim ->
        match primopBuiltinName prim with
        | Some name -> pureImmutableCseBuiltin name
        | None -> false

let private primitivePreservesLocalFacts = function
    | LowOp _ -> true
    | _ -> false

[<Struct>]
type private FactVisit =
    | CheckFacts of node: Expr
    | CheckFactBlocks of remaining: (string * VReg list * Expr) list
    | FinishFactGroup of group: Expr

// CSE asks again about each nested group when it reaches that group. Cache
// only groups, by identity, and stop at the first invalidating instruction.
let private exprPreservesLocalFacts (groups: System.Collections.Generic.Dictionary<Expr, bool>) expr =
    let work = System.Collections.Generic.Stack<FactVisit>()
    let mutable preserves = true
    work.Push(CheckFacts expr)
    while preserves && work.Count <> 0 do
        match work.Pop() with
        | FinishFactGroup group -> groups.[group] <- true
        | CheckFactBlocks [] -> ()
        | CheckFactBlocks ((_, _, body) :: rest) ->
            if not rest.IsEmpty then work.Push(CheckFactBlocks rest)
            work.Push(CheckFacts body)
        | CheckFacts node ->
            match node with
            | LetPrim(_, prim, _, body) when purePrimitiveCanCse prim || primitivePreservesLocalFacts prim ->
                work.Push(CheckFacts body)
            | LetAtom(_, _, body) | Label(_, body) | PushCatch(_, body) | PopCatch body ->
                work.Push(CheckFacts body)
            | CaseTaggedBool(_, thn, els) | CaseRawBool(_, thn, els) ->
                work.Push(CheckFacts els)
                work.Push(CheckFacts thn)
            | MultiLabel blocks ->
                match groups.TryGetValue node with
                | true, value -> preserves <- value
                | false, _ ->
                    work.Push(FinishFactGroup node)
                    work.Push(CheckFactBlocks blocks)
            | Return _ | Goto _ | GotoArgs _ -> ()
            | _ -> preserves <- false
    if not preserves then
        for pending in work do
            match pending with
            | FinishFactGroup group -> groups.[group] <- false
            | _ -> ()
    preserves

[<Literal>]
let private closureFuncIdxOffset = 4L

[<Literal>]
let private closureCapturesOffset = 20L

type private ClosureRecordInfo = {
    Func: string
    Slots: Atom array
}

[<Struct>]
type private ClosureDispatchStage =
    | DispatchFuncIdx of funcIdxInfo: ClosureRecordInfo
    | DispatchMaskedIdx of maskedInfo: ClosureRecordInfo
    | DispatchTableEntry of entryInfo: ClosureRecordInfo
    | DispatchFuncPtr of ptrInfo: ClosureRecordInfo

type private PrimitiveCseKey = {
    Prim: Primop
    Args: Atom list
}

let private newAliasFacts () =
    ScopedDictionary<VReg, Atom>(fun _ atom visit ->
        match atom with Vreg v -> visit v | Lit _ -> ())

let private newCseFacts () =
    ScopedDictionary<PrimitiveCseKey, VReg>(fun key value visit ->
        visit value
        for atom in key.Args do
            match atom with Vreg v -> visit v | Lit _ -> ())

let private newAggregateFacts () =
    ScopedDictionary<VReg, Atom array>(fun _ fields visit ->
        for atom in fields do
            match atom with Vreg v -> visit v | Lit _ -> ())

let private newClosureFacts () =
    ScopedDictionary<VReg, ClosureRecordInfo>(fun _ info visit ->
        for atom in info.Slots do
            match atom with Vreg v -> visit v | Lit _ -> ())

let private newClosureDispatchFacts () =
    ScopedDictionary<VReg, ClosureDispatchStage>(fun _ _ _ -> ())

let private newRangeFacts () =
    ScopedDictionary<VReg, IntRange>(fun _ _ _ -> ())

let private exactRange n = { Min = n; Max = n }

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


let private atomRange (ranges: System.Collections.Generic.Dictionary<VReg, IntRange>) =
    function
    | Lit n -> Some(exactRange n)
    | Vreg v ->
        match ranges.TryGetValue v with
        | true, range -> Some range
        | false, _ -> None

let private bindRange (ranges: ScopedDictionary<VReg, IntRange>) v range =
    match range with
    | Some r -> ranges.Set(v, r)
    | None -> ranges.Remove v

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
    | IAnd W64, [_; Some b], _ when b.Min = b.Max && b.Min >= 0L ->
        Some { Min = 0L; Max = b.Max }
    | IAnd W64, [Some a; _], _ when a.Min = a.Max && a.Min >= 0L ->
        Some { Min = 0L; Max = a.Max }
    | IShl W64, _, _ ->
        exactBinary (fun a b ->
            if b >= 0L && b < 64L then Some(a <<< int b) else None)
    | IShr W64, _, [_; Some shift] ->
        match exactBinary (fun a b ->
            if b >= 0L && b < 64L then Some(a >>> int b) else None) with
        | Some _ as exact -> exact
        | None when shift >= 32L && shift < 64L ->
            let bits = 63 - int shift
            Some { Min = -(1L <<< bits); Max = (1L <<< bits) - 1L }
        | None -> None
    | IShr W64, _, _ ->
        exactBinary (fun a b ->
            if b >= 0L && b < 64L then Some(a >>> int b) else None)
    | IShrU W64, _, [_; Some shift] ->
        match exactBinary (fun a b ->
            if b >= 0L && b < 64L then Some(int64 (uint64 a >>> int b)) else None) with
        | Some _ as exact -> exact
        | None when shift >= 1L && shift < 64L ->
            Some { Min = 0L; Max = int64 (System.UInt64.MaxValue >>> int shift) }
        | None -> None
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

let private comparisonRange = Some { Min = 0L; Max = 1L }

let private tryInferRange ranges prim args =
    match prim with
    | LowOp(ICmp _ | ICmpU _) -> comparisonRange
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
        | Some range when range.Min >= int64 System.Int32.MinValue && range.Max <= int64 System.Int32.MaxValue -> true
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

let private inferMultiLabelParamRanges blocks =
    let labelParams: Map<string, VReg list> =
        blocks
        |> List.map (fun (name, pars, _) -> name, pars)
        |> Map.ofList
    let protectedLabels = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
    // Intersect proofs at the edge, while the block's definitions are still in
    // scope. Keeping a snapshot per jump is quadratic on a chain of guards.
    let proven = System.Collections.Generic.Dictionary<string, VReg list>(System.StringComparer.Ordinal)
    let addIncoming label (defs: ScopedDictionary<VReg, SimpleDef>) guards args =
        match Map.tryFind label labelParams with
        | None | Some [] -> ()
        | Some pars ->
            let candidates =
                match proven.TryGetValue label with
                | true, remaining -> remaining
                | _ -> pars
            if not candidates.IsEmpty then
                let mark = defs.Checkpoint()
                match args with
                | Some values when List.length values = pars.Length ->
                    List.iter2 (fun p atom -> defs.Set(p, SimpleAlias atom)) pars values
                | _ -> ()
                let nonNegative param =
                    let rec check seen = function
                        | Lit n -> n >= 0L && n <= int64 System.Int32.MaxValue
                        | Vreg v when Set.contains v seen -> false
                        | Vreg v ->
                            match defs.Data.TryGetValue v with
                            | true, SimpleAlias atom -> check (Set.add v seen) atom
                            | true, SimplePrim(LowOp(IAdd W32), [Vreg p; Lit 1L])
                            | true, SimplePrim(LowOp(IAdd W32), [Lit 1L; Vreg p]) ->
                                p = param && Set.contains param guards
                            | _ -> false
                    match defs.Data.TryGetValue param with
                    | true, SimpleAlias atom -> check Set.empty atom
                    | _ -> false
                proven.[label] <- List.filter nonNegative candidates
                defs.Rollback mark

    for _, _, body in blocks do
        let defs = ScopedDictionary<VReg, SimpleDef>(fun _ _ _ -> ())
        let branches = System.Collections.Generic.Stack<struct (Expr * Set<VReg> * int)>()
        let mutable current = body
        let mutable guards = Set.empty
        let mutable visiting = true
        let branch thn els thenGuards =
            branches.Push(struct (els, guards, defs.Checkpoint()))
            current <- thn
            guards <- thenGuards
        let resume () =
            if branches.Count = 0 then visiting <- false
            else
                let struct (els, savedGuards, mark) = branches.Pop()
                defs.Rollback mark
                current <- els
                guards <- savedGuards
        while visiting do
            match current with
            | LetAtom(v, atom, next) ->
                defs.Set(v, SimpleAlias atom)
                current <- next
            | LetPrim(cond, (LowOp(ICmp(W32, Lt)) as prim), ([Vreg param; _] as args), CaseRawBool(Vreg cond', thn, els))
                when cond = cond' ->
                defs.Set(cond, SimplePrim(prim, args))
                branch thn els (Set.add param guards)
            | LetPrim(v, prim, args, next) when purePrimitiveCanCse prim || primitivePreservesLocalFacts prim ->
                defs.Set(v, SimplePrim(prim, args))
                current <- next
            | CaseTaggedBool(_, thn, els) | CaseRawBool(_, thn, els) -> branch thn els guards
            | Label(_, next) | PopCatch next -> current <- next
            | PushCatch(handlerLabel, next) ->
                protectedLabels.Add handlerLabel |> ignore
                current <- next
            | PushCatchFrame(_, handlerLabel, _, _) | Throw(handlerLabel, _) ->
                protectedLabels.Add handlerLabel |> ignore
                resume()
            | Goto label ->
                addIncoming label defs guards None
                resume()
            | GotoArgs(label, args) ->
                addIncoming label defs guards (Some args)
                resume()
            | _ -> resume()

    proven
    |> Seq.choose (fun entry ->
        if entry.Value.IsEmpty || protectedLabels.Contains entry.Key then None
        else Some(entry.Key, entry.Value |> List.map (fun p -> p, nonNegativeInt32Range) |> Map.ofList))
    |> Map.ofSeq

let private primitiveCseEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_CSE") <> "0"

let private signCleanFoldEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_SIGN_CLEAN") <> "0"

/// A record no collector-visible slot depends on can go when nothing reads it.
let private canRemoveDeadHeapRecord (record: HeapRecord) =
    match record.Kind with
    | BuiltinMetadata.BytesBlock _ -> true
    | BuiltinMetadata.SlotsBlock -> false
    | BuiltinMetadata.RecordSlots -> record.RootMask = Some 0L
    | BuiltinMetadata.WeakKeyRecord | BuiltinMetadata.ClosureSlots _ -> false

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

let atomsEqual a b =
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

/// Only full-word identities can forward a register: even `x * 1` at W32
/// clears the upper half. Never reclassify an integer as a GC root or address.
let private tryIntegerIdentity (dst: VReg) op args =
    match op, args with
    | (IAdd W64 | IOr W64 | IXor W64), [Lit 0L; Vreg x]
    | (IAdd W64 | ISub W64 | IOr W64 | IXor W64 | IShl W64 | IShr W64 | IShrU W64), [Vreg x; Lit 0L]
    | IMul W64, [Vreg x; Lit 1L]
    | IMul W64, [Lit 1L; Vreg x]
    | IAnd W64, [Vreg x; Lit -1L]
    | IAnd W64, [Lit -1L; Vreg x] when x.Kind = dst.Kind && x <> dst -> ValueSome x
    | _ -> ValueNone

let private tryEvalLiteralLowOp op args =
    let boolLit value = if value then 1L else 0L
    let tryW32Binary f a b =
        match tryInt32 a, tryInt32 b with
        | Some a', Some b' ->
            // Match a W32 destination register, not a sign extension of it.
            Some(int64 (uint32 (f a' b')))
        | _ ->
            None
    match op, args with
    | (IMul (W32 | W64) | IAnd (W32 | W64)), [Lit 0L; _]
    | (IMul (W32 | W64) | IAnd (W32 | W64)), [_; Lit 0L] -> Some 0L
    | (ISub (W32 | W64) | IXor (W32 | W64)), [Vreg a; Vreg b] when a = b -> Some 0L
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
        tryInt32 a |> Option.map (fun a' -> int64 (uint32 (a' <<< int b)))
    | IShr W32, [Lit a; Lit b] when b >= 0L && b < 32L ->
        tryInt32 a |> Option.map (fun a' -> int64 (uint32 (a' >>> int b)))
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

// Operands only: a binder at this node shadows an outer fact in its body,
// not in the operands used to compute the new value.
let private anyOperand test = function
    | LetAtom(_, a, _) | LetLoad(_, _, a, _) | LetHeapLoad(_, _, a, _, _)
    | SetAllocPtr(a, _) | LetICGet(_, a, _, _, _) | Return a | Throw(_, a)
    | CaseRawBool(a, _, _) | CaseTaggedBool(a, _, _) | Switch(_, a, _, _) | PushCatchFrame(a, _, _, _) -> test a
    | Store(_, a, b, _) | HeapStore(_, a, _, b, _) | LetPtrAdd(_, a, b, _) | ThrowWithUnwind(a, b) ->
        test a || test b
    | LetICSet(_, a, b, c, _, _, _, _) -> test a || test b || test c
    | Call(_, _, args, _) | TailCall(_, args) | CallDirect(_, _, args, _) | LetPrim(_, _, args, _)
    | LetJsNewArray(_, args, _) | LetHeapRecord(_, _, args, _) | GotoArgs(_, args) -> List.exists test args
    | Loop(_, args, a, _, _) -> List.exists test args || test a
    | CallIndirect(_, a, args, _) | JsCall(_, _, a, args, _) ->
        test a || List.exists test args
    | JsCallIndirect(_, a, b, args, _) -> test a || test b || List.exists test args
    | LetAllocPtr _ | LetStackAlloc _ | LetFuncAddr _ | LetArgCount _ | LetArgsBase _ | Label _ | PushCatch _ | PopCatch _
    | MultiLabel _ | Goto _ -> false

// Unlike exprStep, this view does not allocate a list of children for every
// instruction or copy a wide group's block list before a short-circuit query.
[<Struct>]
type private Successors =
    | OneBody of binder: VReg voption * single: Expr
    | TwoBodies of first: Expr * second: Expr
    | BlockBodies of blocks: (string * VReg list * Expr) list
    | NoBodies

let private successors = function
    | LetAtom(v, _, b) | LetPrim(v, _, _, b) | LetLoad(v, _, _, b) | LetHeapLoad(v, _, _, _, b)
    | LetPtrAdd(v, _, _, b) | LetAllocPtr(v, b) | LetStackAlloc(v, _, b) | LetFuncAddr(v, _, b) | LetArgsBase(v, b)
    | LetArgCount(v, b) | LetICGet(v, _, _, _, b) | LetICSet(v, _, _, _, _, _, _, b) | LetJsNewArray(v, _, b) | LetHeapRecord(v, _, _, b)
    | Call(v, _, _, b) | CallIndirect(v, _, _, b) | CallDirect(v, _, _, b) | JsCall(v, _, _, _, b)
    | JsCallIndirect(v, _, _, _, b) -> OneBody(ValueSome v, b)
    | Store(_, _, _, b) | HeapStore(_, _, _, _, b) | SetAllocPtr(_, b) | PushCatch(_, b) | PopCatch b
    | Label(_, b) -> OneBody(ValueNone, b)
    | CaseTaggedBool(_, a, b) | CaseRawBool(_, a, b) | PushCatchFrame(_, _, a, b) | Loop(_, _, _, a, b) ->
        TwoBodies(a, b)
    | Switch(_, _, cases, def) ->
        BlockBodies ((cases |> List.map (fun (_, b) -> "", [], b)) @ [ ("", [], def) ])
    | MultiLabel blocks -> BlockBodies blocks
    | Return _ | TailCall _ | Goto _ | GotoArgs _ | Throw _ | ThrowWithUnwind _ -> NoBodies

[<Struct>]
type private ScanWork =
    | Scan of node: Expr
    | ScanBlocks of tail: (string * VReg list * Expr) list

let private exprUsesVReg target expr =
    let work = System.Collections.Generic.Stack<ScanWork>()
    let matches = function Vreg v -> v = target | Lit _ -> false
    let mutable found = false
    work.Push(Scan expr)
    while not found && work.Count <> 0 do
        match work.Pop() with
        | ScanBlocks [] -> ()
        | ScanBlocks ((_, pars, body) :: rest) ->
            if List.contains target pars then found <- true
            else
                if not rest.IsEmpty then work.Push(ScanBlocks rest)
                work.Push(Scan body)
        | Scan node ->
            if anyOperand matches node then found <- true
            else
                match node with
                | Loop(vars, _, _, body, after) ->
                    work.Push(Scan after)
                    if not (List.contains target vars) then work.Push(Scan body)
                | _ ->
                    match successors node with
                    | OneBody(binder, body) ->
                        if binder <> ValueSome target then work.Push(Scan body)
                    | TwoBodies(first, second) ->
                        work.Push(Scan second)
                        work.Push(Scan first)
                    | BlockBodies blocks -> work.Push(ScanBlocks blocks)
                    | NoBodies -> ()
    found

let smiFoldExprUsesVReg target expr = exprUsesVReg target expr

let private iterMultiLabelDefinedVRegs (blocks: (string * VReg list * Expr) list) (onDef: VReg -> unit) =
    let work = System.Collections.Generic.Stack<Expr>()
    for _, pars, body in blocks do
        for p in pars do onDef p
        work.Push body
    while work.Count <> 0 do
        let node = work.Pop()
        match node with
        | Loop(loopVars, _, _, body, after) ->
            for lv in loopVars do onDef lv
            work.Push after
            work.Push body
        | _ ->
            match successors node with
            | OneBody(ValueSome v, b) ->
                onDef v
                work.Push b
            | OneBody(ValueNone, b) ->
                work.Push b
            | TwoBodies(a, b) ->
                work.Push b
                work.Push a
            | BlockBodies inner ->
                for _, pars, b in inner do
                    for p in pars do onDef p
                    work.Push b
            | NoBodies -> ()

let private collectMultiLabelDefinedVRegs (blocks: (string * VReg list * Expr) list) =
    let defined = System.Collections.Generic.HashSet<VReg>()
    iterMultiLabelDefinedVRegs blocks (fun v -> defined.Add v |> ignore)
    defined

let private invalidateVReg
    target
    (aliasState: ScopedDictionary<VReg, Atom>)
    (pureCseState: ScopedDictionary<PrimitiveCseKey, VReg>)
    (mutableCseState: ScopedDictionary<PrimitiveCseKey, VReg>)
    (aggregateState: ScopedDictionary<VReg, Atom array>)
    (closureState: ScopedDictionary<VReg, ClosureRecordInfo>)
    (closureDispatchState: ScopedDictionary<VReg, ClosureDispatchStage>)
    =
    aliasState.Remove target
    aliasState.Invalidate target
    pureCseState.Invalidate target
    mutableCseState.Invalidate target
    aggregateState.Remove target
    aggregateState.Invalidate target
    closureState.Remove target
    closureState.Invalidate target
    closureDispatchState.Remove target
    closureDispatchState.Invalidate target

let private canForwardClosureCapture (dst: VReg) (slotAtom: Atom) =
    match slotAtom with
    | Lit _ ->
        dst.Kind = ValueKind.Int || dst.Kind = ValueKind.Value
    | Vreg src ->
        src.Kind = dst.Kind
        || (dst.Kind = ValueKind.Value && src.Kind = ValueKind.Ref)

let private cseExpr (cseBuiltinRules: CseBuiltinRule list) foldSignClean (devirtClosureTargets: Map<string, FunDef>) expr =
    let mutable stats = emptyStats
    let activeCseRules = not (List.isEmpty cseBuiltinRules)
    let mutable uncountedRewrite = false
    let factGroups = lazy (System.Collections.Generic.Dictionary<Expr, bool>(HashIdentity.Reference))

    let rebuildFrames (frames: ResizeArray<Expr -> Expr>) terminal =
        let mutable result = terminal
        for i = frames.Count - 1 downto 0 do
            result <- frames.[i] result
        result

    // Branches and nested label groups can be thousands deep even when each
    // individual straight-line run is short. Rebuild them in postorder.
    let work = System.Collections.Generic.Stack<unit -> unit>()
    let results = System.Collections.Generic.Stack<Expr>()
    let rec go
        (aliasState: ScopedDictionary<VReg, Atom>)
        (pureCseState: ScopedDictionary<PrimitiveCseKey, VReg>)
        (mutableCseState: ScopedDictionary<PrimitiveCseKey, VReg>)
        (aggregateState: ScopedDictionary<VReg, Atom array>)
        (closureState: ScopedDictionary<VReg, ClosureRecordInfo>)
        (closureDispatchState: ScopedDictionary<VReg, ClosureDispatchStage>)
        (rangeState: ScopedDictionary<VReg, IntRange>)
        expr
        =
        let aliases = aliasState.Data
        let ranges = rangeState.Data
        let subst atom =
            let result = substAtom aliases atom
            if result <> atom then uncountedRewrite <- true
            result
        let substList atoms = List.map subst atoms
        let bind v =
            invalidateVReg v aliasState pureCseState mutableCseState aggregateState closureState closureDispatchState
            rangeState.Remove v
        let bindInferredRange v prim args =
            bindRange rangeState v (tryInferRange ranges prim args)
        let clearEffectFacts () =
            mutableCseState.Clear()
            aggregateState.Clear()
            closureDispatchState.Clear()
        let addAlias v atom = aliasState.Set(v, atom)
        let addCse isPure key v =
            if isPure then pureCseState.Set(key, v) else mutableCseState.Set(key, v)
        let addAggregate v fields = aggregateState.Set(v, fields)

        let frames = ResizeArray<Expr -> Expr>()
        let mutable current = expr
        let mutable scanning = true

        while scanning do
            match current with
            | LetAtom(v, atom, body) ->
                let atom' = subst atom
                bind v
                bindRange rangeState v (atomRange ranges atom')
                match atom' with
                | Vreg src ->
                    match closureState.Data.TryGetValue src with
                    | true, info -> closureState.Set(v, info)
                    | false, _ -> ()
                    match closureDispatchState.Data.TryGetValue src with
                    | true, stage -> closureDispatchState.Set(v, stage)
                    | false, _ -> ()
                | Lit _ -> ()
                frames.Add(fun b -> LetAtom(v, atom', b))
                current <- body

            | LetPrim(shifted, LowOp(IShl W64), [source; Lit 32L],
                LetPrim(cleaned, LowOp(IShr W64), [Vreg shifted'; Lit 32L], rest))
                when foldSignClean
                     && shifted' = shifted
                     && signClean32IdentitySafe ranges (subst source)
                     && subst source <> Vreg shifted ->
                let source' = subst source
                bind shifted
                bind cleaned
                stats <- { stats with SignCleansFolded = stats.SignCleansFolded + 1L }
                addAlias cleaned source'
                bindRange rangeState cleaned (atomRange ranges source')
                // Only the right shift is redundant. Leave the left shift for
                // backwards liveness instead of scanning the suffix at every pair.
                frames.Add(fun b ->
                    LetPrim(shifted, LowOp(IShl W64), [source'; Lit 32L], LetAtom(cleaned, source', b)))
                current <- rest

            | LetPrim(v, prim, args, body) ->
                let args' = substList args
                bind v
                let prim, args' =
                    match prim with
                    | LowOp op ->
                        match tryRewriteLowOpWithRanges ranges op args' with
                        | Some(prim', args'') ->
                            uncountedRewrite <- true
                            prim', args''
                        | None -> prim, args'
                    | _ ->
                        prim, args'
                let recordDispatchPrim v prim' args'' =
                    match prim', args'' with
                    | LowOp(IAnd W64), ([Vreg fIdx; Lit -8L] | [Lit -8L; Vreg fIdx]) ->
                        match closureDispatchState.Data.TryGetValue fIdx with
                        | true, DispatchFuncIdx info -> closureDispatchState.Set(v, DispatchMaskedIdx info)
                        | _ -> ()
                    | LowOp(IAdd W64), ([Lit _; Vreg idx] | [Vreg idx; Lit _]) ->
                        match closureDispatchState.Data.TryGetValue idx with
                        | true, DispatchMaskedIdx info -> closureDispatchState.Set(v, DispatchTableEntry info)
                        | _ -> ()
                    | _ -> ()
                let continueWithLetPrim prim' args'' =
                    bindInferredRange v prim' args''
                    if purePrimitiveCanCse prim' then
                        let isPure = purePrimitiveIsImmutable prim'
                        let key = { Prim = prim'; Args = args'' }
                        let found =
                            if isPure then pureCseState.Data.TryGetValue key
                            else mutableCseState.Data.TryGetValue key
                        match found with
                        | true, existing ->
                            stats <- { stats with PrimitiveCseReuses = stats.PrimitiveCseReuses + 1L }
                            bindRange rangeState v (atomRange ranges (Vreg existing))
                            match closureDispatchState.Data.TryGetValue existing with
                            | true, stage -> closureDispatchState.Set(v, stage)
                            | false, _ -> ()
                            frames.Add(fun b -> LetAtom(v, Vreg existing, b))
                        | false, _ ->
                            // The expression reads the old binding. After an
                            // in-place update its key would name the new one.
                            if not (List.exists (function Vreg arg -> arg = v | _ -> false) args'') then
                                addCse isPure key v
                            recordDispatchPrim v prim' args''
                            frames.Add(fun b -> LetPrim(v, prim', args'', b))
                    else
                        if not (primitivePreservesLocalFacts prim') then
                            clearEffectFacts()
                        else
                            recordDispatchPrim v prim' args''
                        frames.Add(fun b -> LetPrim(v, prim', args'', b))
                    current <- body
                let forwardAtom replacement fieldStat =
                    stats <- fieldStat stats
                    addAlias v replacement
                    bindRange rangeState v (atomRange ranges replacement)
                    frames.Add(fun b -> LetAtom(v, replacement, b))
                    current <- body
                let tryRangeIdentity () =
                    match prim, args' with
                    // A raw predicate already is 0 or 1. Forward it so the
                    // branch can consume the original comparison directly.
                    | LowOp(ICmp((W32 | W64), Ne) | ICmpU((W32 | W64), Ne)),
                      ([x; Lit 0L] | [Lit 0L; x]) ->
                        match atomRange ranges x with
                        | Some r when rangeIsWithin 0L 2L r -> Some x
                        | _ -> None
                    | LowOp(IAnd width), ([x; Lit mask] | [Lit mask; x])
                        when mask >= 0L
                             && (mask &&& (mask + 1L)) = 0L
                             && (width = W64 || (width = W32 && mask <= 0xFFFFFFFFL)) ->
                        match atomRange ranges x with
                        | Some r when r.Min >= 0L && r.Max <= mask -> Some x
                        | _ -> None
                    | _ -> None
                match tryRangeIdentity () with
                | Some x ->
                    forwardAtom x (fun s -> { s with PrimitiveBindingsRemoved = s.PrimitiveBindingsRemoved + 1L })
                | None ->
                match (if activeCseRules then primopBuiltinName prim else None) with
                | Some builtinName ->
                    let ctx : CseBuiltinContext =
                        { BuiltinName = builtinName
                          Prim = prim
                          Args = args'
                          TryGetAggregate = fun v ->
                              match aggregateState.Data.TryGetValue v with
                              | true, fields -> Some fields
                              | false, _ -> None
                          AtomRange = atomRange ranges }
                    match cseBuiltinRules |> List.tryPick (fun rule -> rule ctx) with
                    | Some(ForwardAtom(replacement, updateStats)) ->
                        forwardAtom replacement updateStats
                    | Some(RewritePrim(prim', args'', updateStats)) ->
                        stats <- updateStats stats
                        continueWithLetPrim prim' args''
                    | None ->
                        continueWithLetPrim prim args'
                | None ->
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
                if width = W64 then
                    match ptr' with
                    | Vreg entryAddr ->
                        match closureDispatchState.Data.TryGetValue entryAddr with
                        | true, DispatchTableEntry info -> closureDispatchState.Set(v, DispatchFuncPtr info)
                        | _ -> ()
                    | Lit _ -> ()
                frames.Add(fun b -> LetLoad(v, width, ptr', b))
                current <- body

            | LetHeapLoad(fIdx, W32, closAtom, closureFuncIdxOffset,
                LetPrim(idx, LowOp(IAnd W64), ([Vreg fIdx1; Lit -8L] | [Lit -8L; Vreg fIdx1]),
                    LetPrim(entryAddr, LowOp(IAdd W64), ([Lit _; Vreg idx1] | [Vreg idx1; Lit _]),
                        LetLoad(ptr, W64, Vreg entryAddr1,
                            CallIndirect(v, Vreg ptr1, callClosAtom :: args, body)))))
                when not devirtClosureTargets.IsEmpty
                     && fIdx1 = fIdx && idx1 = idx && entryAddr1 = entryAddr && ptr1 = ptr
                     && fIdx <> idx && fIdx <> entryAddr && fIdx <> ptr
                     && idx <> entryAddr && idx <> ptr && entryAddr <> ptr
                     && (match subst closAtom, subst callClosAtom with
                         | Vreg clos, Vreg clos' when clos = clos' && clos <> fIdx && clos <> idx && clos <> entryAddr && clos <> ptr ->
                             match closureState.Data.TryGetValue clos with
                             | true, info ->
                                 match devirtClosureTargets.TryFind info.Func with
                                 | Some targetFun ->
                                     targetFun.DirectCallAbi
                                     && not targetFun.ThisParam
                                     && targetFun.EnvParam
                                     && targetFun.Params.Length = 1 + args.Length
                                     && not (args |> List.exists (fun a ->
                                         match subst a with
                                         | Vreg r -> r = fIdx || r = idx || r = entryAddr || r = ptr
                                         | Lit _ -> false))
                                     && not (exprUsesVReg fIdx body || exprUsesVReg idx body || exprUsesVReg entryAddr body || exprUsesVReg ptr body)
                                 | None -> false
                             | false, _ -> false
                         | _ -> false) ->
                let clos = match subst closAtom with Vreg c -> c | Lit _ -> failwith "unreachable"
                let info = closureState.Data.[clos]
                let args' = substList args
                bind fIdx
                bind idx
                bind entryAddr
                bind ptr
                bind v
                clearEffectFacts()
                uncountedRewrite <- true
                frames.Add(fun b -> Call(v, info.Func, Vreg clos :: args', b))
                current <- body

            | LetHeapLoad(v, width, ptr, offset, body) ->
                let ptr' = subst ptr
                bind v
                let forwardedCapture =
                    if width = W32 && offset >= closureCapturesOffset && (offset - closureCapturesOffset) % 4L = 0L then
                        match ptr' with
                        | Vreg clos ->
                            match closureState.Data.TryGetValue clos with
                            | true, info ->
                                let slotIdx = 3 + int ((offset - closureCapturesOffset) / 4L)
                                if slotIdx >= 3 && slotIdx < info.Slots.Length then
                                    let slotAtom = info.Slots.[slotIdx]
                                    if canForwardClosureCapture v slotAtom then ValueSome slotAtom
                                    else ValueNone
                                else ValueNone
                            | false, _ -> ValueNone
                        | Lit _ -> ValueNone
                    else ValueNone
                match forwardedCapture with
                | ValueSome slotAtom ->
                    addAlias v slotAtom
                    bindRange rangeState v (atomRange ranges slotAtom)
                    match slotAtom with
                    | Vreg src ->
                        match closureState.Data.TryGetValue src with
                        | true, info -> closureState.Set(v, info)
                        | false, _ -> ()
                    | Lit _ -> ()
                    uncountedRewrite <- true
                    frames.Add(fun b -> LetAtom(v, slotAtom, b))
                    current <- body
                | ValueNone ->
                    if width = W32 && offset = closureFuncIdxOffset then
                        match ptr' with
                        | Vreg clos ->
                            match closureState.Data.TryGetValue clos with
                            | true, info -> closureDispatchState.Set(v, DispatchFuncIdx info)
                            | false, _ -> ()
                        | Lit _ -> ()
                    frames.Add(fun b -> LetHeapLoad(v, width, ptr', offset, b))
                    current <- body

            | LetFuncAddr(v, funcName, body) ->
                bind v
                frames.Add(fun b -> LetFuncAddr(v, funcName, b))
                current <- body

            | LetArgCount(v, body) ->
                bind v
                clearEffectFacts()
                frames.Add(fun b -> LetArgCount(v, b))
                current <- body

            | LetArgsBase(v, body) ->
                bind v
                clearEffectFacts()
                frames.Add(fun b -> LetArgsBase(v, b))
                current <- body

            | LetAllocPtr(v, body) ->
                bind v
                clearEffectFacts()
                frames.Add(fun b -> LetAllocPtr(v, b))
                current <- body

            | LetStackAlloc(v, bytes, body) ->
                bind v
                clearEffectFacts()
                frames.Add(fun b -> LetStackAlloc(v, bytes, b))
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
                match ptr' with
                | Vreg p ->
                    closureState.Remove p
                    closureState.Invalidate p
                | Lit _ -> ()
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
                let devirtTarget =
                    if devirtClosureTargets.IsEmpty then ValueNone
                    else
                        match addr', args' with
                        | Vreg ptr, Vreg clos :: userArgs ->
                            match closureDispatchState.Data.TryGetValue ptr, closureState.Data.TryGetValue clos with
                            | (true, DispatchFuncPtr info), (true, closInfo) when info.Func = closInfo.Func ->
                                match devirtClosureTargets.TryFind info.Func with
                                | Some targetFun
                                    when targetFun.DirectCallAbi
                                         && not targetFun.ThisParam
                                         && targetFun.EnvParam
                                         && targetFun.Params.Length = 1 + userArgs.Length ->
                                    ValueSome(info.Func, Vreg clos :: userArgs)
                                | _ -> ValueNone
                            | _ -> ValueNone
                        | _ -> ValueNone
                bind v
                clearEffectFacts()
                match devirtTarget with
                | ValueSome(func, directArgs) ->
                    uncountedRewrite <- true
                    frames.Add(fun b -> Call(v, func, directArgs, b))
                | ValueNone ->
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

            | LetICSet(v, obj, keyStr, value, propHash, icDataAddr, isStrict, body) ->
                let obj' = subst obj
                let keyStr' = subst keyStr
                let value' = subst value
                bind v
                clearEffectFacts()
                frames.Add(fun b -> LetICSet(v, obj', keyStr', value', propHash, icDataAddr, isStrict, b))
                current <- body







            | LetJsNewArray(v, elems, body) ->
                let elems' = substList elems
                bind v
                clearEffectFacts()
                frames.Add(fun b -> LetJsNewArray(v, elems', b))
                current <- body

            | LetHeapRecord(v, record, elems, body) ->
                let elems' = substList elems
                clearEffectFacts()
                bind v
                match record.Kind with
                | BuiltinMetadata.ClosureSlots _ ->
                    closureState.Set(v, { Func = record.Ctor; Slots = elems' |> List.toArray })
                | _ ->
                    if activeCseRules then
                        addAggregate v (elems' |> List.toArray)
                frames.Add(fun b -> LetHeapRecord(v, record, elems', b))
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

        let finish node = results.Push(rebuildFrames frames node)
        let pair build first second =
            work.Push(fun () ->
                let right = results.Pop()
                finish (build (results.Pop()) right))
            work.Push second
            work.Push first
        let fresh body =
            go (newAliasFacts()) (newCseFacts()) (newCseFacts()) (newAggregateFacts()) (newClosureFacts()) (newClosureDispatchFacts()) (newRangeFacts()) body
        let withRollback visit =
            fun () ->
                let aliasMark = aliasState.Checkpoint()
                let pureCseMark = pureCseState.Checkpoint()
                let mutableCseMark = mutableCseState.Checkpoint()
                let aggregateMark = aggregateState.Checkpoint()
                let closureMark = closureState.Checkpoint()
                let dispatchMark = closureDispatchState.Checkpoint()
                let rangeMark = rangeState.Checkpoint()
                work.Push(fun () ->
                    aliasState.Rollback aliasMark
                    pureCseState.Rollback pureCseMark
                    mutableCseState.Rollback mutableCseMark
                    aggregateState.Rollback aggregateMark
                    closureState.Rollback closureMark
                    closureDispatchState.Rollback dispatchMark
                    rangeState.Rollback rangeMark)
                visit()
        match current with
            | CaseTaggedBool(cond, thn, els)
            | CaseRawBool(cond, thn, els) ->
                let raw = match current with CaseRawBool _ -> true | _ -> false
                let cond' = subst cond
                pair (rebuildCase raw cond')
                    (withRollback (fun () -> go aliasState pureCseState mutableCseState aggregateState closureState closureDispatchState rangeState thn))
                    (fun () -> go aliasState pureCseState mutableCseState aggregateState closureState closureDispatchState rangeState els)

            | Switch(width, scrut, cases, def) ->
                let scrut' = subst scrut
                let revCases = List.rev cases
                work.Push(fun () ->
                    let def' = results.Pop()
                    let mutable rebuiltCases = []
                    for (k, _) in revCases do
                        rebuiltCases <- (k, results.Pop()) :: rebuiltCases
                    finish (Switch(width, scrut', rebuiltCases, def')))
                work.Push(withRollback (fun () -> go aliasState pureCseState mutableCseState aggregateState closureState closureDispatchState rangeState def))
                for (_, arm) in revCases do
                    work.Push(withRollback (fun () -> go aliasState pureCseState mutableCseState aggregateState closureState closureDispatchState rangeState arm))

            | TailCall(fn, args) ->
                let args' = substList args
                finish (TailCall(fn, args'))

            | Label(name, body) ->
                work.Push(fun () -> finish (Label(name, results.Pop())))
                work.Push(fun () -> fresh body)

            | MultiLabel blocks ->
                let carryAggregateFields = exprPreservesLocalFacts factGroups.Value current
                let labelParamRanges =
                    if carryAggregateFields then
                        inferMultiLabelParamRanges blocks
                    else
                        Map.empty
                let multiLabelDefs =
                    if pureCseState.Data.Count > 0 then collectMultiLabelDefinedVRegs blocks else null
                let outerPureMark =
                    if not (isNull multiLabelDefs) then
                        let mark = pureCseState.Checkpoint()
                        for v in multiLabelDefs do pureCseState.Invalidate v
                        mark
                    else
                        -1
                let reversed = List.rev blocks
                work.Push(fun () ->
                    let mutable rebuilt = []
                    for name, pars, _ in reversed do
                        rebuilt <- (name, pars, results.Pop()) :: rebuilt
                    finish (MultiLabel rebuilt))
                if outerPureMark >= 0 then
                    work.Push(fun () -> pureCseState.Rollback outerPureMark)
                for name, pars, body in reversed do
                    work.Push(fun () ->
                        let aliases' = newAliasFacts()
                        let pureCse' = pureCseState
                        let mutableCse' = newCseFacts()
                        let ranges' = newRangeFacts()
                        let dispatch' = newClosureDispatchFacts()
                        let aggregateFields' =
                            if carryAggregateFields then aggregateState else newAggregateFacts()
                        let closures' = closureState
                        let pureMark = pureCse'.Checkpoint()
                        let aggregateMark = aggregateFields'.Checkpoint()
                        let closureMark = closures'.Checkpoint()
                        work.Push(fun () ->
                            pureCse'.Rollback pureMark
                            aggregateFields'.Rollback aggregateMark
                            closures'.Rollback closureMark)
                        match Map.tryFind name labelParamRanges with
                        | Some paramRanges ->
                            paramRanges
                            |> Map.iter (fun p range ->
                                if List.contains p pars then ranges'.Set(p, range))
                        | None -> ()
                        for p in pars do
                            invalidateVReg p aliases' pureCse' mutableCse' aggregateFields' closures' dispatch'
                        go aliases' pureCse' mutableCse' aggregateFields' closures' dispatch' ranges' body)

            | Loop(loopVars, initValues, condition, body, after) ->
                let initValues' = substList initValues
                let condition' = subst condition
                pair (fun b a -> Loop(loopVars, initValues', condition', b, a))
                    (fun () -> fresh body) (fun () -> fresh after)

            | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) ->
                let ctxAddr' = subst ctxAddr
                pair (fun b a -> PushCatchFrame(ctxAddr', handlerLabel, b, a))
                    (fun () -> fresh body) (fun () -> fresh afterBody)

            | Return atom ->
                finish (Return(subst atom))

            | Goto _ ->
                finish current
            | GotoArgs(name, args) ->
                finish (GotoArgs(name, args |> List.map subst))

            | Throw(contLabel, value) ->
                finish (Throw(contLabel, subst value))

            | ThrowWithUnwind(ctxAddr, value) ->
                finish (ThrowWithUnwind(subst ctxAddr, subst value))

            | _ ->
                finish current

    go (newAliasFacts()) (newCseFacts()) (newCseFacts()) (newAggregateFacts()) (newClosureFacts()) (newClosureDispatchFacts()) (newRangeFacts()) expr
    while work.Count > 0 do (work.Pop())()
    let result = results.Pop()
    (if not uncountedRewrite && stats = emptyStats then expr else result), stats

let private jumpLabelCleanupEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_JUMP_LABELS") <> "0"

let private collectReferencedLabels includeJumps expr =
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
        | LetStackAlloc(_, _, body)
        | LetFuncAddr(_, _, body)
        | LetArgCount(_, body)
        | LetArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | LetICSet(_, _, _, _, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | CallDirect(_, _, _, body)
        | JsCall(_, _, _, _, body)
        | JsCallIndirect(_, _, _, _, body)
        | Label(_, body)
        | PopCatch body
        | LetJsNewArray(_, _, body)
        | LetHeapRecord(_, _, _, body) ->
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
        | CaseTaggedBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            work.Push els
            work.Push thn
        | Switch(_, _, cases, def) ->
            work.Push def
            for _, arm in cases do work.Push arm
        | MultiLabel blocks ->
            blocks |> List.iter (fun (_, _, body) -> work.Push body)
        | Loop(_, _, _, body, after) ->
            work.Push after
            work.Push body
        | Goto name | GotoArgs(name, _) when includeJumps -> labels.Add name |> ignore
        | Return _
        | TailCall _
        | Goto _
        | GotoArgs _
        | ThrowWithUnwind _ ->
            ()
    labels

// Only rebuild ancestors of changed nodes; in particular the label passes
// leave a long straight-line function with no jumps entirely untouched.
let private rewriteNodes transform =
    rewriteBottomUp (fun changed child node ->
        transform (if changed then mapChildren child node else node))

let private rewriteLabelGroups transform =
    rewriteNodes (function MultiLabel blocks as group -> transform group blocks | other -> other)

let private simplifyJumpLabels expr =
    let protectedLabels = collectReferencedLabels false expr
    let mutable stats = emptyStats

    let simplifyMultiLabel group blocks =
        match blocks with
        | [] -> group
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
                group
            else
                // Every suffix has one answer. Cache it for all predecessors
                // instead of re-walking a shared tail for each jump block.
                let resolved = System.Collections.Generic.Dictionary<string, string option>()
                let retargets = System.Collections.Generic.Dictionary<string, string>()
                for name in directJumps.Keys do
                    if not (resolved.ContainsKey name) then
                        let path = ResizeArray<string>()
                        let seen = System.Collections.Generic.HashSet<string>()
                        let mutable current = name
                        let mutable answer : string option = None
                        let mutable doneWalking = false
                        while not doneWalking do
                            match resolved.TryGetValue current with
                            | true, cached ->
                                answer <- cached
                                doneWalking <- true
                            | _ when not (seen.Add current) ->
                                doneWalking <- true
                            | _ ->
                                path.Add current
                                match directJumps.TryGetValue current with
                                | true, next -> current <- next
                                | false, _ ->
                                    answer <- Some current
                                    doneWalking <- true
                        for source in path do resolved.[source] <- answer
                    match resolved.[name] with
                    | Some target when target <> name -> retargets.[name] <- target
                    | _ -> ()

                if retargets.Count = 0 then
                    group
                else
                    let removable =
                        retargets.Keys
                        |> Seq.filter (fun name -> name <> entryName)
                        |> Set.ofSeq

                    let retargetGotos = rewriteNodes (fun e ->
                        match e with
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
                        | _ -> e)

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

    rewriteLabelGroups simplifyMultiLabel expr, stats

let private compareBranchExposureEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_EXPOSE_COMPARE_BRANCH") <> "0"

let private isDirectBranchComparePrim = function
    | LowOp(ICmp((W32 | W64), _))
    | LowOp(ICmpU((W32 | W64), _)) -> true
    | _ -> false

let private literalOperand (facts: Map<VReg, int64>) = function
    | Vreg v -> Map.containsKey v facts
    | Lit _ -> false

let private withLiteral facts atom =
    match atom with
    | Vreg v ->
        match Map.tryFind v facts with
        | Some n -> Lit n
        | None -> atom
    | Lit _ -> atom

let private withLiterals facts args =
    if Map.isEmpty facts || not (List.exists (literalOperand facts) args) then args
    else List.map (withLiteral facts) args

// Called only on a changed path. Children were visited last-to-first, so
// popping them in constructor order also handles arbitrarily wide MultiLabels.
let private rebuildLiteralNode facts (children: ResizeArray<Expr>) node =
    let mutable i = children.Count
    let child () = i <- i - 1; children.[i]
    let atom = withLiteral facts
    let atoms = withLiterals facts
    match node with
    | LetAtom(v, a, _) -> LetAtom(v, atom a, child())
    | LetPrim(v, p, args, _) -> LetPrim(v, p, atoms args, child())
    | LetLoad(v, w, p, _) -> LetLoad(v, w, atom p, child())
    | Store(w, p, a, _) -> Store(w, atom p, atom a, child())
    | LetPtrAdd(v, p, off, _) -> LetPtrAdd(v, atom p, atom off, child())
    | LetHeapLoad(v, w, p, off, _) -> LetHeapLoad(v, w, atom p, off, child())
    | HeapStore(w, p, off, a, _) -> HeapStore(w, atom p, off, atom a, child())
    | LetAllocPtr(v, _) -> LetAllocPtr(v, child())
    | SetAllocPtr(a, _) -> SetAllocPtr(atom a, child())
    | LetStackAlloc(v, bytes, _) -> LetStackAlloc(v, bytes, child())
    | LetFuncAddr(v, f, _) -> LetFuncAddr(v, f, child())
    | LetArgCount(v, _) -> LetArgCount(v, child())
    | LetArgsBase(v, _) -> LetArgsBase(v, child())
    | LetICGet(v, a, h, ic, _) -> LetICGet(v, atom a, h, ic, child())
    | LetICSet(v, o, k, valAtom, h, ic, isStrict, _) -> LetICSet(v, atom o, atom k, atom valAtom, h, ic, isStrict, child())
    | Call(v, f, args, _) -> Call(v, f, atoms args, child())
    | TailCall(f, args) -> TailCall(f, atoms args)
    | CallDirect(v, addr, args, _) -> CallDirect(v, addr, atoms args, child())
    | CallIndirect(v, a, args, _) -> CallIndirect(v, atom a, atoms args, child())
    | JsCall(v, f, t, args, _) -> JsCall(v, f, atom t, atoms args, child())
    | JsCallIndirect(v, a, t, args, _) -> JsCallIndirect(v, atom a, atom t, atoms args, child())
    | LetJsNewArray(v, args, _) -> LetJsNewArray(v, atoms args, child())
    | LetHeapRecord(v, record, args, _) -> LetHeapRecord(v, record, atoms args, child())
    | CaseTaggedBool(c, _, _) -> CaseTaggedBool(atom c, child(), child())
    | CaseRawBool(c, _, _) -> CaseRawBool(atom c, child(), child())
    | Switch(w, s, cases, _) ->
        let cases' = cases |> List.map (fun (k, _) -> k, child())
        Switch(w, atom s, cases', child())
    | Label(name, _) -> Label(name, child())
    | Goto _ -> node
    | GotoArgs(name, args) -> GotoArgs(name, atoms args)
    | Return a -> Return(atom a)
    | MultiLabel blocks ->
        MultiLabel(blocks |> List.map (fun ((name, pars, body) as block) ->
            let body' = child()
            if obj.ReferenceEquals(body, body') then block else name, pars, body'))
    | Loop(vars, inits, cond, _, _) -> Loop(vars, atoms inits, atom cond, child(), child())
    | Throw(name, a) -> Throw(name, atom a)
    | PushCatchFrame(ctx, name, _, _) -> PushCatchFrame(atom ctx, name, child(), child())
    | PushCatch(name, _) -> PushCatch(name, child())
    | PopCatch _ -> PopCatch(child())
    | ThrowWithUnwind(ctx, a) -> ThrowWithUnwind(atom ctx, atom a)

[<Struct>]
type private LiteralWork =
    | VisitLiterals of input: Expr * scope: Map<VReg, int64>
    | FinishLiterals of original: Expr * incoming: Map<VReg, int64> * resultBase: int * revision: int

// A compare gives its two arms different facts. Carry them to operand uses
// instead of copying each entire arm before descending into the next compare.
// Constant label parameters use the same walk, all parameters at once; only
// compare exposure (labelRefs = Some) introduces new facts and folds branches.
/// Whether `expr` defines (as a block of a label group, or a Label) any of `labels`.
let private definesAnyLabel (labels: System.Collections.Generic.HashSet<string>) expr =
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push expr
    let mutable found = false
    while not found && work.Count > 0 do
        match work.Pop() with
        | MultiLabel blocks ->
            for name, _, body in blocks do
                if labels.Contains name then found <- true
                work.Push body
        | Label(name, body) ->
            if labels.Contains name then found <- true
            work.Push body
        | node -> iterExprSteps (fun child -> work.Push child) node
    found

let private rewriteKnownLiterals (labelRefs: System.Collections.Generic.HashSet<string> option) initial expr =
    // A catch handler (and a Throw's continuation) is reached through the catch frame,
    // not lexically: a folded branch is dropped only if it defines none of them (a
    // `try` whose body always throws keeps its handler, which the code after it holds).
    let unwindTargets = lazy (collectReferencedLabels false expr)
    let work = System.Collections.Generic.Stack<LiteralWork>()
    let results = ResizeArray<Expr>()
    let mutable revision = 0
    let mutable exposed = 0L
    let mutable folded = 0L
    let visit facts node = work.Push(VisitLiterals(node, facts))
    let finish facts node = work.Push(FinishLiterals(node, facts, results.Count, revision))
    let shadow facts v = if Map.containsKey v facts then Map.remove v facts else facts
    let expose = Option.isSome labelRefs
    visit initial expr
    while work.Count <> 0 do
        match work.Pop() with
        | FinishLiterals(node, facts, start, before) ->
            let result =
                if before <> revision || (not facts.IsEmpty && anyOperand (literalOperand facts) node) then
                    revision <- revision + 1
                    rebuildLiteralNode facts results node
                else node
            results.RemoveRange(start, results.Count - start)
            // After moving a comparison into the entry, bring its mask
            // along too, unless another edge or sibling needs the binding.
            match result with
            | LetPrim(m, (LowOp(IAnd _) as op), args,
                      MultiLabel((entry, [], (LetPrim(_, LowOp(ICmp _), [Vreg x; Lit 0L], _) as test)) :: rest))
                when expose && m = x && not (labelRefs.Value.Contains entry)
                     && not (rest |> List.exists (fun (_, ps, b) -> List.contains m ps || exprUsesVReg m b)) ->
                revision <- revision + 1
                results.Add(MultiLabel((entry, [], LetPrim(m, op, args, test)) :: rest))
            | _ -> results.Add result
        | VisitLiterals(node, facts) ->
            match node with
            | _ when not expose && facts.IsEmpty -> results.Add node
            // Keep both comparisons adjacent to the branch across an
            // unreferenced entry. Do not move definitions used by siblings.
            | LetPrim(a, p, args, LetPrim(b, q, args2, LetPrim(c, (LowOp(IAnd _) as mask),
                  ([Vreg x; Vreg y] as ops), MultiLabel((entry, [], (CaseRawBool(Vreg z, _, _) as branch)) :: rest))))
                when expose && a = x && b = y && c = z && isDirectBranchComparePrim p && isDirectBranchComparePrim q
                     && not (labelRefs.Value.Contains entry)
                     && not (rest |> List.exists (fun (_, ps, body) ->
                         List.contains a ps || List.contains b ps || List.contains c ps ||
                         exprUsesVReg a body || exprUsesVReg b body || exprUsesVReg c body)) ->
                let moved = LetPrim(a, p, args, LetPrim(b, q, args2, LetPrim(c, mask, ops, branch)))
                revision <- revision + 1
                visit facts (MultiLabel((entry, [], moved) :: rest))
            | LetPrim(v, prim, _, (CaseRawBool(Vreg cond, thn, els) as branch))
                when expose && cond = v && isDirectBranchComparePrim prim ->
                exposed <- exposed + 1L
                finish facts node
                finish Map.empty branch  // the branch still tests the compare register
                visit (Map.add v 1L facts) thn
                visit (Map.add v 0L facts) els
            | LetPrim(v, prim, args, MultiLabel((entry, pars,
                        ((CaseRawBool(Vreg cond, thn, els) | CaseTaggedBool(Vreg cond, thn, els)) as branch)) :: rest))
                when expose && cond = v
                     && (match branch with
                         | CaseTaggedBool _ -> List.isEmpty pars
                         | _ -> isDirectBranchComparePrim prim)
                     && not (labelRefs.Value.Contains entry)
                     && not (List.contains v pars)
                     && not (exprUsesVReg v thn || exprUsesVReg v els)
                     && not (rest |> List.exists (fun (_, ps, b) -> List.contains v ps || exprUsesVReg v b)) ->
                // Evaluate compare operands in their original scope. Its binder
                // shadows any outer fact about v in every block, not just entry.
                let moved = LetPrim(v, prim, withLiterals facts args, branch)
                // No re-entry or parameter binding: even a coercing predicate
                // executes exactly once. Only raw results get 0/1 facts above.
                match branch with CaseTaggedBool _ -> exposed <- exposed + 1L | _ -> ()
                revision <- revision + 1
                visit (shadow facts v) (MultiLabel((entry, pars, moved) :: rest))
            | CaseTaggedBool(cond, thn, els) | CaseRawBool(cond, thn, els) when expose ->
                let chosen =
                    match withLiteral facts cond, node with
                    | Lit n, CaseRawBool _ -> tryRawBoolLiteral n
                    | Lit n, _ -> tryTaggedBoolLiteral n
                    | _ -> None
                let chosen =
                    match chosen with
                    | Some takeThen when definesAnyLabel unwindTargets.Value (if takeThen then els else thn) -> None
                    | _ -> chosen
                match chosen with
                | Some takeThen ->
                    folded <- folded + 1L
                    revision <- revision + 1
                    visit facts (if takeThen then thn else els)
                | None ->
                    finish facts node
                    visit facts thn
                    visit facts els
            | MultiLabel blocks ->
                finish facts node
                for _, pars, body in blocks do visit (List.fold shadow facts pars) body
            | Loop(vars, _, _, body, after) ->
                finish facts node
                visit (List.fold shadow facts vars) body
                visit facts after
            | _ ->
                finish facts node
                let bodyFacts = match exprBinder node with ValueSome v -> shadow facts v | ValueNone -> facts
                iterExprSteps (fun child -> visit bodyFacts child) node
    struct (results.[0], exposed, folded)

// The original jump positions bound nested groups. A newly rewritten group
// has no interval and falls back to an exact scan.
type private LabelEdgeIndex = {
    Defined: System.Collections.Generic.HashSet<string>
    Protected: System.Collections.Generic.HashSet<string>
    Intervals: System.Collections.Generic.Dictionary<Expr, struct (int * int)>
    Positions: System.Collections.Generic.Dictionary<string, ResizeArray<int>>
}

let private indexLabelEdges expr =
    let defined = System.Collections.Generic.HashSet<string>()
    let protectedLabels = System.Collections.Generic.HashSet<string>()
    // The index is keyed by label, not scope. A shadowed name cannot
    // participate in a projection across groups, nor can an unwind target.
    let define name =
        if not (defined.Add name) then protectedLabels.Add name |> ignore
    let intervals =
        System.Collections.Generic.Dictionary<Expr, struct (int * int)>(HashIdentity.Reference)
    let positions = System.Collections.Generic.Dictionary<string, ResizeArray<int>>(System.StringComparer.Ordinal)
    let work = System.Collections.Generic.Stack<struct (Expr * int)>()
    let mutable position = 0
    work.Push(struct (expr, -1))
    while work.Count > 0 do
        let struct (node, start) = work.Pop()
        if start >= 0 then
            intervals.[node] <- struct (start, position)
        else
            match node with
            | MultiLabel blocks ->
                for name, _, _ in blocks do define name
                work.Push(struct (node, position))
            | Label(name, _) -> define name
            | PushCatch(name, _) | PushCatchFrame(_, name, _, _) | Throw(name, _) ->
                protectedLabels.Add name |> ignore
            | Goto label | GotoArgs(label, _) ->
                match positions.TryGetValue label with
                | true, entries -> entries.Add position
                | false, _ ->
                    let entries = ResizeArray()
                    entries.Add position
                    positions.[label] <- entries
                position <- position + 1
            | _ -> ()
            iterExprSteps (fun child -> work.Push(struct (child, -1))) node
    { Intervals = intervals; Positions = positions; Defined = defined; Protected = protectedLabels }

let private edgeIndexMayTarget (index: LabelEdgeIndex) (paramsByLabel: Map<string, VReg list>) nested =
    match index.Intervals.TryGetValue nested with
    | false, _ -> true
    | true, struct (first, last) ->
        paramsByLabel
        |> Map.exists (fun label _ ->
            match index.Positions.TryGetValue label with
            | false, _ -> false
            | true, positions ->
                let mutable lo, hi = 0, positions.Count
                while lo < hi do
                    let mid = lo + (hi - lo) / 2
                    if positions.[mid] < first then lo <- mid + 1
                    else hi <- mid
                lo < positions.Count && positions.[lo] < last)

// Keep applications as ordered arguments. Only a bare jump can rely on
// implicit assignments in the consecutive LetAtoms immediately before it.
let private iterLabelEdges index (blockParams: Map<string, VReg list>) (blocks: (string * VReg list * Expr) list) visit =
    let work = System.Collections.Generic.Stack<Expr>()
    for _, _, body in blocks do work.Push body
    while work.Count > 0 do
        let mutable node = work.Pop()
        let mutable assignmentsRev = []
        let mutable scanning = true
        while scanning do
            match node with
            | LetAtom(v, atom, body) ->
                assignmentsRev <- (v, atom) :: assignmentsRev
                node <- body
            | _ -> scanning <- false
        match node with
        | Goto label when Map.containsKey label blockParams -> visit label None assignmentsRev
        | GotoArgs(label, args) when Map.containsKey label blockParams -> visit label (Some args) assignmentsRev
        | MultiLabel _ when not (edgeIndexMayTarget index blockParams node) -> ()
        | _ -> iterExprSteps (fun child -> work.Push child) node

// Facts are universal over applications: a constant survives only if
// every call supplies it. Bare jumps cannot project a multi-value payload.
type private ApplicationFacts = { Constants: Map<VReg, int64>; CanSplit: bool }

let private applicationFacts index formals blocks =
    let facts = System.Collections.Generic.Dictionary<string, ApplicationFacts>()
    iterLabelEdges index formals blocks (fun name args assignments ->
        let pars = formals.[name]
        let seen, prior = facts.TryGetValue name
        let literal known p arg =
            match arg with
            | Lit n when not seen || Map.tryFind p prior.Constants = Some n -> Map.add p n known
            | _ -> known
        let constants, canSplit =
            match args with
            | Some actuals when actuals.Length = pars.Length ->
                List.fold2 literal Map.empty pars actuals, true
            | Some _ -> Map.empty, false
            | None ->
                let known = pars |> List.fold (fun acc p ->
                    match List.tryFind (fun (v, _) -> v = p) assignments with
                    | Some (_, arg) -> literal acc p arg
                    | None -> acc) Map.empty
                match pars, assignments with
                | [p], (v, arg) :: _ when v = p && arg <> Vreg p -> known, true
                | _ -> known, false
        facts.[name] <- { Constants = constants; CanSplit = canSplit && (not seen || prior.CanSplit) })
    facts

let private labelBoolParamSpecializationEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_BOOL_LABEL_PARAMS") <> "0"

type private Selector = {
    Slot: int
    TrueLabel: string
    FalseLabel: string
    Raw: bool
    ThenBody: Expr
    ElseBody: Expr
    Continuations: (string * VReg list * Expr) list
}

// k(..., b, ...) = if b then t else f. Replace each application with
// a branch to kt(payload) or kf(payload). All operands are already atoms.
let private branchToSelector spec atom payload =
    let jump label = if List.isEmpty payload then Goto label else GotoArgs(label, payload)
    let known =
        match atom with
        | Lit n -> if spec.Raw then tryRawBoolLiteral n else tryTaggedBoolLiteral n
        | Vreg _ -> None
    match known with
    | Some take -> jump (if take then spec.TrueLabel else spec.FalseLabel)
    | None -> rebuildCase spec.Raw atom (jump spec.TrueLabel) (jump spec.FalseLabel)

let private specializeLabelParams split functionParams expr =
    let mutable constants = 0L
    let mutable selectors = 0L
    let index = lazy (indexLabelEdges expr)
    let mutable lastId = -1
    let fresh (p: VReg) =
        if lastId < 0 then
            lastId <- List.fold (fun n (v: VReg) -> max n v.Id) (exprMaxVReg expr) functionParams
        lastId <- lastId + 1
        VReg.like lastId p

    let specializeGroup group blocks =
        let formals =
            blocks |> List.choose (function
                | name, (_ :: _ as pars), _ when not (index.Value.Protected.Contains name) -> Some(name, pars)
                | _ -> None) |> Map.ofList
        if formals.IsEmpty then group else
        let facts = applicationFacts index.Value formals blocks
        let literals =
            facts |> Seq.choose (fun kv ->
                if kv.Value.Constants.IsEmpty then None else Some(kv.Key, kv.Value.Constants)) |> Map.ofSeq
        let known name = Map.tryFind name literals |> Option.defaultValue Map.empty
        let remaining name pars =
            let values = known name
            if values.IsEmpty then pars else List.filter (fun p -> not (Map.containsKey p values)) pars
        let choose (name, pars, body) =
            match facts.TryGetValue name with
            | true, info when info.CanSplit ->
                // A nested entry is transparent only if it cannot be re-entered.
                // Do not lift sibling continuations across payload binders.
                let branch, rest =
                    match body with
                    | MultiLabel ((entry, [], (CaseRawBool _ | CaseTaggedBool _ as test)) :: tail)
                        when List.length pars = 1 && not (index.Value.Protected.Contains entry)
                             && not (index.Value.Positions.ContainsKey entry) -> test, tail
                    | _ -> body, []
                match branch with
                | CaseTaggedBool(Vreg p, t, f) | CaseRawBool(Vreg p, t, f)
                    when not (Map.containsKey p info.Constants) && List.contains p pars
                         && not (exprUsesVReg p t || exprUsesVReg p f)
                         && not (rest |> List.exists (fun (_, ps, b) -> List.contains p ps || exprUsesVReg p b)) ->
                    let yes, no = name + "$bool_true", name + "$bool_false"
                    if index.Value.Defined.Contains yes || index.Value.Defined.Contains no
                       || index.Value.Protected.Contains yes || index.Value.Protected.Contains no then None
                    else
                        Some(name, { Slot = remaining name pars |> List.findIndex ((=) p)
                                     TrueLabel = yes; FalseLabel = no
                                     Raw = (match branch with CaseRawBool _ -> true | _ -> false)
                                     ThenBody = t; ElseBody = f; Continuations = rest })
                | _ -> None
            | _ -> None
        let splits =
            match blocks with
            | _ :: targets when split && facts.Count > 0 -> targets |> List.choose choose |> Map.ofList
            | _ -> Map.empty
        if literals.IsEmpty && splits.IsEmpty then group else
        // Rewrite the applications and definitions from the same projections.
        // A bare jump's implicit assignments are consecutive in postorder.
        let rewriteSites body =
            let mutable implicitValues = Map.empty
            rewriteBottomUp (fun changed child node ->
                match node with
                | Goto label ->
                    implicitValues <- known label
                    node
                | LetAtom(v, atom, tail) when not implicitValues.IsEmpty ->
                    if Map.containsKey v implicitValues then child tail
                    elif changed || literalOperand implicitValues atom then
                        LetAtom(v, withLiteral implicitValues atom, child tail)
                    else node
                | _ ->
                    implicitValues <- Map.empty
                    match node with
                    | LetAtom(v, atom, Goto label) ->
                        match Map.tryFind label splits with
                        | Some spec when formals.[label] = [v] -> branchToSelector spec atom []
                        | _ -> node
                    | GotoArgs(label, args) ->
                        let values = known label
                        let actuals =
                            if values.IsEmpty then args else
                            List.zip formals.[label] args
                            |> List.choose (fun (p, a) -> if Map.containsKey p values then None else Some a)
                        match Map.tryFind label splits with
                        | Some spec -> branchToSelector spec actuals.[spec.Slot] (List.removeAt spec.Slot actuals)
                        | None when values.IsEmpty -> node
                        | None -> GotoArgs(label, actuals)
                    | _ -> if changed then mapChildren child node else node) body
        let specialize (name, pars, body) =
            let values = known name
            let pars = remaining name pars
            let rewrite b =
                if values.IsEmpty then rewriteSites b else
                let struct (b', _, _) = rewriteKnownLiterals None values b
                rewriteSites b'
            constants <- constants + int64 values.Count
            match Map.tryFind name splits with
            | None -> [name, pars, rewrite body]
            | Some spec ->
                selectors <- selectors + 1L
                let payload = List.removeAt spec.Slot pars
                // The two arms must not share SSA binders or GC identities.
                let other = List.map fresh payload
                let otherwise = rewrite spec.ElseBody
                let renamed =
                    if payload.IsEmpty then otherwise else
                    let names = List.zip payload other |> Map.ofList
                    let rename v = Map.tryFind v names |> Option.defaultValue v
                    rewriteBottomUp (fun _ child -> mapNode rename child) otherwise
                (spec.TrueLabel, payload, rewrite spec.ThenBody) ::
                (spec.FalseLabel, other, renamed) ::
                (spec.Continuations |> List.map (fun (n, ps, b) -> n, ps, rewriteSites b))
        MultiLabel(List.collect specialize blocks)

    let body = rewriteLabelGroups specializeGroup expr
    body, { emptyStats with LabelConstParamsSpecialized = constants; LabelBoolParamsSpecialized = selectors }

/// Expose raw comparisons to codegen and propagate their results in the
/// dominated arms. The pass can be run independently of CSE and label cleanup.
let private exposeCompareBranchesWith enabled expr =
    if enabled then
        let struct (body, exposed, folded) = rewriteKnownLiterals (Some(collectReferencedLabels true expr)) Map.empty expr
        body, { emptyStats with CompareBranchesExposed = exposed; BranchesFolded = folded }
    else
        expr, emptyStats

let exposeCompareBranches expr =
    exposeCompareBranchesWith (compareBranchExposureEnabled()) expr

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

// All pure-inlineable primitives are LowOps accepted by simpleDirectInlinePrim.
// Check the one resulting body predicate and its size budget in the same walk.
// At node (maxNodes + 1) do not inspect that node or enqueue its children.
let private smallDirectInlineShape maxNodes expr =
    let work = System.Collections.Generic.Stack<Expr>()
    let mutable remaining = maxNodes
    let mutable allowed = true
    let mutable branching = false
    work.Push expr
    while allowed && remaining <> 0 && work.Count <> 0 do
        remaining <- remaining - 1
        match work.Pop() with
        | LetAtom(_, _, body) -> work.Push body
        | LetPrim(_, prim, _, body) when simpleDirectInlinePrim prim -> work.Push body
        | LetHeapRecord(_, _, _, body) -> work.Push body
        | LetHeapLoad(_, W32, _, _, body) -> work.Push body
        | CaseTaggedBool(_, thn, els) | CaseRawBool(_, thn, els) ->
            branching <- true
            work.Push els
            work.Push thn
        | Return _ -> ()
        | _ -> allowed <- false
    if allowed && work.Count = 0 then ValueSome branching else ValueNone

[<Struct>]
type private InlineWork =
    | VisitInline of input: Expr
    | InlineBlocks of tail: (string * VReg list * Expr) list
    | FinishInline of original: Expr * resultBase: int * before: int64

let private simpleDirectInliningEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_LOWIR_INLINE_SIMPLE_DIRECT") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

/// Functions a front-end requires kept out of line and retained (e.g. `[<NoAlloc>]`,
/// `[<NoPreempt>]`, `[<SpinLockAcquire>]`, `[<SpinLockRelease>]`, `[<SpinLockForbid>]`).
let mutable keepOutOfLine : string -> bool = fun _ -> false

let private inlineSmallDirectCalls (contract: ProgramOptimizationContract) (program: Program) : Program * OptimizeStats =
    let allowSimpleOpenWorld = simpleDirectInliningEnabled()
    let walkProgram visit program =
        let work = System.Collections.Generic.Stack<Expr>()
        work.Push program.Main
        for f in program.Functions do work.Push f.Body
        while work.Count <> 0 do
            let node = work.Pop()
            visit node
            iterExprSteps work.Push node
    let directCallCounts = System.Collections.Generic.Dictionary<string, int>(System.StringComparer.Ordinal)
    let escapedOrIndirectRefs = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
    if contract.WholeProgram then
        walkProgram (function
            | Call(_, func, _, _) ->
                let prev = match directCallCounts.TryGetValue func with true, n -> n | false, _ -> 0
                directCallCounts.[func] <- prev + 1
            | JsCall(_, func, _, _, _)
            | LetFuncAddr(_, func, _)
            | LetHeapRecord(_, { Kind = BuiltinMetadata.ClosureSlots _; Ctor = func }, _, _) ->
                escapedOrIndirectRefs.Add func |> ignore
            | _ -> ()) program
    let inlineables =
        program.Functions
        |> List.choose (fun f ->
            if f.DirectCallAbi
               && not f.ThisParam
               && f.Params.Length <= 6
               && not (contract.IsPinnedFunction f.Name)
               && not (contract.IsPinnedRuntimeContract f.Name)
               && not (keepOutOfLine f.Name)
               && (contract.WholeProgram || allowSimpleOpenWorld) then
                let singleUseDirect =
                    contract.WholeProgram
                    && not (escapedOrIndirectRefs.Contains f.Name)
                    && (match directCallCounts.TryGetValue f.Name with true, n -> n <= 1 | false, _ -> true)
                let maxNodes = if singleUseDirect then 128 else 48
                match smallDirectInlineShape maxNodes f.Body with
                | ValueSome branching -> Some(f.Name, (f, branching))
                | ValueNone -> None
            else
                None)
        |> Map.ofList
    if inlineables.IsEmpty then
        program, emptyStats
    else
        let mutable inlined = 0L
        // Assembly label lookup includes function symbols and catch targets. Reserve
        // their names too, but only scan for names if a call actually needs a join.
        let reservedLabels = lazy (
            let used = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
            for f in program.Functions do used.Add f.Name |> ignore
            walkProgram (function
                | Label(name, _) | Goto name | GotoArgs(name, _) | Throw(name, _)
                | PushCatch(name, _) | PushCatchFrame(_, name, _, _)
                | Call(_, name, _, _) | JsCall(_, name, _, _, _) | LetFuncAddr(_, name, _) ->
                    used.Add name |> ignore
                | MultiLabel blocks -> for name, _, _ in blocks do used.Add name |> ignore
                | _ -> ()) program
            used)
        let mutable labelId = 0
        let rec freshLabel () =
            let name = "$inline" + string labelId
            labelId <- labelId + 1
            if reservedLabels.Value.Contains name then freshLabel () else name

        let inlineBody next (callee: FunDef) branching args result cont =
            let parameters = List.fold2 (fun env p a -> Map.add p a env) Map.empty callee.Params args
            let substAtom env atom =
                match atom with
                | Vreg v -> Map.tryFind v env |> Option.defaultValue atom
                | Lit _ -> atom
            let join =
                match cont with
                | Return _ -> ValueNone // already a single terminal instruction
                | _ when branching -> ValueSome(freshLabel())
                | _ -> ValueNone
            // The candidate walk bounds recursion. Extend the substitution only
            // inside the binder's body, never in its RHS or a sibling arm.
            let rec clone env e =
                match e with
                | LetAtom(v, atom, body) ->
                    let v' = VReg.like (next()) v
                    LetAtom(v', substAtom env atom, clone (Map.add v (Vreg v') env) body)
                | LetPrim(v, prim, args, body) ->
                    let v' = VReg.like (next()) v
                    LetPrim(v', prim, List.map (substAtom env) args, clone (Map.add v (Vreg v') env) body)
                | LetHeapRecord(v, record, elems, body) ->
                    let v' = VReg.like (next()) v
                    LetHeapRecord(v', record, List.map (substAtom env) elems, clone (Map.add v (Vreg v') env) body)
                | LetHeapLoad(v, width, ptr, offset, body) ->
                    let v' = VReg.like (next()) v
                    LetHeapLoad(v', width, substAtom env ptr, offset, clone (Map.add v (Vreg v') env) body)
                | CaseTaggedBool(cond, thn, els) ->
                    CaseTaggedBool(substAtom env cond, clone env thn, clone env els)
                | CaseRawBool(cond, thn, els) ->
                    CaseRawBool(substAtom env cond, clone env thn, clone env els)
                | Return atom ->
                    let value = substAtom env atom
                    match join with
                    | ValueSome label -> GotoArgs(label, [value])
                    | ValueNone -> LetAtom(result, value, cont)
                | _ ->
                    failwithf "non-inlineable body reached in LowIR direct-call inliner: %A" (e.GetType().Name)
            let entry = clone parameters callee.Body
            match join with
            | ValueNone -> entry
            | ValueSome label ->
                // Keep the call's assignment in caller scope. In particular a
                // destination can itself be an enclosing block's parameter.
                let phi = VReg.like (next()) result
                MultiLabel [freshLabel(), [], entry; label, [phi], LetAtom(result, Vreg phi, cont)]
        let rewriteExpr (next: unit -> int) expr =
            // rewriteBottomUp visits siblings right-to-left. Register numbers
            // depend on the original left-to-right, continuation-first order.
            let work = System.Collections.Generic.Stack<InlineWork>()
            let results = ResizeArray<Expr>()
            let mutable cursor = 0
            let child (_: Expr) =
                let body = results.[cursor]
                cursor <- cursor + 1
                body
            let finish node = work.Push(FinishInline(node, results.Count, inlined))
            work.Push(VisitInline expr)
            while work.Count <> 0 do
                match work.Pop() with
                | VisitInline node ->
                    match successors node with
                    | NoBodies -> results.Add node
                    | OneBody(_, body) ->
                        finish node
                        work.Push(VisitInline body)
                    | TwoBodies(first, second) ->
                        finish node
                        work.Push(VisitInline second)
                        work.Push(VisitInline first)
                    | BlockBodies blocks ->
                        finish node
                        work.Push(InlineBlocks blocks)
                | InlineBlocks [] -> ()
                | InlineBlocks ((_, _, body) :: rest) ->
                    if not rest.IsEmpty then work.Push(InlineBlocks rest)
                    work.Push(VisitInline body)
                | FinishInline(node, start, before) ->
                    cursor <- start
                    let result =
                        match node with
                        | Call(v, func, args, _) ->
                            match inlineables.TryFind func with
                            | Some(callee, branching) when args.Length = callee.Params.Length ->
                                inlined <- inlined + 1L
                                inlineBody next callee branching args v results.[start]
                            | _ when before <> inlined -> Call(v, func, args, results.[start])
                            | _ -> node
                        | _ when before <> inlined -> mapChildren child node
                        | _ -> node
                    results.RemoveRange(start, results.Count - start)
                    results.Add result
            results.[0]
        let rewriteFunction f =
            let mutable nextVReg = (f.Params |> List.fold (fun n p -> max n p.Id) (exprMaxVReg f.Body)) + 1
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

        let refs = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
        walkProgram (function
            | Call(_, func, _, _)
            | JsCall(_, func, _, _, _)
            | LetFuncAddr(_, func, _)
            | LetHeapRecord(_, { Kind = BuiltinMetadata.ClosureSlots _; Ctor = func }, _, _) ->
                refs.Add func |> ignore
            | _ -> ()) rewritten
        let functions' =
            rewritten.Functions
            |> List.filter (fun f ->
                refs.Contains f.Name
                || not f.DirectCallAbi
                || f.ThisParam
                || f.EnvParam
                || contract.IsPinnedFunction f.Name
                || contract.IsPinnedRuntimeContract f.Name
                || keepOutOfLine f.Name)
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
        | LetStackAlloc(_, _, b)
        | LetFuncAddr(_, _, b)
        | LetArgCount(_, b)
        | LetArgsBase(_, b)
        | PushCatch(_, b)
        | PopCatch b
        | Label(_, b)
        | LetICGet(_, _, _, _, b)
        | LetICSet(_, _, _, _, _, _, _, b)
        | Call(_, _, _, b)
        | CallIndirect(_, _, _, b)
        | CallDirect(_, _, _, b)
        | JsCall(_, _, _, _, b)
        | JsCallIndirect(_, _, _, _, b)
        | LetJsNewArray(_, _, b)
        | LetHeapRecord(_, _, _, b) ->
            work.Push b
        | CaseTaggedBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            work.Push els
            work.Push thn
        | Switch(_, _, cases, def) ->
            work.Push def
            for _, arm in cases do work.Push arm
        | PushCatchFrame(_, _, body, afterBody) ->
            work.Push afterBody
            work.Push body
        | Return _
        | TailCall _
        | Goto _
        | GotoArgs _
        | Throw _
        | ThrowWithUnwind _ ->
            ()
    protectedVRegs

let private literalAtomForwardingEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_LITERAL_ATOMS") <> "0"

/// Free-register sets of optimizeExpr, updated without rebuilding a set that
/// would come out equal (F# Set.add / Set.remove copy the search path even when
/// the element is already there / absent).
let inline private removeFree (id: int) (free: Set<int>) =
    if free.Contains id then free.Remove id else free

let private addAtomFree (atom: Atom) (free: Set<int>) =
    match atom with
    | Lit _ -> free
    | Vreg v -> if free.Contains v.Id then free else free.Add v.Id

let rec private addAtomsFree (atoms: Atom list) (free: Set<int>) =
    match atoms with
    | [] -> free
    | atom :: rest -> addAtomsFree rest (addAtomFree atom free)

let private unionFree (a: Set<int>) (b: Set<int>) =
    if a.IsEmpty then b elif b.IsEmpty then a else Set.union a b

let private optimizeExpr foldBranches purePrimDce forwardLiteralAtoms expr =
    let unwindTargets = lazy (collectReferencedLabels false expr)
    let protectedVRegs = collectProtectedVRegs expr
    let mutable stats = emptyStats
    let mutable uncountedRewrite = false

    let isProtected v = protectedVRegs.Contains v
    let removeParam free (v: VReg) = removeFree v.Id free
    let bindingIsDead v free = not (isProtected v) && not (Set.contains v.Id free)
    let invalidateAtomAlias target (aliases: ScopedDictionary<VReg, Atom>) =
        aliases.Remove target
        aliases.Invalidate target
    let dropAtomAliasesFor vars aliases =
        vars |> List.iter (fun v -> invalidateAtomAlias v aliases)

    let dropPrunedGotoArgs (keepByLabel: Map<string, bool list>) expr =
        rewriteNodes (fun e ->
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
            | _ -> e) expr

    let work = System.Collections.Generic.Stack<unit -> unit>()
    let results = System.Collections.Generic.Stack<Expr * Set<int>>()
    let rec goWithAliases (aliases: ScopedDictionary<VReg, Atom>) expr =
        let addAlias v atom = aliases.Set(v, atom)
        let subst = substAtom aliases.Data
        let substList = substAtoms aliases.Data
        let bind v = invalidateAtomAlias v aliases
        let frames = ResizeArray<(Expr * Set<int> -> Expr * Set<int>)>()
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
                    addAlias v (Lit lit)
                | Vreg src when v <> src && not (isProtected v) ->
                    stats <- { stats with AliasBindingsForwarded = stats.AliasBindingsForwarded + 1L }
                    addAlias v (Vreg src)
                | _ ->
                    frames.Add(fun (body', bodyFree) ->
                        if bindingIsDead v bodyFree then
                            stats <- { stats with LetAtomsRemoved = stats.LetAtomsRemoved + 1L }
                            body', bodyFree
                        else
                            LetAtom(v, atom', body'), addAtomFree atom' (removeFree v.Id bodyFree))
                current <- body
            | LetPrim(v, prim, args, body) ->
                let args' = substList args
                bind v
                match prim with
                | LowOp op ->
                    match tryEvalLiteralLowOp op args' with
                    | Some lit when forwardLiteralAtoms && not (isProtected v) ->
                        stats <- { stats with LiteralBindingsForwarded = stats.LiteralBindingsForwarded + 1L }
                        addAlias v (Lit lit)
                    | Some lit ->
                        uncountedRewrite <- true
                        frames.Add(fun (body', bodyFree) ->
                            if bindingIsDead v bodyFree then
                                stats <- { stats with PrimitiveBindingsRemoved = stats.PrimitiveBindingsRemoved + 1L }
                                body', bodyFree
                            else
                                LetAtom(v, Lit lit, body'), removeFree v.Id bodyFree)
                    | None ->
                        match tryIntegerIdentity v op args' with
                        | ValueSome src when not (isProtected v) ->
                            addAlias v (Vreg src)
                            // Rebinding src kills the alias, not the saved value.
                            // Retain its producer if such a use survives substitution.
                            frames.Add(fun (body', bodyFree) ->
                                if bindingIsDead v bodyFree then
                                    stats <- { stats with PrimitiveBindingsRemoved = stats.PrimitiveBindingsRemoved + 1L }
                                    body', bodyFree
                                else
                                    LetPrim(v, prim, args', body'), addAtomFree (Vreg src) (removeFree v.Id bodyFree))
                        | _ ->
                            frames.Add(fun (body', bodyFree) ->
                                if purePrimDce && bindingIsDead v bodyFree && purePrimitiveCanDrop prim then
                                    stats <- { stats with PrimitiveBindingsRemoved = stats.PrimitiveBindingsRemoved + 1L }
                                    body', bodyFree
                                else
                                    LetPrim(v, prim, args', body'), addAtomsFree args' (removeFree v.Id bodyFree))
                | _ ->
                    frames.Add(fun (body', bodyFree) ->
                        if purePrimDce && bindingIsDead v bodyFree && purePrimitiveCanDrop prim then
                            stats <- { stats with PrimitiveBindingsRemoved = stats.PrimitiveBindingsRemoved + 1L }
                            body', bodyFree
                        else
                            LetPrim(v, prim, args', body'), addAtomsFree args' (removeFree v.Id bodyFree))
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
                        LetPtrAdd(v, ptr', offset', body'), addAtomFree ptr' (addAtomFree offset' (removeFree v.Id bodyFree)))
                current <- body
            | LetFuncAddr(v, funcName, body) ->
                bind v
                frames.Add(fun (body', bodyFree) ->
                    if bindingIsDead v bodyFree then
                        stats <- { stats with FuncAddrBindingsRemoved = stats.FuncAddrBindingsRemoved + 1L }
                        body', bodyFree
                    else
                        LetFuncAddr(v, funcName, body'), removeFree v.Id bodyFree)
                current <- body
            | Call(v, func, args, body) ->
                let args' = substList args
                bind v
                frames.Add(fun (body', bodyFree) ->
                    Call(v, func, args', body'), addAtomsFree args' (removeFree v.Id bodyFree))
                current <- body
            | CallIndirect(v, addr, args, body) ->
                let addr' = subst addr
                let args' = substList args
                bind v
                frames.Add(fun (body', bodyFree) ->
                    CallIndirect(v, addr', args', body'), addAtomFree addr' (addAtomsFree args' (removeFree v.Id bodyFree)))
                current <- body
            | CallDirect(v, addr, args, body) ->
                let args' = substList args
                bind v
                frames.Add(fun (body', bodyFree) ->
                    CallDirect(v, addr, args', body'), addAtomsFree args' (removeFree v.Id bodyFree))
                current <- body
            | JsCall(v, func, thisArg, args, body) ->
                let thisArg' = subst thisArg
                let args' = substList args
                bind v
                frames.Add(fun (body', bodyFree) ->
                    JsCall(v, func, thisArg', args', body'), addAtomFree thisArg' (addAtomsFree args' (removeFree v.Id bodyFree)))
                current <- body
            | JsCallIndirect(v, addr, thisArg, args, body) ->
                let addr' = subst addr
                let thisArg' = subst thisArg
                let args' = substList args
                bind v
                frames.Add(fun (body', bodyFree) ->
                    JsCallIndirect(v, addr', thisArg', args', body'), addAtomFree addr' (addAtomFree thisArg' (addAtomsFree args' (removeFree v.Id bodyFree))))
                current <- body
            | LetAllocPtr(v, body) ->
                bind v
                frames.Add(fun (body', bodyFree) -> LetAllocPtr(v, body'), removeFree v.Id bodyFree)
                current <- body
            | LetStackAlloc(v, bytes, body) ->
                bind v
                frames.Add(fun (body', bodyFree) -> LetStackAlloc(v, bytes, body'), removeFree v.Id bodyFree)
                current <- body
            | SetAllocPtr(atom, body) ->
                let atom' = subst atom
                frames.Add(fun (body', bodyFree) -> SetAllocPtr(atom', body'), addAtomFree atom' bodyFree)
                current <- body
            | LetLoad(v, width, ptr, body) ->
                let ptr' = subst ptr
                bind v
                frames.Add(fun (body', bodyFree) -> LetLoad(v, width, ptr', body'), addAtomFree ptr' (removeFree v.Id bodyFree))
                current <- body
            | Store(width, ptr, value, body) ->
                let ptr' = subst ptr
                let value' = subst value
                frames.Add(fun (body', bodyFree) -> Store(width, ptr', value', body'), addAtomFree ptr' (addAtomFree value' (bodyFree)))
                current <- body
            | LetHeapLoad(v, width, ptr, offset, body) ->
                let ptr' = subst ptr
                bind v
                frames.Add(fun (body', bodyFree) -> LetHeapLoad(v, width, ptr', offset, body'), addAtomFree ptr' (removeFree v.Id bodyFree))
                current <- body
            | HeapStore(width, ptr, offset, value, body) ->
                let ptr' = subst ptr
                let value' = subst value
                frames.Add(fun (body', bodyFree) -> HeapStore(width, ptr', offset, value', body'), addAtomFree ptr' (addAtomFree value' (bodyFree)))
                current <- body
            | LetArgCount(v, body) ->
                bind v
                frames.Add(fun (body', bodyFree) -> LetArgCount(v, body'), removeFree v.Id bodyFree)
                current <- body
            | LetArgsBase(v, body) ->
                bind v
                frames.Add(fun (body', bodyFree) -> LetArgsBase(v, body'), removeFree v.Id bodyFree)
                current <- body
            | LetICGet(v, obj, propHash, icDataAddr, body) ->
                let obj' = subst obj
                bind v
                frames.Add(fun (body', bodyFree) -> LetICGet(v, obj', propHash, icDataAddr, body'), addAtomFree obj' (removeFree v.Id bodyFree))
                current <- body
            | LetICSet(v, obj, keyStr, value, propHash, icDataAddr, isStrict, body) ->
                let obj' = subst obj
                let keyStr' = subst keyStr
                let value' = subst value
                bind v
                frames.Add(fun (body', bodyFree) ->
                    LetICSet(v, obj', keyStr', value', propHash, icDataAddr, isStrict, body'),
                    addAtomFree obj' (addAtomFree keyStr' (addAtomFree value' (removeFree v.Id bodyFree))))
                current <- body
            | PushCatch(handlerLabel, body) ->
                frames.Add(fun (body', bodyFree) -> PushCatch(handlerLabel, body'), bodyFree)
                current <- body
            | PopCatch body ->
                frames.Add(fun (body', bodyFree) -> PopCatch body', bodyFree)
                current <- body
            | LetJsNewArray(v, elems, body) ->
                let elems' = substList elems
                bind v
                frames.Add(fun (body', bodyFree) -> LetJsNewArray(v, elems', body'), addAtomsFree elems' (removeFree v.Id bodyFree))
                current <- body
            | LetHeapRecord(v, record, elems, body) ->
                let elems' = substList elems
                bind v
                frames.Add(fun (body', bodyFree) ->
                    if canRemoveDeadHeapRecord record && bindingIsDead v bodyFree then
                        stats <- { stats with DeadFSharpAggregatesRemoved = stats.DeadFSharpAggregatesRemoved + 1L }
                        body', bodyFree
                    else
                        LetHeapRecord(v, record, elems', body'), addAtomsFree elems' (removeFree v.Id bodyFree))
                current <- body
            | Label(name, body) ->
                frames.Add(fun (body', free) -> Label(name, body'), free)
                current <- body
            | _ ->
                scanning <- false

        let finish result =
            let mutable value = result
            for i = frames.Count - 1 downto 0 do value <- frames.[i] value
            results.Push value
        let pair build first second =
            work.Push(fun () ->
                let right = results.Pop()
                finish (build (results.Pop()) right))
            work.Push second
            work.Push first
        let withRollback visit =
            fun () ->
                let mark = aliases.Checkpoint()
                work.Push(fun () -> aliases.Rollback mark)
                visit()
        match current with
        | CaseTaggedBool(cond, thn, els) | CaseRawBool(cond, thn, els) ->
            let raw = match current with CaseRawBool _ -> true | _ -> false
            let chosen =
                match cond with
                | Lit n when foldBranches -> if raw then tryRawBoolLiteral n else tryTaggedBoolLiteral n
                | _ -> None
            // A branch that defines a catch handler (or a Throw's continuation) stays:
            // those are reached through the catch frame, not lexically.
            let chosen =
                match chosen with
                | Some takeThen when definesAnyLabel unwindTargets.Value (if takeThen then els else thn) -> None
                | _ -> chosen
            match chosen with
            | Some takeThen ->
                stats <- { stats with BranchesFolded = stats.BranchesFolded + 1L }
                if frames.Count <> 0 then work.Push(fun () -> finish (results.Pop()))
                work.Push(fun () -> goWithAliases aliases (if takeThen then thn else els))
            | None ->
                let cond' = subst cond
                pair (fun (t, tf) (e, ef) -> rebuildCase raw cond' t e, addAtomFree cond' (unionFree tf ef))
                    (withRollback (fun () -> goWithAliases aliases thn))
                    (fun () -> goWithAliases aliases els)
        | Return atom ->
            let atom' = subst atom
            finish (Return atom', atomUses atom')
        | TailCall(fn, args) ->
            let args' = substList args
            finish (TailCall(fn, args'), addAtomsFree args' Set.empty)
        | Switch(width, scrut, cases, def) ->
            let scrut' = subst scrut
            let revCases = List.rev cases
            work.Push(fun () ->
                let def', defFree = results.Pop()
                let mutable free = addAtomFree scrut' defFree
                let mutable rebuiltCases = []
                for (k, _) in revCases do
                    let arm', armFree = results.Pop()
                    free <- unionFree free armFree
                    rebuiltCases <- (k, arm') :: rebuiltCases
                finish (Switch(width, scrut', rebuiltCases, def'), free))
            work.Push(withRollback (fun () -> goWithAliases aliases def))
            for (_, arm) in revCases do
                work.Push(withRollback (fun () -> goWithAliases aliases arm))
        | Goto _ -> finish (current, Set.empty)
        | GotoArgs(name, args) ->
            let args' = substList args
            finish (GotoArgs(name, args'), addAtomsFree args' Set.empty)
        | MultiLabel blocks ->
            let reversed = List.rev blocks
            work.Push(fun () ->
                let mutable free = Set.empty
                let mutable rebuilt = []
                let mutable keepByLabel = Map.empty
                for name, pars, _ in reversed do
                    let body', bodyFree = results.Pop()
                    let pars' = pars |> List.filter (fun p -> Set.contains p.Id bodyFree)
                    let removed = pars.Length - pars'.Length
                    if removed <> 0 then
                        stats <- { stats with MultiLabelParamsRemoved = stats.MultiLabelParamsRemoved + int64 removed }
                        keepByLabel <- Map.add name (pars |> List.map (fun p -> Set.contains p.Id bodyFree)) keepByLabel
                    free <- unionFree free (List.fold removeParam bodyFree pars')
                    rebuilt <- (name, pars', body') :: rebuilt
                if not keepByLabel.IsEmpty then
                    rebuilt <- rebuilt |> List.map (fun (n, ps, b) -> n, ps, dropPrunedGotoArgs keepByLabel b)
                finish (MultiLabel rebuilt, free))
            for _, pars, body in reversed do
                work.Push(withRollback (fun () ->
                    dropAtomAliasesFor pars aliases
                    goWithAliases aliases body))
        | Loop(loopVars, initValues, condition, body, after) ->
            let initValues' = substList initValues
            let condition' = subst condition
            pair (fun (body', bodyFree) (after', afterFree) ->
                Loop(loopVars, initValues', condition', body', after'),
                addAtomsFree initValues' (addAtomFree condition' (unionFree (List.fold removeParam bodyFree loopVars) afterFree)))
                (withRollback (fun () ->
                    dropAtomAliasesFor loopVars aliases
                    goWithAliases aliases body))
                (fun () -> goWithAliases aliases after)
        | Throw(label, value) ->
            let value' = subst value
            finish (Throw(label, value'), atomUses value')
        | PushCatchFrame(ctxAddr, handlerLabel, body, after) ->
            let ctxAddr' = subst ctxAddr
            pair (fun (b, bf) (a, af) ->
                PushCatchFrame(ctxAddr', handlerLabel, b, a), addAtomFree ctxAddr' (unionFree bf af))
                (withRollback (fun () -> goWithAliases aliases body))
                (fun () -> goWithAliases aliases after)
        | ThrowWithUnwind(ctxAddr, value) ->
            let ctxAddr' = subst ctxAddr
            let value' = subst value
            finish (ThrowWithUnwind(ctxAddr', value'), addAtomFree ctxAddr' (atomUses value'))
        | _ -> finish (current, Set.empty)

    goWithAliases (newAliasFacts()) expr
    while work.Count <> 0 do (work.Pop())()
    let result = fst (results.Pop())
    (if not uncountedRewrite && stats = emptyStats then expr else result), stats

let optionsEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPTIMIZE") <> "0"

let private traceSetting = lazy (System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_TRACE") = "1")
/// Diagnostic switch, read once per process (nothing sets it in-process).
let traceEnabled () = traceSetting.Value

let private profileSetting = lazy (System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_PROFILE") = "1")

let private runPackPasses (passes: FunctionPass list) body =
    ((body, emptyStats), passes)
    ||> List.fold (fun (current, stats) pass ->
        let next, passStats = pass.Run current
        next, addStats stats passStats)

/// The environment switches of the per-body passes, read once per program
/// optimization rather than once per function body (an environment read costs
/// microseconds on Unix; there are many bodies per unit).
type private BodyPassSwitches =
    { FoldBranches: bool
      PurePrimDce: bool
      PrimitiveCse: bool
      CseBuiltinRules: CseBuiltinRule list
      DevirtClosureTargets: Map<string, FunDef>
      FoldSignClean: bool
      BoolLabelParams: bool
      LiteralAtoms: bool
      CompareBranchExposure: bool
      JumpLabelCleanup: bool }

let private readBodyPassSwitches () =
    { FoldBranches = System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_FOLD_BRANCHES") <> "0"
      PurePrimDce = System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_PRIM_DCE") <> "0"
      PrimitiveCse = primitiveCseEnabled()
      CseBuiltinRules = packRules.CseBuiltinRules
      DevirtClosureTargets = Map.empty
      FoldSignClean = signCleanFoldEnabled()
      BoolLabelParams = labelBoolParamSpecializationEnabled()
      LiteralAtoms = literalAtomForwardingEnabled()
      CompareBranchExposure = compareBranchExposureEnabled()
      JumpLabelCleanup = jumpLabelCleanupEnabled() }

let private licmEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_LICM") <> "0"

// Short-circuit label search without allocating a HashSet/list per block.
let private exprReferencesLabel (target: string) (expr: Expr) : bool =
    let work = System.Collections.Generic.Stack<Expr>()
    let mutable found = false
    work.Push expr
    while not found && work.Count <> 0 do
        match work.Pop() with
        | Goto name | GotoArgs(name, _) ->
            if name = target then found <- true
        | LetAtom(_, _, body)
        | LetPrim(_, _, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | LetHeapLoad(_, _, _, _, body)
        | HeapStore(_, _, _, _, body)
        | LetAllocPtr(_, body)
        | SetAllocPtr(_, body)
        | LetStackAlloc(_, _, body)
        | LetFuncAddr(_, _, body)
        | LetArgCount(_, body)
        | LetArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | LetICSet(_, _, _, _, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | CallDirect(_, _, _, body)
        | JsCall(_, _, _, _, body)
        | JsCallIndirect(_, _, _, _, body)
        | Label(_, body)
        | PopCatch body
        | LetJsNewArray(_, _, body)
        | LetHeapRecord(_, _, _, body) ->
            work.Push body
        | PushCatch(handlerLabel, body) ->
            if handlerLabel = target then found <- true
            else work.Push body
        | PushCatchFrame(_, handlerLabel, body, afterBody) ->
            if handlerLabel = target then found <- true
            else
                work.Push afterBody
                work.Push body
        | Throw(contLabel, _) ->
            if contLabel = target then found <- true
        | CaseTaggedBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            work.Push els
            work.Push thn
        | Switch(_, _, cases, def) ->
            work.Push def
            for _, arm in cases do work.Push arm
        | MultiLabel blocks ->
            for _, _, body in blocks do work.Push body
        | Loop(_, _, _, body, after) ->
            work.Push after
            work.Push body
        | Return _
        | TailCall _
        | ThrowWithUnwind _ ->
            ()
    found

// CRITICAL:
// - Strictly excludes "fsharp_private_immutable_field_get*" (not immutable in frontend emit).
// - Only hoists LowOp when dst and all Vreg operands are ValueKind.Int so Ref/Value
//   operands (e.g. QuoteLang absPtr = ref + heapBase) are never hoisted across GC.
let private canHoistLicmPrim (dst: VReg) prim (args: Atom list) =
    match prim with
    | LowOp op ->
        Op.isTotal op
        && dst.Kind = ValueKind.Int
        && (args |> List.forall (function Lit _ -> true | Vreg a -> a.Kind = ValueKind.Int))
    | LowIntrinsic _
    | LowJsOp _ -> false
    | prim ->
        match primopBuiltinName prim with
        | Some ("fsharp_array_len_smi"
              | "fsharp_byte_array_len_smi"
              | "fsharp_string_length_value"
              | "fsharp_string_length_unchecked_value"
              | "fsharp_ucd_data_length") -> true
        | _ -> false

let private coreLicmDisabled =
    System.Environment.GetEnvironmentVariable("RBT_DISABLE_CORE_LICM") = "1"
let private licmStatsEnabled =
    System.Environment.GetEnvironmentVariable("JS_LICM_STATS") = "1"
let mutable private coreLicmHoistedCount = 0L
let mutable private coreLicmPreheadersCreated = 0L

let private hoistLoopInvariantsLegacy expr =
    if not (licmEnabled()) then
        expr
    else
        let rec hasCandidate = function
            | LetPrim(v, prim, args, rest) -> canHoistLicmPrim v prim args || hasCandidate rest
            | LetAtom(_, _, rest) -> hasCandidate rest
            | _ -> false
        let findBlockIndex blocks target =
            let mutable idx = 0
            let mutable found = -1
            let mutable rest = blocks
            while found < 0 && not (List.isEmpty rest) do
                let n, _, _ = rest.Head
                if n = target then found <- idx
                idx <- idx + 1
                rest <- rest.Tail
            found
        let hoistGroup group blocks =
            let targetIdx, entryTrampoline =
                match blocks with
                | (entryName, [], Goto target) :: rest ->
                    let idx = findBlockIndex rest target
                    if idx >= 0 then idx + 1, Some entryName else 0, None
                | _ :: _ -> 0, None
                | [] -> -1, None
            if targetIdx < 0 then
                group
            else
                let headerName, _, headerBody = blocks.[targetIdx]
                // Bail out before any label/def scan when the header prefix has no hoistable prim.
                if not (hasCandidate headerBody) then
                    group
                elif entryTrampoline |> Option.exists (fun entryName ->
                        blocks |> List.exists (fun (_, _, b) -> exprReferencesLabel entryName b)) then
                    group
                elif not (blocks |> List.exists (fun (_, _, b) -> exprReferencesLabel headerName b)) then
                    group
                else
                    let defCounts = System.Collections.Generic.Dictionary<VReg, int>()
                    iterMultiLabelDefinedVRegs blocks (fun v ->
                        match defCounts.TryGetValue v with
                        | true, count -> defCounts.[v] <- count + 1
                        | false, _ -> defCounts.[v] <- 1)
                    let allParams = System.Collections.Generic.HashSet<VReg>()
                    for _, ps, _ in blocks do
                        for p in ps do allParams.Add p |> ignore
                    let hoisted = ResizeArray<VReg * Primop * Atom list>()
                    let hoistedDefs = System.Collections.Generic.HashSet<VReg>()
                    let skipped = ResizeArray<Expr -> Expr>()
                    let skippedDefs = System.Collections.Generic.HashSet<VReg>()
                    let skippedUses = System.Collections.Generic.HashSet<VReg>()
                    let mutable sawNonTotalSkipped = false
                    let rec scanPrefix cur =
                        match cur with
                        | LetPrim(v, prim, args, rest) ->
                            let isTotal = purePrimitiveCanDrop prim
                            let argsInvariant =
                                args |> List.forall (function
                                    | Lit _ -> true
                                    | Vreg a ->
                                        hoistedDefs.Contains a
                                        || (not (defCounts.ContainsKey a) && not (skippedDefs.Contains a)))
                            let selfRef = args |> List.exists (function Vreg a -> a = v | Lit _ -> false)
                            let uniqueDef =
                                match defCounts.TryGetValue v with
                                | true, 1 -> true
                                | _ -> false
                            let vSafe =
                                uniqueDef
                                && not (allParams.Contains v)
                                && not (skippedDefs.Contains v)
                                && not (skippedUses.Contains v)
                                && not selfRef
                            if canHoistLicmPrim v prim args && (isTotal || not sawNonTotalSkipped) && argsInvariant && vSafe then
                                hoisted.Add(v, prim, args)
                                hoistedDefs.Add v |> ignore
                                scanPrefix rest
                            else
                                if not isTotal then sawNonTotalSkipped <- true
                                skippedDefs.Add v |> ignore
                                for a in args do
                                    match a with Vreg r -> skippedUses.Add r |> ignore | Lit _ -> ()
                                skipped.Add(fun b -> LetPrim(v, prim, args, b))
                                scanPrefix rest
                        | LetAtom(v, atom, rest) ->
                            skippedDefs.Add v |> ignore
                            match atom with Vreg r -> skippedUses.Add r |> ignore | Lit _ -> ()
                            skipped.Add(fun b -> LetAtom(v, atom, b))
                            scanPrefix rest
                        | other -> other
                    let tail = scanPrefix headerBody
                    if hoisted.Count = 0 then
                        group
                    else
                        let mutable rebuiltHeader = tail
                        for i = skipped.Count - 1 downto 0 do
                            rebuiltHeader <- skipped.[i] rebuiltHeader
                        let rebuiltBlocks =
                            blocks |> List.mapi (fun i (n, p, b) ->
                                if i = targetIdx then n, p, rebuiltHeader
                                else n, p, b)
                        let mutable wrapped = MultiLabel rebuiltBlocks
                        for i = hoisted.Count - 1 downto 0 do
                            let v, prim, args = hoisted.[i]
                            wrapped <- LetPrim(v, prim, args, wrapped)
                        wrapped
        rewriteLabelGroups hoistGroup expr

/// Multi-level natural-loop LICM powered by Rbt.Compiler.Core.Cfg.naturalLoops
/// and Dominators.computeChk. Hoists safe ValueKind.Int + length-builtin invariants
/// innermost-first with a strict per-loop hoist cap (6), single-entry reducibility
/// guards, shadowing-aware nested traversal, and dominance-ordered preheaders.
let private hoistLoopInvariants (pars: VReg list) expr =
    if not (licmEnabled()) then
        expr
    elif coreLicmDisabled then
        hoistLoopInvariantsLegacy expr
    else
        let maxHoistedPerLoop = 6
        let mutable nextVRegId = -1
        let freshLike (src: VReg) =
            if nextVRegId < 0 then
                nextVRegId <- 1 + List.fold (fun m (p: VReg) -> max m p.Id) (exprMaxVReg expr) pars
            let v = VReg.like nextVRegId src
            nextVRegId <- nextVRegId + 1
            v
        let usedNames = lazy (
            let names = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
            let st = System.Collections.Generic.Stack<Expr>()
            st.Push expr
            while st.Count > 0 do
                match st.Pop() with
                | Label(n, b) ->
                    names.Add n |> ignore
                    st.Push b
                | MultiLabel inner ->
                    for n, _, b in inner do
                        names.Add n |> ignore
                        st.Push b
                | Goto t | GotoArgs(t, _) | Throw(t, _) ->
                    names.Add t |> ignore
                | PushCatch(h, b) ->
                    names.Add h |> ignore
                    st.Push b
                | PushCatchFrame(_, h, b, after) ->
                    names.Add h |> ignore
                    st.Push after
                    st.Push b
                | node -> iterExprSteps (fun c -> st.Push c) node
            names)
        let mutable preCounter = 0
        let rec freshPreName baseName =
            let cand = baseName + "$licm" + string preCounter
            preCounter <- preCounter + 1
            if usedNames.Value.Add cand then cand else freshPreName baseName
        let hasCatchOrThrow (e: Expr) =
            let st = System.Collections.Generic.Stack<Expr>()
            st.Push e
            let mutable found = false
            while not found && st.Count > 0 do
                match st.Pop() with
                | PushCatch _ | PushCatchFrame _ | Throw _ | ThrowWithUnwind _ -> found <- true
                | node -> iterExprSteps (fun c -> st.Push c) node
            found
        let rec prefixHasCandidate = function
            | LetPrim(v, prim, args, rest) -> canHoistLicmPrim v prim args || prefixHasCandidate rest
            | LetAtom(_, _, rest) -> prefixHasCandidate rest
            | _ -> false
        let collectDirectSuccs (idxOfName: System.Collections.Generic.Dictionary<string, int>) (body: Expr) =
            let seen = System.Collections.Generic.HashSet<int>()
            let out = ResizeArray<int>()
            let st = System.Collections.Generic.Stack<struct (Expr * Set<string>)>()
            st.Push(struct (body, Set.empty))
            while st.Count > 0 do
                let struct (node, shadowed) = st.Pop()
                match node with
                | Goto t | GotoArgs(t, _) ->
                    if not (shadowed.Contains t) then
                        match idxOfName.TryGetValue t with
                        | true, bi when seen.Add bi -> out.Add bi
                        | _ -> ()
                | Label(n, b) ->
                    st.Push(struct (b, shadowed.Add n))
                | MultiLabel inner ->
                    let mutable sh = shadowed
                    for n, _, _ in inner do sh <- sh.Add n
                    for _, _, b in inner do st.Push(struct (b, sh))
                | _ ->
                    iterExprSteps (fun c -> st.Push(struct (c, shadowed))) node
            out.ToArray()
        let bodyReferencesTarget (target: string) (body: Expr) =
            let st = System.Collections.Generic.Stack<struct (Expr * Set<string>)>()
            st.Push(struct (body, Set.empty))
            let mutable found = false
            while not found && st.Count > 0 do
                let struct (node, shadowed) = st.Pop()
                match node with
                | Goto t | GotoArgs(t, _) | Throw(t, _) | PushCatch(t, _) ->
                    if t = target && not (shadowed.Contains t) then found <- true
                    else iterExprSteps (fun c -> st.Push(struct (c, shadowed))) node
                | PushCatchFrame(_, h, b, after) ->
                    if h = target && not (shadowed.Contains h) then found <- true
                    else
                        st.Push(struct (after, shadowed))
                        st.Push(struct (b, shadowed))
                | Label(n, b) ->
                    st.Push(struct (b, shadowed.Add n))
                | MultiLabel inner ->
                    let mutable sh = shadowed
                    for n, _, _ in inner do sh <- sh.Add n
                    for _, _, b in inner do st.Push(struct (b, sh))
                | _ ->
                    iterExprSteps (fun c -> st.Push(struct (c, shadowed))) node
            found
        let rewriteGotoTarget (fromName: string) (toName: string) (body: Expr) =
            let rec go e =
                match e with
                | Goto t when t = fromName -> Goto toName
                | GotoArgs(t, args) when t = fromName -> GotoArgs(toName, args)
                | Label(n, b) ->
                    if n = fromName then e
                    else
                        let b' = go b
                        if obj.ReferenceEquals(b, b') then e else Label(n, b')
                | MultiLabel inner ->
                    if inner |> List.exists (fun (n, _, _) -> n = fromName) then e
                    else
                        let mutable anyChanged = false
                        let inner' =
                            inner |> List.map (fun (n, ps, b) ->
                                let b' = go b
                                if not (obj.ReferenceEquals(b, b')) then anyChanged <- true
                                (n, ps, b'))
                        if anyChanged then MultiLabel inner' else e
                | LetAtom(v, a, b) -> LetAtom(v, a, go b)
                | LetPrim(v, p, args, b) -> LetPrim(v, p, args, go b)
                | LetLoad(v, w, p, b) -> LetLoad(v, w, p, go b)
                | Store(w, p, vl, b) -> Store(w, p, vl, go b)
                | LetPtrAdd(v, p, off, b) -> LetPtrAdd(v, p, off, go b)
                | LetHeapLoad(v, w, p, off, b) -> LetHeapLoad(v, w, p, off, go b)
                | HeapStore(w, p, off, vl, b) -> HeapStore(w, p, off, vl, go b)
                | LetICGet(v, o, h, ic, b) -> LetICGet(v, o, h, ic, go b)
                | LetICSet(v, o, k, vl, h, ic, s, b) -> LetICSet(v, o, k, vl, h, ic, s, go b)
                | LetFuncAddr(v, fn, b) -> LetFuncAddr(v, fn, go b)
                | LetArgCount(v, b) -> LetArgCount(v, go b)
                | LetArgsBase(v, b) -> LetArgsBase(v, go b)
                | LetAllocPtr(v, b) -> LetAllocPtr(v, go b)
                | SetAllocPtr(a, b) -> SetAllocPtr(a, go b)
                | LetStackAlloc(v, bytes, b) -> LetStackAlloc(v, bytes, go b)
                | LetJsNewArray(v, elems, b) -> LetJsNewArray(v, elems, go b)
                | LetHeapRecord(v, recd, elems, b) -> LetHeapRecord(v, recd, elems, go b)
                | Call(v, fn, args, b) -> Call(v, fn, args, go b)
                | CallIndirect(v, fn, args, b) -> CallIndirect(v, fn, args, go b)
                | CallDirect(v, fn, args, b) -> CallDirect(v, fn, args, go b)
                | JsCall(v, fn, th, args, b) -> JsCall(v, fn, th, args, go b)
                | JsCallIndirect(v, fn, th, args, b) -> JsCallIndirect(v, fn, th, args, go b)
                | PushCatch(h, b) -> PushCatch(h, go b)
                | PopCatch b -> PopCatch(go b)
                | CaseTaggedBool(c, t, f) -> CaseTaggedBool(c, go t, go f)
                | CaseRawBool(c, t, f) -> CaseRawBool(c, go t, go f)
                | Switch(w, s, cases, def) -> Switch(w, s, cases |> List.map (fun (k, arm) -> k, go arm), go def)
                | Loop(vars, inits, cond, b, after) -> Loop(vars, inits, cond, go b, go after)
                | PushCatchFrame(ctx, h, b, after) -> PushCatchFrame(ctx, h, go b, go after)
                | Return _ | TailCall _ | Goto _ | GotoArgs _ | Throw _ | ThrowWithUnwind _ -> e
            go body
        let checkHeaderJumps (target: string) (expectedArity: int) (body: Expr) : bool =
            let st = System.Collections.Generic.Stack<struct (Expr * Set<string>)>()
            st.Push(struct (body, Set.empty))
            let mutable ok = true
            while ok && st.Count > 0 do
                let struct (node, shadowed) = st.Pop()
                match node with
                | Goto t ->
                    if t = target && not (shadowed.Contains t) && expectedArity <> 0 then ok <- false
                | GotoArgs(t, args) ->
                    if t = target && not (shadowed.Contains t) && args.Length <> expectedArity then ok <- false
                | Throw(t, _) ->
                    if t = target && not (shadowed.Contains t) then ok <- false
                | PushCatch(t, b) ->
                    if t = target && not (shadowed.Contains t) then ok <- false
                    else st.Push(struct (b, shadowed))
                | PushCatchFrame(_, t, b, after) ->
                    if t = target && not (shadowed.Contains t) then ok <- false
                    else
                        st.Push(struct (after, shadowed))
                        st.Push(struct (b, shadowed))
                | Label(n, b) ->
                    st.Push(struct (b, shadowed.Add n))
                | MultiLabel inner ->
                    let mutable sh = shadowed
                    for n, _, _ in inner do sh <- sh.Add n
                    for _, _, b in inner do st.Push(struct (b, sh))
                | _ ->
                    iterExprSteps (fun c -> st.Push(struct (c, shadowed))) node
            ok
        let appendBackedgeArgs (target: string) (extraArgs: Atom list) (body: Expr) : Expr =
            let rec go e =
                match e with
                | Goto t when t = target -> GotoArgs(target, extraArgs)
                | GotoArgs(t, args) when t = target -> GotoArgs(target, args @ extraArgs)
                | Label(n, b) ->
                    if n = target then e
                    else
                        let b' = go b
                        if obj.ReferenceEquals(b, b') then e else Label(n, b')
                | MultiLabel inner ->
                    if inner |> List.exists (fun (n, _, _) -> n = target) then e
                    else
                        let mutable anyChanged = false
                        let inner' =
                            inner |> List.map (fun (n, ps, b) ->
                                let b' = go b
                                if not (obj.ReferenceEquals(b, b')) then anyChanged <- true
                                (n, ps, b'))
                        if anyChanged then MultiLabel inner' else e
                | LetAtom(v, a, b) -> LetAtom(v, a, go b)
                | LetPrim(v, p, args, b) -> LetPrim(v, p, args, go b)
                | LetLoad(v, w, p, b) -> LetLoad(v, w, p, go b)
                | Store(w, p, vl, b) -> Store(w, p, vl, go b)
                | LetPtrAdd(v, p, off, b) -> LetPtrAdd(v, p, off, go b)
                | LetHeapLoad(v, w, p, off, b) -> LetHeapLoad(v, w, p, off, go b)
                | HeapStore(w, p, off, vl, b) -> HeapStore(w, p, off, vl, go b)
                | LetICGet(v, o, h, ic, b) -> LetICGet(v, o, h, ic, go b)
                | LetICSet(v, o, k, vl, h, ic, s, b) -> LetICSet(v, o, k, vl, h, ic, s, go b)
                | LetFuncAddr(v, fn, b) -> LetFuncAddr(v, fn, go b)
                | LetArgCount(v, b) -> LetArgCount(v, go b)
                | LetArgsBase(v, b) -> LetArgsBase(v, go b)
                | LetAllocPtr(v, b) -> LetAllocPtr(v, go b)
                | SetAllocPtr(a, b) -> SetAllocPtr(a, go b)
                | LetStackAlloc(v, bytes, b) -> LetStackAlloc(v, bytes, go b)
                | LetJsNewArray(v, elems, b) -> LetJsNewArray(v, elems, go b)
                | LetHeapRecord(v, recd, elems, b) -> LetHeapRecord(v, recd, elems, go b)
                | Call(v, fn, args, b) -> Call(v, fn, args, go b)
                | CallIndirect(v, fn, args, b) -> CallIndirect(v, fn, args, go b)
                | CallDirect(v, fn, args, b) -> CallDirect(v, fn, args, go b)
                | JsCall(v, fn, th, args, b) -> JsCall(v, fn, th, args, go b)
                | JsCallIndirect(v, fn, th, args, b) -> JsCallIndirect(v, fn, th, args, go b)
                | PushCatch(h, b) -> PushCatch(h, go b)
                | PopCatch b -> PopCatch(go b)
                | CaseTaggedBool(c, t, f) -> CaseTaggedBool(c, go t, go f)
                | CaseRawBool(c, t, f) -> CaseRawBool(c, go t, go f)
                | Switch(w, s, cases, def) -> Switch(w, s, cases |> List.map (fun (k, arm) -> k, go arm), go def)
                | Loop(vars, inits, cond, b, after) -> Loop(vars, inits, cond, go b, go after)
                | PushCatchFrame(ctx, h, b, after) -> PushCatchFrame(ctx, h, go b, go after)
                | Return _ | TailCall _ | Goto _ | GotoArgs _ | Throw _ | ThrowWithUnwind _ -> e
            go body
        let renameVRegs (subst: System.Collections.Generic.Dictionary<VReg, VReg>) (body: Expr) : Expr =
            let rAtom a =
                match a with
                | Vreg r ->
                    match subst.TryGetValue r with
                    | true, r' -> Vreg r'
                    | false, _ -> a
                | Lit _ -> a
            let rAtoms xs =
                let mutable changed = false
                let ys =
                    xs |> List.map (fun a ->
                        let a' = rAtom a
                        if not (obj.ReferenceEquals(a, a')) then changed <- true
                        a')
                if changed then ys else xs
            let rec go e =
                match e with
                | LetAtom(v, a, b) -> LetAtom(v, rAtom a, go b)
                | LetPrim(v, p, args, b) -> LetPrim(v, p, rAtoms args, go b)
                | CaseTaggedBool(c, t, f) -> CaseTaggedBool(rAtom c, go t, go f)
                | CaseRawBool(c, t, f) -> CaseRawBool(rAtom c, go t, go f)
                | Switch(w, s, cases, def) -> Switch(w, rAtom s, cases |> List.map (fun (k, arm) -> k, go arm), go def)
                | Return a -> Return(rAtom a)
                | TailCall(fn, args) -> TailCall(fn, rAtoms args)
                | Label(n, b) -> Label(n, go b)
                | Goto _ -> e
                | GotoArgs(t, args) -> GotoArgs(t, rAtoms args)
                | MultiLabel inner ->
                    MultiLabel(inner |> List.map (fun (n, ps, b) -> (n, ps, go b)))
                | Loop(vars, inits, cond, b, after) ->
                    Loop(vars, rAtoms inits, rAtom cond, go b, go after)
                | Call(v, fn, args, b) -> Call(v, fn, rAtoms args, go b)
                | CallIndirect(v, fn, args, b) -> CallIndirect(v, rAtom fn, rAtoms args, go b)
                | CallDirect(v, fn, args, b) -> CallDirect(v, fn, rAtoms args, go b)
                | JsCall(v, fn, th, args, b) -> JsCall(v, fn, rAtom th, rAtoms args, go b)
                | JsCallIndirect(v, fn, th, args, b) -> JsCallIndirect(v, rAtom fn, rAtom th, rAtoms args, go b)
                | LetAllocPtr(v, b) -> LetAllocPtr(v, go b)
                | SetAllocPtr(a, b) -> SetAllocPtr(rAtom a, go b)
                | LetStackAlloc(v, bytes, b) -> LetStackAlloc(v, bytes, go b)
                | LetLoad(v, w, p, b) -> LetLoad(v, w, rAtom p, go b)
                | Store(w, p, vl, b) -> Store(w, rAtom p, rAtom vl, go b)
                | LetPtrAdd(v, p, off, b) -> LetPtrAdd(v, rAtom p, rAtom off, go b)
                | LetHeapLoad(v, w, p, off, b) -> LetHeapLoad(v, w, rAtom p, off, go b)
                | HeapStore(w, p, off, vl, b) -> HeapStore(w, rAtom p, off, rAtom vl, go b)
                | LetICGet(v, o, h, ic, b) -> LetICGet(v, rAtom o, h, ic, go b)
                | LetICSet(v, o, k, vl, h, ic, s, b) -> LetICSet(v, rAtom o, rAtom k, rAtom vl, h, ic, s, go b)
                | LetFuncAddr(v, fn, b) -> LetFuncAddr(v, fn, go b)
                | LetArgCount(v, b) -> LetArgCount(v, go b)
                | LetArgsBase(v, b) -> LetArgsBase(v, go b)
                | Throw(t, a) -> Throw(t, rAtom a)
                | PushCatchFrame(ctx, h, b, after) -> PushCatchFrame(rAtom ctx, h, go b, go after)
                | PushCatch(h, b) -> PushCatch(h, go b)
                | PopCatch b -> PopCatch(go b)
                | ThrowWithUnwind(ctx, vl) -> ThrowWithUnwind(rAtom ctx, rAtom vl)
                | LetJsNewArray(v, elems, b) -> LetJsNewArray(v, rAtoms elems, go b)
                | LetHeapRecord(v, recd, elems, b) -> LetHeapRecord(v, recd, rAtoms elems, go b)
            go body
        let hoistGroup group blocks =
            match blocks with
            | [] -> group
            | _ when not (blocks |> List.exists (fun (_, _, b) -> prefixHasCandidate b)) -> group
            | _ when blocks |> List.exists (fun (_, _, b) -> hasCatchOrThrow b) -> group
            | _ ->
                let n = blocks.Length
                let idxOfName = System.Collections.Generic.Dictionary<string, int>(n, System.StringComparer.Ordinal)
                let curBlocks = List.toArray blocks
                for i = 0 to n - 1 do
                    let name, _, _ = curBlocks.[i]
                    if not (idxOfName.ContainsKey name) then idxOfName.[name] <- i
                let blockSuccs = Array.zeroCreate<int[]> n
                let succsMap = Rbt.Compiler.Core.DenseMap.createForBlocks n
                for i = 0 to n - 1 do
                    let _, _, body = curBlocks.[i]
                    let s = collectDirectSuccs idxOfName body
                    blockSuccs.[i] <- s
                    Rbt.Compiler.Core.DenseMap.set succsMap (Rbt.Compiler.Core.BlockId.ofIndex i) (s |> Array.map Rbt.Compiler.Core.BlockId.ofIndex)
                let cfg : Rbt.Compiler.Core.CfgView =
                    { Entry = Rbt.Compiler.Core.BlockId.ofIndex 0
                      BlockCount = n
                      Succs = succsMap }
                let dom = Rbt.Compiler.Core.Dominators.computeChk cfg
                let loops = Rbt.Compiler.Core.Cfg.naturalLoops cfg dom
                if loops.Length = 0 then
                    group
                else
                    System.Array.Sort(loops, System.Comparison(fun (a: Rbt.Compiler.Core.NaturalLoop) (b: Rbt.Compiler.Core.NaturalLoop) ->
                        compare (Rbt.Compiler.Core.DenseBitset.count a.Body) (Rbt.Compiler.Core.DenseBitset.count b.Body)))
                    let preheadersBefore = Array.init n (fun _ -> ResizeArray<string * VReg list * Expr>())
                    let outerHoisted = ResizeArray<VReg * Primop * Atom list>()
                    let mutable changed = false
                    let entryTrampolineTarget =
                        match curBlocks.[0] with
                        | (_, [], Goto target) -> Some target
                        | _ -> None
                    let entryTrampolineName =
                        let eName, _, _ = curBlocks.[0]
                        eName
                    let entryTrampolineReferenced =
                        entryTrampolineTarget.IsSome
                        && (curBlocks |> Array.exists (fun (_, _, b) -> bodyReferencesTarget entryTrampolineName b))
                    for lp in loops do
                        let hIdx = Rbt.Compiler.Core.BlockId.index lp.Header
                        if hIdx >= 0 && hIdx < n then
                            let headerName, headerParams, _ = curBlocks.[hIdx]
                            let inLoop = Array.init n (fun bi ->
                                Rbt.Compiler.Core.DenseBitset.contains lp.Body (Rbt.Compiler.Core.BlockId.ofIndex bi))
                            // Single-entry (reducible) check: no non-loop block or preheader
                            // may jump to a loop member other than the header itself.
                            let mutable hasSideEntry = false
                            for bi = 0 to n - 1 do
                                if not inLoop.[bi] then
                                    for s in blockSuccs.[bi] do
                                        if inLoop.[s] && s <> hIdx then hasSideEntry <- true
                            if not hasSideEntry then
                                for pj = 0 to n - 1 do
                                    for _, _, eb in preheadersBefore.[pj] do
                                        for s in collectDirectSuccs idxOfName eb do
                                            if inLoop.[s] && s <> hIdx then hasSideEntry <- true
                            // Also require entry block 0 to be outside the loop if hIdx > 0.
                            if hIdx > 0 && inLoop.[0] then hasSideEntry <- true
                            if not hasSideEntry then
                                let mutable extPredCount = 0
                                let mutable extPredOnlyTrampoline = true
                                for bi = 0 to n - 1 do
                                    if not inLoop.[bi] then
                                        let _, _, b = curBlocks.[bi]
                                        if bodyReferencesTarget headerName b then
                                            extPredCount <- extPredCount + 1
                                            if bi <> 0 || entryTrampolineTarget <> Some headerName || entryTrampolineReferenced then
                                                extPredOnlyTrampoline <- false
                                for pj = 0 to n - 1 do
                                    for _, _, eb in preheadersBefore.[pj] do
                                        if bodyReferencesTarget headerName eb then
                                            extPredCount <- extPredCount + 1
                                            extPredOnlyTrampoline <- false
                                let canPlaceAtOuter =
                                    (hIdx = 0 && extPredCount = 0)
                                    || (hIdx > 0 && extPredCount = 1 && extPredOnlyTrampoline)
                                let canSynthesizePreheader =
                                    not canPlaceAtOuter
                                    && hIdx > 0
                                    && extPredCount > 0
                                    && preheadersBefore.[hIdx].Count = 0
                                    && (let expectedArity = headerParams.Length
                                        let mutable ok = true
                                        for bi = 0 to n - 1 do
                                            if ok then
                                                let _, _, b = curBlocks.[bi]
                                                if not (checkHeaderJumps headerName expectedArity b) then ok <- false
                                        for pj = 0 to n - 1 do
                                            for _, _, eb in preheadersBefore.[pj] do
                                                if ok && not (checkHeaderJumps headerName expectedArity eb) then ok <- false
                                        ok)
                                if canPlaceAtOuter || canSynthesizePreheader then
                                    let curList = Array.toList curBlocks
                                    let defCounts = System.Collections.Generic.Dictionary<VReg, int>()
                                    iterMultiLabelDefinedVRegs curList (fun v ->
                                        match defCounts.TryGetValue v with
                                        | true, count -> defCounts.[v] <- count + 1
                                        | false, _ -> defCounts.[v] <- 1)
                                    for pj = 0 to n - 1 do
                                        for _, (ps: VReg list), b in preheadersBefore.[pj] do
                                            for p in ps do
                                                match defCounts.TryGetValue p with
                                                | true, count -> defCounts.[p] <- count + 1
                                                | false, _ -> defCounts.[p] <- 1
                                            iterMultiLabelDefinedVRegs [("", [], b)] (fun v ->
                                                match defCounts.TryGetValue v with
                                                | true, count -> defCounts.[v] <- count + 1
                                                | false, _ -> defCounts.[v] <- 1)
                                    let allParams = System.Collections.Generic.HashSet<VReg>()
                                    for _, (ps: VReg list), _ in curBlocks do
                                        for p in ps do allParams.Add p |> ignore
                                    for pj = 0 to n - 1 do
                                        for _, (ps: VReg list), _ in preheadersBefore.[pj] do
                                            for p in ps do allParams.Add p |> ignore
                                    let loopDefined = System.Collections.Generic.HashSet<VReg>()
                                    for bi = 0 to n - 1 do
                                        if inLoop.[bi] then
                                            let _, ps, b = curBlocks.[bi]
                                            for p in ps do loopDefined.Add p |> ignore
                                            iterMultiLabelDefinedVRegs [("", [], b)] (fun v -> loopDefined.Add v |> ignore)
                                    // Synthesized inner-loop preheaders live inside the MultiLabel and
                                    // may execute inside enclosing outer loops; treat their defs as loop-defined.
                                    for pj = 0 to n - 1 do
                                        for _, (ps: VReg list), b in preheadersBefore.[pj] do
                                            for p in ps do loopDefined.Add p |> ignore
                                            iterMultiLabelDefinedVRegs [("", [], b)] (fun v -> loopDefined.Add v |> ignore)
                                    let loopHoisted = ResizeArray<VReg * Primop * Atom list>()
                                    let loopHoistedDefs = System.Collections.Generic.HashSet<VReg>()
                                    let blockUpdates = ResizeArray<int * Expr>()
                                    let scanOrder =
                                        let ord = ResizeArray<int>()
                                        ord.Add hIdx
                                        for bi = 0 to n - 1 do
                                            if inLoop.[bi] && bi <> hIdx then ord.Add bi
                                        ord
                                    for bi in scanOrder do
                                        let _, _, body = curBlocks.[bi]
                                        if loopHoisted.Count < maxHoistedPerLoop && prefixHasCandidate body then
                                            let skipped = ResizeArray<Expr -> Expr>()
                                            let skippedDefs = System.Collections.Generic.HashSet<VReg>()
                                            let skippedUses = System.Collections.Generic.HashSet<VReg>()
                                            let mutable sawNonTotalSkipped = false
                                            let mutable hoistedHere = 0
                                            let rec scan cur =
                                                match cur with
                                                | LetPrim(v, prim, args, rest) ->
                                                    let isTotal = purePrimitiveCanDrop prim
                                                    let allowedByBlock =
                                                        if bi = hIdx then isTotal || not sawNonTotalSkipped
                                                        else isTotal
                                                    let argsInvariant =
                                                        args |> List.forall (function
                                                            | Lit _ -> true
                                                            | Vreg a ->
                                                                loopHoistedDefs.Contains a
                                                                || (not (loopDefined.Contains a) && not (skippedDefs.Contains a)))
                                                    let selfRef = args |> List.exists (function Vreg a -> a = v | Lit _ -> false)
                                                    let uniqueDef =
                                                        match defCounts.TryGetValue v with
                                                        | true, 1 -> true
                                                        | _ -> false
                                                    let vSafe =
                                                        uniqueDef
                                                        && not (allParams.Contains v)
                                                        && not (skippedDefs.Contains v)
                                                        && not (skippedUses.Contains v)
                                                        && not selfRef
                                                    if loopHoisted.Count < maxHoistedPerLoop
                                                       && allowedByBlock
                                                       && canHoistLicmPrim v prim args
                                                       && argsInvariant
                                                       && vSafe then
                                                        loopHoisted.Add(v, prim, args)
                                                        loopHoistedDefs.Add v |> ignore
                                                        hoistedHere <- hoistedHere + 1
                                                        scan rest
                                                    else
                                                        if not isTotal then sawNonTotalSkipped <- true
                                                        skippedDefs.Add v |> ignore
                                                        for a in args do
                                                            match a with Vreg r -> skippedUses.Add r |> ignore | Lit _ -> ()
                                                        skipped.Add(fun b -> LetPrim(v, prim, args, b))
                                                        scan rest
                                                | LetAtom(v, atom, rest) ->
                                                    skippedDefs.Add v |> ignore
                                                    match atom with Vreg r -> skippedUses.Add r |> ignore | Lit _ -> ()
                                                    skipped.Add(fun b -> LetAtom(v, atom, b))
                                                    scan rest
                                                | other -> other
                                            let tail = scan body
                                            if hoistedHere > 0 then
                                                let mutable rebuilt = tail
                                                for i = skipped.Count - 1 downto 0 do
                                                    rebuilt <- skipped.[i] rebuilt
                                                blockUpdates.Add(bi, rebuilt)
                                    if loopHoisted.Count > 0 then
                                        changed <- true
                                        coreLicmHoistedCount <- coreLicmHoistedCount + int64 loopHoisted.Count
                                        for (bi, rebuilt) in blockUpdates do
                                            let bn, bp, _ = curBlocks.[bi]
                                            curBlocks.[bi] <- (bn, bp, rebuilt)
                                        if canPlaceAtOuter then
                                            for item in loopHoisted do outerHoisted.Add item
                                        else
                                            // Option A: thread each hoisted v through headerName as an
                                            // explicit block parameter hv so optimizeExpr keeps every
                                            // hoisted LetPrim live in preName and lowers backedge
                                            // hv -> hv as a 0-instruction identity move.
                                            let renameMap = System.Collections.Generic.Dictionary<VReg, VReg>(loopHoisted.Count)
                                            let hoistedHeaderVarsList = ResizeArray<VReg>(loopHoisted.Count)
                                            for i = 0 to loopHoisted.Count - 1 do
                                                let v, _, _ = loopHoisted.[i]
                                                let hv = freshLike v
                                                hoistedHeaderVarsList.Add hv
                                                renameMap.[v] <- hv
                                            let hoistedHeaderVars = hoistedHeaderVarsList |> Seq.toList
                                            let hoistedHeaderAtoms = hoistedHeaderVars |> List.map Vreg
                                            // Step A: append hoistedHeaderVars to headerName's params
                                            let hn, hp, hb = curBlocks.[hIdx]
                                            curBlocks.[hIdx] <- (hn, hp @ hoistedHeaderVars, hb)
                                            // Step B: append hoistedHeaderAtoms to all in-loop backedges to headerName
                                            for bi = 0 to n - 1 do
                                                if inLoop.[bi] then
                                                    let bn, bp, bb = curBlocks.[bi]
                                                    let bb' = appendBackedgeArgs headerName hoistedHeaderAtoms bb
                                                    if not (obj.ReferenceEquals(bb, bb')) then
                                                        curBlocks.[bi] <- (bn, bp, bb')
                                            for pj = 0 to n - 1 do
                                                if inLoop.[pj] && pj <> hIdx then
                                                    let phs = preheadersBefore.[pj]
                                                    for ei = 0 to phs.Count - 1 do
                                                        let en, ep, eb = phs.[ei]
                                                        let eb' = appendBackedgeArgs headerName hoistedHeaderAtoms eb
                                                        if not (obj.ReferenceEquals(eb, eb')) then
                                                            phs.[ei] <- (en, ep, eb')
                                            // Step C: rename v -> hv across all existing blocks and preheaders
                                            for bi = 0 to n - 1 do
                                                let bn, bp, bb = curBlocks.[bi]
                                                let bb' = renameVRegs renameMap bb
                                                if not (obj.ReferenceEquals(bb, bb')) then
                                                    curBlocks.[bi] <- (bn, bp, bb')
                                            for pj = 0 to n - 1 do
                                                let phs = preheadersBefore.[pj]
                                                for ei = 0 to phs.Count - 1 do
                                                    let en, ep, eb = phs.[ei]
                                                    let eb' = renameVRegs renameMap eb
                                                    if not (obj.ReferenceEquals(eb, eb')) then
                                                        phs.[ei] <- (en, ep, eb')
                                            // Step D: rewrite external jumps to headerName -> preName
                                            let preName = freshPreName headerName
                                            for bi = 0 to n - 1 do
                                                if not inLoop.[bi] then
                                                    let bn, bp, bb = curBlocks.[bi]
                                                    let bb' = rewriteGotoTarget headerName preName bb
                                                    if not (obj.ReferenceEquals(bb, bb')) then
                                                        curBlocks.[bi] <- (bn, bp, bb')
                                            for pj = 0 to n - 1 do
                                                if not inLoop.[pj] then
                                                    let phs = preheadersBefore.[pj]
                                                    for ei = 0 to phs.Count - 1 do
                                                        let en, ep, eb = phs.[ei]
                                                        let eb' = rewriteGotoTarget headerName preName eb
                                                        if not (obj.ReferenceEquals(eb, eb')) then
                                                            phs.[ei] <- (en, ep, eb')
                                            // Step E: build preName keeping original headerParams arity
                                            let preParams = headerParams |> List.map freshLike
                                            let hoistedVars = [ for (v, _, _) in loopHoisted -> Vreg v ]
                                            let mutable preBody = GotoArgs(headerName, (preParams |> List.map Vreg) @ hoistedVars)
                                            for i = loopHoisted.Count - 1 downto 0 do
                                                let v, prim, args = loopHoisted.[i]
                                                preBody <- LetPrim(v, prim, args, preBody)
                                            let phBlock = (preName, preParams, preBody)
                                            preheadersBefore.[hIdx].Add phBlock
                                            coreLicmPreheadersCreated <- coreLicmPreheadersCreated + 1L
                    if not changed then
                        group
                    else
                        let mutable totalExtra = 0
                        for pj = 0 to n - 1 do totalExtra <- totalExtra + preheadersBefore.[pj].Count
                        let allBlocks =
                            let out = ResizeArray<string * VReg list * Expr>(n + totalExtra)
                            for i = 0 to n - 1 do
                                for ph in preheadersBefore.[i] do out.Add ph
                                out.Add curBlocks.[i]
                            out |> Seq.toList
                        let mutable wrapped = MultiLabel allBlocks
                        for i = outerHoisted.Count - 1 downto 0 do
                            let v, prim, args = outerHoisted.[i]
                            wrapped <- LetPrim(v, prim, args, wrapped)
                        wrapped
        let result = rewriteLabelGroups hoistGroup expr
        if licmStatsEnabled && (coreLicmHoistedCount > 0L || coreLicmPreheadersCreated > 0L) then
            eprintfn "[core-licm] hoisted=%d preheaders=%d" coreLicmHoistedCount coreLicmPreheadersCreated
        result

let private coreJsLoopsEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_LOWIR_CORE_JS_LOOPS") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

[<Literal>]
let private coreJsLoopMaxNodes = 2000

/// Post-`js-iv` Core optimization over small, closed, unboxed `MultiLabel` loop subtrees.
/// Cold JS fallback paths outside the loop do not disqualify an eligible inner loop.
let private optimizeCoreJsLoopSubtrees (funcName: string) (pars: VReg list) (body: Expr) : Expr =
    let mutable nextFreshId = -1
    let ensureNextFresh () =
        if nextFreshId < 0 then
            nextFreshId <- 1 + List.fold (fun m (p: VReg) -> max m p.Id) (exprMaxVReg body) pars

    let alphaRename (freeIds: System.Collections.Generic.HashSet<int>) (e: Expr) : Expr =
        let map = System.Collections.Generic.Dictionary<int, VReg>()
        let mapV (v: VReg) : VReg =
            if freeIds.Contains v.Id then v
            else
                match map.TryGetValue v.Id with
                | true, mv -> mv
                | false, _ ->
                    ensureNextFresh ()
                    let mv = VReg.like nextFreshId v
                    nextFreshId <- nextFreshId + 1
                    map.[v.Id] <- mv
                    mv
        rewriteBottomUp (fun _ child node -> mapNode mapV child node) e

    let tryCollectEligible (sub: Expr) : (VReg list * System.Collections.Generic.HashSet<int>) option =
        let localDefs = System.Collections.Generic.HashSet<int>()
        let seenVRegs = System.Collections.Generic.Dictionary<int, VReg>()
        let definedLabels = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
        let seenLabels = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
        let targets = ResizeArray<string>()
        let mutable ok = true
        let mutable hasBackEdge = false
        let mutable nodes = 0
        let recordUse (v: VReg) =
            if VReg.isPending v then ok <- false
            else
                match seenVRegs.TryGetValue v.Id with
                | true, prev when prev.Kind <> v.Kind || prev.Source <> v.Source -> ok <- false
                | true, _ -> ()
                | false, _ -> seenVRegs.[v.Id] <- v
        let recordAtom = function Lit _ -> () | Vreg v -> recordUse v
        let recordAtoms = List.iter recordAtom
        let recordDef (v: VReg) =
            recordUse v
            if ok && not (localDefs.Add v.Id) then ok <- false
        let work = System.Collections.Generic.Stack<struct (Expr * string option)>()
        work.Push(struct (sub, None))
        while ok && work.Count > 0 do
            let struct (e, markSeenLabel) = work.Pop()
            match markSeenLabel with
            | Some lbl -> seenLabels.Add lbl |> ignore
            | None -> ()
            nodes <- nodes + 1
            if nodes > coreJsLoopMaxNodes then
                ok <- false
            else
                match e with
                | LetAtom(v, a, b) ->
                    recordDef v; recordAtom a; work.Push(struct (b, None))
                | LetPrim(v, prim, args, b) ->
                    match prim with
                    | LowJsOp _ -> ok <- false
                    | _ -> recordDef v; recordAtoms args; work.Push(struct (b, None))
                | LetLoad(v, _, ptr, b) ->
                    recordDef v; recordAtom ptr; work.Push(struct (b, None))
                | Store(_, ptr, value, b) ->
                    recordAtom ptr; recordAtom value; work.Push(struct (b, None))
                | LetPtrAdd(v, ptr, off, b) ->
                    recordDef v; recordAtom ptr; recordAtom off; work.Push(struct (b, None))
                | LetStackAlloc(v, _, b) ->
                    recordDef v; work.Push(struct (b, None))
                | LetHeapLoad(v, _, ptr, _, b) ->
                    recordDef v; recordAtom ptr; work.Push(struct (b, None))
                | HeapStore(_, ptr, _, value, b) ->
                    recordAtom ptr; recordAtom value; work.Push(struct (b, None))
                | LetHeapRecord(v, _, elems, b) ->
                    recordDef v; recordAtoms elems; work.Push(struct (b, None))
                | Call(v, _, args, b) ->
                    recordDef v; recordAtoms args; work.Push(struct (b, None))
                | CallIndirect(v, addr, args, b) ->
                    recordDef v; recordAtom addr; recordAtoms args; work.Push(struct (b, None))
                | CallDirect(v, _, args, b) ->
                    recordDef v; recordAtoms args; work.Push(struct (b, None))
                | TailCall(_, args) ->
                    recordAtoms args
                | ThrowWithUnwind(ctx, value) ->
                    recordAtom ctx; recordAtom value
                | CaseRawBool(c, t, f) ->
                    recordAtom c; work.Push(struct (f, None)); work.Push(struct (t, None))
                | Return a ->
                    recordAtom a
                | Goto tgt ->
                    targets.Add tgt
                    if seenLabels.Contains tgt then hasBackEdge <- true
                | GotoArgs(tgt, args) ->
                    recordAtoms args
                    targets.Add tgt
                    if seenLabels.Contains tgt then hasBackEdge <- true
                | Label(name, b) ->
                    if not (definedLabels.Add name) then ok <- false
                    else work.Push(struct (b, Some name))
                | MultiLabel blocks ->
                    for (name, ps, _) in blocks do
                        if not (definedLabels.Add name) then ok <- false
                        for p in ps do recordDef p
                    if ok then
                        // Push in reverse so block bodies are processed in forward list order
                        // and each block's name is added to `seenLabels` upon entry.
                        for (name, _, b) in List.rev blocks do
                            work.Push(struct (b, Some name))
                | CaseTaggedBool _ | Switch _ | Loop _
                | JsCall _ | JsCallIndirect _
                | LetAllocPtr _ | SetAllocPtr _
                | LetICGet _ | LetICSet _
                | LetFuncAddr _ | LetArgCount _ | LetArgsBase _
                | Throw _ | PushCatchFrame _ | PushCatch _ | PopCatch _
                | LetJsNewArray _ ->
                    ok <- false
        if not ok || not hasBackEdge then None
        else
            let mutable allClosed = true
            let mutable ti = 0
            while allClosed && ti < targets.Count do
                if not (definedLabels.Contains targets.[ti]) then allClosed <- false
                ti <- ti + 1
            if not allClosed then None
            else
                let freeIds = System.Collections.Generic.HashSet<int>()
                let freeList = ResizeArray<VReg>()
                for kv in seenVRegs do
                    if not (localDefs.Contains kv.Key) then
                        freeIds.Add kv.Key |> ignore
                        freeList.Add kv.Value
                freeList.Sort(fun a b -> compare a.Id b.Id)
                Some(List.ofSeq freeList, freeIds)

    rewriteLabelGroups (fun group _ ->
        match tryCollectEligible group with
        | None -> group
        | Some(freePars, freeIds) ->
            let optSub = LowIrToCore.optimizeBodyForce funcName freePars group
            if obj.ReferenceEquals(optSub, group) then group
            else alphaRename freeIds optSub) body

let private optimizeBodyOnce (switches: BodyPassSwitches) funcName pars body =
    let preCseBody, preCseStats = runPackPasses packPassesBeforeCse body
    let coreBody = LowIrToCore.optimizeBody funcName pars preCseBody
    let coreOptimized = not (obj.ReferenceEquals(coreBody, preCseBody))
    let cseBody, cseStats =
        if switches.PrimitiveCse then
            let c, cs = cseExpr switches.CseBuiltinRules switches.FoldSignClean switches.DevirtClosureTargets coreBody
            (if coreOptimized then c else hoistLoopInvariants pars c), cs
        else
            coreBody, emptyStats
    let postCseBody, postCseStats = runPackPasses packPassesAfterCse cseBody
    let postCoreBody =
        if not coreOptimized
           && not (List.isEmpty packPassesAfterCse)
           && coreJsLoopsEnabled () then
            optimizeCoreJsLoopSubtrees funcName pars postCseBody
        else
            postCseBody
    let specialized, labelStats = specializeLabelParams switches.BoolLabelParams pars postCoreBody
    let body0, bodyStats = optimizeExpr switches.FoldBranches switches.PurePrimDce switches.LiteralAtoms specialized
    let body1, exposeStats = exposeCompareBranchesWith switches.CompareBranchExposure body0
    let body', jumpStats =
        if switches.JumpLabelCleanup then
            simplifyJumpLabels body1
        else
            body1, emptyStats
    body',
    addStats preCseStats (addStats cseStats (addStats postCseStats (addStats labelStats (addStats bodyStats (addStats exposeStats jumpStats)))))

let private optimizeProgramOnce (switches: BodyPassSwitches) (previous: Program option) (program: Program) : Program * OptimizeStats =
    let profile = profileSetting.Value
    let mutable visited = 0L
    let mutable rewritten = 0L
    let mutable reused = 0L
    let optimize funcName pars old body =
        if old |> Option.exists (fun prior -> obj.ReferenceEquals(prior, body)) then
            reused <- reused + 1L
            body, emptyStats
        else
            visited <- visited + 1L
            let result, stats = optimizeBodyOnce switches funcName pars body
            if obj.ReferenceEquals(result, body) then reused <- reused + 1L
            else rewritten <- rewritten + 1L
            result, stats
    let mutable prior = previous |> Option.map (fun p -> p.Functions)
    let mutable remaining = program.Functions
    let mutable functions : ResizeArray<FunDef> = null
    let mutable funStats = emptyStats
    let mutable functionRebuilds = 0L
    while not (List.isEmpty remaining) do
        let f = remaining.Head
        let old =
            match prior with
            | Some (p :: rest) ->
                prior <- Some rest
                Some p.Body
            | _ -> None
        let body, stats = optimize f.Name f.Params old f.Body
        if not (obj.ReferenceEquals(body, f.Body)) then
            functionRebuilds <- functionRebuilds + 1L
            if isNull functions then
                functions <- ResizeArray()
                let mutable prefix = program.Functions
                while not (obj.ReferenceEquals(prefix, remaining)) do
                    functions.Add prefix.Head
                    prefix <- prefix.Tail
            functions.Add { f with Body = body }
        elif not (isNull functions) then functions.Add f
        funStats <- addStats funStats stats
        remaining <- remaining.Tail
    let main, mainStats = optimize "<main>" [] (previous |> Option.map (fun p -> p.Main)) program.Main
    if profile then
        System.Console.Error.WriteLine($"[lowir-opt-profile] bodyVisits={visited} bodyRewrites={rewritten} functionRebuilds={functionRebuilds} bodyReuses={reused}")
    (if isNull functions && obj.ReferenceEquals(main, program.Main) then program
     else { Functions = (if isNull functions then program.Functions else List.ofSeq functions); Main = main }),
    addStats funStats mainStats

/// Latency-sensitive compilations can omit the repeat sweep. This never
/// suppresses cleanup of newly inlined bodies.
type OptimizationBudget = SingleSweep | Full
let optimizeWithBudget budget (contract: ProgramOptimizationContract) (program: Program) : Program * OptimizeStats =
    let switches0 = readBodyPassSwitches ()
    let canInline =
        System.Environment.GetEnvironmentVariable("JS_LOWIR_INLINE_DIRECT") <> "0"
        && (contract.WholeProgram || simpleDirectInliningEnabled())
    let devirtTargets (prog: Program) =
        if contract.WholeProgram then
            prog.Functions
            |> List.choose (fun f ->
                if f.DirectCallAbi && not f.ThisParam && f.EnvParam then Some(f.Name, f)
                else None)
            |> Map.ofList
        else
            Map.empty
    let inlined0, inlineStats0 =
        if canInline then inlineSmallDirectCalls contract program
        else program, emptyStats
    let switches1 = { switches0 with DevirtClosureTargets = devirtTargets inlined0 }
    let pass1, stats1 = optimizeProgramOnce switches1 None inlined0
    let inlined1, inlineStats1 =
        if canInline && not (obj.ReferenceEquals(pass1, inlined0)) then
            inlineSmallDirectCalls contract pass1
        else
            pass1, emptyStats
    let totalStats = addStats inlineStats0 (addStats stats1 inlineStats1)
    if obj.ReferenceEquals(inlined1, inlined0) || (budget = SingleSweep && not canInline) then
        inlined1, totalStats
    else
        let prevForPass2 =
            if obj.ReferenceEquals(inlined1, pass1) then Some inlined0
            elif inlined1.Functions.Length = pass1.Functions.Length then Some pass1
            else None
        let switches2 = { switches0 with DevirtClosureTargets = devirtTargets inlined1 }
        let pass2, stats2 = optimizeProgramOnce switches2 prevForPass2 inlined1
        pass2, addStats totalStats stats2

let optimizeProgramWithContractAndStats contract program =
    optimizeWithBudget Full contract program

let optimizeProgramWithStats (program: Program) : Program * OptimizeStats =
    optimizeProgramWithContractAndStats ProgramOptimizationContract.openWorld program

let optimizeProgram program =
    optimizeProgramWithStats program |> fst
