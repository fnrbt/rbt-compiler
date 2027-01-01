/// F#-front-end inline code generators.
///
/// Every builtin the F# front-end wants emitted inline (rather than called) is
/// an InlineBuiltin entry here: its emitter, the argument shapes it handles
/// without a call, and the branch-fusion / safepoint facts the generic code
/// generator needs. The entries are handed to LowCodeGen through the F# language
/// pack (FSharpPack.fs). LowCodeGen itself has no arm for any of these names,
/// and the JS engine never installs them.
///
/// Target-neutral: everything is written with Masm operations, StructuredAsm
/// labels and fused conditions (docs/BACKENDS.md). Heap layout facts come from
/// the shared heap idioms below; only F# semantics (what a hole, a list cell,
/// an out-of-range index or a union tag yields) are decided here.
module Js.FSharpBackend.CodeGen

open Js.IR
open Js.IR.Types
open Js.IR.LowIR
open Js.IR.JitConvention
open Js.Asm
open Js.Asm.StructuredAsm
open Js.Asm.BackendInterface
open Js.IR.LowCodeGen
// Last, so Width/W32/... are the machine widths (Js.IR.Types has its own).
open Js.Asm.Machine

module HC = Js.IR.HeapCodegen

// ============================================================================
// Register roles of an inline builtin (JitConvention's inline contract)
// ============================================================================

let private res = inlineResult
let private t1 = inlineScratch1
let private t2 = inlineScratch2
/// Float scratch of an inline sequence.
let private ft = FReg.F0

/// `n` more scratch registers for an inline loop: allocatable registers the caller does not
/// need preserved, topped up with live ones. Returns (registers, the live ones among them,
/// which the sequence saves and restores with one batched push / pop).
let private extraScratch (a: InlineEmitArgs) (n: int) : Reg list * Reg list =
    let live = defaultArg a.CallerSavedRegs callerSavedAllocatableRegs
    let isLive r = List.contains r live
    let chosen =
        (callerSavedAllocatableRegs |> List.filter (isLive >> not)) @ (callerSavedAllocatableRegs |> List.filter isLive)
        |> List.take n
    chosen, chosen |> List.filter isLive

let private saveRegs (regs: Reg list) = match regs with [] -> Nil | _ -> Instr(Masm.push regs)
let private restoreRegs (regs: Reg list) = match regs with [] -> Nil | _ -> Instr(Masm.pop regs)

let private fresh = freshGuardLabel
let private movImm (dst: Reg) (value: int64) =
    if value = 0L then Instr(HC.Mc.zero dst) else Instr(Masm.movImm W64 dst value)

let private movImmBytes (dst: Reg) (value: int64) : byte[] =
    if value = 0L then HC.Mc.zero dst else Masm.movImm W64 dst value

let private perTargetLeaf<'K when 'K : equality> (make: 'K -> byte[]) =
    let cache = System.Collections.Concurrent.ConcurrentDictionary<Js.Asm.Target.Arch * 'K, Lazy<byte[]>>()
    fun (key: 'K) ->
        cache.GetOrAdd(
            (Js.Asm.Target.current, key),
            fun _ -> lazy (make key)).Value

/// Emit a heap-ref guard followed by deref+followForwarding; jumps to `notRef` if not a heap ref.
let private emitDerefLiveOrBranch (a: Masm.Asm) (absReg: Reg) (tagReg: Reg) (notRef: Masm.Label) (longBranch: bool) =
    if longBranch then
        HC.Value.branchUnlessHeapRef a absReg notRef
    else
        HC.Value.branchUnlessHeapRefShort a absReg notRef
    a.Emit(HC.Obj.absFromRef absReg absReg)
    HC.Obj.followForwarding a absReg tagReg

/// Emit deref of an F# array (bytes block, or also slots block if `acceptSlots`).
/// Input: `absReg` = array value; clobbers `tagReg`. On fallthrough `absReg` = live block abs addr.
let private emitDerefArrayOrBranch (a: Masm.Asm) (absReg: Reg) (tagReg: Reg) (acceptSlots: bool) (notArray: Masm.Label) (longBranch: bool) =
    let isArray = a.NewLabel()
    emitDerefLiveOrBranch a absReg tagReg notArray longBranch
    if acceptSlots then
        a.Branch(CCmp(Eq, W32, tagReg, Imm HC.Block.slotsTag), isArray, false)
    a.Branch(CCmp(Ne, W32, tagReg, Imm HC.Block.bytesTag), notArray, longBranch)
    a.Bind isArray

// ============================================================================
// Structured-assembly glue over the shared heap idioms (Js.IR.HeapCodegen,
// which owns every layout fact used here)
// ============================================================================

/// The value word of a slot that holds no value: all tag bits set.
let private holeValue = HC.Value.tagMask

let private absFromRef (dst: Reg) (ref: Reg) = Instr(HC.Obj.absFromRef dst ref)
let private loadHeaderTag (dst: Reg) (abs: Reg) = Instr(HC.Obj.loadTag dst abs)

/// Continue at `isRef` when `r` holds a heap reference, else at `notRef`.
let private branchHeapRef (r: Reg) (isRef: string) (notRef: string) : S =
    let tagCheck = fresh "heap_ref_tag"
    LabelBlock [
        (fresh "heap_ref_zero", Br(CZero r, notRef, tagCheck))
        (tagCheck, Br(CTest(true, W64, r, Imm HC.Value.tagMask), isRef, notRef))
    ]

/// `ref` holds a heap reference: abs := address of the live object (following forwarding
/// headers; abs may be ref). Falls through with the live object's header tag in `tag`.
let private derefLive (abs: Reg) (ref: Reg) (tag: Reg) : S =
    seqList [
        absFromRef abs ref
        Instr(HC.Obj.followForwardingBytes abs tag)
    ]

/// A heap reference in `value` is replaced by the live object's reference. Clobbers abs, tmp.
let private normalizeRef (value: Reg) (abs: Reg) (tmp: Reg) = Instr(HC.Ref.normalizeBytes value abs tmp)

let private smiEncode (r: Reg) = Instr(HC.Value.smiEncode r r)

/// dst := the integer of the Smi in src, from its low word.
let private smiDecode32 (dst: Reg) (src: Reg) =
    seqList [
        Instr(Masm.extend true W32 dst src)
        Instr(HC.Value.smiDecode dst dst)
    ]

let private blockLength (dst: Reg) (abs: Reg) = Instr(HC.Block.loadLength dst abs)
let private blockElem (abs: Reg) (index: Reg) (elemBytes: int) = HC.Block.elem abs index elemBytes

/// Continue at `inBounds` when 0 <= index < length of the block at `abs` (one unsigned
/// compare), else at `outOfBounds`. Clobbers tmp.
let private branchBlockIndex (abs: Reg) (index: Reg) (tmp: Reg) (inBounds: string) (outOfBounds: string) =
    seqList [
        blockLength tmp abs
        Br(CCmp(LtU, W64, index, Rg tmp), inBounds, outOfBounds)
    ]

let private stringLength (dst: Reg) (abs: Reg) = Instr(HC.Str.loadLength dst abs)
let private stringChar (dst: Reg) (abs: Reg) (index: Reg) = Instr(Masm.load W16 false dst (HC.Str.charAt abs index))
let private stringCharAt (dst: Reg) (abs: Reg) (i: int) = Instr(Masm.load W16 false dst (HC.Str.charAtConst abs i))

// ============================================================================
// F# semantics
// ============================================================================

let private isFSharpStringPredicateBuiltinName (name: string) =
    // These LowIR helpers are F#-specific predicates whose codegen contract is
    // a raw 0/1 integer result. Do not treat this as a general JS truthiness or
    // F# data-representation rule.
    name = "fsharp_string_eq_lit"
    || name = "fsharp_string_eq_lit_value"
    || name = "fsharp_string_eq_lower_lit"
    || name = "fsharp_string_starts_with"
    || name = "fsharp_string_starts_with_lit"
    || name = "fsharp_string_starts_with_lower_lit"
    || name = "fsharp_string_ends_with"
    || name = "fsharp_string_ends_with_lit"
    || name = "fsharp_string_ends_with_lower_lit"

let private rawPrivateUnionTagEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_RAW_PRIVATE_UNION_TAG") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private rawPrivateFieldGetEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CODEGEN_RAW_PRIVATE_FIELD_GET") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

/// What a field read of a non-record, a hole, or an out-of-range index yields.
let private undefinedValue = HC.Value.undefinedBits

let private unitResult writeResult = if writeResult then movImm res undefinedValue else Nil

// ---- record / union / list fields (compact records: field i at compactArrayFieldDisp i) ----

/// Store a raw 32-bit field of a record; anything but a record is ignored.
let private genFSharpFieldSetSmi (ctx: AllocCtx) prefix followForwardingHeaders writeResult arr index value =
    let disp = compactArrayFieldDisp index
    let deref = fresh (prefix + "_deref")
    let doneLabel = fresh (prefix + "_done")
    LabelBlock [
        (fresh (prefix + "_entry"), seqList [
            loadAtomTo ctx arr res
            loadAtomTo ctx value t1
            branchHeapRef res deref doneLabel
        ])
        (deref, seqList [
            (if followForwardingHeaders then derefLive res res t2 else absFromRef res res)
            Instr(Masm.store W32 (Mem.at res disp) t1)
        ])
        (doneLabel, unitResult writeResult)
    ]

let private genFSharpPrivateFieldSetSmiUnchecked (ctx: AllocCtx) writeResult arr index value =
    let disp = compactArrayFieldDisp index
    seqList [
        loadAtomTo ctx arr res
        loadAtomTo ctx value t1
        absFromRef res res
        Instr(Masm.store W32 (Mem.at res disp) t1)
        unitResult writeResult
    ]

let private genFSharpPrivateFieldSetUnchecked (ctx: AllocCtx) writeResult arr index value =
    let disp = compactArrayFieldDisp index
    seqList [
        loadAtomTo ctx arr res
        loadAtomTo ctx value t1
        absFromRef res res
        Instr(Masm.lea res (Mem.at res disp))
        Instr(Masm.store W32 (Mem.at res 0) t1)
        HC.Barrier.storeBarrier res t1 t2
        unitResult writeResult
    ]

let private genFSharpPrivateFieldAddSmiUnchecked (ctx: AllocCtx) writeResult arr index delta =
    if delta < int64 System.Int32.MinValue || delta > int64 System.Int32.MaxValue then
        failwithf "fsharp_private_field_add_smi_unchecked delta out of range: %d" delta
    let taggedDelta = delta <<< HC.Value.smiShift
    if taggedDelta < int64 System.Int32.MinValue || taggedDelta > int64 System.Int32.MaxValue then
        failwithf "fsharp_private_field_add_smi_unchecked tagged delta out of range: %d" taggedDelta
    let disp = compactArrayFieldDisp index
    seqList [
        loadAtomTo ctx arr res
        absFromRef res res
        Instr(Masm.aluMem Add W32 (Mem.at res disp) (Imm taggedDelta))
        unitResult writeResult
    ]

/// Specialized leaf for field get ref at fixed displacement (index 0 / undefined, index 1 / 0L).
/// Input: res = arr. Output: res = live field ref or invalidValue. Clobbers res, t1, t2.
let private fieldGetRefConstLeaf =
    perTargetLeaf (fun (disp: int, invalidValue: int64) ->
        HC.asmBytes (fun a ->
            let invalid = a.NewLabel()
            let doneLabel = a.NewLabel()
            emitDerefLiveOrBranch a res t2 invalid false
            a.Emit(Masm.load W32 false res (Mem.at res disp))
            a.Branch(CCmp(Eq, W64, res, Imm holeValue), invalid, false)
            a.Emit(HC.Ref.normalizeBytes res t2 t1)
            a.Jump(doneLabel, false)
            a.Bind invalid
            a.Emit(movImmBytes res invalidValue)
            a.Bind doneLabel))

/// General leaf for field get ref at runtime displacement.
/// Input: res = arr, t1 = disp. Output: res = live field ref or invalidValue. Clobbers res, t1, t2.
let private fieldGetRefDispLeaf =
    perTargetLeaf (fun (invalidValue: int64) ->
        HC.asmBytes (fun a ->
            let invalid = a.NewLabel()
            let doneLabel = a.NewLabel()
            emitDerefLiveOrBranch a res t2 invalid false
            a.Emit(Masm.alu Add W64 res res (Rg t1))
            a.Emit(Masm.load W32 false res (Mem.at res 0))
            a.Branch(CCmp(Eq, W64, res, Imm holeValue), invalid, false)
            a.Emit(HC.Ref.normalizeBytes res t2 t1)
            a.Jump(doneLabel, false)
            a.Bind invalid
            a.Emit(movImmBytes res invalidValue)
            a.Bind doneLabel))

/// Leaf for raw field get (no reference normalization).
/// Input: res = arr, t1 = disp. Output: res = field word or undefined. Clobbers res, t2.
let private fieldGetRawDispLeaf =
    perTargetLeaf (fun () ->
        HC.asmBytes (fun a ->
            let undef = a.NewLabel()
            let doneLabel = a.NewLabel()
            emitDerefLiveOrBranch a res t2 undef false
            a.Emit(Masm.alu Add W64 res res (Rg t1))
            a.Emit(Masm.load W32 false res (Mem.at res 0))
            a.Branch(CCmp(Eq, W64, res, Imm holeValue), undef, false)
            a.Jump(doneLabel, false)
            a.Bind undef
            a.Emit(movImmBytes res undefinedValue)
            a.Bind doneLabel))

/// Leaf for signed 32-bit integer field get.
/// Input: res = arr, t1 = disp. Output: res = sign-extended field or undefined. Clobbers res, t2.
let private fieldGetSmiDispLeaf =
    perTargetLeaf (fun () ->
        HC.asmBytes (fun a ->
            let undef = a.NewLabel()
            let doneLabel = a.NewLabel()
            emitDerefLiveOrBranch a res t2 undef false
            a.Emit(Masm.alu Add W64 res res (Rg t1))
            a.Emit(Masm.load W32 true res (Mem.at res 0))
            a.Jump(doneLabel, false)
            a.Bind undef
            a.Emit(movImmBytes res undefinedValue)
            a.Bind doneLabel))

/// Leaf for union tag with forwarding header chasing.
/// Input: res = union value. Output: res = tag (or immediate value unchanged). Clobbers res, t2.
let private unionTagLeaf =
    perTargetLeaf (fun () ->
        HC.asmBytes (fun a ->
            let doneLabel = a.NewLabel()
            emitDerefLiveOrBranch a res t2 doneLabel false
            a.Emit(Masm.load W32 false res (Mem.at res (compactArrayFieldDisp 0L)))
            a.Bind doneLabel))

/// A reference field of a record, list cell or union case: `invalidValue` for a non-record or a
/// hole; a reference to a forwarded object is replaced by the live object's reference.
let private genFSharpFieldGetRef (ctx: AllocCtx) _prefix (invalidValue: int64) arr index =
    let disp = compactArrayFieldDisp index
    if (index = 0L && invalidValue = undefinedValue) || (index = 1L && invalidValue = 0L) then
        seqList [
            loadAtomTo ctx arr res
            CallLeaf(fieldGetRefConstLeaf (disp, invalidValue))
        ]
    else
        seqList [
            loadAtomTo ctx arr res
            movImm t1 (int64 disp)
            CallLeaf(fieldGetRefDispLeaf invalidValue)
        ]

/// The raw field word (no reference normalization): undefined for a non-record or a hole.
let private genFSharpFieldGetRaw (ctx: AllocCtx) _prefix arr index =
    let disp = compactArrayFieldDisp index
    seqList [
        loadAtomTo ctx arr res
        movImm t1 (int64 disp)
        CallLeaf(fieldGetRawDispLeaf ())
    ]

/// A raw 32-bit integer field (sign-extended): undefined for a non-record.
let private genFSharpFieldGetSmi (ctx: AllocCtx) _prefix arr index =
    let disp = compactArrayFieldDisp index
    seqList [
        loadAtomTo ctx arr res
        movImm t1 (int64 disp)
        CallLeaf(fieldGetSmiDispLeaf ())
    ]

/// The field of a value statically known to be a record: no checks.
let private genFSharpFieldGetUnchecked (ctx: AllocCtx) (signed: bool) arr index =
    let disp = compactArrayFieldDisp index
    seqList [
        loadAtomTo ctx arr res
        (if rawPrivateFieldGetEnabled () then absFromRef res res else derefLive res res t2)
        Instr(Masm.load W32 signed res (Mem.at res disp))
    ]

/// A union value's tag: field 0 of a case record; a value that is not a reference (a nullary
/// case's immediate, or 0) is its own tag.
let private genFSharpUnionTag (ctx: AllocCtx) prefix followForwardingHeaders useLeaf value =
    if followForwardingHeaders && useLeaf then
        seqList [
            loadAtomTo ctx value res
            CallLeaf(unionTagLeaf ())
        ]
    else
        let deref = fresh (prefix + "_deref")
        let doneLabel = fresh (prefix + "_done")
        LabelBlock [
            (fresh (prefix + "_entry"), seqList [
                loadAtomTo ctx value res
                branchHeapRef res deref doneLabel
            ])
            (deref, seqList [
                (if followForwardingHeaders then derefLive res res t2 else absFromRef res res)
                Instr(Masm.load W32 false res (Mem.at res (compactArrayFieldDisp 0L)))
            ])
            (doneLabel, Nil)
        ]

// ---- strings ----

let private literalStringChars builtin length charAtoms =
    let chars =
        charAtoms
        |> List.map (function Lit ch -> ch | _ -> failwithf "%s char args must be literals" builtin)
    if length < 0L || length > int64 System.Int32.MaxValue || int64 chars.Length <> length then
        failwithf "%s length mismatch: length=%d chars=%d" builtin length chars.Length
    chars
    |> List.iter (fun ch ->
        if ch < 0L || ch > int64 System.UInt16.MaxValue then
            failwithf "%s char out of UTF-16 range: %d" builtin ch)
    chars

let private asciiLowerLiteralCharNeedsFold ch =
    let chInt = int ch
    chInt >= int 'a' && chInt <= int 'z'

let private packLiteralWord (chs: int64 list) =
    let mutable expected = 0UL
    let mutable foldMask = 0UL
    chs
    |> List.iteri (fun k ch ->
        let shift = k * 16
        expected <- expected ||| (uint64 ch <<< shift)
        if asciiLowerLiteralCharNeedsFold ch then
            foldMask <- foldMask ||| (0x0020UL <<< shift))
    int64 expected, int64 foldMask

/// Accumulate differences between UTF-16 code units at `basePtr + dataOffset` and `chars`
/// into `acc` using 64-bit (4-char), 32-bit (2-char), and 16-bit (1-char) loads. Clobbers `tmp`.
let private accumulateLiteralChunks (acc: Reg) (tmp: Reg) (basePtr: Reg) (asciiLower: bool) (chars: int64 list) : S =
    let emitChunk width index chunk =
        let expected, foldMask = packLiteralWord chunk
        let disp = HC.Str.dataOffset + index * 2
        seqList [
            Instr(Masm.load width false tmp (Mem.at basePtr disp))
            if asciiLower && foldMask <> 0L then Instr(Masm.alu Or W64 tmp tmp (Imm foldMask)) else Nil
            if expected <> 0L then Instr(Masm.alu Xor W64 tmp tmp (Imm expected)) else Nil
            Instr(Masm.alu Or W64 acc acc (Rg tmp))
        ]
    let rec loop index remaining accStmts =
        match remaining with
        | c0 :: c1 :: c2 :: c3 :: rest ->
            loop (index + 4) rest (emitChunk W64 index [c0; c1; c2; c3] :: accStmts)
        | c0 :: c1 :: rest ->
            loop (index + 2) rest (emitChunk W32 index [c0; c1] :: accStmts)
        | [c0] ->
            seqList (List.rev (emitChunk W16 index [c0] :: accStmts))
        | [] ->
            seqList (List.rev accStmts)
    loop 0 chars []

/// Prefix / suffix test against a literal: 0 for a non-string or a shorter string.
let private genFSharpStringAffixLitCore labelPrefix ctx value (length: int64) chars isEndsWith asciiLower =
    let deref = fresh (labelPrefix + "_deref")
    let compare = fresh (labelPrefix + "_compare")
    let falseLabel = fresh (labelPrefix + "_false")
    let doneLabel = fresh (labelPrefix + "_done")
    LabelBlock [
        (fresh (labelPrefix + "_entry"), seqList [
            loadAtomTo ctx value res
            branchHeapRef res deref falseLabel
        ])
        (deref, seqList [
            absFromRef res res
            stringLength t2 res
            Br(CCmp(LtU, W64, t2, Imm length), falseLabel, compare)
        ])
        (compare, seqList [
            if isEndsWith then
                // Address the suffix as if it were a prefix.
                Instr(Masm.alu Sub W64 t2 t2 (Imm length))
                Instr(Masm.lea res (Mem.idx res t2 2 0))
            movImm t1 0L
            accumulateLiteralChunks t1 t2 res asciiLower chars
            Instr(Masm.setCond (CZero t1) res)
            Goto doneLabel
        ])
        (falseLabel, movImm res 0L)
        (doneLabel, Nil)
    ]

/// Equality with a literal: 0 for a non-string. Without checkTag the value is statically a string
/// (or 0).
let private genFSharpStringEqLit labelPrefix ctx value (length: int64) chars checkTag asciiLower =
    let deref = fresh (labelPrefix + "_deref")
    let compare = fresh (labelPrefix + "_compare")
    let falseLabel = fresh (labelPrefix + "_false")
    let doneLabel = fresh (labelPrefix + "_done")
    LabelBlock [
        (fresh (labelPrefix + "_entry"), seqList [
            loadAtomTo ctx value res
            if checkTag then branchHeapRef res deref falseLabel
            else Br(CZero res, falseLabel, deref)
        ])
        (deref, seqList [
            absFromRef res res
            stringLength t1 res
            if length = 0L then
                Instr(Masm.setCond (CZero t1) res)
                Goto doneLabel
            else
                Br(CCmp(Ne, W64, t1, Imm length), falseLabel, compare)
        ])
        if length <> 0L then
            (compare, seqList [
                movImm t1 0L
                accumulateLiteralChunks t1 t2 res asciiLower chars
                Instr(Masm.setCond (CZero t1) res)
                Goto doneLabel
            ])
        (falseLabel, movImm res 0L)
        (doneLabel, Nil)
    ]

// ---- arrays ----

// F# arrays are storage blocks (docs/HEAP-LAYOUTS.md): an array of references is a slots block,
// an array of raw 32-bit scalars a bytes block of 4-byte elements, a byte[] a bytes block of
// bytes. All three keep a 32-bit length at +4 and the elements at +8. The array builtins below
// that are not byte-array builtins accept either block: an empty array literal has root mask 0
// whatever its element type, so it is a bytes block.

/// Load `arr`; when it is an F# array (a bytes block, or also a slots block when `acceptSlots`)
/// continue at `isArray` with its live address in `abs`, else at `notArray`. Clobbers tag.
let private derefArray (ctx: AllocCtx) arr (abs: Reg) (tag: Reg) acceptSlots isArray notArray : S =
    let deref = fresh "fsharp_array_deref"
    let bytesCheck = fresh "fsharp_array_bytes"
    LabelBlock [
        (fresh "fsharp_array_entry", seqList [
            loadAtomTo ctx arr abs
            branchHeapRef abs deref notArray
        ])
        (deref, seqList [
            derefLive abs abs tag
            if acceptSlots then Br(CCmp(Eq, W32, tag, Imm HC.Block.slotsTag), isArray, bytesCheck)
            else Goto bytesCheck
        ])
        (bytesCheck, Br(CCmp(Eq, W32, tag, Imm HC.Block.bytesTag), isArray, notArray))
    ]

/// Leaf for array length as Smi; Smi 0 for anything but an array.
/// Input: t2 = arr. Output: res = Smi length. Clobbers res, t1, t2.
let private arrayLenSmiLeaf =
    perTargetLeaf (fun (acceptSlots: bool) ->
        HC.asmBytes (fun a ->
            let zero = a.NewLabel()
            let doneLabel = a.NewLabel()
            emitDerefArrayOrBranch a t2 t1 acceptSlots zero false
            a.Emit(HC.Block.loadLength res t2)
            a.Emit(HC.Value.smiEncode res res)
            a.Jump(doneLabel, false)
            a.Bind zero
            a.Emit(movImmBytes res (HC.Value.smiBits 0L))
            a.Bind doneLabel))

/// Length as a Smi; Smi 0 for anything but an array.
let private genFSharpArrayLenSmi (ctx: AllocCtx) acceptSlots (arr: Atom) =
    seqList [
        loadAtomTo ctx arr t2
        CallLeaf(arrayLenSmiLeaf acceptSlots)
    ]

/// Leaf for array element access at raw integer index.
/// Input: t2 = arr, res = index. Output: res = element or undefined. Clobbers res, t1, t2.
let private arrayGetIndexLeaf =
    perTargetLeaf (fun (normalizeRootElems: bool) ->
        HC.asmBytes (fun a ->
            let undef = a.NewLabel()
            let doneLabel = a.NewLabel()
            if normalizeRootElems then
                let bytes = a.NewLabel()
                emitDerefLiveOrBranch a t2 t1 undef true
                a.Branch(CCmp(Ne, W32, t1, Imm HC.Block.slotsTag), bytes, false)
                a.Emit(HC.Block.loadLength t1 t2)
                a.Branch(CCmp(GeU, W64, res, Rg t1), undef, false)
                a.Emit(Masm.load W32 false res (blockElem t2 res 4))
                a.Branch(CCmp(Eq, W64, res, Imm holeValue), undef, false)
                a.Emit(HC.Ref.normalizeBytes res t2 t1)
                a.Jump(doneLabel, false)
                a.Bind bytes
                a.Branch(CCmp(Ne, W32, t1, Imm HC.Block.bytesTag), undef, false)
                a.Emit(HC.Block.loadLength t1 t2)
                a.Branch(CCmp(GeU, W64, res, Rg t1), undef, false)
                a.Emit(Masm.load W32 false res (blockElem t2 res 4))
                a.Jump(doneLabel, false)
            else
                emitDerefArrayOrBranch a t2 t1 true undef false
                a.Emit(HC.Block.loadLength t1 t2)
                a.Branch(CCmp(GeU, W64, res, Rg t1), undef, false)
                a.Emit(Masm.load W32 false res (blockElem t2 res 4))
                a.Jump(doneLabel, false)
            a.Bind undef
            a.Emit(movImmBytes res undefinedValue)
            a.Bind doneLabel))

/// Element `index` (raw integer) of an array: undefined for anything but an array or an index out
/// of range. With normalizeRootElems a slots block's element is a reference: a hole reads as
/// undefined and a forwarded reference is replaced by the live one.
let private genFSharpArrayGetIndex (ctx: AllocCtx) (arr: Atom) (index: Atom) (normalizeRootElems: bool) =
    seqList [
        loadAtomTo ctx arr t2
        loadAtomTo ctx index res
        CallLeaf(arrayGetIndexLeaf normalizeRootElems)
    ]

/// Element of an array statically known, with an index statically in range.
let private genFSharpArrayGetIndexUnchecked (ctx: AllocCtx) (arr: Atom) (index: Atom) =
    seqList [
        loadAtomTo ctx arr t2
        loadAtomTo ctx index res
        absFromRef t2 t2
        Instr(Masm.load W32 false res (blockElem t2 res 4))
    ]

/// Element access of a known array whose length the caller already holds: only the bounds check.
let private genFSharpArrayGetKnownLength (ctx: AllocCtx) (elemWidth: Width) (arr: Atom) (index: Atom) (length: Atom) =
    let load = fresh "fsharp_array_known_load"
    let undef = fresh "fsharp_array_known_undef"
    let doneLabel = fresh "fsharp_array_known_done"
    LabelBlock [
        (fresh "fsharp_array_known_entry", seqList [
            loadAtomTo ctx arr t2
            loadAtomTo ctx index res
            loadAtomTo ctx length t1
            Br(CCmp(LtU, W64, res, Rg t1), load, undef)
        ])
        (load, seqList [
            absFromRef t2 t2
            Instr(Masm.load elemWidth false res (blockElem t2 res (Width.bytes elemWidth)))
            Goto doneLabel
        ])
        (undef, movImm res undefinedValue)
        (doneLabel, Nil)
    ]

/// Leaf for byte[] element read.
/// Input: t2 = arr, res = index. Output: res = byte or undefined. Clobbers res, t1, t2.
let private byteArrayGetU8Leaf =
    perTargetLeaf (fun () ->
        HC.asmBytes (fun a ->
            let undef = a.NewLabel()
            let doneLabel = a.NewLabel()
            emitDerefArrayOrBranch a t2 t1 false undef false
            a.Emit(HC.Block.loadLength t1 t2)
            a.Branch(CCmp(GeU, W64, res, Rg t1), undef, false)
            a.Emit(Masm.load W8 false res (blockElem t2 res 1))
            a.Jump(doneLabel, false)
            a.Bind undef
            a.Emit(movImmBytes res undefinedValue)
            a.Bind doneLabel))

/// byte[] element: undefined for anything but a byte[] or an index out of range.
let private genFSharpByteArrayGetU8 (ctx: AllocCtx) (arr: Atom) (index: Atom) =
    seqList [
        loadAtomTo ctx arr t2
        loadAtomTo ctx index res
        CallLeaf(byteArrayGetU8Leaf ())
    ]

/// Big-endian 1/2/4-byte read at byte `index` of a byte[] known to be in range.
let private genFSharpByteArrayGetBEUnchecked (ctx: AllocCtx) (width: Width) (arr: Atom) (index: Atom) =
    seqList [
        loadAtomTo ctx arr t2
        loadAtomTo ctx index res
        absFromRef t2 t2
        Instr(Masm.load width false res (blockElem t2 res 1))
        if Js.Asm.Target.isBigEndian () then Nil
        else
            match width with
            | W8 -> Nil
            | W16 ->
                seqList [
                    Instr(Masm.unary Bswap W32 res res)
                    Instr(Masm.alu Shr W32 res res (Imm 16L))
                ]
            | W32 -> Instr(Masm.unary Bswap W32 res res)
            | W64 -> failwith "genFSharpByteArrayGetBEUnchecked: 64-bit reads are not an F# builtin"
    ]

/// Leaf for byte[] element store.
/// Input: t2 = arr, res = index, t1 = value. Clobbers res, t1, t2.
let private byteArraySetU8Leaf =
    perTargetLeaf (fun () ->
        HC.asmBytes (fun a ->
            let doneLabel = a.NewLabel()
            // Preserve value (t1) across derefArray tag check using stack? Better:
            // push t1? No — use longBranch=false and check tag in res? Wait, res holds index!
            // Caller passes value in t1; save/restore t1 around emitDerefArrayOrBranch!
            a.Emit(Masm.push [ t1 ])
            emitDerefArrayOrBranch a t2 t1 false doneLabel false
            a.Emit(HC.Block.loadLength t1 t2)
            a.Branch(CCmp(GeU, W64, res, Rg t1), doneLabel, false)
            a.Emit(Masm.pop [ t1 ])
            a.Emit(Masm.store W8 (blockElem t2 res 1) t1)
            let fin = a.NewLabel()
            a.Jump(fin, false)
            a.Bind doneLabel
            a.Emit(Masm.pop [ t1 ])
            a.Bind fin))

/// byte[] store of the value's low byte; anything but a byte[] or an index out of range is ignored.
let private genFSharpByteArraySetU8 (ctx: AllocCtx) (arr: Atom) (index: Atom) (value: Atom) (writeResult: bool) =
    seqList [
        loadAtomTo ctx arr t2
        loadAtomTo ctx index res
        loadAtomTo ctx value t1
        CallLeaf(byteArraySetU8Leaf ())
        unitResult writeResult
    ]

/// Leaf for F# array store at a Smi index (includes GC write barrier).
/// Leaf for F# array store at a Smi index (includes GC write barrier unless skipBarrier or BytesBlock).
/// Input: t2 = arr, res = smi index, t1 = value. Clobbers res, t1, t2.
let private arraySetLeaf =
    perTargetLeaf (fun (_wb: Js.IR.CompileTarget.WriteBarrierPolicy, skipBarrier: bool) ->
        HC.asmBytes (fun a ->
            let doneLabel = a.NewLabel()
            let fin = a.NewLabel()
            a.Emit(Masm.push [ t1 ])
            emitDerefArrayOrBranch a t2 t1 true doneLabel true
            a.Emit(Masm.alu And W64 t1 res (Imm HC.Value.tagMask))
            a.Branch(CCmp(Ne, W64, t1, Imm HC.Value.smiTag), doneLabel, true)
            a.Emit(Masm.alu Sar W64 res res (Imm(int64 HC.Value.smiShift)))
            a.Emit(HC.Block.loadLength t1 t2)
            a.Branch(CCmp(GeU, W64, res, Rg t1), doneLabel, true)
            a.Emit(Masm.pop [ t1 ])
            a.Emit(Masm.lea res (blockElem t2 res 4))
            a.Emit(Masm.store W32 (Mem.at res 0) t1)
            if not skipBarrier then
                a.Emit(HC.Obj.loadTag t2 t2)
                a.Branch(CCmp(Eq, W32, t2, Imm HC.Block.bytesTag), fin, false)
                HC.Barrier.emit a res t1 t2
            a.Jump(fin, false)
            a.Bind doneLabel
            a.Emit(Masm.pop [ t1 ])
            a.Bind fin))

/// Array store at a Smi index; anything but an array, a non-Smi index or an index out of range is
/// ignored.
let private genFSharpArraySet (ctx: AllocCtx) (arr: Atom) (index: Atom) (value: Atom) (skipBarrier: bool) (writeResult: bool) =
    seqList [
        loadAtomTo ctx arr t2
        loadAtomTo ctx index res
        loadAtomTo ctx value t1
        CallLeaf(arraySetLeaf ((Js.IR.CompileTarget.GcPolicy.current ()).WriteBarrier, skipBarrier))
        unitResult writeResult
    ]

/// Leaf for ResizeArray/JS-array length as Smi (handles small inline, JS LargeArray, and
/// NativeRuntime SlotsBlock companion). Input: t2 = arr. Output: res = Smi length. Clobbers res, t1, t2.
let private resizeArrayLenSmiLeaf =
    perTargetLeaf (fun () ->
        HC.asmBytes (fun a ->
            let zero = a.NewLabel()
            let large = a.NewLabel()
            let encode = a.NewLabel()
            let doneLabel = a.NewLabel()
            emitDerefLiveOrBranch a t2 t1 zero false
            a.Branch(CCmp(Ne, W32, t1, Imm Js.IR.Types.HeapTag.Array), zero, false)
            a.Emit(Masm.load W16 false res (Mem.at t2 2))
            a.Branch(CCmp(Eq, W64, res, Imm 0xFFFFL), large, false)
            a.Emit(Masm.load W32 false t1 (Mem.at t2 4))
            a.Branch(CZero t1, encode, false)
            a.Branch(CTest(false, W64, t1, Imm HC.Value.tagMask), encode, false)
            a.Emit(HC.Obj.absFromRef t2 t1)
            HC.Obj.followForwarding a t2 t1
            a.Branch(CCmp(Ne, W32, t1, Imm HC.Block.slotsTag), encode, false)
            a.Emit(Masm.load W32 false res (Mem.at t2 (int Js.QuoteLang.TypedPtr.Offsets.BlockData)))
            a.Jump(doneLabel, false)
            a.Bind large
            a.Emit(Masm.load W32 false res (Mem.at t2 (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength)))
            a.Bind encode
            a.Emit(HC.Value.smiEncode res res)
            a.Jump(doneLabel, false)
            a.Bind zero
            a.Emit(movImmBytes res (HC.Value.smiBits 0L))
            a.Bind doneLabel))

/// Leaf for ResizeArray/JS-array element access at raw int64 index (handles small inline,
/// JS LargeArray, and NativeRuntime SlotsBlock companion).
/// Input: t2 = arr, res = raw index. Output: res = element or undefined. Clobbers res, t1, t2.
let private resizeArrayGetIndexLeaf =
    perTargetLeaf (fun () ->
        HC.asmBytes (fun a ->
            let undef = a.NewLabel()
            let large = a.NewLabel()
            let smallLoad = a.NewLabel()
            let checkCompanion = a.NewLabel()
            let normalize = a.NewLabel()
            let doneLabel = a.NewLabel()
            a.Branch(CCmp(Lt, W64, res, Imm 0L), undef, true)
            emitDerefLiveOrBranch a t2 t1 undef true
            a.Branch(CCmp(Ne, W32, t1, Imm Js.IR.Types.HeapTag.Array), undef, true)
            a.Emit(Masm.load W16 false t1 (Mem.at t2 2))
            a.Branch(CCmp(Eq, W64, t1, Imm 0xFFFFL), large, false)
            a.Emit(Masm.load W32 false t1 (Mem.at t2 4))
            a.Branch(CZero t1, smallLoad, false)
            a.Branch(CTest(false, W64, t1, Imm HC.Value.tagMask), smallLoad, false)
            a.Emit(Masm.push [ t2 ])
            a.Emit(HC.Obj.absFromRef t2 t1)
            HC.Obj.followForwarding a t2 t1
            a.Branch(CCmp(Eq, W32, t1, Imm HC.Block.slotsTag), checkCompanion, false)
            a.Emit(Masm.pop [ t2 ])
            a.Bind smallLoad
            a.Emit(Masm.load W16 false t1 (Mem.at t2 2))
            a.Branch(CCmp(GeU, W64, res, Rg t1), undef, false)
            a.Emit(Masm.load W32 false res (Mem.idx t2 res 4 (int Js.QuoteLang.TypedPtr.Offsets.ArrayData)))
            a.Jump(normalize, false)
            a.Bind checkCompanion
            a.Emit(Masm.adjustSp (Js.Asm.Abi.pushSize 1))
            a.Emit(Masm.load W32 false t1 (Mem.at t2 (int Js.QuoteLang.TypedPtr.Offsets.BlockData)))
            a.Emit(HC.Value.smiDecode t1 t1)
            a.Branch(CCmp(GeU, W64, res, Rg t1), undef, false)
            a.Emit(Masm.load W32 false res (Mem.idx t2 res 4 (int Js.QuoteLang.TypedPtr.Offsets.BlockData + 4)))
            a.Jump(normalize, false)
            a.Bind large
            a.Emit(Masm.load W32 false t1 (Mem.at t2 (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength)))
            a.Branch(CCmp(GeU, W64, res, Rg t1), undef, false)
            a.Emit(Masm.load W32 false res (Mem.idx t2 res 4 (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayData)))
            a.Bind normalize
            a.Branch(CCmp(Eq, W64, res, Imm holeValue), undef, false)
            a.Emit(HC.Ref.normalizeBytes res t2 t1)
            a.Jump(doneLabel, false)
            a.Bind undef
            a.Emit(movImmBytes res undefinedValue)
            a.Bind doneLabel))

// ---- ASCII class tests: a raw 0/1 in res ----

/// dst := 1 when `src` (a UTF-16 code unit) matches `part`, else 0.
let private asciiPartTo (src: Reg) (dst: Reg) (part: AsciiPredicatePart) =
    match part with
    | AsciiEq code -> Instr(Masm.setCond (CCmp(Eq, W64, src, Imm(int64 code))) dst)
    | AsciiRange(lo, hi) ->
        seqList [
            Instr(Masm.alu Sub W64 dst src (Imm(int64 lo)))
            Instr(Masm.setCond (CCmp(LeU, W64, dst, Imm(int64 (hi - lo)))) dst)
        ]

let private genAsciiClass (ctx: AllocCtx) value (matchMeansTrue: bool) (parts: AsciiPredicatePart list) =
    // A single test computes in place; several keep the code unit in t1.
    let src = match parts with [_] -> res | _ -> t1
    seqList [
        loadAtomTo ctx value src
        match parts with
        | [] -> movImm res 0L
        | first :: rest ->
            seqList [
                asciiPartTo src res first
                yield!
                    rest
                    |> List.map (fun part ->
                        seqList [
                            asciiPartTo t1 t2 part
                            Instr(Masm.alu Or W64 res res (Rg t2))
                        ])
            ]
        if matchMeansTrue then Nil else Instr(Masm.alu Xor W64 res res (Imm 1L))
    ]

let private tryAsciiPredicateSpec name =
    let eq n = AsciiEq n
    let range lo hi = AsciiRange(lo, hi)
    match name with
    | "fsharp_char_is_whitespace_ascii" ->
        Some(true, [eq 32; eq 9; eq 10; eq 13])
    | "fsharp_char_is_digit_ascii" ->
        Some(true, [range 48 57])
    | "fsharp_char_is_hex_digit_ascii" ->
        Some(true, [range 48 57; range 65 70; range 97 102])
    | "fsharp_char_is_letter_ascii"
    | "fsharp_char_is_html_ident_start_ascii" ->
        Some(true, [range 65 90; range 97 122])
    | "fsharp_char_is_letter_or_digit_ascii" ->
        Some(true, [range 48 57; range 65 90; range 97 122])
    | "fsharp_char_is_css_ident_start_ascii" ->
        Some(true, [range 65 90; range 97 122; eq 45; eq 95])
    | "fsharp_char_is_css_ident_char_ascii" ->
        Some(true, [range 48 57; range 65 90; range 97 122; eq 45; eq 95])
    | "fsharp_char_is_html_ident_char_ascii" ->
        Some(true, [range 48 57; range 65 90; range 97 122; eq 45; eq 58; eq 95])
    | "fsharp_char_is_html_attr_name_ascii" ->
        Some(false, [eq 32; eq 9; eq 10; eq 13; eq 47; eq 62; eq 61; eq 34; eq 39; eq 60])
    | _ ->
        None

/// The value emitter of a char class builtin: the same spec its fused branch form uses.
let private emitAsciiClass name =
    let matchMeansTrue, parts =
        match tryAsciiPredicateSpec name with
        | Some spec -> spec
        | None -> failwithf "%s is not an ASCII class builtin" name
    fun (a: InlineEmitArgs) ->
        match a.Args with
        | [value] -> Some(genAsciiClass a.Ctx value matchMeansTrue parts)
        | _ -> None

// ============================================================================
// Emitters
// ============================================================================

/// F# `compare` on strings returns String.CompareOrdinal's actual difference, not its sign.
/// Keep the scan in a shared, non-allocating leaf; dereference each string just once.
let private stringCompareOrdinalLeaf =
    perTargetLeaf (fun () ->
        HC.asmBytes (fun a ->
            let equal, less, greater = a.NewLabel(), a.NewLabel(), a.NewLabel()
            let loop64, tailCheck, scan, diff, prefix, lengths =
                a.NewLabel(), a.NewLabel(), a.NewLabel(), a.NewLabel(), a.NewLabel(), a.NewLabel()
            let restore, doneLabel = a.NewLabel(), a.NewLabel()
            let left, right = t1, t2
            a.Branch(CCmp(Eq, W64, left, Rg right), equal)
            a.Branch(CCmp(Eq, W64, left, Imm HC.Value.nullBits), less)
            a.Branch(CCmp(Eq, W64, right, Imm HC.Value.nullBits), greater)

            let saved = List.take 4 callerSavedAllocatableRegs
            let lenA, lenB, i, ch = saved[0], saved[1], saved[2], saved[3]
            a.Emit(Masm.push saved)
            // Like checked string length, a non-reference other than null has zero length.
            let deref ptr len =
                let skip = a.NewLabel()
                a.Emit(HC.Mc.zero len)
                HC.Value.branchUnlessHeapRefShort a ptr skip
                a.Emit(HC.Obj.absFromRef ptr ptr)
                a.Emit(HC.Str.loadLength len ptr)
                a.Bind skip
            deref left lenA
            deref right lenB
            a.Emit(HC.Mc.zero i)
            a.Branch(CZero lenA, prefix)
            a.Branch(CZero lenB, prefix)
            a.Branch(CCmp(LtU, W64, lenA, Imm 4L), scan)
            a.Branch(CCmp(LtU, W64, lenB, Imm 4L), scan)
            a.Bind loop64
            a.Emit(Masm.load W64 false res (HC.Str.charAt left i))
            a.Emit(Masm.load W64 false ch (HC.Str.charAt right i))
            a.Branch(CCmp(Ne, W64, res, Rg ch), scan)
            a.Emit(Masm.alu Add W64 i i (Imm 4L))
            a.Emit(Masm.alu Add W64 res i (Imm 4L))
            a.Branch(CCmp(GtU, W64, res, Rg lenA), tailCheck)
            a.Branch(CCmp(LeU, W64, res, Rg lenB), loop64)
            a.Bind tailCheck
            a.Branch(CCmp(GeU, W64, i, Rg lenA), prefix)
            a.Branch(CCmp(GeU, W64, i, Rg lenB), prefix)
            a.Bind scan
            a.Emit(Masm.load W16 false res (HC.Str.charAt left i))
            a.Emit(Masm.load W16 false ch (HC.Str.charAt right i))
            a.Bind diff
            a.Emit(Masm.alu Sub W64 res res (Rg ch))
            a.Branch(CCmp(Ne, W64, res, Imm 0L), restore)
            a.Emit(Masm.alu Add W64 i i (Imm 1L))
            a.Branch(CCmp(GeU, W64, i, Rg lenA), prefix)
            a.Branch(CCmp(LtU, W64, i, Rg lenB), scan)
            a.Bind prefix
            // .NET compares UTF-16 units in pairs, at least one pair even for an empty
            // string. An odd-length prefix compares its terminator with the next unit
            // ("abc" vs "abcd" gives -100). Never read padding from the heap.
            let pad = a.NewLabel()
            a.Branch(CCmp(Eq, W64, lenA, Rg lenB), lengths)
            a.Branch(CZero i, pad)
            a.Branch(CTest(true, W64, i, Imm 1L), lengths)
            a.Bind pad
            let paddedUnit dst ptr len =
                let skip = a.NewLabel()
                a.Emit(HC.Mc.zero dst)
                a.Branch(CCmp(GeU, W64, i, Rg len), skip, false)
                a.Emit(Masm.load W16 false dst (HC.Str.charAt ptr i))
                a.Bind skip
            paddedUnit res left lenA
            paddedUnit ch right lenB
            a.Jump(diff, true)
            a.Bind lengths
            a.Emit(Masm.alu Sub W64 res lenA (Rg lenB))
            a.Bind restore
            a.Emit(Masm.pop saved)
            a.Jump(doneLabel, false)
            a.Bind less
            a.Emit(movImmBytes res -1L)
            a.Jump(doneLabel, false)
            a.Bind greater
            a.Emit(movImmBytes res 1L)
            a.Jump(doneLabel, false)
            a.Bind equal
            a.Emit(HC.Mc.zero res)
            a.Bind doneLabel))

let private stringHashLeaf =
    perTargetLeaf (fun () ->
        HC.asmBytes (fun a ->
            let isNull, nonRef, loopHead, restore, doneLabel =
                a.NewLabel(), a.NewLabel(), a.NewLabel(), a.NewLabel(), a.NewLabel()
            a.Branch(CCmp(Eq, W64, res, Imm HC.Value.nullBits), isNull)
            HC.Value.branchUnlessHeapRefShort a res nonRef
            let saved = List.take 1 callerSavedAllocatableRegs
            let endPtr = saved[0]
            a.Emit(Masm.push saved)
            a.Emit(HC.Obj.absFromRef t1 res)
            a.Emit(HC.Str.loadLength t2 t1)
            a.Emit(movImmBytes res 5381L)
            a.Branch(CZero t2, restore)
            a.Emit(Masm.alu Shl W64 t2 t2 (Imm 1L))
            a.Emit(Masm.alu Add W64 t1 t1 (Imm (int64 HC.Str.dataOffset)))
            a.Emit(Masm.alu Add W64 endPtr t1 (Rg t2))
            a.Bind loopHead
            a.Emit(Masm.alu Shl W64 t2 res (Imm 5L))
            a.Emit(Masm.alu Add W64 res res (Rg t2))
            a.Emit(Masm.load W16 false t2 (Mem.at t1 0))
            a.Emit(Masm.alu Xor W64 res res (Rg t2))
            a.Emit(Masm.alu And W64 res res (Imm 0x7FFFFFFFL))
            a.Emit(Masm.alu Add W64 t1 t1 (Imm 2L))
            a.Branch(CCmp(LtU, W64, t1, Rg endPtr), loopHead)
            a.Bind restore
            a.Emit(Masm.pop saved)
            a.Jump(doneLabel, false)
            a.Bind nonRef
            a.Emit(movImmBytes res 5381L)
            a.Jump(doneLabel, false)
            a.Bind isNull
            a.Emit(HC.Mc.zero res)
            a.Bind doneLabel))

let private emit_fsharp_string_hash (a: InlineEmitArgs) : S option =
    match a.Args with
    | [value] ->
        Some(seqList [
            loadAtomTo a.Ctx value res
            CallLeaf(stringHashLeaf ())
        ])
    | _ -> None

let private stringEqualsLeaf =
    perTargetLeaf (fun () ->
        HC.asmBytes (fun a ->
            let equal, notEqual, loop64, loop16, tailCheck, restore, doneLabel =
                a.NewLabel(), a.NewLabel(), a.NewLabel(), a.NewLabel(), a.NewLabel(), a.NewLabel(), a.NewLabel()
            let left, right = t1, t2
            a.Branch(CCmp(Eq, W64, left, Rg right), equal)
            a.Branch(CCmp(Eq, W64, left, Imm HC.Value.nullBits), notEqual)
            a.Branch(CCmp(Eq, W64, right, Imm HC.Value.nullBits), notEqual)
            let saved = List.take 4 callerSavedAllocatableRegs
            let lenA, lenB, i, ch = saved[0], saved[1], saved[2], saved[3]
            a.Emit(Masm.push saved)
            let deref ptr len =
                let skip = a.NewLabel()
                a.Emit(HC.Mc.zero len)
                HC.Value.branchUnlessHeapRefShort a ptr skip
                a.Emit(HC.Obj.absFromRef ptr ptr)
                a.Emit(HC.Str.loadLength len ptr)
                a.Bind skip
            deref left lenA
            deref right lenB
            let diffRestore = a.NewLabel()
            a.Branch(CCmp(Ne, W64, lenA, Rg lenB), diffRestore)
            a.Emit(HC.Mc.zero i)
            let okRestore = a.NewLabel()
            a.Branch(CZero lenA, okRestore)
            a.Branch(CCmp(LtU, W64, lenA, Imm 4L), tailCheck)
            a.Bind loop64
            a.Emit(Masm.load W64 false res (HC.Str.charAt left i))
            a.Emit(Masm.load W64 false ch (HC.Str.charAt right i))
            a.Branch(CCmp(Ne, W64, res, Rg ch), diffRestore)
            a.Emit(Masm.alu Add W64 i i (Imm 4L))
            a.Emit(Masm.alu Add W64 res i (Imm 4L))
            a.Branch(CCmp(LeU, W64, res, Rg lenA), loop64)
            a.Bind tailCheck
            a.Branch(CCmp(GeU, W64, i, Rg lenA), okRestore)
            a.Bind loop16
            a.Emit(Masm.load W16 false res (HC.Str.charAt left i))
            a.Emit(Masm.load W16 false ch (HC.Str.charAt right i))
            a.Branch(CCmp(Ne, W64, res, Rg ch), diffRestore)
            a.Emit(Masm.alu Add W64 i i (Imm 1L))
            a.Branch(CCmp(LtU, W64, i, Rg lenA), loop16)
            a.Bind okRestore
            a.Emit(movImmBytes res 1L)
            a.Emit(Masm.pop saved)
            a.Jump(doneLabel, false)
            a.Bind diffRestore
            a.Emit(HC.Mc.zero res)
            a.Emit(Masm.pop saved)
            a.Jump(doneLabel, false)
            a.Bind equal
            a.Emit(movImmBytes res 1L)
            a.Jump(doneLabel, false)
            a.Bind notEqual
            a.Emit(HC.Mc.zero res)
            a.Bind doneLabel))

let private emit_fsharp_string_equals (a: InlineEmitArgs) : S option =
    match a.Args with
    | [left; right] ->
        Some(seqList [
            loadAtomTo a.Ctx left t1
            loadAtomTo a.Ctx right t2
            CallLeaf(stringEqualsLeaf ())
        ])
    | _ -> None

let private emit_fsharp_string_compare_ordinal (a: InlineEmitArgs) : S option =
    match a.Args with
    | [left; right] ->
        Some(seqList [
            loadAtomTo a.Ctx left t1
            loadAtomTo a.Ctx right t2
            CallLeaf(stringCompareOrdinalLeaf ())
        ])
    | _ -> None

let private stringLengthLeaf =
    perTargetLeaf (fun () ->
        HC.asmBytes (fun a ->
            let zero = a.NewLabel()
            let doneLabel = a.NewLabel()
            HC.Value.branchUnlessHeapRefShort a res zero
            a.Emit(HC.Obj.absFromRef res res)
            a.Emit(HC.Str.loadLength res res)
            a.Jump(doneLabel, false)
            a.Bind zero
            a.Emit(HC.Mc.zero res)
            a.Bind doneLabel))

let private stringCharCodeAtLeaf =
    perTargetLeaf (fun () ->
        HC.asmBytes (fun a ->
            let zero = a.NewLabel()
            let doneLabel = a.NewLabel()
            HC.Value.branchUnlessHeapRefShort a res zero
            a.Emit(HC.Obj.absFromRef res res)
            a.Emit(HC.Str.loadLength t2 res)
            a.Branch(CCmp(GeU, W64, t1, Rg t2), zero, false)
            a.Emit(Masm.load W16 false res (HC.Str.charAt res t1))
            a.Jump(doneLabel, false)
            a.Bind zero
            a.Emit(HC.Mc.zero res)
            a.Bind doneLabel))

let private emit_fsharp_string_length_value (a: InlineEmitArgs) : S option =
    match a.Args with
    | [value] ->
        Some(seqList [
            loadAtomTo a.Ctx value res
            CallLeaf(stringLengthLeaf ())
        ])
    | _ -> None

let private emit_fsharp_string_length_unchecked_value (a: InlineEmitArgs) : S option =
    match a.Args with
    | [value] ->
        Some(seqList [
            loadAtomTo a.Ctx value res
            absFromRef res res
            stringLength res res
        ])
    | _ -> None

let private emit_fsharp_string_char_code_at (a: InlineEmitArgs) : S option =
    match a.Args with
    | [value; index] ->
        Some(seqList [
            loadAtomTo a.Ctx value res
            loadAtomTo a.Ctx index t1
            CallLeaf(stringCharCodeAtLeaf ())
        ])
    | _ -> None

let private emit_fsharp_string_char_code_at_unchecked (a: InlineEmitArgs) : S option =
    match a.Args with
    | [value; index] ->
        Some(seqList [
            loadAtomTo a.Ctx value res
            loadAtomTo a.Ctx index t1
            absFromRef res res
            stringChar res res t1
        ])
    | _ -> None

let private emitStringLit builtin (gen: AllocCtx -> Atom -> int64 -> int64 list -> S) (a: InlineEmitArgs) : S option =
    match a.Args with
    | value :: Lit length :: charAtoms when charAtoms |> List.forall (function Lit _ -> true | _ -> false) ->
        Some(gen a.Ctx value length (literalStringChars builtin length charAtoms))
    | _ ->
        failwithf "%s expects a string, literal length, and literal UTF-16 char codes" builtin

let private emit_fsharp_string_eq_lit =
    emitStringLit "fsharp_string_eq_lit" (fun ctx value length chars ->
        genFSharpStringEqLit "fsharp_str_eq_lit" ctx value length chars true false)

let private emit_fsharp_string_eq_lit_value =
    emitStringLit "fsharp_string_eq_lit_value" (fun ctx value length chars ->
        genFSharpStringEqLit "fsharp_str_eq_lit" ctx value length chars false false)

let private emit_fsharp_string_eq_lower_lit =
    emitStringLit "fsharp_string_eq_lower_lit" (fun ctx value length chars ->
        genFSharpStringEqLit "fsharp_str_eq_lower_lit" ctx value length chars true true)

let private emit_fsharp_string_starts_with_lit =
    emitStringLit "fsharp_string_starts_with_lit" (fun ctx value length chars ->
        genFSharpStringAffixLitCore "fsharp_str_starts_lit" ctx value length chars false false)

let private emit_fsharp_string_starts_with_lower_lit =
    emitStringLit "fsharp_string_starts_with_lower_lit" (fun ctx value length chars ->
        genFSharpStringAffixLitCore "fsharp_str_starts_lower_lit" ctx value length chars false true)

let private emit_fsharp_string_ends_with_lit =
    emitStringLit "fsharp_string_ends_with_lit" (fun ctx value length chars ->
        genFSharpStringAffixLitCore "fsharp_str_ends_lit" ctx value length chars true false)

let private emit_fsharp_string_ends_with_lower_lit =
    emitStringLit "fsharp_string_ends_with_lower_lit" (fun ctx value length chars ->
        genFSharpStringAffixLitCore "fsharp_str_ends_lower_lit" ctx value length chars true true)

/// First index >= start of a code unit in a string; -1 when absent or not a string.
let private emit_fsharp_string_index_of_char (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value; needle; start] ->
        let scratch, saved = extraScratch a 2
        let len, ch = scratch.[0], scratch.[1]
        let deref = fresh "fsharp_str_index_char_deref"
        let scan = fresh "fsharp_str_index_char_scan"
        let next = fresh "fsharp_str_index_char_next"
        let found = fresh "fsharp_str_index_char_found"
        let notFound = fresh "fsharp_str_index_char_not_found"
        let doneLabel = fresh "fsharp_str_index_char_done"
        Some(LabelBlock [
            (fresh "fsharp_str_index_char_entry", seqList [
                saveRegs saved
                loadAtomTo ctx value res
                loadAtomTo ctx needle t1
                loadAtomTo ctx start t2
                branchHeapRef res deref notFound
            ])
            (deref, seqList [
                absFromRef res res
                stringLength len res
                Br(CCmp(LtU, W64, t2, Rg len), scan, notFound)
            ])
            (scan, seqList [
                stringChar ch res t2
                Br(CCmp(Eq, W64, ch, Rg t1), found, next)
            ])
            (next, seqList [
                Instr(Masm.alu Add W64 t2 t2 (Imm 1L))
                Br(CCmp(LtU, W64, t2, Rg len), scan, notFound)
            ])
            (found, seqList [
                Instr(Masm.mov W64 res t2)
                Goto doneLabel
            ])
            (notFound, movImm res -1L)
            (doneLabel, restoreRegs saved)
        ])
    | _ -> None

/// String prefix / suffix test of two strings: 0 when either is not a string.
let private genFSharpStringAffix (a: InlineEmitArgs) labelPrefix isEndsWith value affix : S =
    let ctx = a.Ctx
    let scratch, saved = extraScratch a 2
    let e1, e2 = scratch.[0], scratch.[1]
    let affixCheck = fresh (labelPrefix + "_affix_check")
    let lengths = fresh (labelPrefix + "_lengths")
    let setup = fresh (labelPrefix + "_setup")
    let wordTest = fresh (labelPrefix + "_word_test")
    let wordBody = fresh (labelPrefix + "_word_body")
    let tailTest = fresh (labelPrefix + "_tail_test")
    let tailBody = fresh (labelPrefix + "_tail_body")
    let yes = fresh (labelPrefix + "_yes")
    let no = fresh (labelPrefix + "_no")
    let doneLabel = fresh (labelPrefix + "_done")
    LabelBlock [
        (fresh (labelPrefix + "_entry"), seqList [
            saveRegs saved
            loadAtomTo ctx value res
            loadAtomTo ctx affix t1
            branchHeapRef res affixCheck no
        ])
        (affixCheck, branchHeapRef t1 lengths no)
        (lengths, seqList [
            absFromRef res res
            absFromRef t1 t1
            stringLength t2 res
            stringLength e1 t1
            Br(CCmp(LtU, W64, t2, Rg e1), no, setup)
        ])
        (setup, seqList [
            if isEndsWith then
                // Address the value's suffix as if it were a prefix.
                Instr(Masm.alu Sub W64 t2 t2 (Rg e1))
                Instr(Masm.lea res (Mem.idx res t2 2 0))
            // t2 := byte offset past the last code unit to compare; compared downwards.
            Instr(Masm.alu Add W64 t2 e1 (Rg e1))
        ])
        (wordTest, Br(CCmp(LtU, W64, t2, Imm 8L), tailTest, wordBody))
        (wordBody, seqList [
            Instr(Masm.alu Sub W64 t2 t2 (Imm 8L))
            Instr(Masm.load W64 false e1 (Mem.idx res t2 1 HC.Str.dataOffset))
            Instr(Masm.load W64 false e2 (Mem.idx t1 t2 1 HC.Str.dataOffset))
            Br(CCmp(Eq, W64, e1, Rg e2), wordTest, no)
        ])
        (tailTest, Br(CZero t2, yes, tailBody))
        (tailBody, seqList [
            Instr(Masm.alu Sub W64 t2 t2 (Imm 2L))
            Instr(Masm.load W16 false e1 (Mem.idx res t2 1 HC.Str.dataOffset))
            Instr(Masm.load W16 false e2 (Mem.idx t1 t2 1 HC.Str.dataOffset))
            Br(CCmp(Eq, W64, e1, Rg e2), tailTest, no)
        ])
        (yes, seqList [
            movImm res 1L
            Goto doneLabel
        ])
        (no, movImm res 0L)
        (doneLabel, restoreRegs saved)
    ]

let private emit_fsharp_string_starts_with (a: InlineEmitArgs) : S option =
    match a.Args with
    | [value; prefix] -> Some(genFSharpStringAffix a "fsharp_str_starts_with" false value prefix)
    | _ -> None

let private emit_fsharp_string_ends_with (a: InlineEmitArgs) : S option =
    match a.Args with
    | [value; suffix] -> Some(genFSharpStringAffix a "fsharp_str_ends_with" true value suffix)
    | _ -> None

let private fieldGet (gen: AllocCtx -> Atom -> int64 -> S) (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; Lit index] -> Some(gen a.Ctx arr index)
    | _ -> None

let private emit_fsharp_compact_field_get =
    fieldGet (fun ctx arr index -> genFSharpFieldGetRef ctx "fsharp_compact_get" undefinedValue arr index)

let private emit_fsharp_private_immutable_field_get =
    fieldGet (fun ctx arr index -> genFSharpFieldGetRef ctx "fsharp_private_immut_get" undefinedValue arr index)

let private emit_fsharp_private_immutable_field_get_raw =
    fieldGet (fun ctx arr index -> genFSharpFieldGetRaw ctx "fsharp_private_immut_get_raw" arr index)

let private emit_fsharp_private_immutable_field_get_unchecked =
    fieldGet (fun ctx arr index -> genFSharpFieldGetUnchecked ctx false arr index)

let private emit_fsharp_private_field_get_smi_unchecked =
    fieldGet (fun ctx arr index -> genFSharpFieldGetUnchecked ctx true arr index)

let private emit_fsharp_compact_field_get_smi =
    fieldGet (fun ctx arr index -> genFSharpFieldGetSmi ctx "fsharp_compact_get_smi" arr index)

let private emit_fsharp_private_field_get_smi =
    fieldGet (fun ctx arr index -> genFSharpFieldGetSmi ctx "fsharp_private_get_smi" arr index)

let private emit_fsharp_private_immutable_field_get_smi =
    fieldGet (fun ctx arr index -> genFSharpFieldGetSmi ctx "fsharp_private_get_smi" arr index)

// Unboxing a float is a pointer chase and a load, not a function call.
//
// This is the exact semantics of the `fsharp_float_unbox_raw` builtin
// (js/Runtime/BuiltinRegistry.fs), transcribed:
//
//     tag = x &&& 7
//     if tag = 1                 then f64 (decodeSmi x)      // small int
//     elif tag = 0 && x <> 0 then
//          if header tag = 0     then load64 [abs + 4]       // boxed float
//          else                       NaN
//     else                            NaN
//
// No allocation, no call, no store: nothing here can trigger a collection,
// so no root frame is published and the value never needs a GC home. The
// result is raw f64 bits (ResultIsNonRoot), unchanged from the call form.
// `lowBuiltinIsInlineOnlyCodegen` must agree that this emits no call, or the
// pre-computed call-safepoint stack maps would shift by one.
let private emit_fsharp_float_unbox_raw (a: InlineEmitArgs) : S option =
    match a.Args with
    | [value] ->
        let heapRef = fresh "fsharp_float_unbox_raw_heap_ref"
        let deref = fresh "fsharp_float_unbox_raw_deref"
        let loadBits = fresh "fsharp_float_unbox_raw_load_bits"
        let smiCheck = fresh "fsharp_float_unbox_raw_smi_check"
        let fromSmi = fresh "fsharp_float_unbox_raw_from_smi"
        let nan = fresh "fsharp_float_unbox_raw_nan"
        let doneLabel = fresh "fsharp_float_unbox_raw_done"
        Some(LabelBlock [
            (fresh "fsharp_float_unbox_raw_entry", seqList [
                loadAtomTo a.Ctx value res
                Instr(Masm.alu And W64 t1 res (Imm HC.Value.tagMask))
                Br(CZero t1, heapRef, smiCheck)
            ])
            // Tag 0 is a heap reference — except for the value 0, which is not.
            (heapRef, Br(CZero res, nan, deref))
            (deref, seqList [
                absFromRef t2 res
                loadHeaderTag t1 t2
                Br(CCmp(Eq, W32, t1, Imm HeapTag.Number), loadBits, nan)
            ])
            (loadBits, seqList [
                Instr(Masm.load W64 false res (Mem.at t2 HeapNumber.bitsSlot))
                Goto doneLabel
            ])
            // Any other tag is a small integer, or it is not a number at all.
            (smiCheck, Br(CCmp(Eq, W64, t1, Imm HC.Value.smiTag), fromSmi, nan))
            (fromSmi, seqList [
                smiDecode32 res res
                Instr(Masm.intToFloat true W64 Double ft res)
                Instr(Masm.fBitsToReg Double res ft)
                Goto doneLabel
            ])
            (nan, movImm res 0x7FF8000000000000L)
            (doneLabel, Nil)
        ])
    | _ -> None

[<AbstractClass; Sealed>]
type private FloatBoxSlowPathThread =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private active: bool
    static member Active
        with get () = FloatBoxSlowPathThread.active
        and set v = FloatBoxSlowPathThread.active <- v

/// Uniform HeapNumber header word: HeapTags.Number | StandardMagic | gcSlotCount(0).
let private heapNumberHeader = Js.QuoteLang.TypedPtr.HeapHeader.numberHeader

/// Box raw IEEE-754 float64 bits into a tagged JS number (Smi when an exact integer in
/// [-2^28, 2^28 - 1] excluding -0.0, else a 16-byte HeapNumber). Falls back to `num_from_f64_bits`
/// only when the nursery has no room (or under StressCollect) so GC and root frames run safely.
let private emit_fsharp_float_box_raw (a: InlineEmitArgs) : S option =
    if FloatBoxSlowPathThread.Active || not (BuiltinRegistry.isRegistered a.Builtins "num_from_f64_bits") then
        None
    else
        match a.Args with
        | [bits] ->
            let gcPolicy = Js.IR.CompileTarget.GcPolicy.current ()
            let checkExact = fresh "fsharp_float_box_raw_check_exact"
            let makeSmi = fresh "fsharp_float_box_raw_make_smi"
            let heapAlloc = fresh "fsharp_float_box_raw_heap_alloc"
            let bumpAlloc = fresh "fsharp_float_box_raw_bump_alloc"
            let slowPath = fresh "fsharp_float_box_raw_slow"
            let doneLabel = fresh "fsharp_float_box_raw_done"
            let callSlowPath () =
                FloatBoxSlowPathThread.Active <- true
                try a.EmitPrimop (LowBuiltin "num_from_f64_bits") [bits]
                finally FloatBoxSlowPathThread.Active <- false
            Some(LabelBlock [
                (fresh "fsharp_float_box_raw_entry", seqList [
                    loadAtomTo a.Ctx bits t1
                    Instr(Masm.regToFBits Double ft t1)
                    Instr(Masm.floatToInt MinOnInvalid true W64 Double res ft)
                    Instr(Masm.alu Add W64 t2 res (Imm 0x10000000L))
                    Br(CCmp(LtU, W64, t2, Imm 0x20000000L), checkExact, heapAlloc)
                ])
                // Round-trip back to IEEE-754 bits and compare with the original word:
                // rejects fractional values, NaN, and -0.0 (whose conversion yields +0.0 bits).
                (checkExact, seqList [
                    Instr(Masm.intToFloat true W64 Double ft res)
                    Instr(Masm.fBitsToReg Double t2 ft)
                    Br(CCmp(Eq, W64, t1, Rg t2), makeSmi, heapAlloc)
                ])
                (makeSmi, seqList [
                    smiEncode res
                    Goto doneLabel
                ])
                (heapAlloc,
                 if gcPolicy.StressCollect then
                     Goto slowPath
                 else
                     seqList [
                         Instr(Masm.alu Add W64 t2 allocPtr (Imm(int64 HeapNumber.size)))
                         loadContextField res Context.AllocEnd
                         Br(CCmp(LeU, W64, t2, Rg res), bumpAlloc, slowPath)
                     ])
                (bumpAlloc, seqList [
                    movImm t2 heapNumberHeader
                    Alloc.storeHeaderWord32 0 t2
                    Instr(Masm.store W64 (Mem.at allocPtr HeapNumber.bitsSlot) t1)
                    Instr(Alloc.takeRefBytes res)
                    Instr(Alloc.bumpBytes HeapNumber.size)
                    Context.syncAllocPtr ()
                    Goto doneLabel
                ])
                (slowPath, seqList [
                    callSlowPath ()
                    Goto doneLabel
                ])
                (doneLabel, Nil)
            ])
        | _ -> None

/// The raw private union tag: one compact sequence with no structured labels. It trusts that a
/// private union value is never forwarded when read.
let private genPrivateUnionTagRaw (ctx: AllocCtx) value =
    seqList [
        loadAtomTo ctx value res
        Instr(HC.asmBytes (fun asm ->
            let doneLabel = asm.NewLabel()
            asm.Branch(CTest(false, W64, res, Imm HC.Value.tagMask), doneLabel, false)
            asm.Branch(CZero res, doneLabel, false)
            asm.Emit(HC.Obj.absFromRef res res)
            asm.Emit(Masm.load W32 false res (Mem.at res (compactArrayFieldDisp 0L)))
            asm.Bind doneLabel))
    ]

let private emit_fsharp_private_union_tag (a: InlineEmitArgs) : S option =
    match a.Args with
    | [value] when rawPrivateUnionTagEnabled () -> Some(genPrivateUnionTagRaw a.Ctx value)
    | [value] -> Some(genFSharpUnionTag a.Ctx "fsharp_private_union_tag" true false value)
    | _ -> None

let private emit_fsharp_union_tag (a: InlineEmitArgs) : S option =
    match a.Args with
    | [value] -> Some(genFSharpUnionTag a.Ctx "fsharp_union_tag" true true value)
    | _ -> None

let private fieldSet (gen: AllocCtx -> Atom -> int64 -> Atom -> S) (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; Lit index; value] -> Some(gen a.Ctx arr index value)
    | _ -> None

let private fieldAdd writeResult (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; Lit index; Lit delta] -> Some(genFSharpPrivateFieldAddSmiUnchecked a.Ctx writeResult arr index delta)
    | _ -> None

let private emit_fsharp_compact_field_set_smi =
    fieldSet (fun ctx arr index value -> genFSharpFieldSetSmi ctx "fsharp_compact_set_smi" true true arr index value)

let private emit_fsharp_private_field_set_smi_unchecked =
    fieldSet (fun ctx arr index value -> genFSharpPrivateFieldSetSmiUnchecked ctx true arr index value)

let private emit_fsharp_private_field_set_unchecked =
    fieldSet (fun ctx arr index value -> genFSharpPrivateFieldSetUnchecked ctx true arr index value)

let private emit_fsharp_private_field_add_smi_unchecked = fieldAdd true

let private emit_fsharp_private_field_set_smi =
    fieldSet (fun ctx arr index value -> genFSharpFieldSetSmi ctx "fsharp_private_set_smi" false true arr index value)

let private emit_fsharp_list_head (a: InlineEmitArgs) : S option =
    match a.Args with
    | [list] -> Some(genFSharpFieldGetRef a.Ctx "fsharp_list_head" undefinedValue list 0L)
    | _ -> None

/// The tail of anything but a cons cell is the empty list (0).
let private emit_fsharp_list_tail (a: InlineEmitArgs) : S option =
    match a.Args with
    | [list] -> Some(genFSharpFieldGetRef a.Ctx "fsharp_list_tail" 0L list 1L)
    | _ -> None

let private emit_fsharp_array_len_smi (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr] -> Some(genFSharpArrayLenSmi a.Ctx true arr)
    | _ -> None

let private emit_fsharp_array_get_index (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; index] -> Some(genFSharpArrayGetIndex a.Ctx arr index true)
    | _ -> None

let private emit_fsharp_array_get_index_raw (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; index] -> Some(genFSharpArrayGetIndex a.Ctx arr index false)
    | _ -> None

let private emit_fsharp_array_get_index_raw_known_length (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; index; length] -> Some(genFSharpArrayGetKnownLength a.Ctx W32 arr index length)
    | _ -> None

let private emit_fsharp_array_get_index_raw_unchecked (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; index] -> Some(genFSharpArrayGetIndexUnchecked a.Ctx arr index)
    | _ -> None

let private emit_fsharp_array_set (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; index; value] -> Some(genFSharpArraySet a.Ctx arr index value false true)
    | _ -> None

let private emit_fsharp_array_set_raw (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; index; value] -> Some(genFSharpArraySet a.Ctx arr index value true true)
    | _ -> None

let private emit_fsharp_resize_array_len_smi (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr] ->
        Some(seqList [
            loadAtomTo a.Ctx arr t2
            CallLeaf(resizeArrayLenSmiLeaf ())
        ])
    | _ -> None

let private emit_fsharp_resize_array_get_index (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; index] ->
        Some(seqList [
            loadAtomTo a.Ctx arr t2
            loadAtomTo a.Ctx index res
            CallLeaf(resizeArrayGetIndexLeaf ())
        ])
    | _ -> None

let private emit_fsharp_byte_array_len_smi (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr] -> Some(genFSharpArrayLenSmi a.Ctx false arr)
    | _ -> None

let private emit_fsharp_byte_array_get_u8_raw (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; index] -> Some(genFSharpByteArrayGetU8 a.Ctx arr index)
    | _ -> None

let private emit_fsharp_byte_array_get_u8_known_length (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; index; length] -> Some(genFSharpArrayGetKnownLength a.Ctx W8 arr index length)
    | _ -> None

let private emit_fsharp_byte_array_get_u8_unchecked (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; index] -> Some(genFSharpByteArrayGetBEUnchecked a.Ctx W8 arr index)
    | _ -> None

let private emit_fsharp_byte_array_get_u16_be_unchecked (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; index] -> Some(genFSharpByteArrayGetBEUnchecked a.Ctx W16 arr index)
    | _ -> None

let private emit_fsharp_byte_array_get_u32_be_unchecked (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; index] -> Some(genFSharpByteArrayGetBEUnchecked a.Ctx W32 arr index)
    | _ -> None

let private emit_fsharp_byte_array_set_u8 (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; index; value] -> Some(genFSharpByteArraySetU8 a.Ctx arr index value true)
    | _ -> None

/// `ResizeArray.Add` / `StringBuilder.Append` / `Stack.Push`: the builtin is an alias of the
/// runtime's array push, so emit it as that primop - the generic code generator then uses its
/// inline append (store + length bump while the array has reserved capacity) and only calls
/// the runtime to grow. Emitted under its own name every push was a full runtime call.
let private emit_fsharp_resize_array_push (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; value] -> Some(a.EmitPrimop (LowBuiltin "method_arr_push") [arr; value])
    | _ -> None

let private emit_fsharp_array_alloc (a: InlineEmitArgs) : S option =
    match a.Args with
    | [length] -> Some(a.EmitPrimop (LowBuiltin "fsharp_array_alloc_root") [length])
    | _ -> None

let private emitEffectOnly_fsharp_compact_field_set_smi =
    fieldSet (fun ctx arr index value -> genFSharpFieldSetSmi ctx "fsharp_compact_set_smi" true false arr index value)

let private emitEffectOnly_fsharp_private_field_set_smi_unchecked =
    fieldSet (fun ctx arr index value -> genFSharpPrivateFieldSetSmiUnchecked ctx false arr index value)

let private emitEffectOnly_fsharp_private_field_set_unchecked =
    fieldSet (fun ctx arr index value -> genFSharpPrivateFieldSetUnchecked ctx false arr index value)

let private emitEffectOnly_fsharp_private_field_add_smi_unchecked = fieldAdd false

let private emitEffectOnly_fsharp_private_field_set_smi =
    fieldSet (fun ctx arr index value -> genFSharpFieldSetSmi ctx "fsharp_private_set_smi" false false arr index value)

let private emitEffectOnly_fsharp_array_set (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; index; value] -> Some(genFSharpArraySet a.Ctx arr index value false false)
    | _ -> None

let private emitEffectOnly_fsharp_array_set_raw (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; index; value] -> Some(genFSharpArraySet a.Ctx arr index value true false)
    | _ -> None

let private emitEffectOnly_fsharp_byte_array_set_u8 (a: InlineEmitArgs) : S option =
    match a.Args with
    | [arr; index; value] -> Some(genFSharpByteArraySetU8 a.Ctx arr index value false)
    | _ -> None

let private emit_fsharp_char_is_whitespace_ascii = emitAsciiClass "fsharp_char_is_whitespace_ascii"
let private emit_fsharp_char_is_digit_ascii = emitAsciiClass "fsharp_char_is_digit_ascii"
let private emit_fsharp_char_is_hex_digit_ascii = emitAsciiClass "fsharp_char_is_hex_digit_ascii"
let private emit_fsharp_char_is_letter_ascii = emitAsciiClass "fsharp_char_is_letter_ascii"
let private emit_fsharp_char_is_letter_or_digit_ascii = emitAsciiClass "fsharp_char_is_letter_or_digit_ascii"
let private emit_fsharp_char_is_css_ident_start_ascii = emitAsciiClass "fsharp_char_is_css_ident_start_ascii"
let private emit_fsharp_char_is_css_ident_char_ascii = emitAsciiClass "fsharp_char_is_css_ident_char_ascii"
let private emit_fsharp_char_is_html_ident_start_ascii = emitAsciiClass "fsharp_char_is_html_ident_start_ascii"
let private emit_fsharp_char_is_html_ident_char_ascii = emitAsciiClass "fsharp_char_is_html_ident_char_ascii"
let private emit_fsharp_char_is_html_attr_name_ascii = emitAsciiClass "fsharp_char_is_html_attr_name_ascii"

let private tryStringLitPredicateFlavor name =
    match name with
    | "fsharp_string_starts_with_lit" ->
        Some { LabelPrefix = "fsharp_str_starts_lit_branch"; IsEndsWith = false; AsciiLower = false }
    | "fsharp_string_starts_with_lower_lit" ->
        Some { LabelPrefix = "fsharp_str_starts_lower_lit_branch"; IsEndsWith = false; AsciiLower = true }
    | "fsharp_string_ends_with_lit" ->
        Some { LabelPrefix = "fsharp_str_ends_lit_branch"; IsEndsWith = true; AsciiLower = false }
    | "fsharp_string_ends_with_lower_lit" ->
        Some { LabelPrefix = "fsharp_str_ends_lower_lit_branch"; IsEndsWith = true; AsciiLower = true }
    | _ ->
        None

let private returnsScalarBool name =
    Js.FSharpBackend.BuiltinNames.isFSharpCharPredicateName name || isFSharpStringPredicateBuiltinName name

let private inlineBuiltin name : InlineBuiltin =
    { Name = name
      IsPrefix = false
      Emit = (fun _ -> None)
      EmitEffectOnly = (fun _ -> None)
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (fun _ -> false)
      ReturnsScalarBool = false
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = false
      Allocates = false
      CallSafepoint = (fun _ _ -> None) }

let inlineBuiltins : InlineBuiltin list =
    [
      { inlineBuiltin "fsharp_string_hash" with
          Emit = emit_fsharp_string_hash
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_string_equals" with
          Emit = emit_fsharp_string_equals
          IsInlineOnly = (function [_; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_string_compare_ordinal" with
          Emit = emit_fsharp_string_compare_ordinal
          IsInlineOnly = (function [_; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_string_length_value" with
          Emit = emit_fsharp_string_length_value
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_string_length_unchecked_value" with
          Emit = emit_fsharp_string_length_unchecked_value
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_string_char_code_at" with
          Emit = emit_fsharp_string_char_code_at
          IsInlineOnly = (function [_; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_string_char_code_at_unchecked" with
          Emit = emit_fsharp_string_char_code_at_unchecked
          IsInlineOnly = (function [_; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_char_is_whitespace_ascii" with
          Emit = emit_fsharp_char_is_whitespace_ascii
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_char_is_digit_ascii" with
          Emit = emit_fsharp_char_is_digit_ascii
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_char_is_hex_digit_ascii" with
          Emit = emit_fsharp_char_is_hex_digit_ascii
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_char_is_letter_ascii" with
          Emit = emit_fsharp_char_is_letter_ascii
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_char_is_letter_or_digit_ascii" with
          Emit = emit_fsharp_char_is_letter_or_digit_ascii
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_char_is_css_ident_start_ascii" with
          Emit = emit_fsharp_char_is_css_ident_start_ascii
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_char_is_css_ident_char_ascii" with
          Emit = emit_fsharp_char_is_css_ident_char_ascii
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_char_is_html_ident_start_ascii" with
          Emit = emit_fsharp_char_is_html_ident_start_ascii
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_char_is_html_ident_char_ascii" with
          Emit = emit_fsharp_char_is_html_ident_char_ascii
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_char_is_html_attr_name_ascii" with
          Emit = emit_fsharp_char_is_html_attr_name_ascii
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_string_eq_lit" with
          Emit = emit_fsharp_string_eq_lit
          IsInlineOnly = (function _ -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_string_eq_lit_value" with
          Emit = emit_fsharp_string_eq_lit_value
          IsInlineOnly = (function _ -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_string_eq_lower_lit" with
          Emit = emit_fsharp_string_eq_lower_lit
          IsInlineOnly = (function _ -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_string_index_of_char" with
          Emit = emit_fsharp_string_index_of_char
          IsInlineOnly = (function [_; _; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_string_starts_with" with
          Emit = emit_fsharp_string_starts_with
          IsInlineOnly = (function [_; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_string_starts_with_lit" with
          Emit = emit_fsharp_string_starts_with_lit
          IsInlineOnly = (function _ -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_string_starts_with_lower_lit" with
          Emit = emit_fsharp_string_starts_with_lower_lit
          IsInlineOnly = (function _ -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_string_ends_with" with
          Emit = emit_fsharp_string_ends_with
          IsInlineOnly = (function [_; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_string_ends_with_lit" with
          Emit = emit_fsharp_string_ends_with_lit
          IsInlineOnly = (function _ -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_string_ends_with_lower_lit" with
          Emit = emit_fsharp_string_ends_with_lower_lit
          IsInlineOnly = (function _ -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_compact_field_get" with
          Emit = emit_fsharp_compact_field_get
          IsInlineOnly = (function [_; Lit _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_private_immutable_field_get_raw" with
          Emit = emit_fsharp_private_immutable_field_get_raw
          IsInlineOnly = (function [_; Lit _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_private_immutable_field_get_unchecked" with
          Emit = emit_fsharp_private_immutable_field_get_unchecked
          IsInlineOnly = (function [_; Lit _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_private_field_get_smi_unchecked" with
          Emit = emit_fsharp_private_field_get_smi_unchecked
          IsInlineOnly = (function [_; Lit _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_private_immutable_field_get" with
          Emit = emit_fsharp_private_immutable_field_get
          IsInlineOnly = (function [_; Lit _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_compact_field_get_smi" with
          Emit = emit_fsharp_compact_field_get_smi
          IsInlineOnly = (function [_; Lit _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_float_unbox_raw" with
          Emit = emit_fsharp_float_unbox_raw
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_float_box_raw" with
          Emit = emit_fsharp_float_box_raw
          Allocates = true
          CallSafepoint = (fun registeredMaySafepoint args -> match args with [_] -> Some(registeredMaySafepoint "num_from_f64_bits") | _ -> None)
      }
      { inlineBuiltin "num_from_f64_bits" with
          Emit = emit_fsharp_float_box_raw
          Allocates = true
          CallSafepoint = (fun registeredMaySafepoint args -> match args with [_] -> Some(registeredMaySafepoint "num_from_f64_bits") | _ -> None)
      }
      { inlineBuiltin "fsharp_private_union_tag" with
          Emit = emit_fsharp_private_union_tag
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_union_tag" with
          Emit = emit_fsharp_union_tag
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_private_field_get_smi" with
          Emit = emit_fsharp_private_field_get_smi
          IsInlineOnly = (function [_; Lit _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_private_immutable_field_get_smi" with
          Emit = emit_fsharp_private_immutable_field_get_smi
          IsInlineOnly = (function [_; Lit _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_compact_field_set_smi" with
          Emit = emit_fsharp_compact_field_set_smi
          EmitEffectOnly = emitEffectOnly_fsharp_compact_field_set_smi
          IsInlineOnly = (function [_; Lit _; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_private_field_set_smi_unchecked" with
          Emit = emit_fsharp_private_field_set_smi_unchecked
          EmitEffectOnly = emitEffectOnly_fsharp_private_field_set_smi_unchecked
          IsInlineOnly = (function [_; Lit _; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_private_field_set_unchecked" with
          Emit = emit_fsharp_private_field_set_unchecked
          EmitEffectOnly = emitEffectOnly_fsharp_private_field_set_unchecked
          IsInlineOnly = (function [_; Lit _; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_private_field_add_smi_unchecked" with
          Emit = emit_fsharp_private_field_add_smi_unchecked
          EmitEffectOnly = emitEffectOnly_fsharp_private_field_add_smi_unchecked
          IsInlineOnly = (function [_; Lit _; Lit _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_private_field_set_smi" with
          Emit = emit_fsharp_private_field_set_smi
          EmitEffectOnly = emitEffectOnly_fsharp_private_field_set_smi
          IsInlineOnly = (function [_; Lit _; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_list_head" with
          Emit = emit_fsharp_list_head
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_list_tail" with
          Emit = emit_fsharp_list_tail
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_array_len_smi" with
          Emit = emit_fsharp_array_len_smi
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_array_get_index" with
          Emit = emit_fsharp_array_get_index
          IsInlineOnly = (function [_; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_array_get_index_raw" with
          Emit = emit_fsharp_array_get_index_raw
          IsInlineOnly = (function [_; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_array_get_index_raw_known_length" with
          Emit = emit_fsharp_array_get_index_raw_known_length
          IsInlineOnly = (function [_; _; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_array_get_index_raw_unchecked" with
          Emit = emit_fsharp_array_get_index_raw_unchecked
          IsInlineOnly = (function [_; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_array_set" with
          Emit = emit_fsharp_array_set
          EmitEffectOnly = emitEffectOnly_fsharp_array_set
          IsInlineOnly = (function [_; _; _] -> true | _ -> false)
          NeverSafepoints = true
      }
      // The same store; only the facts differ (FSharpBuiltinFacts: the value is not a root).
      { inlineBuiltin "fsharp_array_set_raw" with
          Emit = emit_fsharp_array_set_raw
          EmitEffectOnly = emitEffectOnly_fsharp_array_set_raw
          IsInlineOnly = (function [_; _; _] -> true | _ -> false)
          NeverSafepoints = true
      }
      { inlineBuiltin "fsharp_resize_array_len_smi" with
          Emit = emit_fsharp_resize_array_len_smi
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_resize_array_get_index" with
          Emit = emit_fsharp_resize_array_get_index
          IsInlineOnly = (function [_; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_byte_array_len_smi" with
          Emit = emit_fsharp_byte_array_len_smi
          IsInlineOnly = (function [_] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_byte_array_get_u8_raw" with
          Emit = emit_fsharp_byte_array_get_u8_raw
          IsInlineOnly = (function [_; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_byte_array_get_u8_known_length" with
          Emit = emit_fsharp_byte_array_get_u8_known_length
          IsInlineOnly = (function [_; _; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_byte_array_get_u8_unchecked" with
          Emit = emit_fsharp_byte_array_get_u8_unchecked
          IsInlineOnly = (function [_; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_byte_array_get_u16_be_unchecked" with
          Emit = emit_fsharp_byte_array_get_u16_be_unchecked
          IsInlineOnly = (function [_; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_byte_array_get_u32_be_unchecked" with
          Emit = emit_fsharp_byte_array_get_u32_be_unchecked
          IsInlineOnly = (function [_; _] -> true | _ -> false)
      }
      { inlineBuiltin "fsharp_byte_array_set_u8" with
          Emit = emit_fsharp_byte_array_set_u8
          EmitEffectOnly = emitEffectOnly_fsharp_byte_array_set_u8
          IsInlineOnly = (function [_; _; _] -> true | _ -> false)
          NeverSafepoints = true
      }
      { inlineBuiltin "fsharp_resize_array_push" with
          Emit = emit_fsharp_resize_array_push
          Allocates = true
          CallSafepoint = (fun registeredMaySafepoint args -> match args with [_; _] -> Some(registeredMaySafepoint "method_arr_push") | _ -> None)
      }
      { inlineBuiltin "fsharp_array_alloc" with
          Emit = emit_fsharp_array_alloc
          Allocates = true
          CallSafepoint = (fun registeredMaySafepoint args -> match args with [_] -> Some(registeredMaySafepoint "fsharp_array_alloc_root" || registeredMaySafepoint "arr_alloc") | _ -> None)
      }
      { inlineBuiltin "fsharp_array_alloc_root" with
          Allocates = true
      }
      { inlineBuiltin "fsharp_array_alloc_raw" with
          Allocates = true
      }
      { inlineBuiltin "fsharp_byte_array_alloc" with
          Allocates = true
      }
    ]
    |> List.map (fun entry ->
        if entry.IsPrefix then
            entry
        else
            { entry with
                ReturnsScalarBool = returnsScalarBool entry.Name
                AsciiPredicate = tryAsciiPredicateSpec entry.Name
                StringLitPredicate = tryStringLitPredicateFlavor entry.Name })
