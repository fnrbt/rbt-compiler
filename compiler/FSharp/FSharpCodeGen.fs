/// F#-front-end inline code generators.
///
/// Every builtin the F# front-end wants emitted inline (rather than called) is
/// an InlineBuiltin entry here: its emitter, the argument shapes it handles
/// without a call, and the branch-fusion / safepoint facts the generic code
/// generator needs. The entries are handed to LowCodeGen through the F# language
/// pack (FSharpPack.fs). LowCodeGen itself has no arm for any of these names,
/// and the JS engine never installs them.
module Js.FSharpBackend.CodeGen

open System.Runtime.InteropServices
open Js.IR
open Js.IR.Types
open Js.IR.LowIR
open Js.IR.JitConvention
open Js.Asm.Encoding
open Js.Asm.StructuredAsm
open Js.Asm.BackendInterface
open Js.Asm.X64Codec
open Js.IR.LowCodeGen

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

let private genFSharpFieldSetSmi (ctx: AllocCtx) prefix followForwarding writeResult arr index value =
    let disp = compactArrayFieldDisp index
    let p = freshGuardLabel prefix
    let entry = p + "_entry"
    let nonZero = p + "_non_zero"
    let storeField = p + "_store"
    let doneLabel = p + "_done"
    let doneBlock =
        if writeResult then
            seqList [ Instr(X64.movImm64 Reg.RAX 3UL) ]
        else
            Nil
    if followForwarding then
        let deref = p + "_deref"
        let checkParent = p + "_check_parent"
        let parentForwarded = p + "_parent_forwarded"
        LabelBlock [
            (entry, seqList [
                loadAtomTo ctx arr Reg.RAX
                loadAtomTo ctx value Reg.RCX
                Br(Cond.CZero Reg.RAX, doneLabel, nonZero)
            ])
            (nonZero, seqList [
                Instr(X64.movRegReg Reg.RDX Reg.RAX)
                Instr(andImmBest Reg.RDX 7)
                Br(Cond.CNotZero Reg.RDX, doneLabel, deref)
            ])
            (deref, seqList [
                Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                Goto checkParent
            ])
            (checkParent, seqList [
                Instr(movzxRegMemByte Reg.RDX Reg.RAX)
                Instr(X64.subImmBest Reg.RDX 7)
                Br(Cond.CZero Reg.RDX, parentForwarded, storeField)
            ])
            (parentForwarded, seqList [
                Instr(movReg32MemDisp8 Reg.RAX Reg.RAX 4y)
                Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                Goto checkParent
            ])
            (storeField, seqList [
                Instr(movMemDisp32Reg32 Reg.RAX disp Reg.RCX)
                Goto doneLabel
            ])
            (doneLabel, doneBlock)
        ]
    else
        LabelBlock [
            (entry, seqList [
                loadAtomTo ctx arr Reg.RAX
                loadAtomTo ctx value Reg.RCX
                Br(Cond.CZero Reg.RAX, doneLabel, nonZero)
            ])
            (nonZero, seqList [
                Instr(X64.movRegReg Reg.RDX Reg.RAX)
                Instr(andImmBest Reg.RDX 7)
                Br(Cond.CNotZero Reg.RDX, doneLabel, storeField)
            ])
            (storeField, seqList [
                Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                Instr(movMemDisp32Reg32 Reg.RAX disp Reg.RCX)
                Goto doneLabel
            ])
            (doneLabel, doneBlock)
        ]

let private genFSharpPrivateFieldSetSmiUnchecked (ctx: AllocCtx) writeResult arr index value =
    let disp = compactArrayFieldDisp index
    seqList [
        loadAtomTo ctx arr Reg.RAX
        loadAtomTo ctx value Reg.RCX
        Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
        Instr(movMemDisp32Reg32 Reg.RAX disp Reg.RCX)
        if writeResult then Instr(X64.movImm64 Reg.RAX 3UL) else Nil
    ]

let private genFSharpPrivateFieldSetUnchecked (ctx: AllocCtx) writeResult arr index value =
    let disp = compactArrayFieldDisp index
    seqList [
        loadAtomTo ctx arr Reg.RAX
        loadAtomTo ctx value Reg.RCX
        Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
        Instr(movMemDisp32Reg32 Reg.RAX disp Reg.RCX)
        Instr(X64.addImmBest Reg.RAX disp)
        genHeapWriteBarrierFromRaxRcx "fsharp_ref_field_wb" writeResult
    ]

let private genFSharpPrivateFieldAddSmiUnchecked (ctx: AllocCtx) writeResult arr index delta =
    if delta < int64 System.Int32.MinValue || delta > int64 System.Int32.MaxValue then
        failwithf "fsharp_private_field_add_smi_unchecked delta out of range: %d" delta
    let taggedDelta = delta <<< 3
    if taggedDelta < int64 System.Int32.MinValue || taggedDelta > int64 System.Int32.MaxValue then
        failwithf "fsharp_private_field_add_smi_unchecked tagged delta out of range: %d" taggedDelta
    let disp = compactArrayFieldDisp index
    seqList [
        loadAtomTo ctx arr Reg.RAX
        Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
        Instr(addMemDisp32ImmBest32 Reg.RAX disp (int32 taggedDelta))
        if writeResult then Instr(X64.movImm64 Reg.RAX 3UL) else Nil
    ]

let private genFSharpListFieldGet (ctx: AllocCtx) labelPrefix invalidValue arr index =
    let disp = compactArrayFieldDisp index
    let p = freshGuardLabel labelPrefix
    let entry = p + "_entry"
    let nonZero = p + "_non_zero"
    let deref = p + "_deref"
    let checkParent = p + "_check_parent"
    let parentForwarded = p + "_parent_forwarded"
    let loadField = p + "_load"
    let valueNonZero = p + "_value_non_zero"
    let valueTagCheck = p + "_value_tag_check"
    let valueForwardCheck = p + "_value_forward_check"
    let valueForwardLoop = p + "_value_forward_loop"
    let valueForwarded = p + "_value_forwarded"
    let invalid = p + "_invalid"
    let doneLabel = p + "_done"
    let invalidBody =
        if invalidValue = 0UL then
            seqList [
                Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                Goto doneLabel
            ]
        else
            seqList [
                Instr(X64.movImm64 Reg.RAX invalidValue)
                Goto doneLabel
            ]
    LabelBlock [
        (entry, seqList [
            loadAtomTo ctx arr Reg.RAX
            Br(Cond.CZero Reg.RAX, invalid, nonZero)
        ])
        (nonZero, seqList [
            Instr(X64.movRegReg Reg.RDX Reg.RAX)
            Instr(andImmBest Reg.RDX 7)
            Br(Cond.CNotZero Reg.RDX, invalid, deref)
        ])
        (deref, seqList [
            Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
            Goto checkParent
        ])
        (checkParent, seqList [
            Instr(movzxRegMemByte Reg.RDX Reg.RAX)
            Instr(X64.subImmBest Reg.RDX 7)
            Br(Cond.CZero Reg.RDX, parentForwarded, loadField)
        ])
        (parentForwarded, seqList [
            Instr(movReg32MemDisp8 Reg.RAX Reg.RAX 4y)
            Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
            Goto checkParent
        ])
        (loadField, seqList [
            Instr(mov32RegMemDisp32 Reg.RAX Reg.RAX disp)
            Instr(X64.movRegReg Reg.RDX Reg.RAX)
            Instr(X64.subImmBest Reg.RDX 7)
            Br(Cond.CZero Reg.RDX, invalid, valueNonZero)
        ])
        (valueNonZero, seqList [
            Br(Cond.CZero Reg.RAX, doneLabel, valueTagCheck)
        ])
        (valueTagCheck, seqList [
            Instr(X64.movRegReg Reg.RDX Reg.RAX)
            Instr(andImmBest Reg.RDX 7)
            Br(Cond.CNotZero Reg.RDX, doneLabel, valueForwardCheck)
        ])
        (valueForwardCheck, seqList [
            Instr(leaRegSib Reg.RDX heapBaseReg Reg.RAX 1)
            Goto valueForwardLoop
        ])
        (valueForwardLoop, seqList [
            Instr(movzxRegMemByte Reg.RCX Reg.RDX)
            Instr(X64.subImmBest Reg.RCX 7)
            Br(Cond.CZero Reg.RCX, valueForwarded, doneLabel)
        ])
        (valueForwarded, seqList [
            Instr(movReg32MemDisp8 Reg.RAX Reg.RDX 4y)
            Instr(leaRegSib Reg.RDX heapBaseReg Reg.RAX 1)
            Goto valueForwardLoop
        ])
        (invalid, invalidBody)
        (doneLabel, Nil)
    ]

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

let private genFSharpStringStartsWithLitCore labelPrefix ctx value length chars asciiLower =
    let p = freshGuardLabel labelPrefix
    let entry = p + "_entry"
    let nonZero = p + "_non_zero"
    let deref = p + "_deref"
    let lengthCheck = p + "_length"
    let compare = p + "_compare"
    let falseLabel = p + "_false"
    let doneLabel = p + "_done"
    let charBlocks =
        chars
        |> List.mapi (fun i ch ->
            seqList [
                Instr(X64.movRegReg Reg.RDX Reg.RAX)
                Instr(X64.addImmBest Reg.RDX (4 + i * 2))
                Instr(movzxRegMemWord Reg.RDX Reg.RDX)
                if asciiLower && asciiLowerLiteralCharNeedsFold ch then Instr(X64.orImmBest Reg.RDX 32) else Nil
                Instr(X64.subImmBest Reg.RDX (int ch))
                Instr(orRegReg Reg.RCX Reg.RDX)
            ])
    LabelBlock (
        [
            (entry, seqList [
                loadAtomTo ctx value Reg.RAX
                Br(Cond.CZero Reg.RAX, falseLabel, nonZero)
            ])
            (nonZero, seqList [
                Instr(X64.movRegReg Reg.RDX Reg.RAX)
                Instr(andImmBest Reg.RDX 7)
                Br(Cond.CNotZero Reg.RDX, falseLabel, deref)
            ])
            (deref, seqList [
                Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                Goto lengthCheck
            ])
            (lengthCheck, seqList [
                Instr(movReg32Mem Reg.RDX Reg.RAX)
                Instr(shrRegImm8 Reg.RDX 8uy)
                Instr(movImmBest Reg.RCX length)
                Br(Cond.CBelow(Reg.RDX, Reg.RCX), falseLabel, compare)
            ])
            (compare, seqList ([
                Instr(X64.xorRegReg Reg.RCX Reg.RCX)
            ]
            @ charBlocks
            @ [
                Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                Instr(X64.testRegReg Reg.RCX Reg.RCX)
                Instr(sete Reg.RAX)
                Goto doneLabel
            ]))
            (falseLabel, seqList [
                Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                Goto doneLabel
            ])
            (doneLabel, Nil)
        ])

let private genFSharpStringStartsWithLit ctx value length chars =
    genFSharpStringStartsWithLitCore "fsharp_str_starts_lit" ctx value length chars false

let private genFSharpStringStartsWithLowerLit ctx value length chars =
    genFSharpStringStartsWithLitCore "fsharp_str_starts_lower_lit" ctx value length chars true

let private genFSharpStringEndsWithLitCore labelPrefix ctx value length chars asciiLower =
    let p = freshGuardLabel labelPrefix
    let entry = p + "_entry"
    let nonZero = p + "_non_zero"
    let deref = p + "_deref"
    let lengthCheck = p + "_length"
    let compare = p + "_compare"
    let falseLabel = p + "_false"
    let doneLabel = p + "_done"
    let charBlocks =
        chars
        |> List.mapi (fun i ch ->
            let suffixDistance = int (length - int64 i)
            seqList [
                Instr(movReg32Mem Reg.RDX Reg.RAX)
                Instr(shrRegImm8 Reg.RDX 8uy)
                Instr(X64.subImmBest Reg.RDX suffixDistance)
                Instr(leaRegSib Reg.RDX Reg.RAX Reg.RDX 2)
                Instr(X64.addImmBest Reg.RDX 4)
                Instr(movzxRegMemWord Reg.RDX Reg.RDX)
                if asciiLower && asciiLowerLiteralCharNeedsFold ch then Instr(X64.orImmBest Reg.RDX 32) else Nil
                Instr(X64.subImmBest Reg.RDX (int ch))
                Instr(orRegReg Reg.RCX Reg.RDX)
            ])
    LabelBlock (
        [
            (entry, seqList [
                loadAtomTo ctx value Reg.RAX
                Br(Cond.CZero Reg.RAX, falseLabel, nonZero)
            ])
            (nonZero, seqList [
                Instr(X64.movRegReg Reg.RDX Reg.RAX)
                Instr(andImmBest Reg.RDX 7)
                Br(Cond.CNotZero Reg.RDX, falseLabel, deref)
            ])
            (deref, seqList [
                Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                Goto lengthCheck
            ])
            (lengthCheck, seqList [
                Instr(movReg32Mem Reg.RDX Reg.RAX)
                Instr(shrRegImm8 Reg.RDX 8uy)
                Instr(movImmBest Reg.RCX length)
                Br(Cond.CBelow(Reg.RDX, Reg.RCX), falseLabel, compare)
            ])
            (compare, seqList ([
                Instr(X64.xorRegReg Reg.RCX Reg.RCX)
            ]
            @ charBlocks
            @ [
                Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                Instr(X64.testRegReg Reg.RCX Reg.RCX)
                Instr(sete Reg.RAX)
                Goto doneLabel
            ]))
            (falseLabel, seqList [
                Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                Goto doneLabel
            ])
            (doneLabel, Nil)
        ])

let private genFSharpStringEndsWithLit ctx value length chars =
    genFSharpStringEndsWithLitCore "fsharp_str_ends_lit" ctx value length chars false

let private genFSharpStringEndsWithLowerLit ctx value length chars =
    genFSharpStringEndsWithLitCore "fsharp_str_ends_lower_lit" ctx value length chars true

let private genFSharpStringEqLit ctx value length chars checkTag =
    let p = freshGuardLabel "fsharp_str_eq_lit"
    let entry = p + "_entry"
    let nonZero = p + "_non_zero"
    let deref = p + "_deref"
    let compare = p + "_compare"
    let falseLabel = p + "_false"
    let doneLabel = p + "_done"
    let charChecks =
        chars
        |> List.mapi (fun i ch ->
            seqList [
                Instr(X64.movRegReg Reg.RDX Reg.RAX)
                Instr(X64.addImmBest Reg.RDX (4 + i * 2))
                Instr(movzxRegMemWord Reg.RDX Reg.RDX)
                Instr(X64.subImmBest Reg.RDX (int ch))
                Instr(orRegReg Reg.RCX Reg.RDX)
            ])
    let compareBlock =
        seqList ([
            Instr(X64.xorRegReg Reg.RCX Reg.RCX)
            Instr(movReg32Mem Reg.RDX Reg.RAX)
            Instr(shrRegImm8 Reg.RDX 8uy)
            Instr(X64.subImmBest Reg.RDX (int length))
            Instr(orRegReg Reg.RCX Reg.RDX)
        ]
        @ charChecks
        @ [
            Instr(X64.xorRegReg Reg.RAX Reg.RAX)
            Instr(X64.testRegReg Reg.RCX Reg.RCX)
            Instr(sete Reg.RAX)
            Goto doneLabel
        ])
    if checkTag then
        LabelBlock [
            (entry, seqList [
                loadAtomTo ctx value Reg.RAX
                Br(Cond.CZero Reg.RAX, falseLabel, nonZero)
            ])
            (nonZero, seqList [
                Instr(X64.movRegReg Reg.RDX Reg.RAX)
                Instr(andImmBest Reg.RDX 7)
                Br(Cond.CNotZero Reg.RDX, falseLabel, deref)
            ])
            (deref, seqList [
                Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                Goto compare
            ])
            (compare, compareBlock)
            (falseLabel, seqList [
                Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                Goto doneLabel
            ])
            (doneLabel, Nil)
        ]
    else
        LabelBlock [
            (entry, seqList [
                loadAtomTo ctx value Reg.RAX
                Br(Cond.CZero Reg.RAX, falseLabel, compare)
            ])
            (compare, seqList [
                Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                compareBlock
            ])
            (falseLabel, seqList [
                Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                Goto doneLabel
            ])
            (doneLabel, Nil)
        ]

let private genFSharpStringEqLowerLit ctx value length chars =
    let p = freshGuardLabel "fsharp_str_eq_lower_lit"
    let entry = p + "_entry"
    let nonZero = p + "_non_zero"
    let deref = p + "_deref"
    let compare = p + "_compare"
    let falseLabel = p + "_false"
    let doneLabel = p + "_done"
    let charChecks =
        chars
        |> List.mapi (fun i ch ->
            let chInt = int ch
            let isAsciiLower = chInt >= int 'a' && chInt <= int 'z'
            seqList [
                Instr(X64.movRegReg Reg.RDX Reg.RAX)
                Instr(X64.addImmBest Reg.RDX (4 + i * 2))
                Instr(movzxRegMemWord Reg.RDX Reg.RDX)
                if isAsciiLower then Instr(X64.orImmBest Reg.RDX 32) else Nil
                Instr(X64.subImmBest Reg.RDX chInt)
                Instr(orRegReg Reg.RCX Reg.RDX)
            ])
    let compareBlock =
        seqList ([
            Instr(X64.xorRegReg Reg.RCX Reg.RCX)
            Instr(movReg32Mem Reg.RDX Reg.RAX)
            Instr(shrRegImm8 Reg.RDX 8uy)
            Instr(X64.subImmBest Reg.RDX (int length))
            Instr(orRegReg Reg.RCX Reg.RDX)
        ]
        @ charChecks
        @ [
            Instr(X64.xorRegReg Reg.RAX Reg.RAX)
            Instr(X64.testRegReg Reg.RCX Reg.RCX)
            Instr(sete Reg.RAX)
            Goto doneLabel
        ])
    LabelBlock [
            (entry, seqList [
                loadAtomTo ctx value Reg.RAX
                Br(Cond.CZero Reg.RAX, falseLabel, nonZero)
            ])
            (nonZero, seqList [
                Instr(X64.movRegReg Reg.RDX Reg.RAX)
                Instr(andImmBest Reg.RDX 7)
                Br(Cond.CNotZero Reg.RDX, falseLabel, deref)
            ])
            (deref, seqList [
                Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                Goto compare
            ])
            (compare, compareBlock)
            (falseLabel, seqList [
                Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                Goto doneLabel
            ])
            (doneLabel, Nil)
        ]

// F# arrays are storage blocks (docs/HEAP-LAYOUTS.md): an array of references is a slots block,
// an array of raw 32-bit scalars a bytes block of 4-byte elements, a byte[] a bytes block of
// bytes. All three keep a 32-bit length at +4 and the elements at +8. The array builtins below
// that are not byte-array builtins accept either block: an empty array literal has root mask 0
// whatever its element type, so it is a bytes block.
let private blockLengthDisp = sbyte heapBlockLengthOffset
let private blockDataDisp = sbyte heapBlockDataOffset

let private genFSharpArrayLenSmiRaw (ctx: AllocCtx) (arr: Atom) =
    let b = RawCodeBuilder()
    let emit bytes = b.Emit(bytes)
    let label name = b.Label(name)
    let jmp name = b.Jmp8(name)
    let jmpNear name = b.Jmp(name)
    let je name = b.Jcc8(0x74uy, name)
    let jne name = b.Jcc8(0x75uy, name)

    emit (loadAtomToBytes ctx arr Reg.RDX)
    emit (X64.testRegReg Reg.RDX Reg.RDX)
    je "zero"
    emit (X64.movRegReg Reg.RCX Reg.RDX)
    emit (andImmBest Reg.RCX 7)
    jne "zero"
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)

    label "forward_check"
    emit (movzxRegMemByte Reg.RCX Reg.RDX)
    emit (X64.cmpImmBest Reg.RCX 7)
    je "forwarded"
    emit (X64.cmpImmBest Reg.RCX heapSlotsTag)
    je "block"
    emit (X64.cmpImmBest Reg.RCX heapBytesTag)
    jne "zero"

    label "block"
    emit (movReg32MemDisp8 Reg.RAX Reg.RDX blockLengthDisp)

    label "encode"
    emit (X64.shlImm Reg.RAX 3)
    emit (X64.orImm32 Reg.RAX 1)
    jmp "done"

    label "forwarded"
    emit (movReg32MemDisp8 Reg.RDX Reg.RDX 4y)
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)
    jmpNear "forward_check"

    label "zero"
    emit (movImmBest Reg.RAX (smiBits 0))

    label "done"
    b.ToArray()

let private genFSharpArrayGetIndexRaw (ctx: AllocCtx) (arr: Atom) (index: Atom) (normalizeRootElems: bool) =
    let b = RawCodeBuilder()
    let emit bytes = b.Emit(bytes)
    let label name = b.Label(name)
    let jmpNear name = b.Jmp(name)
    let je name = b.Jcc8(0x74uy, name)
    let jne name = b.Jcc8(0x75uy, name)
    let jeNear name = b.Jcc(0x84uy, name)
    let jneNear name = b.Jcc(0x85uy, name)
    let jlNear name = b.Jcc(0x8Cuy, name)
    let jaeNear name = b.Jcc(0x83uy, name)

    emit (loadAtomToBytes ctx arr Reg.RDX)
    emit (X64.testRegReg Reg.RDX Reg.RDX)
    jeNear "undef"
    emit (X64.movRegReg Reg.RCX Reg.RDX)
    emit (andImmBest Reg.RCX 7)
    jneNear "undef"
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)

    label "forward_check"
    emit (movzxRegMemByte Reg.RCX Reg.RDX)
    emit (X64.cmpImmBest Reg.RCX 7)
    jeNear "forwarded"
    emit (X64.cmpImmBest Reg.RCX heapSlotsTag)
    jeNear "slots"
    emit (X64.cmpImmBest Reg.RCX heapBytesTag)
    jneNear "undef"

    // A bytes block (4-byte raw elements): the element as it is.
    emit (loadAtomToBytes ctx index Reg.RAX)
    emit (X64.cmpImmBest Reg.RAX 0)
    jlNear "undef"
    emit (movReg32MemDisp8 Reg.RCX Reg.RDX blockLengthDisp)
    emit (X64.cmpRegReg Reg.RAX Reg.RCX)
    jaeNear "undef"
    emit (movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.RAX 4 blockDataDisp)
    jmpNear "done"

    // A slots block: the element, a reference followed through a forwarding header when asked.
    label "slots"
    emit (loadAtomToBytes ctx index Reg.RAX)
    emit (X64.cmpImmBest Reg.RAX 0)
    jlNear "undef"
    emit (movReg32MemDisp8 Reg.RCX Reg.RDX blockLengthDisp)
    emit (X64.cmpRegReg Reg.RAX Reg.RCX)
    jaeNear "undef"
    emit (movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.RAX 4 blockDataDisp)
    if normalizeRootElems then
        emit (X64.cmpImmBest Reg.RAX 7)
        jeNear "undef"
        emit (X64.testRegReg Reg.RAX Reg.RAX)
        jeNear "done"
        emit (X64.movRegReg Reg.RCX Reg.RAX)
        emit (andImmBest Reg.RCX 7)
        jneNear "done"
        emit (leaRegSib Reg.RDX heapBaseReg Reg.RAX 1)

        label "value_forward_loop"
        emit (movzxRegMemByte Reg.RCX Reg.RDX)
        emit (X64.cmpImmBest Reg.RCX 7)
        jneNear "done"
        emit (movReg32MemDisp8 Reg.RAX Reg.RDX 4y)
        emit (leaRegSib Reg.RDX heapBaseReg Reg.RAX 1)
        jmpNear "value_forward_loop"
    else
        jmpNear "done"

    label "forwarded"
    emit (movReg32MemDisp8 Reg.RDX Reg.RDX 4y)
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)
    jmpNear "forward_check"

    label "undef"
    emit (movImmBest Reg.RAX 3L)

    label "done"
    b.ToArray()

let private genFSharpArrayGetIndexRawUnchecked (ctx: AllocCtx) (arr: Atom) (index: Atom) =
    let b = RawCodeBuilder()
    let emit bytes = b.Emit(bytes)

    emit (loadAtomToBytes ctx arr Reg.RDX)
    emit (loadAtomToBytes ctx index Reg.RAX)
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)
    emit (movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.RAX 4 blockDataDisp)
    b.ToArray()

let private genFSharpArrayGetIndexRawKnownLength (ctx: AllocCtx) (arr: Atom) (index: Atom) (length: Atom) =
    let b = RawCodeBuilder()
    let emit bytes = b.Emit(bytes)
    let label name = b.Label(name)
    let jmp name = b.Jmp8(name)
    let jlNear name = b.Jcc(0x8Cuy, name)
    let jaeNear name = b.Jcc(0x83uy, name)

    emit (loadAtomToBytes ctx arr Reg.RDX)
    emit (loadAtomToBytes ctx index Reg.RAX)
    emit (X64.cmpImmBest Reg.RAX 0)
    jlNear "undef"
    emit (loadAtomToBytes ctx length Reg.RCX)
    emit (X64.cmpRegReg Reg.RAX Reg.RCX)
    jaeNear "undef"
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)
    emit (movReg32MemSibDisp8 Reg.RAX Reg.RDX Reg.RAX 4 blockDataDisp)
    jmp "done"

    label "undef"
    emit (movImmBest Reg.RAX 3L)

    label "done"
    b.ToArray()

let private genFSharpByteArrayLenSmiRaw (ctx: AllocCtx) (arr: Atom) =
    let b = RawCodeBuilder()
    let emit bytes = b.Emit(bytes)
    let label name = b.Label(name)
    let jmpNear name = b.Jmp(name)
    let je name = b.Jcc8(0x74uy, name)
    let jne name = b.Jcc8(0x75uy, name)

    emit (loadAtomToBytes ctx arr Reg.RDX)
    emit (X64.testRegReg Reg.RDX Reg.RDX)
    je "zero"
    emit (X64.movRegReg Reg.RCX Reg.RDX)
    emit (andImmBest Reg.RCX 7)
    jne "zero"
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)

    label "forward_check"
    emit (movzxRegMemByte Reg.RCX Reg.RDX)
    emit (X64.cmpImmBest Reg.RCX 7)
    je "forwarded"
    emit (X64.cmpImmBest Reg.RCX heapBytesTag)
    jne "zero"

    emit (movReg32MemDisp8 Reg.RAX Reg.RDX blockLengthDisp)
    emit (X64.shlImm Reg.RAX 3)
    emit (X64.orImm32 Reg.RAX 1)
    jmpNear "done"

    label "forwarded"
    emit (movReg32MemDisp8 Reg.RDX Reg.RDX 4y)
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)
    jmpNear "forward_check"

    label "zero"
    emit (movImmBest Reg.RAX (smiBits 0))

    label "done"
    b.ToArray()

let private genFSharpByteArrayGetU8Raw (ctx: AllocCtx) (arr: Atom) (index: Atom) =
    let b = RawCodeBuilder()
    let emit bytes = b.Emit(bytes)
    let label name = b.Label(name)
    let jmpNear name = b.Jmp(name)
    let jeNear name = b.Jcc(0x84uy, name)
    let jneNear name = b.Jcc(0x85uy, name)
    let jlNear name = b.Jcc(0x8Cuy, name)
    let jaeNear name = b.Jcc(0x83uy, name)

    emit (loadAtomToBytes ctx arr Reg.RDX)
    emit (X64.testRegReg Reg.RDX Reg.RDX)
    jeNear "undef"
    emit (X64.movRegReg Reg.RCX Reg.RDX)
    emit (andImmBest Reg.RCX 7)
    jneNear "undef"
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)

    label "forward_check"
    emit (movzxRegMemByte Reg.RCX Reg.RDX)
    emit (X64.cmpImmBest Reg.RCX 7)
    jeNear "forwarded"
    emit (X64.cmpImmBest Reg.RCX heapBytesTag)
    jneNear "undef"

    emit (loadAtomToBytes ctx index Reg.RAX)
    emit (X64.cmpImmBest Reg.RAX 0)
    jlNear "undef"

    emit (movReg32MemDisp8 Reg.RCX Reg.RDX blockLengthDisp)
    emit (X64.cmpRegReg Reg.RAX Reg.RCX)
    jaeNear "undef"

    emit (X64.addImmBest Reg.RDX heapBlockDataOffset)
    emit (leaRegSib Reg.RDX Reg.RDX Reg.RAX 1)
    emit (movzxRegMemByte Reg.RAX Reg.RDX)
    jmpNear "done"

    label "forwarded"
    emit (movReg32MemDisp8 Reg.RDX Reg.RDX 4y)
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)
    jmpNear "forward_check"

    label "undef"
    emit (movImmBest Reg.RAX 3L)

    label "done"
    b.ToArray()

let private genFSharpByteArrayGetU8KnownLength (ctx: AllocCtx) (arr: Atom) (index: Atom) (length: Atom) =
    let b = RawCodeBuilder()
    let emit bytes = b.Emit(bytes)
    let label name = b.Label(name)
    let jmp name = b.Jmp8(name)
    let jlNear name = b.Jcc(0x8Cuy, name)
    let jaeNear name = b.Jcc(0x83uy, name)

    emit (loadAtomToBytes ctx arr Reg.RDX)
    emit (loadAtomToBytes ctx index Reg.RAX)
    emit (X64.cmpImmBest Reg.RAX 0)
    jlNear "undef"
    emit (loadAtomToBytes ctx length Reg.RCX)
    emit (X64.cmpRegReg Reg.RAX Reg.RCX)
    jaeNear "undef"
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)
    emit (X64.addImmBest Reg.RDX heapBlockDataOffset)
    emit (leaRegSib Reg.RDX Reg.RDX Reg.RAX 1)
    emit (movzxRegMemByte Reg.RAX Reg.RDX)
    jmp "done"

    label "undef"
    emit (movImmBest Reg.RAX 3L)

    label "done"
    b.ToArray()

let private genFSharpByteArrayGetU8Unchecked (ctx: AllocCtx) (arr: Atom) (index: Atom) =
    let b = RawCodeBuilder()
    let emit bytes = b.Emit(bytes)

    emit (loadAtomToBytes ctx arr Reg.RDX)
    emit (loadAtomToBytes ctx index Reg.RAX)
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)
    emit (X64.addImmBest Reg.RDX heapBlockDataOffset)
    emit (leaRegSib Reg.RDX Reg.RDX Reg.RAX 1)
    emit (movzxRegMemByte Reg.RAX Reg.RDX)
    b.ToArray()

let private genFSharpByteArrayGetU16BEUnchecked (ctx: AllocCtx) (arr: Atom) (index: Atom) =
    let b = RawCodeBuilder()
    let emit bytes = b.Emit(bytes)

    emit (loadAtomToBytes ctx arr Reg.RDX)
    emit (loadAtomToBytes ctx index Reg.RAX)
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)
    emit (X64.addImmBest Reg.RDX heapBlockDataOffset)
    emit (leaRegSib Reg.RDX Reg.RDX Reg.RAX 1)
    emit (movzxRegMemByte Reg.RAX Reg.RDX)
    emit (X64.shlImm Reg.RAX 8)
    emit (X64.addImmBest Reg.RDX 1)
    emit (movzxRegMemByte Reg.RCX Reg.RDX)
    emit (orRegReg Reg.RAX Reg.RCX)
    b.ToArray()

let private genFSharpByteArrayGetU32BEUnchecked (ctx: AllocCtx) (arr: Atom) (index: Atom) =
    let b = RawCodeBuilder()
    let emit bytes = b.Emit(bytes)

    emit (loadAtomToBytes ctx arr Reg.RDX)
    emit (loadAtomToBytes ctx index Reg.RAX)
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)
    emit (X64.addImmBest Reg.RDX heapBlockDataOffset)
    emit (leaRegSib Reg.RDX Reg.RDX Reg.RAX 1)
    emit (movzxRegMemByte Reg.RAX Reg.RDX)
    emit (X64.shlImm Reg.RAX 24)
    emit (X64.addImmBest Reg.RDX 1)
    emit (movzxRegMemByte Reg.RCX Reg.RDX)
    emit (X64.shlImm Reg.RCX 16)
    emit (orRegReg Reg.RAX Reg.RCX)
    emit (X64.addImmBest Reg.RDX 1)
    emit (movzxRegMemByte Reg.RCX Reg.RDX)
    emit (X64.shlImm Reg.RCX 8)
    emit (orRegReg Reg.RAX Reg.RCX)
    emit (X64.addImmBest Reg.RDX 1)
    emit (movzxRegMemByte Reg.RCX Reg.RDX)
    emit (orRegReg Reg.RAX Reg.RCX)
    b.ToArray()

let private genFSharpByteArraySetU8 (ctx: AllocCtx) (arr: Atom) (index: Atom) (value: Atom) (writeResult: bool) =
    let b = RawCodeBuilder()
    let emit bytes = b.Emit(bytes)
    let label name = b.Label(name)
    let jmpNear name = b.Jmp(name)
    let jeNear name = b.Jcc(0x84uy, name)
    let jneNear name = b.Jcc(0x85uy, name)
    let jlNear name = b.Jcc(0x8Cuy, name)
    let jaeNear name = b.Jcc(0x83uy, name)

    emit (loadAtomToBytes ctx arr Reg.RDX)
    emit (X64.testRegReg Reg.RDX Reg.RDX)
    jeNear "done"
    emit (X64.movRegReg Reg.RCX Reg.RDX)
    emit (andImmBest Reg.RCX 7)
    jneNear "done"
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)

    label "forward_check"
    emit (movzxRegMemByte Reg.RCX Reg.RDX)
    emit (X64.cmpImmBest Reg.RCX 7)
    jeNear "forwarded"
    emit (X64.cmpImmBest Reg.RCX heapBytesTag)
    jneNear "done"

    emit (loadAtomToBytes ctx index Reg.RAX)
    emit (X64.cmpImmBest Reg.RAX 0)
    jlNear "done"

    emit (movReg32MemDisp8 Reg.RCX Reg.RDX blockLengthDisp)
    emit (X64.cmpRegReg Reg.RAX Reg.RCX)
    jaeNear "done"

    emit (X64.addImmBest Reg.RDX heapBlockDataOffset)
    emit (leaRegSib Reg.RDX Reg.RDX Reg.RAX 1)
    emit (loadAtomToBytes ctx value Reg.RCX)
    emit (andImmBest Reg.RCX 0xFF)
    emit (movMemReg8 Reg.RDX Reg.RCX)
    jmpNear "done"

    label "forwarded"
    emit (movReg32MemDisp8 Reg.RDX Reg.RDX 4y)
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)
    jmpNear "forward_check"

    label "done"
    if writeResult then
        emit (movImmBest Reg.RAX 3L)
    b.ToArray()

let private genFSharpArraySetRaw (ctx: AllocCtx) (arr: Atom) (index: Atom) (value: Atom) (writeResult: bool) =
    let b = RawCodeBuilder()
    let emit bytes = b.Emit(bytes)
    let label name = b.Label(name)
    let jmp name = b.Jmp8(name)
    let je name = b.Jcc8(0x74uy, name)
    let jmpNear name = b.Jmp(name)
    let jeNear name = b.Jcc(0x84uy, name)
    let jneNear name = b.Jcc(0x85uy, name)
    let jlNear name = b.Jcc(0x8Cuy, name)
    let jaeNear name = b.Jcc(0x83uy, name)

    emit (loadAtomToBytes ctx arr Reg.RDX)
    emit (X64.testRegReg Reg.RDX Reg.RDX)
    jeNear "done"
    emit (X64.movRegReg Reg.RCX Reg.RDX)
    emit (andImmBest Reg.RCX 7)
    jneNear "done"
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)

    label "forward_check"
    emit (movzxRegMemByte Reg.RCX Reg.RDX)
    emit (X64.cmpImmBest Reg.RCX 7)
    jeNear "forwarded"
    emit (X64.cmpImmBest Reg.RCX heapSlotsTag)
    je "block"
    emit (X64.cmpImmBest Reg.RCX heapBytesTag)
    jneNear "done"

    label "block"
    emit (loadAtomToBytes ctx index Reg.RAX)
    emit (X64.movRegReg Reg.RCX Reg.RAX)
    emit (andImmBest Reg.RCX 7)
    emit (X64.cmpImmBest Reg.RCX 1)
    jneNear "done"
    emit (X64.sarImm Reg.RAX 3)
    emit (X64.cmpImmBest Reg.RAX 0)
    jlNear "done"

    emit (movReg32MemDisp8 Reg.RCX Reg.RDX blockLengthDisp)
    emit (X64.cmpRegReg Reg.RAX Reg.RCX)
    jaeNear "done"

    // The barrier for either block: a raw element of a bytes block that looks like a young
    // reference only marks a card the collector scans for nothing.
    emit (loadAtomToBytes ctx value Reg.RCX)
    emit (movMemSibDisp8Reg32 Reg.RDX Reg.RAX 4 blockDataDisp Reg.RCX)
    emit (X64.shlImm Reg.RAX 2)
    emit (X64.addRegReg Reg.RAX Reg.RDX)
    emit (X64.addImmBest Reg.RAX heapBlockDataOffset)
    appendHeapWriteBarrierFromRaxRcxRaw b
    jmpNear "done"

    label "forwarded"
    emit (movReg32MemDisp8 Reg.RDX Reg.RDX 4y)
    emit (leaRegSib Reg.RDX heapBaseReg Reg.RDX 1)
    jmpNear "forward_check"

    label "done"
    if writeResult then
        emit (movImmBest Reg.RAX 3L)
    b.ToArray()

let private genPrivateUnionTagRaw (ctx: AllocCtx) (value: Atom) =
    let b = RawCodeBuilder()
    let emit bytes = b.Emit(bytes)
    let label name = b.Label(name)
    let je name = b.Jcc8(0x74uy, name)
    let jne name = b.Jcc8(0x75uy, name)

    emit (loadAtomToBytes ctx value Reg.RAX)
    emit (X64.movRegReg Reg.RDX Reg.RAX)
    emit (andImmBest Reg.RDX 7)
    jne "done"
    emit (X64.testRegReg Reg.RAX Reg.RAX)
    je "done"
    emit (leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
    emit (mov32RegMemDisp32 Reg.RAX Reg.RAX (compactArrayFieldDisp 0L))

    label "done"
    b.ToArray()


// ASCII class tests leaving a raw 0/1 in the destination register.
let private asciiRangeTo (ctx: AllocCtx) value lo hi dst =
    seqList [
        loadAtomTo ctx value dst
        Instr(X64.subImmBest dst lo)
        Instr(X64.cmpImmBest dst (hi - lo))
        Instr(setbe dst)
        Instr(movzxRegByte dst dst)
    ]

let private asciiEqTo (ctx: AllocCtx) value code dst =
    seqList [
        loadAtomTo ctx value dst
        Instr(X64.cmpImmBest dst code)
        Instr(sete dst)
        Instr(movzxRegByte dst dst)
    ]

let private asciiAny (emitters: (Reg -> S) list) =
    match emitters with
    | [] ->
        Instr(X64.xorRegReg Reg.RAX Reg.RAX)
    | first :: rest ->
        seqList [
            first Reg.RAX
            yield!
                rest
                |> List.map (fun emit ->
                    seqList [
                        emit Reg.RDX
                        Instr(orRegReg Reg.RAX Reg.RDX)
                    ])
        ]

let private asciiLetter (ctx: AllocCtx) value =
    asciiAny [asciiRangeTo ctx value 65 90; asciiRangeTo ctx value 97 122]

let private asciiLetterOrDigit (ctx: AllocCtx) value =
    asciiAny [asciiRangeTo ctx value 48 57; asciiRangeTo ctx value 65 90; asciiRangeTo ctx value 97 122]

let private emit_fsharp_string_length_value (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value] ->
        let emit () : S =
            let p = freshGuardLabel "fsharp_str_len"
            let entry = p + "_entry"
            let nonZero = p + "_non_zero"
            let length = p + "_length"
            let zero = p + "_zero"
            let doneLabel = p + "_done"
            LabelBlock [
                (entry, seqList [
                    loadAtomTo ctx value Reg.RAX
                    Br(Cond.CZero Reg.RAX, zero, nonZero)
                ])
                (nonZero, seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero Reg.RDX, zero, length)
                ])
                (length, seqList [
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Instr(movReg32Mem Reg.RAX Reg.RAX)
                    Instr(shrRegImm8 Reg.RAX 8uy)
                    Goto doneLabel
                ])
                (zero, seqList [
                    Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                    Goto doneLabel
                ])
                (doneLabel, Nil)
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_string_length_unchecked_value (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value] ->
        let emit () : S =
            seqList [
                loadAtomTo ctx value Reg.RAX
                Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                Instr(movReg32Mem Reg.RAX Reg.RAX)
                Instr(shrRegImm8 Reg.RAX 8uy)
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_string_char_code_at (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value; index] ->
        let emit () : S =
            let p = freshGuardLabel "fsharp_str_char"
            let entry = p + "_entry"
            let nonZero = p + "_non_zero"
            let boundsCheck = p + "_bounds_check"
            let loadChar = p + "_load"
            let zero = p + "_zero"
            let doneLabel = p + "_done"
            LabelBlock [
                (entry, seqList [
                    loadAtomTo ctx value Reg.RAX
                    loadAtomTo ctx index Reg.RCX
                    Br(Cond.CZero Reg.RAX, zero, nonZero)
                ])
                (nonZero, seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero Reg.RDX, zero, boundsCheck)
                ])
                (boundsCheck, seqList [
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Instr(movReg32Mem Reg.RDX Reg.RAX)
                    Instr(shrRegImm8 Reg.RDX 8uy)
                    Br(Cond.CBelow(Reg.RCX, Reg.RDX), loadChar, zero)
                ])
                (loadChar, seqList [
                    Instr(leaRegSib Reg.RAX Reg.RAX Reg.RCX 2)
                    Instr(X64.addImmBest Reg.RAX 4)
                    Instr(movzxRegMemWord Reg.RAX Reg.RAX)
                    Goto doneLabel
                ])
                (zero, seqList [
                    Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                    Goto doneLabel
                ])
                (doneLabel, Nil)
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_string_char_code_at_unchecked (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value; index] ->
        let emit () : S =
            seqList [
                loadAtomTo ctx value Reg.RAX
                loadAtomTo ctx index Reg.RCX
                Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                Instr(leaRegSib Reg.RAX Reg.RAX Reg.RCX 2)
                Instr(X64.addImmBest Reg.RAX 4)
                Instr(movzxRegMemWord Reg.RAX Reg.RAX)
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_char_is_whitespace_ascii (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value] ->
        let emit () : S =
            asciiAny [
                asciiEqTo ctx value 32
                asciiEqTo ctx value 9
                asciiEqTo ctx value 10
                asciiEqTo ctx value 13
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_char_is_digit_ascii (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value] ->
        let emit () : S =
            asciiRangeTo ctx value 48 57 Reg.RAX
        Some(emit ())
    | _ -> None

let private emit_fsharp_char_is_hex_digit_ascii (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value] ->
        let emit () : S =
            asciiAny [
                asciiRangeTo ctx value 48 57
                asciiRangeTo ctx value 65 70
                asciiRangeTo ctx value 97 102
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_char_is_letter_ascii (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value] ->
        let emit () : S =
            asciiLetter ctx value
        Some(emit ())
    | _ -> None

let private emit_fsharp_char_is_letter_or_digit_ascii (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value] ->
        let emit () : S =
            asciiLetterOrDigit ctx value
        Some(emit ())
    | _ -> None

let private emit_fsharp_char_is_css_ident_start_ascii (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value] ->
        let emit () : S =
            asciiAny [
                asciiRangeTo ctx value 65 90
                asciiRangeTo ctx value 97 122
                asciiEqTo ctx value 45
                asciiEqTo ctx value 95
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_char_is_css_ident_char_ascii (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value] ->
        let emit () : S =
            asciiAny [
                asciiRangeTo ctx value 48 57
                asciiRangeTo ctx value 65 90
                asciiRangeTo ctx value 97 122
                asciiEqTo ctx value 45
                asciiEqTo ctx value 95
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_char_is_html_ident_start_ascii (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value] ->
        let emit () : S =
            asciiLetter ctx value
        Some(emit ())
    | _ -> None

let private emit_fsharp_char_is_html_ident_char_ascii (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value] ->
        let emit () : S =
            asciiAny [
                asciiRangeTo ctx value 48 57
                asciiRangeTo ctx value 65 90
                asciiRangeTo ctx value 97 122
                asciiEqTo ctx value 45
                asciiEqTo ctx value 58
                asciiEqTo ctx value 95
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_char_is_html_attr_name_ascii (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value] ->
        let emit () : S =
            seqList [
                asciiAny [
                    asciiEqTo ctx value 32
                    asciiEqTo ctx value 9
                    asciiEqTo ctx value 10
                    asciiEqTo ctx value 13
                    asciiEqTo ctx value 47
                    asciiEqTo ctx value 62
                    asciiEqTo ctx value 61
                    asciiEqTo ctx value 34
                    asciiEqTo ctx value 39
                    asciiEqTo ctx value 60
                ]
                Instr(X64.movImm32 Reg.RDX 1u)
                Instr(xorRegReg Reg.RAX Reg.RDX)
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_string_eq_lit (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | value :: Lit length :: charAtoms when charAtoms |> List.forall (function Lit _ -> true | _ -> false) ->
        let emit () : S =
            let chars = literalStringChars "fsharp_string_eq_lit" length charAtoms
            genFSharpStringEqLit ctx value length chars true
        Some(emit ())
    | _ ->
        let emit () : S =
            failwith "fsharp_string_eq_lit expects a string, literal length, and literal UTF-16 char codes"
        Some(emit ())

let private emit_fsharp_string_eq_lit_value (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | value :: Lit length :: charAtoms when charAtoms |> List.forall (function Lit _ -> true | _ -> false) ->
        let emit () : S =
            let chars = literalStringChars "fsharp_string_eq_lit_value" length charAtoms
            genFSharpStringEqLit ctx value length chars false
        Some(emit ())
    | _ ->
        let emit () : S =
            failwith "fsharp_string_eq_lit_value expects a typed F# string, literal length, and literal UTF-16 char codes"
        Some(emit ())

let private emit_fsharp_string_eq_lower_lit (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | value :: Lit length :: charAtoms when charAtoms |> List.forall (function Lit _ -> true | _ -> false) ->
        let emit () : S =
            let chars = literalStringChars "fsharp_string_eq_lower_lit" length charAtoms
            genFSharpStringEqLowerLit ctx value length chars
        Some(emit ())
    | _ ->
        let emit () : S =
            failwith "fsharp_string_eq_lower_lit expects a string, literal length, and literal UTF-16 char codes"
        Some(emit ())

let private emit_fsharp_string_index_of_char (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    let callerSavedRegs = a.CallerSavedRegs
    let scratchRegsToSave (scratchRegs: Reg list) =
        match callerSavedRegs with
        | Some liveRegs ->
            scratchRegs |> List.filter (fun reg -> List.contains reg liveRegs)
        | None ->
            scratchRegs
    let pushScratchRegs regs =
        regs |> List.map (fun reg -> Instr(X64.push reg))
    let popScratchRegs regs =
        regs |> List.rev |> List.map (fun reg -> Instr(X64.pop reg))
    match a.Args with
    | [value; needle; start] ->
        let emit () : S =
            let p = freshGuardLabel "fsharp_str_index_char"
            let entry = p + "_entry"
            let nonZero = p + "_non_zero"
            let deref = p + "_deref"
            let boundsCheck = p + "_bounds_check"
            let scan = p + "_scan"
            let found = p + "_found"
            let next = p + "_next"
            let notFound = p + "_not_found"
            let doneLabel = p + "_done"
            let savedScratch = scratchRegsToSave [Reg.R8; Reg.R9]
            LabelBlock [
                (entry, seqList [
                    yield! pushScratchRegs savedScratch
                    loadAtomTo ctx value Reg.RAX
                    loadAtomTo ctx needle Reg.RCX
                    loadAtomTo ctx start Reg.RDX
                    Br(Cond.CZero Reg.RAX, notFound, nonZero)
                ])
                (nonZero, seqList [
                    Instr(X64.movRegReg Reg.R8 Reg.RAX)
                    Instr(andImmBest Reg.R8 7)
                    Br(Cond.CNotZero Reg.R8, notFound, deref)
                ])
                (deref, seqList [
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto boundsCheck
                ])
                (boundsCheck, seqList [
                    Instr(movReg32Mem Reg.R8 Reg.RAX)
                    Instr(shrRegImm8 Reg.R8 8uy)
                    Br(Cond.CBelow(Reg.RDX, Reg.R8), scan, notFound)
                ])
                (scan, seqList [
                    Instr(leaRegSib Reg.R9 Reg.RAX Reg.RDX 2)
                    Instr(X64.addImmBest Reg.R9 4)
                    Instr(movzxRegMemWord Reg.R9 Reg.R9)
                    Br(Cond.CEqual(Reg.R9, Reg.RCX), found, next)
                ])
                (next, seqList [
                    Instr(X64.addImmBest Reg.RDX 1)
                    Br(Cond.CBelow(Reg.RDX, Reg.R8), scan, notFound)
                ])
                (found, seqList [
                    Instr(X64.movRegReg Reg.RAX Reg.RDX)
                    Goto doneLabel
                ])
                (notFound, seqList [
                    Instr(movImmBest Reg.RAX -1L)
                    Goto doneLabel
                ])
                (doneLabel, seqList [
                    yield! popScratchRegs savedScratch
                ])
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_string_starts_with (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value; prefix] ->
        let emit () : S =
            let p = freshGuardLabel "fsharp_str_starts_with"
            let entry = p + "_entry"
            let valueNonZero = p + "_value_non_zero"
            let prefixNonZero = p + "_prefix_non_zero"
            let deref = p + "_deref"
            let lengthCheck = p + "_length_check"
            let loopTest = p + "_loop_test"
            let loopBody = p + "_loop_body"
            let next = p + "_next"
            let yes = p + "_yes"
            let no = p + "_no"
            let doneLabel = p + "_done"
            LabelBlock [
                (entry, seqList [
                    Instr(X64.push Reg.R8)
                    Instr(X64.push Reg.R9)
                    Instr(X64.push Reg.R10)
                    Instr(X64.push Reg.R11)
                    loadAtomTo ctx value Reg.RAX
                    loadAtomTo ctx prefix Reg.RCX
                    Br(Cond.CZero Reg.RAX, no, valueNonZero)
                ])
                (valueNonZero, seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero Reg.RDX, no, prefixNonZero)
                ])
                (prefixNonZero, seqList [
                    Br(Cond.CZero Reg.RCX, no, deref)
                ])
                (deref, seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero Reg.RDX, no, lengthCheck)
                ])
                (lengthCheck, seqList [
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Instr(leaRegSib Reg.RCX heapBaseReg Reg.RCX 1)
                    Instr(movReg32Mem Reg.R8 Reg.RAX)
                    Instr(shrRegImm8 Reg.R8 8uy)
                    Instr(movReg32Mem Reg.R9 Reg.RCX)
                    Instr(shrRegImm8 Reg.R9 8uy)
                    Instr(X64.xorRegReg Reg.RDX Reg.RDX)
                    Br(Cond.CBelow(Reg.R8, Reg.R9), no, loopTest)
                ])
                (loopTest, seqList [
                    Br(Cond.CEqual(Reg.RDX, Reg.R9), yes, loopBody)
                ])
                (loopBody, seqList [
                    Instr(leaRegSib Reg.R10 Reg.RAX Reg.RDX 2)
                    Instr(X64.addImmBest Reg.R10 4)
                    Instr(movzxRegMemWord Reg.R10 Reg.R10)
                    Instr(leaRegSib Reg.R11 Reg.RCX Reg.RDX 2)
                    Instr(X64.addImmBest Reg.R11 4)
                    Instr(movzxRegMemWord Reg.R11 Reg.R11)
                    Br(Cond.CEqual(Reg.R10, Reg.R11), next, no)
                ])
                (next, seqList [
                    Instr(X64.addImmBest Reg.RDX 1)
                    Goto loopTest
                ])
                (yes, seqList [
                    Instr(movImmBest Reg.RAX 1L)
                    Goto doneLabel
                ])
                (no, seqList [
                    Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                    Goto doneLabel
                ])
                (doneLabel, seqList [
                    Instr(X64.pop Reg.R11)
                    Instr(X64.pop Reg.R10)
                    Instr(X64.pop Reg.R9)
                    Instr(X64.pop Reg.R8)
                ])
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_string_starts_with_lit (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | value :: Lit length :: charAtoms when charAtoms |> List.forall (function Lit _ -> true | _ -> false) ->
        let emit () : S =
            let chars = literalStringChars "fsharp_string_starts_with_lit" length charAtoms
            genFSharpStringStartsWithLit ctx value length chars
        Some(emit ())
    | _ ->
        let emit () : S =
            failwith "fsharp_string_starts_with_lit expects a string, literal length, and literal UTF-16 char codes"
        Some(emit ())

let private emit_fsharp_string_starts_with_lower_lit (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | value :: Lit length :: charAtoms when charAtoms |> List.forall (function Lit _ -> true | _ -> false) ->
        let emit () : S =
            let chars = literalStringChars "fsharp_string_starts_with_lower_lit" length charAtoms
            genFSharpStringStartsWithLowerLit ctx value length chars
        Some(emit ())
    | _ ->
        let emit () : S =
            failwith "fsharp_string_starts_with_lower_lit expects a string, literal length, and literal UTF-16 char codes"
        Some(emit ())

let private emit_fsharp_string_ends_with (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value; suffix] ->
        let emit () : S =
            let p = freshGuardLabel "fsharp_str_ends_with"
            let entry = p + "_entry"
            let valueNonZero = p + "_value_non_zero"
            let suffixNonZero = p + "_suffix_non_zero"
            let deref = p + "_deref"
            let lengthCheck = p + "_length_check"
            let loopTest = p + "_loop_test"
            let loopBody = p + "_loop_body"
            let next = p + "_next"
            let yes = p + "_yes"
            let no = p + "_no"
            let doneLabel = p + "_done"
            LabelBlock [
                (entry, seqList [
                    Instr(X64.push Reg.R8)
                    Instr(X64.push Reg.R9)
                    Instr(X64.push Reg.R10)
                    Instr(X64.push Reg.R11)
                    loadAtomTo ctx value Reg.RAX
                    loadAtomTo ctx suffix Reg.RCX
                    Br(Cond.CZero Reg.RAX, no, valueNonZero)
                ])
                (valueNonZero, seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero Reg.RDX, no, suffixNonZero)
                ])
                (suffixNonZero, seqList [
                    Br(Cond.CZero Reg.RCX, no, deref)
                ])
                (deref, seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RCX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero Reg.RDX, no, lengthCheck)
                ])
                (lengthCheck, seqList [
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Instr(leaRegSib Reg.RCX heapBaseReg Reg.RCX 1)
                    Instr(movReg32Mem Reg.R8 Reg.RAX)
                    Instr(shrRegImm8 Reg.R8 8uy)
                    Instr(movReg32Mem Reg.R9 Reg.RCX)
                    Instr(shrRegImm8 Reg.R9 8uy)
                    Instr(X64.xorRegReg Reg.RDX Reg.RDX)
                    Br(Cond.CBelow(Reg.R8, Reg.R9), no, loopTest)
                ])
                (loopTest, seqList [
                    Br(Cond.CEqual(Reg.RDX, Reg.R9), yes, loopBody)
                ])
                (loopBody, seqList [
                    Instr(X64.movRegReg Reg.R10 Reg.R8)
                    Instr(X64.subRegReg Reg.R10 Reg.R9)
                    Instr(X64.addRegReg Reg.R10 Reg.RDX)
                    Instr(leaRegSib Reg.R10 Reg.RAX Reg.R10 2)
                    Instr(X64.addImmBest Reg.R10 4)
                    Instr(movzxRegMemWord Reg.R10 Reg.R10)
                    Instr(leaRegSib Reg.R11 Reg.RCX Reg.RDX 2)
                    Instr(X64.addImmBest Reg.R11 4)
                    Instr(movzxRegMemWord Reg.R11 Reg.R11)
                    Br(Cond.CEqual(Reg.R10, Reg.R11), next, no)
                ])
                (next, seqList [
                    Instr(X64.addImmBest Reg.RDX 1)
                    Goto loopTest
                ])
                (yes, seqList [
                    Instr(movImmBest Reg.RAX 1L)
                    Goto doneLabel
                ])
                (no, seqList [
                    Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                    Goto doneLabel
                ])
                (doneLabel, seqList [
                    Instr(X64.pop Reg.R11)
                    Instr(X64.pop Reg.R10)
                    Instr(X64.pop Reg.R9)
                    Instr(X64.pop Reg.R8)
                ])
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_string_ends_with_lit (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | value :: Lit length :: charAtoms when charAtoms |> List.forall (function Lit _ -> true | _ -> false) ->
        let emit () : S =
            let chars = literalStringChars "fsharp_string_ends_with_lit" length charAtoms
            genFSharpStringEndsWithLit ctx value length chars
        Some(emit ())
    | _ ->
        let emit () : S =
            failwith "fsharp_string_ends_with_lit expects a string, literal length, and literal UTF-16 char codes"
        Some(emit ())

let private emit_fsharp_string_ends_with_lower_lit (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | value :: Lit length :: charAtoms when charAtoms |> List.forall (function Lit _ -> true | _ -> false) ->
        let emit () : S =
            let chars = literalStringChars "fsharp_string_ends_with_lower_lit" length charAtoms
            genFSharpStringEndsWithLowerLit ctx value length chars
        Some(emit ())
    | _ ->
        let emit () : S =
            failwith "fsharp_string_ends_with_lower_lit expects a string, literal length, and literal UTF-16 char codes"
        Some(emit ())

let private emit_fsharp_compact_field_get (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index] ->
        let emit () : S =
            let disp = compactArrayFieldDisp index
            let p = freshGuardLabel "fsharp_compact_get"
            let entry = p + "_entry"
            let nonZero = p + "_non_zero"
            let deref = p + "_deref"
            let checkParent = p + "_check_parent"
            let parentForwarded = p + "_parent_forwarded"
            let loadField = p + "_load"
            let valueNonZero = p + "_value_non_zero"
            let valueTagCheck = p + "_value_tag_check"
            let valueForwardCheck = p + "_value_forward_check"
            let valueForwardLoop = p + "_value_forward_loop"
            let valueForwarded = p + "_value_forwarded"
            let undef = p + "_undef"
            let doneLabel = p + "_done"
            LabelBlock [
                (entry, seqList [
                    loadAtomTo ctx arr Reg.RAX
                    Br(Cond.CZero Reg.RAX, undef, nonZero)
                ])
                (nonZero, seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero Reg.RDX, undef, deref)
                ])
                (deref, seqList [
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (checkParent, seqList [
                    Instr(movzxRegMemByte Reg.RDX Reg.RAX)
                    Instr(X64.subImmBest Reg.RDX 7)
                    Br(Cond.CZero Reg.RDX, parentForwarded, loadField)
                ])
                (parentForwarded, seqList [
                    Instr(movReg32MemDisp8 Reg.RAX Reg.RAX 4y)
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (loadField, seqList [
                    Instr(mov32RegMemDisp32 Reg.RAX Reg.RAX disp)
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.subImmBest Reg.RDX 7)
                    Br(Cond.CZero Reg.RDX, undef, valueNonZero)
                ])
                (valueNonZero, seqList [
                    Br(Cond.CZero Reg.RAX, doneLabel, valueTagCheck)
                ])
                (valueTagCheck, seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero Reg.RDX, doneLabel, valueForwardCheck)
                ])
                (valueForwardCheck, seqList [
                    Instr(leaRegSib Reg.RDX heapBaseReg Reg.RAX 1)
                    Goto valueForwardLoop
                ])
                (valueForwardLoop, seqList [
                    Instr(movzxRegMemByte Reg.RCX Reg.RDX)
                    Instr(X64.subImmBest Reg.RCX 7)
                    Br(Cond.CZero Reg.RCX, valueForwarded, doneLabel)
                ])
                (valueForwarded, seqList [
                    Instr(movReg32MemDisp8 Reg.RAX Reg.RDX 4y)
                    Instr(leaRegSib Reg.RDX heapBaseReg Reg.RAX 1)
                    Goto valueForwardLoop
                ])
                (undef, seqList [
                    Instr(X64.movImm64 Reg.RAX 3UL)
                    Goto doneLabel
                ])
                (doneLabel, Nil)
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_private_immutable_field_get_raw (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index] ->
        let emit () : S =
            let disp = compactArrayFieldDisp index
            let p = freshGuardLabel "fsharp_private_immut_get_raw"
            let entry = p + "_entry"
            let nonZero = p + "_non_zero"
            let deref = p + "_deref"
            let checkParent = p + "_check_parent"
            let parentForwarded = p + "_parent_forwarded"
            let loadField = p + "_load"
            let undef = p + "_undef"
            let doneLabel = p + "_done"
            LabelBlock [
                (entry, seqList [
                    loadAtomTo ctx arr Reg.RAX
                    Br(Cond.CZero Reg.RAX, undef, nonZero)
                ])
                (nonZero, seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero Reg.RDX, undef, deref)
                ])
                (deref, seqList [
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (checkParent, seqList [
                    Instr(movzxRegMemByte Reg.RDX Reg.RAX)
                    Instr(X64.subImmBest Reg.RDX 7)
                    Br(Cond.CZero Reg.RDX, parentForwarded, loadField)
                ])
                (parentForwarded, seqList [
                    Instr(movReg32MemDisp8 Reg.RAX Reg.RAX 4y)
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (loadField, seqList [
                    Instr(mov32RegMemDisp32 Reg.RAX Reg.RAX disp)
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.subImmBest Reg.RDX 7)
                    Br(Cond.CZero Reg.RDX, undef, doneLabel)
                ])
                (undef, seqList [
                    Instr(X64.movImm64 Reg.RAX 3UL)
                    Goto doneLabel
                ])
                (doneLabel, Nil)
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_private_immutable_field_get_unchecked (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index] ->
        let emit () : S =
            let disp = compactArrayFieldDisp index
            let p = freshGuardLabel "fsharp_private_immut_get_unchecked"
            let checkParent = p + "_check_parent"
            let parentForwarded = p + "_parent_forwarded"
            let loadField = p + "_load"
            LabelBlock [
                (p + "_entry", seqList [
                    loadAtomTo ctx arr Reg.RAX
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (checkParent, seqList [
                    Instr(movzxRegMemByte Reg.RDX Reg.RAX)
                    Instr(X64.subImmBest Reg.RDX 7)
                    Br(Cond.CZero Reg.RDX, parentForwarded, loadField)
                ])
                (parentForwarded, seqList [
                    Instr(movReg32MemDisp8 Reg.RAX Reg.RAX 4y)
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (loadField, Instr(mov32RegMemDisp32 Reg.RAX Reg.RAX disp))
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_private_field_get_smi_unchecked (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index] ->
        let emit () : S =
            let disp = compactArrayFieldDisp index
            let p = freshGuardLabel "fsharp_private_get_smi_unchecked"
            let checkParent = p + "_check_parent"
            let parentForwarded = p + "_parent_forwarded"
            let loadField = p + "_load"
            LabelBlock [
                (p + "_entry", seqList [
                    loadAtomTo ctx arr Reg.RAX
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (checkParent, seqList [
                    Instr(movzxRegMemByte Reg.RDX Reg.RAX)
                    Instr(X64.subImmBest Reg.RDX 7)
                    Br(Cond.CZero Reg.RDX, parentForwarded, loadField)
                ])
                (parentForwarded, seqList [
                    Instr(movReg32MemDisp8 Reg.RAX Reg.RAX 4y)
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (loadField, seqList [
                    Instr(mov32RegMemDisp32 Reg.RAX Reg.RAX disp)
                    Instr(X64.movsxd Reg.RAX)
                ])
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_private_immutable_field_get (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index] ->
        let emit () : S =
            let disp = compactArrayFieldDisp index
            let p = freshGuardLabel "fsharp_private_immut_get"
            let entry = p + "_entry"
            let nonZero = p + "_non_zero"
            let deref = p + "_deref"
            let checkParent = p + "_check_parent"
            let parentForwarded = p + "_parent_forwarded"
            let loadField = p + "_load"
            let valueNonZero = p + "_value_non_zero"
            let valueTagCheck = p + "_value_tag_check"
            let valueForwardCheck = p + "_value_forward_check"
            let valueForwardLoop = p + "_value_forward_loop"
            let valueForwarded = p + "_value_forwarded"
            let undef = p + "_undef"
            let doneLabel = p + "_done"
            LabelBlock [
                (entry, seqList [
                    loadAtomTo ctx arr Reg.RAX
                    Br(Cond.CZero Reg.RAX, undef, nonZero)
                ])
                (nonZero, seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero Reg.RDX, undef, deref)
                ])
                (deref, seqList [
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (checkParent, seqList [
                    Instr(movzxRegMemByte Reg.RDX Reg.RAX)
                    Instr(X64.subImmBest Reg.RDX 7)
                    Br(Cond.CZero Reg.RDX, parentForwarded, loadField)
                ])
                (parentForwarded, seqList [
                    Instr(movReg32MemDisp8 Reg.RAX Reg.RAX 4y)
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (loadField, seqList [
                    Instr(mov32RegMemDisp32 Reg.RAX Reg.RAX disp)
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(X64.subImmBest Reg.RDX 7)
                    Br(Cond.CZero Reg.RDX, undef, valueNonZero)
                ])
                (valueNonZero, seqList [
                    Br(Cond.CZero Reg.RAX, doneLabel, valueTagCheck)
                ])
                (valueTagCheck, seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero Reg.RDX, doneLabel, valueForwardCheck)
                ])
                (valueForwardCheck, seqList [
                    Instr(leaRegSib Reg.RDX heapBaseReg Reg.RAX 1)
                    Goto valueForwardLoop
                ])
                (valueForwardLoop, seqList [
                    Instr(movzxRegMemByte Reg.RCX Reg.RDX)
                    Instr(X64.subImmBest Reg.RCX 7)
                    Br(Cond.CZero Reg.RCX, valueForwarded, doneLabel)
                ])
                (valueForwarded, seqList [
                    Instr(movReg32MemDisp8 Reg.RAX Reg.RDX 4y)
                    Instr(leaRegSib Reg.RDX heapBaseReg Reg.RAX 1)
                    Goto valueForwardLoop
                ])
                (undef, seqList [
                    Instr(X64.movImm64 Reg.RAX 3UL)
                    Goto doneLabel
                ])
                (doneLabel, Nil)
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_compact_field_get_smi (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index] ->
        let emit () : S =
            let disp = compactArrayFieldDisp index
            let p = freshGuardLabel "fsharp_compact_get_smi"
            let entry = p + "_entry"
            let nonZero = p + "_non_zero"
            let deref = p + "_deref"
            let checkParent = p + "_check_parent"
            let parentForwarded = p + "_parent_forwarded"
            let loadField = p + "_load"
            let undef = p + "_undef"
            let doneLabel = p + "_done"
            LabelBlock [
                (entry, seqList [
                    loadAtomTo ctx arr Reg.RAX
                    Br(Cond.CZero Reg.RAX, undef, nonZero)
                ])
                (nonZero, seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero Reg.RDX, undef, deref)
                ])
                (deref, seqList [
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (checkParent, seqList [
                    Instr(movzxRegMemByte Reg.RDX Reg.RAX)
                    Instr(X64.subImmBest Reg.RDX 7)
                    Br(Cond.CZero Reg.RDX, parentForwarded, loadField)
                ])
                (parentForwarded, seqList [
                    Instr(movReg32MemDisp8 Reg.RAX Reg.RAX 4y)
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (loadField, seqList [
                    Instr(mov32RegMemDisp32 Reg.RAX Reg.RAX disp)
                    Instr(X64.movsxd Reg.RAX)
                    Goto doneLabel
                ])
                (undef, seqList [
                    Instr(X64.movImm64 Reg.RAX 3UL)
                    Goto doneLabel
                ])
                (doneLabel, Nil)
            ]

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
        Some(emit ())
    | _ -> None

let private emit_fsharp_float_unbox_raw (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value] ->
        let emit () : S =
            let p = freshGuardLabel "fsharp_float_unbox_raw"
            let entry = p + "_entry"
            let heapRef = p + "_heap_ref"
            let deref = p + "_deref"
            let loadBits = p + "_load_bits"
            let smiCheck = p + "_smi_check"
            let fromSmi = p + "_from_smi"
            let nan = p + "_nan"
            let doneLabel = p + "_done"
            LabelBlock [
                (entry, seqList [
                    loadAtomTo ctx value Reg.RAX
                    Instr(X64.movRegReg Reg.RCX Reg.RAX)
                    Instr(andImmBest Reg.RCX 7)
                    Br(Cond.CZero Reg.RCX, heapRef, smiCheck)
                ])
                // Tag 0 is a heap reference — except for the value 0, which is not.
                (heapRef, Br(Cond.CZero Reg.RAX, nan, deref))
                (deref, seqList [
                    Heap.absFromOffset Reg.RDX Reg.RAX
                    HeapNumber.loadTagByte Reg.RCX Reg.RDX
                    Br(Cond.CEqualImm32(Reg.RCX, int32 HeapTag.Number), loadBits, nan)
                ])
                (loadBits, seqList [
                    HeapNumber.loadBits Reg.RAX Reg.RDX
                    Goto doneLabel
                ])
                // Any other tag is a small integer, or it is not a number at all.
                (smiCheck, Br(Cond.CEqualImm32(Reg.RCX, int32 Tag.Smi), fromSmi, nan))
                (fromSmi, seqList [
                    // decodeSmi: sign-extend the low 32 bits, then drop the 3 tag bits.
                    Instr(X64.movsxd Reg.RAX)
                    Instr(X64.sarImm Reg.RAX 3)
                    Instr(cvtsi2sdXmmReg Xmm.Xmm0 Reg.RAX)
                    Instr(movqRegXmm Reg.RAX Xmm.Xmm0)
                    Goto doneLabel
                ])
                (nan, seqList [
                    Instr(X64.movImm64 Reg.RAX 0x7FF8000000000000UL)
                    Goto doneLabel
                ])
                (doneLabel, Nil)
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_private_union_tag (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value] when rawPrivateUnionTagEnabled() ->
        let emit () : S =
            Instr(genPrivateUnionTagRaw ctx value)
        Some(emit ())
    | [value] ->
        let emit () : S =
            let p = freshGuardLabel "fsharp_private_union_tag"
            let entry = p + "_entry"
            let nonZero = p + "_non_zero"
            let deref = p + "_deref"
            let checkParent = p + "_check_parent"
            let parentForwarded = p + "_parent_forwarded"
            let loadTag = p + "_load"
            let zero = p + "_zero"
            let doneLabel = p + "_done"
            LabelBlock [
                (entry, seqList [
                    loadAtomTo ctx value Reg.RAX
                    Br(Cond.CZero Reg.RAX, zero, nonZero)
                ])
                (nonZero, seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero Reg.RDX, doneLabel, deref)
                ])
                (deref, seqList [
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (checkParent, seqList [
                    Instr(movzxRegMemByte Reg.RDX Reg.RAX)
                    Instr(X64.subImmBest Reg.RDX 7)
                    Br(Cond.CZero Reg.RDX, parentForwarded, loadTag)
                ])
                (parentForwarded, seqList [
                    Instr(movReg32MemDisp8 Reg.RAX Reg.RAX 4y)
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (loadTag, seqList [
                    Instr(mov32RegMemDisp32 Reg.RAX Reg.RAX (compactArrayFieldDisp 0L))
                    Goto doneLabel
                ])
                (zero, seqList [
                    Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                    Goto doneLabel
                ])
                (doneLabel, Nil)
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_union_tag (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [value] ->
        let emit () : S =
            let p = freshGuardLabel "fsharp_union_tag"
            let entry = p + "_entry"
            let nonZero = p + "_non_zero"
            let deref = p + "_deref"
            let checkParent = p + "_check_parent"
            let parentForwarded = p + "_parent_forwarded"
            let loadTag = p + "_load"
            let zero = p + "_zero"
            let doneLabel = p + "_done"
            LabelBlock [
                (entry, seqList [
                    loadAtomTo ctx value Reg.RAX
                    Br(Cond.CZero Reg.RAX, zero, nonZero)
                ])
                (nonZero, seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero Reg.RDX, doneLabel, deref)
                ])
                (deref, seqList [
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (checkParent, seqList [
                    Instr(movzxRegMemByte Reg.RDX Reg.RAX)
                    Instr(X64.subImmBest Reg.RDX 7)
                    Br(Cond.CZero Reg.RDX, parentForwarded, loadTag)
                ])
                (parentForwarded, seqList [
                    Instr(movReg32MemDisp8 Reg.RAX Reg.RAX 4y)
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (loadTag, seqList [
                    Instr(mov32RegMemDisp32 Reg.RAX Reg.RAX (compactArrayFieldDisp 0L))
                    Goto doneLabel
                ])
                (zero, seqList [
                    Instr(X64.xorRegReg Reg.RAX Reg.RAX)
                    Goto doneLabel
                ])
                (doneLabel, Nil)
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_private_field_get_smi (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index] ->
        let emit () : S =
            let disp = compactArrayFieldDisp index
            let p = freshGuardLabel "fsharp_private_get_smi"
            let entry = p + "_entry"
            let nonZero = p + "_non_zero"
            let deref = p + "_deref"
            let checkParent = p + "_check_parent"
            let parentForwarded = p + "_parent_forwarded"
            let loadField = p + "_load"
            let undef = p + "_undef"
            let doneLabel = p + "_done"
            LabelBlock [
                (entry, seqList [
                    loadAtomTo ctx arr Reg.RAX
                    Br(Cond.CZero Reg.RAX, undef, nonZero)
                ])
                (nonZero, seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero Reg.RDX, undef, deref)
                ])
                (deref, seqList [
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (checkParent, seqList [
                    Instr(movzxRegMemByte Reg.RDX Reg.RAX)
                    Instr(X64.subImmBest Reg.RDX 7)
                    Br(Cond.CZero Reg.RDX, parentForwarded, loadField)
                ])
                (parentForwarded, seqList [
                    Instr(movReg32MemDisp8 Reg.RAX Reg.RAX 4y)
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (loadField, seqList [
                    Instr(mov32RegMemDisp32 Reg.RAX Reg.RAX disp)
                    Instr(X64.movsxd Reg.RAX)
                    Goto doneLabel
                ])
                (undef, seqList [
                    Instr(X64.movImm64 Reg.RAX 3UL)
                    Goto doneLabel
                ])
                (doneLabel, Nil)
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_private_immutable_field_get_smi (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index] ->
        let emit () : S =
            let disp = compactArrayFieldDisp index
            let p = freshGuardLabel "fsharp_private_get_smi"
            let entry = p + "_entry"
            let nonZero = p + "_non_zero"
            let deref = p + "_deref"
            let checkParent = p + "_check_parent"
            let parentForwarded = p + "_parent_forwarded"
            let loadField = p + "_load"
            let undef = p + "_undef"
            let doneLabel = p + "_done"
            LabelBlock [
                (entry, seqList [
                    loadAtomTo ctx arr Reg.RAX
                    Br(Cond.CZero Reg.RAX, undef, nonZero)
                ])
                (nonZero, seqList [
                    Instr(X64.movRegReg Reg.RDX Reg.RAX)
                    Instr(andImmBest Reg.RDX 7)
                    Br(Cond.CNotZero Reg.RDX, undef, deref)
                ])
                (deref, seqList [
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (checkParent, seqList [
                    Instr(movzxRegMemByte Reg.RDX Reg.RAX)
                    Instr(X64.subImmBest Reg.RDX 7)
                    Br(Cond.CZero Reg.RDX, parentForwarded, loadField)
                ])
                (parentForwarded, seqList [
                    Instr(movReg32MemDisp8 Reg.RAX Reg.RAX 4y)
                    Instr(leaRegSib Reg.RAX heapBaseReg Reg.RAX 1)
                    Goto checkParent
                ])
                (loadField, seqList [
                    Instr(mov32RegMemDisp32 Reg.RAX Reg.RAX disp)
                    Instr(X64.movsxd Reg.RAX)
                    Goto doneLabel
                ])
                (undef, seqList [
                    Instr(X64.movImm64 Reg.RAX 3UL)
                    Goto doneLabel
                ])
                (doneLabel, Nil)
            ]
        Some(emit ())
    | _ -> None

let private emit_fsharp_compact_field_set_smi (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index; value] ->
        let emit () : S =
            genFSharpFieldSetSmi ctx "fsharp_compact_set_smi" true true arr index value
        Some(emit ())
    | _ -> None

let private emit_fsharp_private_field_set_smi_unchecked (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index; value] ->
        let emit () : S =
            genFSharpPrivateFieldSetSmiUnchecked ctx true arr index value
        Some(emit ())
    | _ -> None

let private emit_fsharp_private_field_set_unchecked (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index; value] ->
        let emit () : S =
            genFSharpPrivateFieldSetUnchecked ctx true arr index value
        Some(emit ())
    | _ -> None

let private emit_fsharp_private_field_add_smi_unchecked (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index; Lit delta] ->
        let emit () : S =
            genFSharpPrivateFieldAddSmiUnchecked ctx true arr index delta
        Some(emit ())
    | _ -> None

let private emit_fsharp_private_field_set_smi (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index; value] ->
        let emit () : S =
            genFSharpFieldSetSmi ctx "fsharp_private_set_smi" false true arr index value
        Some(emit ())
    | _ -> None

let private emit_fsharp_list_head (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [list] ->
        let emit () : S =
            genFSharpListFieldGet ctx "fsharp_list_head" 3UL list 0L
        Some(emit ())
    | _ -> None

let private emit_fsharp_list_tail (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [list] ->
        let emit () : S =
            genFSharpListFieldGet ctx "fsharp_list_tail" 0UL list 1L
        Some(emit ())
    | _ -> None

let private emit_fsharp_array_len_smi (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr] ->
        let emit () : S =
            Instr(genFSharpArrayLenSmiRaw ctx arr)
        Some(emit ())
    | _ -> None

let private emit_fsharp_array_get_index (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; index] ->
        let emit () : S =
            Instr(genFSharpArrayGetIndexRaw ctx arr index true)
        Some(emit ())
    | _ -> None

let private emit_fsharp_array_get_index_raw (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; index] ->
        let emit () : S =
            Instr(genFSharpArrayGetIndexRaw ctx arr index false)
        Some(emit ())
    | _ -> None

let private emit_fsharp_array_get_index_raw_known_length (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; index; length] ->
        let emit () : S =
            Instr(genFSharpArrayGetIndexRawKnownLength ctx arr index length)
        Some(emit ())
    | _ -> None

let private emit_fsharp_array_get_index_raw_unchecked (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; index] ->
        let emit () : S =
            Instr(genFSharpArrayGetIndexRawUnchecked ctx arr index)
        Some(emit ())
    | _ -> None

let private emit_fsharp_array_set (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; index; value] ->
        let emit () : S =
            Instr(genFSharpArraySetRaw ctx arr index value true)
        Some(emit ())
    | _ -> None

let private emit_fsharp_byte_array_len_smi (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr] ->
        let emit () : S =
            Instr(genFSharpByteArrayLenSmiRaw ctx arr)
        Some(emit ())
    | _ -> None

let private emit_fsharp_byte_array_get_u8_raw (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; index] ->
        let emit () : S =
            Instr(genFSharpByteArrayGetU8Raw ctx arr index)
        Some(emit ())
    | _ -> None

let private emit_fsharp_byte_array_get_u8_known_length (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; index; length] ->
        let emit () : S =
            Instr(genFSharpByteArrayGetU8KnownLength ctx arr index length)
        Some(emit ())
    | _ -> None

let private emit_fsharp_byte_array_get_u8_unchecked (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; index] ->
        let emit () : S =
            Instr(genFSharpByteArrayGetU8Unchecked ctx arr index)
        Some(emit ())
    | _ -> None

let private emit_fsharp_byte_array_get_u16_be_unchecked (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; index] ->
        let emit () : S =
            Instr(genFSharpByteArrayGetU16BEUnchecked ctx arr index)
        Some(emit ())
    | _ -> None

let private emit_fsharp_byte_array_get_u32_be_unchecked (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; index] ->
        let emit () : S =
            Instr(genFSharpByteArrayGetU32BEUnchecked ctx arr index)
        Some(emit ())
    | _ -> None

let private emit_fsharp_byte_array_set_u8 (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; index; value] ->
        let emit () : S =
            Instr(genFSharpByteArraySetU8 ctx arr index value true)
        Some(emit ())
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
    let ctx = a.Ctx
    let builtins = a.Builtins
    let callerSavedRegs = a.CallerSavedRegs
    let genPrimopWithCallerSaved (_: AllocCtx) (_: BuiltinRegistry) (_: Reg list option) (p: Primop) (args: Atom list) = a.EmitPrimop p args
    match a.Args with
    | [length] ->
        let emit () : S =
            genPrimopWithCallerSaved ctx builtins callerSavedRegs (LowBuiltin "fsharp_array_alloc_root") [length]
        Some(emit ())
    | _ -> None

let private emitEffectOnly_fsharp_compact_field_set_smi (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index; value] ->
        let emit () : S =
            genFSharpFieldSetSmi ctx "fsharp_compact_set_smi" true false arr index value
        Some(emit ())
    | _ -> None

let private emitEffectOnly_fsharp_private_field_set_smi_unchecked (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index; value] ->
        let emit () : S =
            genFSharpPrivateFieldSetSmiUnchecked ctx false arr index value
        Some(emit ())
    | _ -> None

let private emitEffectOnly_fsharp_private_field_set_unchecked (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index; value] ->
        let emit () : S =
            genFSharpPrivateFieldSetUnchecked ctx false arr index value
        Some(emit ())
    | _ -> None

let private emitEffectOnly_fsharp_private_field_add_smi_unchecked (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index; Lit delta] ->
        let emit () : S =
            genFSharpPrivateFieldAddSmiUnchecked ctx false arr index delta
        Some(emit ())
    | _ -> None

let private emitEffectOnly_fsharp_private_field_set_smi (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; Lit index; value] ->
        let emit () : S =
            genFSharpFieldSetSmi ctx "fsharp_private_set_smi" false false arr index value
        Some(emit ())
    | _ -> None

let private emitEffectOnly_fsharp_array_set (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; index; value] ->
        let emit () : S =
            Instr(genFSharpArraySetRaw ctx arr index value false)
        Some(emit ())
    | _ -> None

let private emitEffectOnly_fsharp_byte_array_set_u8 (a: InlineEmitArgs) : S option =
    let ctx = a.Ctx
    match a.Args with
    | [arr; index; value] ->
        let emit () : S =
            Instr(genFSharpByteArraySetU8 ctx arr index value false)
        Some(emit ())
    | _ -> None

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
          Emit = emit_fsharp_array_set
          EmitEffectOnly = emitEffectOnly_fsharp_array_set
          IsInlineOnly = (function [_; _; _] -> true | _ -> false)
          NeverSafepoints = true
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
