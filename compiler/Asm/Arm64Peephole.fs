/// Shared freestanding à la carte ARM64 Peephole & Idiom-Fusion Optimizer
/// (`Rbt.Compiler.Core.Arm64Peephole`).
///
/// 100% freestanding (#if RBT -warnaserror clean, zero JS/F# frontend deps, zero BCL collections).
/// Directly usable by:
///   1. F# ARM64 (`StructuredAsm` / `rbt-os` M1),
///   2. LLVM bitcode -> ARM64 (`Rbt.Compiler.Llvm.LlvmCodeGen`),
///   3. `rbt-os` x86_64->ARM64 DBT (`lib/dbt/X64Tier2Ssa.fs`) — replacing duplicate
///      Step-6 idiom-fusion code with one verified shared module!
///
/// Encapsulates all reusable ARM64 idiom rules:
///   - Shifted/rotated register ALU (`ADD/SUB/AND/ORR/EOR d, a, b, LSL/LSR/ASR/ROR #k`)
///   - 3-insn DBT SHA-256 chain (`MOV + ROR/LSR/LSL + EOR/ADD` -> single shifted/rotated op)
///   - `BIC` / `ORN` / `EON` (`MVN + AND/ORR/EOR` and `MOV + MVN + AND` -> single op)
///   - `MADD` / `MSUB` (`MUL + ADD/SUB` -> single fused multiply-add/sub)
///   - `CSEL` branchless select helper (`tryFuseCsel`)
///   - `TBZ` / `TBNZ` (`TST #(1<<b) + B.EQ/B.NE` -> single bit-test branch)
///   - `CBZ` / `CBNZ` (`CMP #0 / TST r, r + B.EQ/B.NE` -> single compare-zero branch)
///   - `LDP` / `STP` adjacent 64-bit GPR & FP load/store pairing (offset & negative LDUR/STUR)
///   - 3-address `MOV + ALU` and `MOV + Shift/Rotate` fusion
///   - Redundant self-`MOV x, x` / `ADD x, x, #0` & redundant `UXTW`/`UXTB`/`UXTH`/`SXTW` elimination
///   - Exact internal PC-relative branch remapping so shrinking basic blocks with internal
///     short branches preserves 100% bit-exact branch targets!
module Rbt.Compiler.Core.Arm64Peephole

open Js.Asm.Arm64Asm

// ============================================================================
// Telemetry & Configuration
// ============================================================================

type PeepholeStats =
    { mutable ShiftedAluFused: int
      mutable BicFused: int
      mutable MaddMsubFused: int
      mutable TbzCbzFused: int
      mutable LdpStpPaired: int
      mutable MovAluFused: int
      mutable RedundantMovExtElided: int
      mutable CselEmitted: int }

let createStats () : PeepholeStats =
    { ShiftedAluFused = 0
      BicFused = 0
      MaddMsubFused = 0
      TbzCbzFused = 0
      LdpStpPaired = 0
      MovAluFused = 0
      RedundantMovExtElided = 0
      CselEmitted = 0 }

let totalFusions (s: PeepholeStats) : int =
    s.ShiftedAluFused + s.BicFused + s.MaddMsubFused + s.TbzCbzFused
    + s.LdpStpPaired + s.MovAluFused + s.RedundantMovExtElided + s.CselEmitted

type PeepholeConfig =
    { EnableShiftedAlu: bool
      EnableBic: bool
      EnableMaddMsub: bool
      EnableTbzCbz: bool
      EnableLdpStp: bool
      EnableMovFusion: bool
      EnableRedundantElim: bool
      /// True when flags are guaranteed dead after every fused TST/CMP+B.cond sequence
      /// (always true in IMasm/StructuredAsm/LlvmCodeGen; pass false if caller preserves NZCV).
      FlagsDeadAfterBranch: bool
      /// Maximum peephole fixpoint passes over a word sequence.
      MaxPasses: int }

let defaultConfig : PeepholeConfig =
    { EnableShiftedAlu = true
      EnableBic = true
      EnableMaddMsub = true
      EnableTbzCbz = true
      EnableLdpStp = true
      EnableMovFusion = true
      EnableRedundantElim = true
      FlagsDeadAfterBranch = true
      MaxPasses = 3 }

// ============================================================================
// Exact AArch64 Instruction Word Decoders (Mirroring Js.Asm.Arm64Asm)
// ============================================================================

let inline private is64Bit (w: uint32) : bool = (w &&& 0x80000000u) <> 0u
let inline private rdOf (w: uint32) : int = int (w &&& 31u)
let inline private rnOf (w: uint32) : int = int ((w >>> 5) &&& 31u)
let inline private rmOf (w: uint32) : int = int ((w >>> 16) &&& 31u)
let inline private raOf (w: uint32) : int = int ((w >>> 10) &&& 31u)

let inline private sext9 (v: uint32) : int =
    let s = int (v &&& 0x1FFu)
    if (s &&& 0x100) <> 0 then s ||| (-512) else s

[<Struct>]
type private DecShift =
    | ShNone
    | ShImm of is64: bool * rd: int * rn: int * kind: Shift * amt: int

/// Decode `LSL/LSR/ASR/ROR Rd, Rn, #imm` (immediate shifts/rotates).
let private decodeShiftImm (w: uint32) : DecShift =
    let rd = rdOf w
    let rn = rnOf w
    if rd = 31 || rn = 31 then ShNone
    // LSR 64-bit: UBFM Xd, Xn, #immr, #63
    elif (w &&& 0xFFC0FC00u) = 0xD340FC00u then
        let amt = int ((w >>> 16) &&& 63u)
        if amt > 0 then ShImm(true, rd, rn, Shift.LSR, amt) else ShNone
    // LSR 32-bit: UBFM Wd, Wn, #immr, #31
    elif (w &&& 0xFFC0FC00u) = 0x53007C00u then
        let amt = int ((w >>> 16) &&& 31u)
        if amt > 0 then ShImm(false, rd, rn, Shift.LSR, amt) else ShNone
    // ASR 64-bit: SBFM Xd, Xn, #immr, #63
    elif (w &&& 0xFFC0FC00u) = 0x9340FC00u then
        let amt = int ((w >>> 16) &&& 63u)
        if amt > 0 then ShImm(true, rd, rn, Shift.ASR, amt) else ShNone
    // ASR 32-bit: SBFM Wd, Wn, #immr, #31
    elif (w &&& 0xFFC0FC00u) = 0x13007C00u then
        let amt = int ((w >>> 16) &&& 31u)
        if amt > 0 then ShImm(false, rd, rn, Shift.ASR, amt) else ShNone
    // LSL 64-bit: UBFM Xd, Xn, #(64-s), #(63-s)
    elif (w &&& 0xFFC00000u) = 0xD3400000u then
        let immr = int ((w >>> 16) &&& 63u)
        let imms = int ((w >>> 10) &&& 63u)
        if imms < 63 && imms + 1 = immr then ShImm(true, rd, rn, Shift.LSL, 64 - immr)
        else ShNone
    // LSL 32-bit: UBFM Wd, Wn, #(32-s), #(31-s)
    elif (w &&& 0xFFC00000u) = 0x53000000u then
        let immr = int ((w >>> 16) &&& 31u)
        let imms = int ((w >>> 10) &&& 31u)
        if imms < 31 && imms + 1 = immr then ShImm(false, rd, rn, Shift.LSL, 32 - immr)
        else ShNone
    // ROR 64-bit: EXTR Xd, Xn, Xn, #s
    elif (w &&& 0xFFE00000u) = 0x93C00000u && rn = rmOf w then
        let amt = int ((w >>> 10) &&& 63u)
        if amt > 0 then ShImm(true, rd, rn, Shift.ROR, amt) else ShNone
    // ROR 32-bit: EXTR Wd, Wn, Wn, #s
    elif (w &&& 0xFFE00000u) = 0x13800000u && rn = rmOf w then
        let amt = int ((w >>> 10) &&& 31u)
        if amt > 0 then ShImm(false, rd, rn, Shift.ROR, amt) else ShNone
    else ShNone

type AluRegKind =
    | AluNone = 0
    | AluAdd = 1
    | AluSub = 2
    | AluAnd = 3
    | AluOrr = 4
    | AluEor = 5

/// Decode unshifted 3-register non-flag-setting `ADD/SUB/AND/ORR/EOR Rd, Rn, Rm`.
let private decodeUnshiftedAlu (w: uint32) : struct (AluRegKind * bool * int * int * int) =
    let is64 = is64Bit w
    let rd = rdOf w
    let rn = rnOf w
    let rm = rmOf w
    if rd = 31 || rn = 31 || rm = 31 then struct (AluRegKind.AluNone, false, 0, 0, 0)
    else
        let m = w &&& 0x7FE0FC00u
        if m = 0x0B000000u then struct (AluRegKind.AluAdd, is64, rd, rn, rm)
        elif m = 0x4B000000u then struct (AluRegKind.AluSub, is64, rd, rn, rm)
        elif m = 0x0A000000u then struct (AluRegKind.AluAnd, is64, rd, rn, rm)
        elif m = 0x2A000000u then struct (AluRegKind.AluOrr, is64, rd, rn, rm)
        elif m = 0x4A000000u then struct (AluRegKind.AluEor, is64, rd, rn, rm)
        else struct (AluRegKind.AluNone, false, 0, 0, 0)

let private encodeShiftedAlu (kind: AluRegKind) (is64: bool) (rd: int) (rn: int) (rm: int) (sh: Shift) (amt: int) : uint32 voption =
    match kind with
    | AluRegKind.AluAdd when sh <> Shift.ROR -> ValueSome (addRegS is64 rd rn rm sh amt)
    | AluRegKind.AluSub when sh <> Shift.ROR -> ValueSome (subRegS is64 rd rn rm sh amt)
    | AluRegKind.AluAnd -> ValueSome (andRegS is64 rd rn rm sh amt)
    | AluRegKind.AluOrr -> ValueSome (orrRegS is64 rd rn rm sh amt)
    | AluRegKind.AluEor -> ValueSome (eorRegS is64 rd rn rm sh amt)
    | _ -> ValueNone

/// Decode `MOV Rd, Rm` (`ORR Rd, XZR, Rm, LSL #0`).
let private tryDecodeMovReg (w: uint32) : struct (bool * int * int) voption =
    if (w &&& 0x7FE0FFE0u) = 0x2A0003E0u then
        let rd = rdOf w
        let rm = rmOf w
        if rd <> 31 && rm <> 31 then ValueSome (struct (is64Bit w, rd, rm))
        else ValueNone
    else ValueNone

/// Decode `MVN Rd, Rm` (`ORN Rd, XZR, Rm, LSL #0`).
let private tryDecodeMvnReg (w: uint32) : struct (bool * int * int) voption =
    if (w &&& 0x7FE0FFE0u) = 0x2A2003E0u then
        let rd = rdOf w
        let rm = rmOf w
        if rd <> 31 && rm <> 31 then ValueSome (struct (is64Bit w, rd, rm))
        else ValueNone
    else ValueNone

/// Decode `MUL Rd, Rn, Rm` (`MADD Rd, Rn, Rm, XZR`).
let private tryDecodeMul (w: uint32) : struct (bool * int * int * int) voption =
    if (w &&& 0x7FE0FC00u) = 0x1B007C00u then
        let rd = rdOf w
        let rn = rnOf w
        let rm = rmOf w
        if rd <> 31 && rn <> 31 && rm <> 31 then ValueSome (struct (is64Bit w, rd, rn, rm))
        else ValueNone
    else ValueNone

/// Decode `TST Rn, #(1ULL <<< bit)` (`ANDS XZR, Rn, #bitmask` where mask is a single power-of-2 bit).
/// Returns `ValueSome (rn, bitIndex)` (bitIndex in 0..63 for 64-bit, 0..31 for 32-bit).
let tryDecodeSingleBitTst (w: uint32) : struct (int * int) voption =
    if (w &&& 0x7F80001Fu) = 0x7200001Fu then
        let is64 = is64Bit w
        let nbit = int ((w >>> 22) &&& 1u)
        let immr = int ((w >>> 16) &&& 63u)
        let imms = int ((w >>> 10) &&& 63u)
        let rn = rnOf w
        if rn = 31 then ValueNone
        elif is64 && nbit = 1 && imms = 0 then
            let bit = (64 - immr) &&& 63
            ValueSome (struct (rn, bit))
        elif (not is64) && nbit = 0 && imms = 0 && immr < 32 then
            let bit = (32 - immr) &&& 31
            ValueSome (struct (rn, bit))
        else ValueNone
    else ValueNone

/// Decode `CMP Rn, #0` (`SUBS XZR, Rn, #0`) or `TST Rn, Rn` (`ANDS XZR, Rn, Rn, LSL #0`).
/// Returns `ValueSome (is64, rn)`.
let private tryDecodeCmpZero (w: uint32) : struct (bool * int) voption =
    // SUBS XZR, Rn, #0 (non-SP: rn <> 31)
    if (w &&& 0x7FFFFC1Fu) = 0x7100001Fu then
        let rn = rnOf w
        if rn <> 31 then ValueSome (struct (is64Bit w, rn)) else ValueNone
    // ANDS XZR, Rn, Rn, LSL #0
    elif (w &&& 0x7FE0FC1Fu) = 0x6A00001Fu then
        let rn = rnOf w
        let rm = rmOf w
        if rn = rm && rn <> 31 then ValueSome (struct (is64Bit w, rn)) else ValueNone
    else ValueNone

/// Decode `B.EQ #off` or `B.NE #off`. Returns `ValueSome (isEq, byteOff)`.
let private tryDecodeBCondEqNe (w: uint32) : struct (bool * int) voption =
    if (w &&& 0xFF000010u) = 0x54000000u then
        let cond = int (w &&& 15u)
        if cond = int Cond.EQ || cond = int Cond.NE then
            ValueSome (struct (cond = int Cond.EQ, getPcRelOffset w))
        else ValueNone
    else ValueNone

[<Struct>]
type private LdSt64Info =
    { IsLoad: bool
      IsFp: bool
      Rt: int
      Rn: int
      Offset: int }

/// Decode 64-bit GPR (`LDR/STR/LDUR/STUR Xt, [Xn, #off]`) or 64-bit FP (`LDR/STR/LDUR/STUR Dt, [Xn, #off]`).
let private tryDecodeLdSt64 (w: uint32) : LdSt64Info voption =
    let rt = rdOf w
    let rn = rnOf w
    let hi10 = w &&& 0xFFC00000u
    // Unsigned scaled offset (GPR 64-bit / FP 64-bit)
    if hi10 = 0xF9400000u && rt <> 31 then
        ValueSome { IsLoad = true; IsFp = false; Rt = rt; Rn = rn; Offset = int ((w >>> 10) &&& 0xFFFu) * 8 }
    elif hi10 = 0xF9000000u && rt <> 31 then
        ValueSome { IsLoad = false; IsFp = false; Rt = rt; Rn = rn; Offset = int ((w >>> 10) &&& 0xFFFu) * 8 }
    elif hi10 = 0xFD400000u then
        ValueSome { IsLoad = true; IsFp = true; Rt = rt; Rn = rn; Offset = int ((w >>> 10) &&& 0xFFFu) * 8 }
    elif hi10 = 0xFD000000u then
        ValueSome { IsLoad = false; IsFp = true; Rt = rt; Rn = rn; Offset = int ((w >>> 10) &&& 0xFFFu) * 8 }
    else
        // Unscaled signed 9-bit offset (LDUR/STUR)
        let mUn = w &&& 0xFFE00C00u
        if mUn = 0xF8400000u && rt <> 31 then
            ValueSome { IsLoad = true; IsFp = false; Rt = rt; Rn = rn; Offset = sext9 ((w >>> 12) &&& 0x1FFu) }
        elif mUn = 0xF8000000u && rt <> 31 then
            ValueSome { IsLoad = false; IsFp = false; Rt = rt; Rn = rn; Offset = sext9 ((w >>> 12) &&& 0x1FFu) }
        elif mUn = 0xFC400000u then
            ValueSome { IsLoad = true; IsFp = true; Rt = rt; Rn = rn; Offset = sext9 ((w >>> 12) &&& 0x1FFu) }
        elif mUn = 0xFC000000u then
            ValueSome { IsLoad = false; IsFp = true; Rt = rt; Rn = rn; Offset = sext9 ((w >>> 12) &&& 0x1FFu) }
        else ValueNone

/// True when `w` is an instruction that writes 32-bit `Wd` (implicitly zero-extending bits 32..63 to 0!).
let private writesZeroExtended32 (w: uint32) (reg: int) : bool =
    if reg = 31 || rdOf w <> reg then false
    else
        // 32-bit data processing (non-flag or flag) writing Wd: bit 31 = 0
        if is64Bit w then false
        else
            let op0 = (w >>> 24) &&& 0x1Fu
            // ADD/SUB imm/reg, AND/ORR/EOR/BIC imm/reg, MOVZ/MOVN/MOVK, UBFM/SBFM/EXTR, MADD/MUL, UDIV/SDIV, CSEL/CSET
            if (w &&& 0x1F000000u) = 0x11000000u then true // ADD/SUB imm W
            elif (w &&& 0x1F200000u) = 0x0B000000u then true // ADD/SUB reg W
            elif (w &&& 0x1F000000u) = 0x0A000000u then true // Logical reg W (MOV W, AND/ORR/EOR/BIC)
            elif (w &&& 0x1F800000u) = 0x12000000u then true // Logical imm W
            elif (w &&& 0x1F800000u) = 0x12800000u then true // MOVZ/MOVN/MOVK W
            elif (w &&& 0x1F800000u) = 0x13000000u then true // UBFM/SBFM/BFM/EXTR W
            elif (w &&& 0x1F000000u) = 0x1B000000u then true // MADD/MSUB/MUL W
            elif (w &&& 0x1FE00000u) = 0x1AC00000u then true // UDIV/SDIV/LSLV/LSRV/ASRV/RORV W
            elif (w &&& 0x1FE00000u) = 0x1A800000u then true // CSEL/CSINC/CSINV/CSNEG W
            elif (w &&& 0xFFC00000u) = 0xB9400000u then true // LDR W, [Xn, #uimm]
            elif (w &&& 0xFFC00000u) = 0x39400000u then true // LDRB W, [Xn, #uimm]
            elif (w &&& 0xFFC00000u) = 0x79400000u then true // LDRH W, [Xn, #uimm]
            else ignore op0; false

// ============================================================================
// À La Carte Idiom Combinators (Directly Callable from DBT / Llvm / LowCodeGen!)
// ============================================================================

/// Try fusing `shiftWord` (`LSL/LSR/ASR/ROR rt, rs, #k`) + `aluWord` (`ADD/SUB/AND/ORR/EOR rd, rn, rt`).
/// Sound whenever `rt = rd` (overwritten by the fused op) OR `rtDeadAfter` is true!
let tryFuseShiftAlu (shiftWord: uint32) (aluWord: uint32) (rtDeadAfter: bool) : uint32 voption =
    match decodeShiftImm shiftWord with
    | ShImm (sh64, rt, rs, shKind, shAmt) ->
        let struct (aluKind, alu64, rd, rn, rm) = decodeUnshiftedAlu aluWord
        if aluKind <> AluRegKind.AluNone && sh64 = alu64 && (rt = rd || rtDeadAfter) then
            if rm = rt && rn <> rt then
                encodeShiftedAlu aluKind alu64 rd rn rs shKind shAmt
            elif rn = rt && rm <> rt && aluKind <> AluRegKind.AluSub then
                // Commutative ops (`ADD/AND/ORR/EOR`) can swap operand order so shifted reg is Rm!
                encodeShiftedAlu aluKind alu64 rd rm rs shKind shAmt
            elif rn = rt && rm = rt then
                // `ADD rd, rt, rt` with `rt = rs << k` cannot drop `rt` unless `rs` is shifted on both sides
                ValueNone
            else ValueNone
        else ValueNone
    | ShNone -> ValueNone

/// Try fusing 3-instruction DBT SHA-256 chain:
/// `MOV rt, rs; ROR/LSR/LSL/ASR rt, rt, #k; EOR/ADD/SUB/AND/ORR rd, rd, rt`
/// into a SINGLE shifted/rotated register instruction!
let tryFuseMovShiftAlu (movWord: uint32) (shiftWord: uint32) (aluWord: uint32) (rtDeadAfter: bool) : uint32 voption =
    match tryDecodeMovReg movWord, decodeShiftImm shiftWord with
    | ValueSome (struct (m64, rt, rs)), ShImm (sh64, sRd, sRn, shKind, shAmt) when m64 = sh64 && sRd = rt && sRn = rt ->
        let struct (aluKind, alu64, rd, rn, rm) = decodeUnshiftedAlu aluWord
        if aluKind <> AluRegKind.AluNone && alu64 = sh64 && (rt = rd || rtDeadAfter) then
            if rm = rt && rn <> rt then
                encodeShiftedAlu aluKind alu64 rd rn rs shKind shAmt
            elif rn = rt && rm <> rt && aluKind <> AluRegKind.AluSub then
                encodeShiftedAlu aluKind alu64 rd rm rs shKind shAmt
            else ValueNone
        else ValueNone
    | _ -> ValueNone

/// Try fusing `MVN rt, rs; AND/ORR/EOR rd, rn, rt` -> single `BIC/ORN/EON rd, rn, rs`!
let tryFuseBic (mvnWord: uint32) (aluWord: uint32) (rtDeadAfter: bool) : uint32 voption =
    match tryDecodeMvnReg mvnWord with
    | ValueSome (struct (m64, rt, rs)) ->
        let struct (aluKind, alu64, rd, rn, rm) = decodeUnshiftedAlu aluWord
        if m64 = alu64 && (rt = rd || rtDeadAfter) then
            let other =
                if rm = rt && rn <> rt then rn
                elif rn = rt && rm <> rt then rm
                else -1
            if other >= 0 then
                match aluKind with
                | AluRegKind.AluAnd -> ValueSome (bicReg alu64 rd other rs)
                | AluRegKind.AluOrr -> ValueSome (ornRegS alu64 rd other rs Shift.LSL 0)
                | AluRegKind.AluEor -> ValueSome (eonRegS alu64 rd other rs Shift.LSL 0)
                | _ -> ValueNone
            else ValueNone
        else ValueNone
    | ValueNone -> ValueNone

/// Try fusing 3-instruction DBT `MOV rt, rs; MVN rt, rt; AND rd, rd, rt` -> single `BIC rd, rd, rs`!
let tryFuseMovMvnAnd (movWord: uint32) (mvnWord: uint32) (aluWord: uint32) (rtDeadAfter: bool) : uint32 voption =
    match tryDecodeMovReg movWord, tryDecodeMvnReg mvnWord with
    | ValueSome (struct (m64, rt, rs)), ValueSome (struct (n64, nRd, nRm)) when m64 = n64 && nRd = rt && nRm = rt ->
        tryFuseBic (mvnReg m64 rt rs) aluWord rtDeadAfter
    | _ -> ValueNone

/// Try fusing `MUL rt, ra, rb; ADD/SUB rd, rn, rt` -> single `MADD/MSUB rd, ra, rb, rn`!
let tryFuseMaddMsub (mulWord: uint32) (addSubWord: uint32) (rtDeadAfter: bool) : uint32 voption =
    match tryDecodeMul mulWord with
    | ValueSome (struct (m64, rt, ra, rb)) ->
        let struct (aluKind, alu64, rd, rn, rm) = decodeUnshiftedAlu addSubWord
        if m64 = alu64 && (rt = rd || rtDeadAfter) then
            match aluKind with
            | AluRegKind.AluAdd ->
                if rm = rt && rn <> rt then ValueSome (madd alu64 rd ra rb rn)
                elif rn = rt && rm <> rt then ValueSome (madd alu64 rd ra rb rm)
                else ValueNone
            | AluRegKind.AluSub ->
                // `SUB rd, rn, rt` where `rt = ra * rb` => `rn - ra * rb` = `MSUB rd, ra, rb, rn`!
                if rm = rt && rn <> rt then ValueSome (msub alu64 rd ra rb rn)
                else ValueNone
            | _ -> ValueNone
        else ValueNone
    | ValueNone -> ValueNone

/// Try fusing `MOV rd, rs; ALU rd, rd, rx` -> single 3-address `ALU rd, rs, rx` (or `ALU rd, rx, rs`).
let tryFuseMovAlu (movWord: uint32) (aluWord: uint32) : uint32 voption =
    match tryDecodeMovReg movWord with
    | ValueSome (struct (m64, rd, rs)) ->
        let struct (aluKind, alu64, ard, arn, arm) = decodeUnshiftedAlu aluWord
        if aluKind <> AluRegKind.AluNone && m64 = alu64 && ard = rd then
            if arn = rd && arm <> rd then
                encodeShiftedAlu aluKind alu64 rd rs arm Shift.LSL 0
            elif arm = rd && arn <> rd then
                encodeShiftedAlu aluKind alu64 rd arn rs Shift.LSL 0
            else ValueNone
        else ValueNone
    | ValueNone -> ValueNone

/// Try fusing `MOV rd, rs; LSL/LSR/ASR/ROR rd, rd, #k` -> single 3-address shift/rotate!
let tryFuseMovShift (movWord: uint32) (shiftWord: uint32) : uint32 voption =
    match tryDecodeMovReg movWord, decodeShiftImm shiftWord with
    | ValueSome (struct (m64, rd, rs)), ShImm (s64, srd, srn, shKind, shAmt) when m64 = s64 && srd = rd && srn = rd ->
        match shKind with
        | Shift.LSL -> ValueSome (lslImm s64 rd rs shAmt)
        | Shift.LSR -> ValueSome (lsrImm s64 rd rs shAmt)
        | Shift.ASR -> ValueSome (asrImm s64 rd rs shAmt)
        | Shift.ROR -> ValueSome (rorImm s64 rd rs shAmt)
        | _ -> ValueNone
    | _ -> ValueNone

/// Try fusing `TST rn, #(1<<b); B.EQ/B.NE #off` -> single `TBZ/TBNZ rn, #b, #(off+4)` (relative to TST PC!).
/// Note: because `B.cond` sat at `pc + 4`, its target is `(pc + 4) + off`, so relative to `pc` the offset is `off + 4`
/// (if `off >= 0`, wait: `target = (pc + 4) + off`, so `target - pc = off + 4` — and for internal targets within a
/// shrinking block our remapper recomputes exact offsets after shrinking!).
let tryFuseTbz (tstWord: uint32) (bcondWord: uint32) : uint32 voption =
    match tryDecodeSingleBitTst tstWord, tryDecodeBCondEqNe bcondWord with
    | ValueSome (struct (rn, bit)), ValueSome (struct (isEq, bOff)) ->
        let newOff = bOff + 4
        if (newOff &&& 3) = 0 && fitsSigned 16 (int64 newOff) then
            ValueSome (if isEq then tbz rn bit newOff else tbnz rn bit newOff)
        else ValueNone
    | _ -> ValueNone

/// Try fusing `CMP rn, #0` (or `TST rn, rn`) + `B.EQ/B.NE #off` -> single `CBZ/CBNZ rn, #(off+4)`!
let tryFuseCbz (cmpWord: uint32) (bcondWord: uint32) : uint32 voption =
    match tryDecodeCmpZero cmpWord, tryDecodeBCondEqNe bcondWord with
    | ValueSome (struct (is64, rn)), ValueSome (struct (isEq, bOff)) ->
        let newOff = bOff + 4
        if (newOff &&& 3) = 0 && fitsSigned 21 (int64 newOff) then
            ValueSome (if isEq then cbz is64 rn newOff else cbnz is64 rn newOff)
        else ValueNone
    | _ -> ValueNone

/// Try pairing two adjacent 64-bit GPR or FP loads/stores into a single `LDP` / `STP`!
/// Handles both ascending (`[rn, #off]` then `[rn, #off+8]`) and descending (`[rn, #off+8]` then `[rn, #off]`),
/// including negative frame offsets (`LDUR`/`STUR [FP, #-16]` + `[FP, #-8]`).
let tryPairLdSt (w0: uint32) (w1: uint32) : uint32 voption =
    match tryDecodeLdSt64 w0, tryDecodeLdSt64 w1 with
    | ValueSome a, ValueSome b when a.IsLoad = b.IsLoad && a.IsFp = b.IsFp && a.Rn = b.Rn ->
        let okOff (o: int) = (o &&& 7) = 0 && o >= -512 && o <= 504
        if b.Offset = a.Offset + 8 && okOff a.Offset then
            // Ascending order: a at off, b at off+8
            if a.IsLoad then
                // LDP requires rt1 <> rt2, and first load must not have clobbered base Rn
                if a.Rt <> b.Rt && (a.IsFp || a.Rt <> a.Rn) then
                    ValueSome (if a.IsFp then ldpD PairMode.Offset a.Rt b.Rt a.Rn a.Offset else ldpX PairMode.Offset a.Rt b.Rt a.Rn a.Offset)
                else ValueNone
            else
                ValueSome (if a.IsFp then stpD PairMode.Offset a.Rt b.Rt a.Rn a.Offset else stpX PairMode.Offset a.Rt b.Rt a.Rn a.Offset)
        elif a.Offset = b.Offset + 8 && okOff b.Offset then
            // Descending order: a at off+8, b at off
            if a.IsLoad then
                if a.Rt <> b.Rt && (a.IsFp || a.Rt <> a.Rn) then
                    ValueSome (if a.IsFp then ldpD PairMode.Offset b.Rt a.Rt a.Rn b.Offset else ldpX PairMode.Offset b.Rt a.Rt a.Rn b.Offset)
                else ValueNone
            else
                ValueSome (if a.IsFp then stpD PairMode.Offset b.Rt a.Rt a.Rn b.Offset else stpX PairMode.Offset b.Rt a.Rt a.Rn b.Offset)
        else ValueNone
    | _ -> ValueNone

/// Branchless `CSEL` combinator: emit `CSEL rd, rTrue, rFalse, cond` (zero branches!).
let emitCsel (is64: bool) (rd: int) (rTrue: int) (rFalse: int) (cond: Cond) (statsOpt: PeepholeStats voption) : uint32 =
    match statsOpt with
    | ValueSome s -> s.CselEmitted <- s.CselEmitted + 1
    | ValueNone -> ()
    csel is64 rd rTrue rFalse cond

// ============================================================================
// Block-Level Word & Byte Peephole Optimizer (With Exact Branch Remapping!)
// ============================================================================

/// Check if an instruction word is a redundant no-op move (`MOV Xr, Xr` or `ADD Xr, Xr, #0` non-SP).
let private isRedundantSelfMove (w: uint32) : bool =
    match tryDecodeMovReg w with
    | ValueSome (struct (true, rd, rm)) when rd = rm -> true
    | _ ->
        // ADD Xd, Xd, #0 (64-bit, non-SP: rd <> 31)
        if (w &&& 0xFFFFFC00u) = 0x91000000u then
            let rd = rdOf w
            let rn = rnOf w
            rd = rn && rd <> 31
        else false

/// Check if `w1` is a redundant zero/sign extension immediately following `w0`.
let private isRedundantExtAfter (w0: uint32) (w1: uint32) : bool =
    // UXTW Xd, Wd (= MOV Wd, Wd) right after any 32-bit Wd-producing instruction
    match tryDecodeMovReg w1 with
    | ValueSome (struct (false, rd, rm)) when rd = rm && writesZeroExtended32 w0 rd -> true
    | _ ->
        // UXTB Wd, Wd (0x53001C00) immediately after LDRB Wd, [Xn, #uimm] (0x39400000)
        if (w1 &&& 0xFFFFFC00u) = 0x53001C00u && rdOf w1 = rnOf w1 && rdOf w1 <> 31 then
            let r = rdOf w1
            ((w0 &&& 0xFFC00000u) = 0x39400000u && rdOf w0 = r)
            || (w0 = w1) // duplicate UXTB
        // UXTH Wd, Wd (0x53003C00) immediately after LDRH Wd, [Xn, #uimm] (0x79400000)
        elif (w1 &&& 0xFFFFFC00u) = 0x53003C00u && rdOf w1 = rnOf w1 && rdOf w1 <> 31 then
            let r = rdOf w1
            ((w0 &&& 0xFFC00000u) = 0x79400000u && rdOf w0 = r)
            || (w0 = w1) // duplicate UXTH
        // Duplicate SXTW Xd, Wd (0x93407C00)
        elif (w1 &&& 0xFFFFFC00u) = 0x93407C00u && rdOf w1 = rnOf w1 && rdOf w1 <> 31 && w0 = w1 then
            true
        else false

/// Single peephole pass over an array of ARM64 instruction words, preserving all internal
/// PC-relative branch targets (`B`, `BL`, `B.cond`, `CBZ/CBNZ`, `TBZ/TBNZ`, `ADR`)!
/// Any instruction targeted by an internal PC-relative branch is marked as a branch-target
/// barrier so fusions NEVER merge across a jump landing pad!
/// `isDeadAfter idx reg`: optional liveness oracle returning true if `reg` is provably dead
/// immediately after instruction index `idx` (pass `fun _ _ -> false` when unknown; fusions
/// where `rt = rd` remain 100% sound even without liveness!).
let private runOnce
    (cfg: PeepholeConfig)
    (isDeadAfter: int -> int -> bool)
    (statsOpt: PeepholeStats voption)
    (words: uint32[]) : uint32[] * bool =
    let n = words.Length
    if n = 0 then words, false
    else
        // 1. Scan PC-relative instructions:
        //    - If any PC-rel instruction targets OUTSIDE [0..n], abort shrinking (keep intact!)
        //      so external branch offsets are never invalidated.
        //    - Mark every internal target index in `isBranchTarget` so no fusion crosses a label!
        let isBranchTarget = Array.zeroCreate<byte> (n + 1)
        let origTarget = Array.create n -1
        let mutable hasExternalPcRel = false
        let mutable k = 0
        while k < n && not hasExternalPcRel do
            let w = words.[k]
            match classifyPcRel w with
            | NotPcRel -> ()
            | _ ->
                let byteOff = getPcRelOffset w
                if (byteOff &&& 3) <> 0 then
                    hasExternalPcRel <- true
                else
                    let tgtIdx = k + (byteOff / 4)
                    if tgtIdx < 0 || tgtIdx > n then
                        hasExternalPcRel <- true
                    else
                        origTarget.[k] <- tgtIdx
                        isBranchTarget.[tgtIdx] <- 1uy
            k <- k + 1

        if hasExternalPcRel then
            words, false
        else
            let out = Array.zeroCreate<uint32> n
            let outOrigPcRelIdx = Array.create n -1
            // Maps every original word index `0..n` to its new output word index `0..outLen`
            let oldToNew = Array.create (n + 1) -1
            let mutable outLen = 0
            let mutable i = 0
            let mutable changed = false

            let inline bump (f: PeepholeStats -> unit) =
                match statsOpt with
                | ValueSome s -> f s
                | ValueNone -> ()

            while i < n do
                oldToNew.[i] <- outLen
                let w0 = words.[i]
                let mutable matched = false

                // Rule 0: Redundant self-MOV / ADD #0 elimination
                if not matched && cfg.EnableRedundantElim && isRedundantSelfMove w0 then
                    bump (fun s -> s.RedundantMovExtElided <- s.RedundantMovExtElided + 1)
                    changed <- true
                    i <- i + 1
                    matched <- true

                // Rule 1: Redundant UXTW/UXTB/UXTH/SXTW after preceding emitted instruction
                if not matched && cfg.EnableRedundantElim && outLen > 0 && isBranchTarget.[i] = 0uy
                   && isRedundantExtAfter out.[outLen - 1] w0 then
                    bump (fun s -> s.RedundantMovExtElided <- s.RedundantMovExtElided + 1)
                    changed <- true
                    i <- i + 1
                    matched <- true

                // 3-instruction rules (require i+1 and i+2 NOT to be branch targets!)
                if not matched && i + 2 < n && isBranchTarget.[i + 1] = 0uy && isBranchTarget.[i + 2] = 0uy then
                    let w1 = words.[i + 1]
                    let w2 = words.[i + 2]
                    // Rule 2: 3-insn DBT SHA-256 `MOV + Shift/Rot + EOR/ADD/SUB/AND/ORR`
                    if cfg.EnableShiftedAlu then
                        let rt = rdOf w0
                        match tryFuseMovShiftAlu w0 w1 w2 (isDeadAfter (i + 2) rt) with
                        | ValueSome fused ->
                            oldToNew.[i + 1] <- outLen
                            oldToNew.[i + 2] <- outLen
                            out.[outLen] <- fused
                            outLen <- outLen + 1
                            bump (fun s -> s.ShiftedAluFused <- s.ShiftedAluFused + 1)
                            changed <- true
                            i <- i + 3
                            matched <- true
                        | ValueNone -> ()
                    // Rule 3: 3-insn DBT `MOV + MVN + AND` -> `BIC`
                    if not matched && cfg.EnableBic then
                        let rt = rdOf w0
                        match tryFuseMovMvnAnd w0 w1 w2 (isDeadAfter (i + 2) rt) with
                        | ValueSome fused ->
                            oldToNew.[i + 1] <- outLen
                            oldToNew.[i + 2] <- outLen
                            out.[outLen] <- fused
                            outLen <- outLen + 1
                            bump (fun s -> s.BicFused <- s.BicFused + 1)
                            changed <- true
                            i <- i + 3
                            matched <- true
                        | ValueNone -> ()

                // 2-instruction rules (require i+1 NOT to be a branch target!)
                if not matched && i + 1 < n && isBranchTarget.[i + 1] = 0uy then
                    let w1 = words.[i + 1]

                    // Rule 4: `Shift/Rot + ADD/SUB/AND/ORR/EOR` -> Shifted-register ALU
                    if not matched && cfg.EnableShiftedAlu then
                        let rt = rdOf w0
                        match tryFuseShiftAlu w0 w1 (isDeadAfter (i + 1) rt) with
                        | ValueSome fused ->
                            oldToNew.[i + 1] <- outLen
                            out.[outLen] <- fused
                            outLen <- outLen + 1
                            bump (fun s -> s.ShiftedAluFused <- s.ShiftedAluFused + 1)
                            changed <- true
                            i <- i + 2
                            matched <- true
                        | ValueNone -> ()

                    // Rule 5: `MVN + AND/ORR/EOR` -> `BIC/ORN/EON`
                    if not matched && cfg.EnableBic then
                        let rt = rdOf w0
                        match tryFuseBic w0 w1 (isDeadAfter (i + 1) rt) with
                        | ValueSome fused ->
                            oldToNew.[i + 1] <- outLen
                            out.[outLen] <- fused
                            outLen <- outLen + 1
                            bump (fun s -> s.BicFused <- s.BicFused + 1)
                            changed <- true
                            i <- i + 2
                            matched <- true
                        | ValueNone -> ()

                    // Rule 6: `MUL + ADD/SUB` -> `MADD/MSUB`
                    if not matched && cfg.EnableMaddMsub then
                        let rt = rdOf w0
                        match tryFuseMaddMsub w0 w1 (isDeadAfter (i + 1) rt) with
                        | ValueSome fused ->
                            oldToNew.[i + 1] <- outLen
                            out.[outLen] <- fused
                            outLen <- outLen + 1
                            bump (fun s -> s.MaddMsubFused <- s.MaddMsubFused + 1)
                            changed <- true
                            i <- i + 2
                            matched <- true
                        | ValueNone -> ()

                    // Rule 7: `TST #(1<<b) + B.EQ/B.NE` -> `TBZ/TBNZ`
                    if not matched && cfg.EnableTbzCbz && cfg.FlagsDeadAfterBranch && origTarget.[i + 1] >= 0 then
                        match tryFuseTbz w0 w1 with
                        | ValueSome fused ->
                            oldToNew.[i + 1] <- outLen
                            out.[outLen] <- fused
                            outOrigPcRelIdx.[outLen] <- i + 1
                            outLen <- outLen + 1
                            bump (fun s -> s.TbzCbzFused <- s.TbzCbzFused + 1)
                            changed <- true
                            i <- i + 2
                            matched <- true
                        | ValueNone -> ()

                    // Rule 8: `CMP #0 / TST r, r + B.EQ/B.NE` -> `CBZ/CBNZ`
                    if not matched && cfg.EnableTbzCbz && cfg.FlagsDeadAfterBranch && origTarget.[i + 1] >= 0 then
                        match tryFuseCbz w0 w1 with
                        | ValueSome fused ->
                            oldToNew.[i + 1] <- outLen
                            out.[outLen] <- fused
                            outOrigPcRelIdx.[outLen] <- i + 1
                            outLen <- outLen + 1
                            bump (fun s -> s.TbzCbzFused <- s.TbzCbzFused + 1)
                            changed <- true
                            i <- i + 2
                            matched <- true
                        | ValueNone -> ()

                    // Rule 9: Adjacent `LDR/STR` (GPR or FP) -> `LDP/STP`
                    if not matched && cfg.EnableLdpStp then
                        match tryPairLdSt w0 w1 with
                        | ValueSome paired ->
                            oldToNew.[i + 1] <- outLen
                            out.[outLen] <- paired
                            outLen <- outLen + 1
                            bump (fun s -> s.LdpStpPaired <- s.LdpStpPaired + 1)
                            changed <- true
                            i <- i + 2
                            matched <- true
                        | ValueNone -> ()

                    // Rule 10: `MOV rd, rs; ALU rd, rd, rx` -> 3-address `ALU rd, rs, rx`
                    if not matched && cfg.EnableMovFusion then
                        match tryFuseMovAlu w0 w1 with
                        | ValueSome fused ->
                            oldToNew.[i + 1] <- outLen
                            out.[outLen] <- fused
                            outLen <- outLen + 1
                            bump (fun s -> s.MovAluFused <- s.MovAluFused + 1)
                            changed <- true
                            i <- i + 2
                            matched <- true
                        | ValueNone -> ()

                    // Rule 11: `MOV rd, rs; Shift/Rot rd, rd, #k` -> 3-address `Shift/Rot rd, rs, #k`
                    if not matched && cfg.EnableMovFusion then
                        match tryFuseMovShift w0 w1 with
                        | ValueSome fused ->
                            oldToNew.[i + 1] <- outLen
                            out.[outLen] <- fused
                            outLen <- outLen + 1
                            bump (fun s -> s.MovAluFused <- s.MovAluFused + 1)
                            changed <- true
                            i <- i + 2
                            matched <- true
                        | ValueNone -> ()

                if not matched then
                    out.[outLen] <- w0
                    if origTarget.[i] >= 0 then
                        outOrigPcRelIdx.[outLen] <- i
                    outLen <- outLen + 1
                    i <- i + 1

            oldToNew.[n] <- outLen

            if not changed then
                words, false
            else
                // Remap every internal PC-relative instruction to its exact new word offset!
                let mutable remapOk = true
                let mutable j = 0
                while remapOk && j < outLen do
                    let origIdx = outOrigPcRelIdx.[j]
                    if origIdx >= 0 then
                        let oldTgt = origTarget.[origIdx]
                        let newTgt = oldToNew.[oldTgt]
                        let newByteOff = (newTgt - j) * 4
                        let w = out.[j]
                        let canFit =
                            match classifyPcRel w with
                            | B | BL -> fitsSigned 28 (int64 newByteOff)
                            | BCond | CompareBranch -> fitsSigned 21 (int64 newByteOff)
                            | TestBranch -> fitsSigned 16 (int64 newByteOff)
                            | Adr -> fitsSigned 21 (int64 newByteOff)
                            | NotPcRel -> true
                        if canFit then
                            out.[j] <- setPcRelOffset w newByteOff
                        else
                            remapOk <- false
                    j <- j + 1

                if not remapOk then
                    words, false
                else
                    let result = Array.zeroCreate<uint32> outLen
                    let mutable m = 0
                    while m < outLen do
                        result.[m] <- out.[m]
                        m <- m + 1
                    result, true

/// Optimize an array of ARM64 instruction words with custom config, liveness oracle, and optional stats.
let optimizeWordsEx
    (cfg: PeepholeConfig)
    (isDeadAfter: int -> int -> bool)
    (statsOpt: PeepholeStats voption)
    (words: uint32[]) : uint32[] =
    let limit = if cfg.MaxPasses < 1 then 1 else cfg.MaxPasses
    let mutable cur = words
    let mutable pass = 0
    let mutable running = true
    while running && pass < limit do
        let next, ch = runOnce cfg isDeadAfter statsOpt cur
        cur <- next
        if not ch then running <- false
        pass <- pass + 1
    cur

/// Optimize an array of ARM64 instruction words with default config (no external liveness required).
let optimizeWords (words: uint32[]) : uint32[] =
    optimizeWordsEx defaultConfig (fun _ _ -> false) ValueNone words

/// Optimize an array of ARM64 instruction words, collecting `PeepholeStats`.
let optimizeWordsWithStats (stats: PeepholeStats) (words: uint32[]) : uint32[] =
    optimizeWordsEx defaultConfig (fun _ _ -> false) (ValueSome stats) words

/// Optimize a raw little-endian ARM64 machine-code byte slice (must be a multiple of 4 bytes).
let optimizeBytesEx (cfg: PeepholeConfig) (statsOpt: PeepholeStats voption) (bytes: byte[]) : byte[] =
    if bytes.Length < 8 || (bytes.Length &&& 3) <> 0 then bytes
    else
        let wc = bytes.Length / 4
        let words = Array.zeroCreate<uint32> wc
        let mutable i = 0
        while i < wc do
            words.[i] <- readWord bytes (i * 4)
            i <- i + 1
        let opt = optimizeWordsEx cfg (fun _ _ -> false) statsOpt words
        if opt.Length = wc then
            let mutable same = true
            let mutable j = 0
            while same && j < wc do
                if opt.[j] <> words.[j] then same <- false
                j <- j + 1
            if same then bytes else toBytesArray opt
        else
            toBytesArray opt

/// Optimize a raw little-endian ARM64 machine-code byte slice with default config.
let optimizeBytes (bytes: byte[]) : byte[] =
    optimizeBytesEx defaultConfig ValueNone bytes
