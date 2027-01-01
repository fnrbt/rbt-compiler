/// Big-Endian PowerPC (PPC64-BE & PPC32-BE) patch sites, instruction relocations,
/// and Big-Endian data relocation helpers.
module Js.Asm.PpcReloc

open Js.Asm.BackendInterface
module P = Js.Asm.PpcAsm

// ============================================================================
// Standard ELF PowerPC / PowerPC64 Relocation Types
// ============================================================================

module ElfRelocType =
    [<Literal>]
    let R_PPC_NONE = 0u
    [<Literal>]
    let R_PPC_ADDR32 = 1u
    [<Literal>]
    let R_PPC_ADDR16_LO = 4u
    [<Literal>]
    let R_PPC_ADDR16_HI = 5u
    [<Literal>]
    let R_PPC_ADDR16_HA = 6u
    [<Literal>]
    let R_PPC_REL24 = 10u
    [<Literal>]
    let R_PPC_REL14 = 11u
    [<Literal>]
    let R_PPC_REL32 = 26u
    [<Literal>]
    let R_PPC64_ADDR64 = 38u
    [<Literal>]
    let R_PPC64_TOC16_HA = 50u
    [<Literal>]
    let R_PPC64_TOC16_LO = 48u

// ============================================================================
// Range Limits
// ============================================================================

/// B-form (`bc`) signed 16-bit word-aligned offset: [-32768, +32764].
[<Literal>]
let ShortBranchMin = -32768L
[<Literal>]
let ShortBranchMax = 32764L

/// I-form (`b`/`bl`) signed 26-bit word-aligned offset: [-33554432, +33554428].
[<Literal>]
let LongBranchMin = -33554432L
[<Literal>]
let LongBranchMax = 33554428L

/// PC-relative `bcl 20,31,.+4; mflr; addis @ha; addi @l` signed 32-bit reach (relative to siteAddr + 8).
[<Literal>]
let LeaMin = -0x7FFF8000L
[<Literal>]
let LeaMax = 0x7FFF7FFFL

/// Split a signed 32-bit delta into PowerPC high-adjusted (`@ha`) and low signed (`@l`) 16-bit halves
/// such that `(int64 hi <<< 16) + int64 lo = delta`.
let inline splitHaLo (delta: int64) : int16 * int16 =
    if delta < LeaMin || delta > LeaMax then
        invalidArg "delta" (sprintf "PowerPC @ha/@l delta out of signed 32-bit range: %d" delta)
    let lo = int16 (delta &&& 0xFFFFL)
    let hi = int16 ((delta - int64 lo) >>> 16)
    hi, lo

let reaches (kind: SiteKind) (delta: int64) : bool =
    match kind with
    | ShortBranch | TinyBranch -> (delta &&& 3L) = 0L && delta >= ShortBranchMin && delta <= ShortBranchMax
    | LongBranch -> (delta &&& 3L) = 0L && delta >= LongBranchMin && delta <= LongBranchMax
    | AddressOf ->
        let adj = delta - 8L
        adj >= LeaMin && adj <= LeaMax
    | Imm64 -> true

// ============================================================================
// Instruction Patching & Readback (Big-Endian)
// ============================================================================

/// Patch an I-form (`b`/`bl`) instruction at `code.[idx..idx+3]` with `delta`.
let patchBranch24 (code: byte[]) (idx: int) (delta: int64) : unit =
    if (delta &&& 3L) <> 0L || delta < LongBranchMin || delta > LongBranchMax then
        invalidArg "delta" (sprintf "PpcReloc.patchBranch24: offset %d out of range" delta)
    let w = P.readWord code idx
    let op = w >>> 26
    if op <> 18u then
        invalidArg "code" (sprintf "PpcReloc.patchBranch24: expected I-form opcode 18 at %d, got %u (0x%08X)" idx op w)
    let patched = (w &&& 0xFC000003u) ||| (uint32 delta &&& 0x03FFFFFCu)
    P.writeWord code idx patched

/// Read the signed byte offset from an I-form (`b`/`bl`) instruction at `code.[idx..idx+3]`.
let readBranch24 (code: byte[]) (idx: int) : int64 =
    let w = P.readWord code idx
    let raw = int32 (w &&& 0x03FFFFFCu)
    // Sign-extend 26-bit field (bits 25..0)
    int64 ((raw <<< 6) >>> 6)

/// Patch a B-form (`bc`) instruction at `code.[idx..idx+3]` with `delta`.
let patchBranch14 (code: byte[]) (idx: int) (delta: int64) : unit =
    if (delta &&& 3L) <> 0L || delta < ShortBranchMin || delta > ShortBranchMax then
        invalidArg "delta" (sprintf "PpcReloc.patchBranch14: offset %d out of range" delta)
    let w = P.readWord code idx
    let op = w >>> 26
    if op <> 16u then
        invalidArg "code" (sprintf "PpcReloc.patchBranch14: expected B-form opcode 16 at %d, got %u (0x%08X)" idx op w)
    let patched = (w &&& 0xFFFF0003u) ||| (uint32 delta &&& 0xFFFCu)
    P.writeWord code idx patched

/// Read the signed byte offset from a B-form (`bc`) instruction at `code.[idx..idx+3]`.
let readBranch14 (code: byte[]) (idx: int) : int64 =
    let w = P.readWord code idx
    let raw = int32 (int16 (w &&& 0xFFFCu))
    int64 raw

/// Emit the 6-instruction (24-byte) PC-relative address sequence:
///   +0:  mflr  r0
///   +4:  bcl   20, 31, .+4   (LR := siteAddr + 8)
///   +8:  mflr  dst
///   +12: mtlr  r0
///   +16: addis dst, dst, hi_ha
///   +20: addi  dst, dst, lo
let emitLeaRelWords (dstGpr: int) : uint32[] =
    [| P.mflr P.Regs.SCR0
       P.bclGetPc ()
       P.mflr dstGpr
       P.mtlr P.Regs.SCR0
       P.addis dstGpr dstGpr 0
       P.addi dstGpr dstGpr 0 |]

/// Patch a 6-instruction `LeaRel` site starting at `code.[idx]` where `targetAddr - siteAddr = delta`.
let patchLeaRel (code: byte[]) (idx: int) (delta: int64) : unit =
    let adj = delta - 8L
    let hi, lo = splitHaLo adj
    let wAddis = P.readWord code (idx + 16)
    let wAddi = P.readWord code (idx + 20)
    if (wAddis >>> 26) <> 15u || (wAddi >>> 26) <> 14u then
        invalidArg "code" (sprintf "PpcReloc.patchLeaRel: expected addis/addi at +%d/+%d" (idx + 16) (idx + 20))
    P.writeWord code (idx + 16) ((wAddis &&& 0xFFFF0000u) ||| (uint32 hi &&& 0xFFFFu))
    P.writeWord code (idx + 20) ((wAddi &&& 0xFFFF0000u) ||| (uint32 lo &&& 0xFFFFu))

/// Read the `targetAddr - siteAddr` delta from a patched `LeaRel` site at `code.[idx]`.
let readLeaRel (code: byte[]) (idx: int) : int64 =
    let wAddis = P.readWord code (idx + 16)
    let wAddi = P.readWord code (idx + 20)
    let hi = int64 (int16 (wAddis &&& 0xFFFFu))
    let lo = int64 (int16 (wAddi &&& 0xFFFFu))
    (hi <<< 16) + lo + 8L

/// Patch a 5-instruction (20-byte) PPC64 `MovImm64Fixed` site starting at `code.[idx]`.
let patchMovImm64Fixed (code: byte[]) (idx: int) (value: uint64) : unit =
    let w0 = P.readWord code idx
    if (w0 >>> 26) <> 15u then
        invalidArg "code" (sprintf "PpcReloc.patchMovImm64Fixed: expected lis at %d, got 0x%08X" idx w0)
    let rd = int ((w0 >>> 21) &&& 31u)
    let ws = P.movImm64Fixed rd value
    for i = 0 to 4 do
        P.writeWord code (idx + i * 4) ws.[i]

/// Read the 64-bit immediate from a PPC64 `MovImm64Fixed` site at `code.[idx]`.
let readMovImm64Fixed (code: byte[]) (idx: int) : uint64 =
    let h1 = uint64 (P.readWord code idx &&& 0xFFFFu)
    let h0 = uint64 (P.readWord code (idx + 4) &&& 0xFFFFu)
    let l1 = uint64 (P.readWord code (idx + 12) &&& 0xFFFFu)
    let l0 = uint64 (P.readWord code (idx + 16) &&& 0xFFFFu)
    (h1 <<< 48) ||| (h0 <<< 32) ||| (l1 <<< 16) ||| l0

/// Emit a 4-instruction (16-byte) fixed patchable 64-bit immediate load for a PPC32 `(hi, lo)` pair.
/// If `hi < 0` (single-word 32-bit pointer reg), emits 2 NOPs + `lis lo` + `ori lo`.
let emitMovImm64Fixed32Words (hiReg: int) (loReg: int) (value: uint64) : uint32[] =
    let hi32 = uint32 (value >>> 32)
    let lo32 = uint32 value
    let wHi =
        if hiReg >= 0 then P.movImm32Fixed hiReg hi32
        else [| P.nop (); P.nop () |]
    let wLo = P.movImm32Fixed loReg lo32
    [| wHi.[0]; wHi.[1]; wLo.[0]; wLo.[1] |]

/// Patch a 4-instruction (16-byte) PPC32 `MovImm64Fixed` site starting at `code.[idx]`.
let patchMovImm64Fixed32 (code: byte[]) (idx: int) (value: uint64) : unit =
    let w0 = P.readWord code idx
    let w2 = P.readWord code (idx + 8)
    if (w2 >>> 26) <> 15u then
        invalidArg "code" (sprintf "PpcReloc.patchMovImm64Fixed32: expected lis at %d, got 0x%08X" (idx + 8) w2)
    let loReg = int ((w2 >>> 21) &&& 31u)
    let hiReg = if (w0 >>> 26) = 15u then int ((w0 >>> 21) &&& 31u) else -1
    let ws = emitMovImm64Fixed32Words hiReg loReg value
    for i = 0 to 3 do
        P.writeWord code (idx + i * 4) ws.[i]

/// Read the 64-bit immediate from a PPC32 `MovImm64Fixed` site starting at `code.[idx]`.
let readMovImm64Fixed32 (code: byte[]) (idx: int) : uint64 =
    let w0 = P.readWord code idx
    let hi32 =
        if (w0 >>> 26) = 15u then
            let h1 = uint64 (w0 &&& 0xFFFFu)
            let h0 = uint64 (P.readWord code (idx + 4) &&& 0xFFFFu)
            (h1 <<< 16) ||| h0
        else 0UL
    let l1 = uint64 (P.readWord code (idx + 8) &&& 0xFFFFu)
    let l0 = uint64 (P.readWord code (idx + 12) &&& 0xFFFFu)
    (hi32 <<< 32) ||| (l1 <<< 16) ||| l0

/// Patch a `Site` for PPC64 (`is64 = true`) or PPC32 (`is64 = false`).
let patchSite (is64: bool) (code: byte[]) (codeOffset: int) (site: Site) (siteAddr: int64) (targetAddr: int64) : unit =
    let idx = codeOffset + site.Pos
    match site.Kind with
    | Imm64 ->
        if is64 then patchMovImm64Fixed code idx (uint64 targetAddr)
        else patchMovImm64Fixed32 code idx (uint64 targetAddr)
    | ShortBranch | TinyBranch -> patchBranch14 code idx (targetAddr - siteAddr)
    | LongBranch -> patchBranch24 code idx (targetAddr - siteAddr)
    | AddressOf -> patchLeaRel code idx (targetAddr - siteAddr)

/// Read back the target address of a `Site` for PPC64 (`is64 = true`) or PPC32 (`is64 = false`).
let readSite (is64: bool) (code: byte[]) (codeOffset: int) (site: Site) (siteAddr: int64) : int64 =
    let idx = codeOffset + site.Pos
    match site.Kind with
    | Imm64 ->
        if is64 then int64 (readMovImm64Fixed code idx)
        else int64 (readMovImm64Fixed32 code idx)
    | ShortBranch | TinyBranch -> siteAddr + readBranch14 code idx
    | LongBranch -> siteAddr + readBranch24 code idx
    | AddressOf -> siteAddr + readLeaRel code idx

/// Patch an 8-byte Big-Endian absolute address into a `.data` or `.rodata` buffer.
let inline patchDataRelocBE (buf: byte[]) (offset: int) (targetAddr: uint64) : unit =
    P.writeU64BE buf offset targetAddr
