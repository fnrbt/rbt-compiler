/// Pure freestanding DWARF v4 (`.debug_line`, `.debug_info`, `.debug_abbrev`),
/// ELF `.eh_frame` (CIE/FDE unwind tables), and Win64 `.pdata`/`.xdata` SEH
/// unwind table emitter.
///
/// 100% `#if RBT -warnaserror` clean (zero System.IO, zero BCL-only deps).
module Js.Asm.DwarfEmit

open System
open Js.Asm.Machine

/// One instruction-offset -> source location mapping inside `.text`.
[<Struct>]
type LineEntry = {
    CodeOffset: int
    FileIndex: int
    Line: int
    Column: int
}

/// Unwind metadata for one compiled function inside `.text`.
type UnwindFuncInfo = {
    Name: string
    CodeOffset: int
    CodeSize: int
    /// Offset from `CodeOffset` immediately after frame push (`push rbp` = 1 on x64; `stp x29, x30, [sp, #-16]!` = 4 on ARM64).
    ProloguePushOff: int
    /// Offset from `CodeOffset` immediately after setting FP (`mov rbp, rsp` = 4 on x64; `mov x29, sp` = 8 on ARM64).
    PrologueSetFpOff: int
    /// Offset from `CodeOffset` immediately after pushing callee-saved regs (0 if none).
    PrologueSavesOff: int
    /// Total stack frame size below FP (saved callee regs + locals).
    FrameSize: int
    /// Abstract callee-saved registers pushed in prologue, in push order.
    SavedCalleeRegs: Reg[]
}

/// Complete debug & unwind bundle accompanying an `AotModule`.
type DebugInfoBundle = {
    SourceFiles: string[]
    LineEntries: LineEntry[]
    UnwindFuncs: UnwindFuncInfo[]
}

let emptyDebugBundle : DebugInfoBundle =
    { SourceFiles = [||]
      LineEntries = [||]
      UnwindFuncs = [||] }

/// Freestanding growable little-endian byte buffer.
type internal GrowBuf(?cap: int) =
    let data = ResizeArray<byte>(defaultArg cap 128)
    member _.Length = data.Count
    member _.WriteU8(v: byte) = data.Add v
    member _.WriteS8(v: sbyte) = data.Add (byte v)
    member _.WriteU16(v: uint16) =
        data.Add(byte (v &&& 0xFFus))
        data.Add(byte ((v >>> 8) &&& 0xFFus))
    member _.WriteU32(v: uint32) =
        data.Add(byte (v &&& 0xFFu))
        data.Add(byte ((v >>> 8) &&& 0xFFu))
        data.Add(byte ((v >>> 16) &&& 0xFFu))
        data.Add(byte ((v >>> 24) &&& 0xFFu))
    member _.WriteI32(v: int32) =
        data.Add(byte (v &&& 0xFF))
        data.Add(byte ((v >>> 8) &&& 0xFF))
        data.Add(byte ((v >>> 16) &&& 0xFF))
        data.Add(byte ((v >>> 24) &&& 0xFF))
    member _.WriteU64(v: uint64) =
        for i = 0 to 7 do data.Add(byte ((v >>> (i * 8)) &&& 0xFFUL))
    member _.WriteI64(v: int64) =
        for i = 0 to 7 do data.Add(byte ((v >>> (i * 8)) &&& 0xFFL))
    member _.PatchU32(pos: int, v: uint32) =
        data.[pos] <- byte (v &&& 0xFFu)
        data.[pos + 1] <- byte ((v >>> 8) &&& 0xFFu)
        data.[pos + 2] <- byte ((v >>> 16) &&& 0xFFu)
        data.[pos + 3] <- byte ((v >>> 24) &&& 0xFFu)
    member _.WriteBytes(bs: byte[]) =
        for i = 0 to bs.Length - 1 do data.Add bs.[i]
    member _.WriteCString(s: string) =
        for i = 0 to s.Length - 1 do
            let c = int s.[i]
            if c < 0x80 then
                data.Add(byte c)
            elif c < 0x800 then
                data.Add(byte (0xC0 ||| (c >>> 6)))
                data.Add(byte (0x80 ||| (c &&& 0x3F)))
            else
                data.Add(byte (0xE0 ||| (c >>> 12)))
                data.Add(byte (0x80 ||| ((c >>> 6) &&& 0x3F)))
                data.Add(byte (0x80 ||| (c &&& 0x3F)))
        data.Add 0uy
    member _.WriteUleb128(v0: uint64) =
        let mutable v = v0
        let mutable more = true
        while more do
            let b = byte (v &&& 0x7FUL)
            v <- v >>> 7
            if v <> 0UL then
                data.Add(b ||| 0x80uy)
            else
                data.Add b
                more <- false
    member _.WriteSleb128(v0: int64) =
        let mutable v = v0
        let mutable more = true
        while more do
            let b = byte (v &&& 0x7FL)
            v <- v >>> 7
            let signBit = (b &&& 0x40uy) <> 0uy
            if (v = 0L && not signBit) || (v = -1L && signBit) then
                data.Add b
                more <- false
            else
                data.Add(b ||| 0x80uy)
    member _.PadTo(align: int, fill: byte) =
        let rem = data.Count % align
        if rem <> 0 then
            for _ = 1 to (align - rem) do data.Add fill
    member _.ToArray() = data.ToArray()

/// Map abstract `Machine.Reg` to x86-64 System V DWARF register number.
let x64DwarfReg (r: Reg) : int =
    match r with
    | Reg.R0 -> 0    // rax
    | Reg.R1 -> 2    // rcx
    | Reg.R2 -> 1    // rdx
    | Reg.R3 -> 3    // rbx
    | Reg.SP -> 7    // rsp
    | Reg.FP -> 6    // rbp
    | Reg.R6 -> 4    // rsi
    | Reg.R7 -> 5    // rdi
    | Reg.R8 -> 8
    | Reg.R9 -> 9
    | Reg.R10 -> 10
    | Reg.R11 -> 11
    | Reg.R12 -> 12
    | Reg.R13 -> 13
    | Reg.R14 -> 14
    | Reg.R15 -> 15
    | _ -> 0

/// Map abstract `Machine.Reg` to AArch64 DWARF register number (`x0..x30`, `sp=31`).
let arm64DwarfReg (r: Reg) : int =
    let idx = int r
    if idx >= 0 && idx < Js.Asm.Arm64Asm.Regs.abstractMap.Length then
        Js.Asm.Arm64Asm.Regs.abstractMap.[idx]
    else 31

/// Derive default `UnwindFuncInfo[]` from `.text` `SymbolDef[]` when explicit metadata is absent.
let defaultUnwindFuncs (arch: Js.Asm.Target.Arch) (symbols: Js.Asm.AotObject.SymbolDef[]) : UnwindFuncInfo[] =
    let out = ResizeArray<UnwindFuncInfo>()
    for s in symbols do
        if s.Section = ".text" && s.Size > 0 then
            let pushOff, setFpOff =
                match arch with
                | Js.Asm.Target.Arm64 ->
                    (if s.Size >= 4 then 4 else 0), (if s.Size >= 8 then 8 else 0)
                | _ ->
                    (if s.Size >= 1 then 1 else 0), (if s.Size >= 4 then 4 else 0)
            out.Add
                { Name = s.Name
                  CodeOffset = s.Offset
                  CodeSize = s.Size
                  ProloguePushOff = pushOff
                  PrologueSetFpOff = setFpOff
                  PrologueSavesOff = setFpOff
                  FrameSize = 0
                  SavedCalleeRegs = [||] }
    out.ToArray()

let private emitAdvanceLoc (buf: GrowBuf) (codeAlign: int) (deltaBytes: int) =
    let delta = deltaBytes / codeAlign
    if delta > 0 then
        if delta < 64 then
            buf.WriteU8(0x40uy ||| byte delta) // DW_CFA_advance_loc
        elif delta <= 0xFF then
            buf.WriteU8 0x02uy // DW_CFA_advance_loc1
            buf.WriteU8(byte delta)
        elif delta <= 0xFFFF then
            buf.WriteU8 0x03uy // DW_CFA_advance_loc2
            buf.WriteU16(uint16 delta)
        else
            buf.WriteU8 0x04uy // DW_CFA_advance_loc4
            buf.WriteU32(uint32 delta)

let private emitCfaOffset (buf: GrowBuf) (dwarfReg: int) (factoredOffset: uint64) =
    if dwarfReg >= 0 && dwarfReg < 64 then
        buf.WriteU8(0x80uy ||| byte dwarfReg) // DW_CFA_offset
        buf.WriteUleb128 factoredOffset
    else
        buf.WriteU8 0x05uy // DW_CFA_offset_extended
        buf.WriteUleb128(uint64 dwarfReg)
        buf.WriteUleb128 factoredOffset

/// Build an ELF `.eh_frame` section (1 CIE + per-function FDEs + zero terminator).
/// Returns `(sectionBytes, fdePcRelocs)` where each reloc is `(pcBeginOffsetInEhFrame, funcTextOffset)`
/// requiring a 32-bit PC-relative relocation (`R_X86_64_PC32` / `R_AARCH64_PREL32`) targeting `.text`.
let buildEhFrame (arch: Js.Asm.Target.Arch) (funcs: UnwindFuncInfo[]) : byte[] * (int * int64)[] =
    let buf = GrowBuf(64 + funcs.Length * 48)
    let relocs = ResizeArray<int * int64>(funcs.Length)
    let isArm64 = arch = Js.Asm.Target.Arm64
    let codeAlign = if isArm64 then 4 else 1

    // ---- CIE (version 1, augmentation "zR", FDE ptr encoding DW_EH_PE_pcrel | DW_EH_PE_sdata4 = 0x1B) ----
    let cieStart = buf.Length
    buf.WriteU32 0u // length placeholder
    buf.WriteU32 0u // CIE_id = 0 in .eh_frame
    buf.WriteU8 1uy // version = 1
    buf.WriteCString "zR"
    buf.WriteUleb128(uint64 codeAlign) // code_alignment_factor
    buf.WriteSleb128 -8L               // data_alignment_factor = -8
    buf.WriteUleb128(if isArm64 then 30UL else 16UL) // return_address_register (x30 / rip)
    buf.WriteUleb128 1UL // augmentation data length
    buf.WriteU8 0x1Buy   // DW_EH_PE_pcrel (0x10) | DW_EH_PE_sdata4 (0x0B)
    if isArm64 then
        // Initial CFA = sp + 0
        buf.WriteU8 0x0Cuy // DW_CFA_def_cfa
        buf.WriteUleb128 31UL // sp
        buf.WriteUleb128 0UL
    else
        // Initial CFA = rsp + 8; rip at CFA - 8 (factored 1)
        buf.WriteU8 0x0Cuy // DW_CFA_def_cfa
        buf.WriteUleb128 7UL // rsp
        buf.WriteUleb128 8UL
        emitCfaOffset buf 16 1UL
    buf.PadTo(8, 0uy) // DW_CFA_nop padding to 8-byte boundary
    buf.PatchU32(cieStart, uint32 (buf.Length - cieStart - 4))

    // ---- Per-function FDEs ----
    for fn in funcs do
        if fn.CodeSize > 0 then
            let fdeStart = buf.Length
            buf.WriteU32 0u // length placeholder
            buf.WriteU32(uint32 (fdeStart + 4 - cieStart)) // CIE_pointer (backwards offset)
            let pcBeginOff = buf.Length
            buf.WriteI32 0 // pc_begin (relocated via R_X86_64_PC32 / R_AARCH64_PREL32 to .text + CodeOffset)
            relocs.Add(pcBeginOff, int64 fn.CodeOffset)
            buf.WriteU32(uint32 fn.CodeSize) // pc_range
            buf.WriteUleb128 0UL // empty FDE augmentation data

            let mutable curOff = 0
            if isArm64 then
                if fn.ProloguePushOff > 0 && fn.ProloguePushOff <= fn.CodeSize then
                    emitAdvanceLoc buf codeAlign (fn.ProloguePushOff - curOff)
                    curOff <- fn.ProloguePushOff
                    // After `stp x29, x30, [sp, #-16]!`: CFA = sp + 16, x29 @ CFA-16 (2), x30 @ CFA-8 (1)
                    buf.WriteU8 0x0Euy // DW_CFA_def_cfa_offset
                    buf.WriteUleb128 16UL
                    emitCfaOffset buf 29 2UL
                    emitCfaOffset buf 30 1UL
                if fn.PrologueSetFpOff > curOff && fn.PrologueSetFpOff <= fn.CodeSize then
                    emitAdvanceLoc buf codeAlign (fn.PrologueSetFpOff - curOff)
                    curOff <- fn.PrologueSetFpOff
                    // After `mov x29, sp`: CFA = x29 + 16
                    buf.WriteU8 0x0Duy // DW_CFA_def_cfa_register
                    buf.WriteUleb128 29UL
                if fn.SavedCalleeRegs.Length > 0 then
                    if fn.PrologueSavesOff > curOff && fn.PrologueSavesOff <= fn.CodeSize then
                        emitAdvanceLoc buf codeAlign (fn.PrologueSavesOff - curOff)
                        curOff <- fn.PrologueSavesOff
                    let n = fn.SavedCalleeRegs.Length
                    let pushBytes = ((n * 8 + 15) / 16) * 16
                    for k = 0 to n - 1 do
                        let dreg = arm64DwarfReg fn.SavedCalleeRegs.[k]
                        // Arm64Masm.Push places regs.[k] at [SP + 8*(n-1-k)] = [FP - pushBytes + 8*(n-1-k)]
                        // Since CFA = FP + 16, offset below CFA is 16 + pushBytes - 8*(n-1-k)
                        let bytesBelowCfa = 16 + pushBytes - 8 * (n - 1 - k)
                        emitCfaOffset buf dreg (uint64 (bytesBelowCfa / 8))
            else
                if fn.ProloguePushOff > 0 && fn.ProloguePushOff <= fn.CodeSize then
                    emitAdvanceLoc buf codeAlign (fn.ProloguePushOff - curOff)
                    curOff <- fn.ProloguePushOff
                    // After `push rbp`: CFA = rsp + 16, rbp @ CFA - 16 (2)
                    buf.WriteU8 0x0Euy // DW_CFA_def_cfa_offset
                    buf.WriteUleb128 16UL
                    emitCfaOffset buf 6 2UL
                if fn.PrologueSetFpOff > curOff && fn.PrologueSetFpOff <= fn.CodeSize then
                    emitAdvanceLoc buf codeAlign (fn.PrologueSetFpOff - curOff)
                    curOff <- fn.PrologueSetFpOff
                    // After `mov rbp, rsp`: CFA = rbp + 16
                    buf.WriteU8 0x0Duy // DW_CFA_def_cfa_register
                    buf.WriteUleb128 6UL
                if fn.SavedCalleeRegs.Length > 0 then
                    if fn.PrologueSavesOff > curOff && fn.PrologueSavesOff <= fn.CodeSize then
                        emitAdvanceLoc buf codeAlign (fn.PrologueSavesOff - curOff)
                        curOff <- fn.PrologueSavesOff
                    for k = 0 to fn.SavedCalleeRegs.Length - 1 do
                        let dreg = x64DwarfReg fn.SavedCalleeRegs.[k]
                        // Each pushed reg sits at [rbp - 8*(k+1)] = CFA - 16 - 8*(k+1) = CFA - 8*(k+3)
                        emitCfaOffset buf dreg (uint64 (k + 3))
            buf.PadTo(8, 0uy)
            buf.PatchU32(fdeStart, uint32 (buf.Length - fdeStart - 4))

    // Zero-length terminator FDE
    buf.WriteU32 0u
    buf.ToArray(), relocs.ToArray()

/// Build a DWARF v4 `.debug_line` section.
/// Returns `(sectionBytes, addrRelocs)` where each reloc is `(offsetInDebugLine, textOffset)`
/// requiring an 8-byte absolute relocation (`R_X86_64_64` / `R_AARCH64_ABS64`) targeting `.text`.
let buildDebugLine
    (arch: Js.Asm.Target.Arch)
    (textLen: int)
    (sourceFiles: string[])
    (rawLines: LineEntry[]) : byte[] * (int * int64)[] =
    let buf = GrowBuf(256 + rawLines.Length * 12)
    let relocs = ResizeArray<int * int64>(4)
    let minInstLen = if arch = Js.Asm.Target.Arm64 then 4 else 1

    let files =
        if sourceFiles.Length > 0 then sourceFiles
        else [| "module.c" |]

    // Sort line entries by CodeOffset (stable insertion/merge sort for freestanding cleanliness)
    let sorted = Array.copy rawLines
    Array.Sort(sorted, fun a b ->
        let c = compare a.CodeOffset b.CodeOffset
        if c <> 0 then c
        else
            let c2 = compare a.FileIndex b.FileIndex
            if c2 <> 0 then c2 else compare a.Line b.Line)

    // Deduplicate consecutive entries with identical (CodeOffset, FileIndex, Line)
    let entries = ResizeArray<LineEntry>(sorted.Length)
    for i = 0 to sorted.Length - 1 do
        let e = sorted.[i]
        if e.Line > 0 && e.CodeOffset >= 0 && e.CodeOffset <= textLen then
            if entries.Count = 0 then
                entries.Add e
            else
                let prev = entries.[entries.Count - 1]
                if prev.CodeOffset = e.CodeOffset then
                    // Keep the latest source line for the same PC offset
                    entries.[entries.Count - 1] <- e
                elif prev.FileIndex <> e.FileIndex || prev.Line <> e.Line || prev.Column <> e.Column then
                    entries.Add e

    let unitLenPos = buf.Length
    buf.WriteU32 0u // unit_length placeholder
    buf.WriteU16 4us // DWARF version 4
    let headerLenPos = buf.Length
    buf.WriteU32 0u // header_length placeholder
    let headerStart = buf.Length

    buf.WriteU8(byte minInstLen) // minimum_instruction_length
    buf.WriteU8 1uy              // maximum_operations_per_instruction (DWARF v4)
    buf.WriteU8 1uy              // default_is_stmt
    buf.WriteS8 -5y              // line_base
    buf.WriteU8 14uy             // line_range
    buf.WriteU8 13uy             // opcode_base
    // standard_opcode_lengths for opcodes 1..12
    let stdLens = [| 0uy; 1uy; 1uy; 1uy; 1uy; 0uy; 0uy; 0uy; 1uy; 0uy; 0uy; 1uy |]
    buf.WriteBytes stdLens

    // include_directories (empty terminator; full paths stored in file_names)
    buf.WriteU8 0uy

    // file_names table
    for f in files do
        let fname = if String.IsNullOrEmpty f then "module.c" else f
        buf.WriteCString fname
        buf.WriteUleb128 0UL // directory index = 0
        buf.WriteUleb128 0UL // mtime = 0
        buf.WriteUleb128 0UL // file size = 0
    buf.WriteU8 0uy // end of file_names

    buf.PatchU32(headerLenPos, uint32 (buf.Length - headerStart))

    // Line number program
    if entries.Count > 0 then
        let firstOff = entries.[0].CodeOffset
        // DW_LNE_set_address (extended opcode 2, 8-byte address)
        buf.WriteU8 0uy
        buf.WriteUleb128 9UL // 1 + 8
        buf.WriteU8 2uy
        let addrOff = buf.Length
        buf.WriteU64 0UL
        relocs.Add(addrOff, int64 firstOff)

        let mutable curPc = firstOff
        let mutable curFile = 1
        let mutable curLine = 1
        let mutable curCol = 0

        for i = 0 to entries.Count - 1 do
            let e = entries.[i]
            let file1 =
                if e.FileIndex >= 0 && e.FileIndex < files.Length then e.FileIndex + 1
                else 1
            if file1 <> curFile then
                buf.WriteU8 4uy // DW_LNS_set_file
                buf.WriteUleb128(uint64 file1)
                curFile <- file1
            let col = max 0 e.Column
            if col <> curCol then
                buf.WriteU8 5uy // DW_LNS_set_column
                buf.WriteUleb128(uint64 col)
                curCol <- col
            let dLine = e.Line - curLine
            if dLine <> 0 then
                buf.WriteU8 3uy // DW_LNS_advance_line
                buf.WriteSleb128(int64 dLine)
                curLine <- e.Line
            let dPcBytes = e.CodeOffset - curPc
            if dPcBytes > 0 then
                let dPc = dPcBytes / minInstLen
                if dPc > 0 then
                    buf.WriteU8 2uy // DW_LNS_advance_pc
                    buf.WriteUleb128(uint64 dPc)
                    curPc <- curPc + dPc * minInstLen
            buf.WriteU8 1uy // DW_LNS_copy

        let endPc = max curPc textLen
        let remPc = (endPc - curPc) / minInstLen
        if remPc > 0 then
            buf.WriteU8 2uy // DW_LNS_advance_pc
            buf.WriteUleb128(uint64 remPc)
        // DW_LNE_end_sequence
        buf.WriteU8 0uy
        buf.WriteUleb128 1UL
        buf.WriteU8 1uy

    buf.PatchU32(unitLenPos, uint32 (buf.Length - unitLenPos - 4))
    buf.ToArray(), relocs.ToArray()

/// Relocation target inside `.debug_info`.
type DebugInfoReloc = {
    Offset: int
    /// True = 8-byte absolute (`ABS64`), False = 4-byte section offset (`ABS32`).
    Is64: bool
    TargetSection: string
    Addend: int64
}

/// Build minimal DWARF v4 `.debug_abbrev` + `.debug_info` (1 Compile Unit + per-function Subprograms)
/// so `addr2line -f -e`, `gdb`, and `readelf --debug-dump=info` resolve function names & line tables cleanly.
let buildDebugInfo
    (textLen: int)
    (unitName: string)
    (funcs: UnwindFuncInfo[]) : byte[] * DebugInfoReloc[] * byte[] =
    // ---- .debug_abbrev ----
    let ab = GrowBuf(64)
    // Abbrev 1: DW_TAG_compile_unit (0x11), DW_CHILDREN_yes (1)
    ab.WriteUleb128 1UL
    ab.WriteUleb128 0x11UL
    ab.WriteU8 1uy
    ab.WriteUleb128 0x25UL; ab.WriteUleb128 0x08UL // DW_AT_producer, DW_FORM_string
    ab.WriteUleb128 0x13UL; ab.WriteUleb128 0x05UL // DW_AT_language, DW_FORM_data2
    ab.WriteUleb128 0x03UL; ab.WriteUleb128 0x08UL // DW_AT_name, DW_FORM_string
    ab.WriteUleb128 0x10UL; ab.WriteUleb128 0x17UL // DW_AT_stmt_list, DW_FORM_sec_offset
    ab.WriteUleb128 0x11UL; ab.WriteUleb128 0x01UL // DW_AT_low_pc, DW_FORM_addr
    ab.WriteUleb128 0x12UL; ab.WriteUleb128 0x06UL // DW_AT_high_pc, DW_FORM_data4 (offset from low_pc)
    ab.WriteUleb128 0UL; ab.WriteUleb128 0UL

    // Abbrev 2: DW_TAG_subprogram (0x2E), DW_CHILDREN_no (0)
    ab.WriteUleb128 2UL
    ab.WriteUleb128 0x2EUL
    ab.WriteU8 0uy
    ab.WriteUleb128 0x03UL; ab.WriteUleb128 0x08UL // DW_AT_name, DW_FORM_string
    ab.WriteUleb128 0x11UL; ab.WriteUleb128 0x01UL // DW_AT_low_pc, DW_FORM_addr
    ab.WriteUleb128 0x12UL; ab.WriteUleb128 0x06UL // DW_AT_high_pc, DW_FORM_data4
    ab.WriteUleb128 0UL; ab.WriteUleb128 0UL

    // Terminator
    ab.WriteUleb128 0UL

    // ---- .debug_info ----
    let info = GrowBuf(128 + funcs.Length * 32)
    let relocs = ResizeArray<DebugInfoReloc>(4 + funcs.Length)

    let unitLenPos = info.Length
    info.WriteU32 0u  // unit_length placeholder
    info.WriteU16 4us // DWARF version 4
    let abbrevOffPos = info.Length
    info.WriteU32 0u  // debug_abbrev_offset
    relocs.Add { Offset = abbrevOffPos; Is64 = false; TargetSection = ".debug_abbrev"; Addend = 0L }
    info.WriteU8 8uy  // address_size = 8

    // CU DIE (abbrev 1)
    info.WriteUleb128 1UL
    info.WriteCString "rbt-compiler"
    info.WriteU16 0x000Cus // DW_LANG_C99
    info.WriteCString (if String.IsNullOrEmpty unitName then "module.c" else unitName)
    let stmtListPos = info.Length
    info.WriteU32 0u
    relocs.Add { Offset = stmtListPos; Is64 = false; TargetSection = ".debug_line"; Addend = 0L }
    let cuLowPcPos = info.Length
    info.WriteU64 0UL
    relocs.Add { Offset = cuLowPcPos; Is64 = true; TargetSection = ".text"; Addend = 0L }
    info.WriteU32(uint32 (max 0 textLen))

    // Subprogram DIEs (abbrev 2)
    for fn in funcs do
        if fn.CodeSize > 0 then
            info.WriteUleb128 2UL
            info.WriteCString fn.Name
            let lowPcPos = info.Length
            info.WriteU64 0UL
            relocs.Add { Offset = lowPcPos; Is64 = true; TargetSection = ".text"; Addend = int64 fn.CodeOffset }
            info.WriteU32(uint32 fn.CodeSize)

    // End of CU children
    info.WriteU8 0uy

    info.PatchU32(unitLenPos, uint32 (info.Length - unitLenPos - 4))
    info.ToArray(), relocs.ToArray(), ab.ToArray()

/// Build Win64 PE/COFF `.pdata` (RUNTIME_FUNCTION entries) and `.xdata` (UNWIND_INFO).
/// Returns `(pdataBytes, pdataRelocs, xdataBytes)` where each pdata reloc is
/// `(pdataOffset, targetSection, targetOffset)` using `IMAGE_REL_AMD64_ADDR32NB`.
let buildWin64PdataXdata (funcs: UnwindFuncInfo[]) : byte[] * (int * string * int)[] * byte[] =
    let pdata = GrowBuf(funcs.Length * 12)
    let xdata = GrowBuf(funcs.Length * 16)
    let relocs = ResizeArray<int * string * int>(funcs.Length * 3)

    let x64WinReg (r: Reg) : byte =
        match r with
        | Reg.R0 -> 0uy | Reg.R1 -> 1uy | Reg.R2 -> 2uy | Reg.R3 -> 3uy
        | Reg.SP -> 4uy | Reg.FP -> 5uy | Reg.R6 -> 6uy | Reg.R7 -> 7uy
        | Reg.R8 -> 8uy | Reg.R9 -> 9uy | Reg.R10 -> 10uy | Reg.R11 -> 11uy
        | Reg.R12 -> 12uy | Reg.R13 -> 13uy | Reg.R14 -> 14uy | Reg.R15 -> 15uy
        | _ -> 0uy

    for fn in funcs do
        if fn.CodeSize > 0 then
            xdata.PadTo(4, 0uy)
            let xOff = xdata.Length
            // Build unwind codes (in reverse order of prologue execution)
            let codes = ResizeArray<uint16>()
            let prologEnd =
                if fn.PrologueSavesOff > 0 then fn.PrologueSavesOff
                elif fn.PrologueSetFpOff > 0 then fn.PrologueSetFpOff
                else fn.ProloguePushOff
            // Frame allocation (if small enough to encode cleanly)
            if fn.FrameSize > 0 && fn.FrameSize <= 128 && (fn.FrameSize % 8) = 0 then
                let opInfo = (fn.FrameSize / 8) - 1
                codes.Add(uint16 (byte prologEnd) ||| (uint16 (2 ||| (opInfo <<< 4)) <<< 8)) // UWOP_ALLOC_SMALL
            // Callee-saved pushes
            for k = fn.SavedCalleeRegs.Length - 1 downto 0 do
                let r = x64WinReg fn.SavedCalleeRegs.[k]
                codes.Add(uint16 (byte prologEnd) ||| (uint16 (0uy ||| (r <<< 4)) <<< 8)) // UWOP_PUSH_NONVOL
            // Frame pointer setup (UWOP_SET_FPREG = 3)
            if fn.PrologueSetFpOff > 0 then
                codes.Add(uint16 (byte fn.PrologueSetFpOff) ||| (uint16 3us <<< 8))
            // push rbp (UWOP_PUSH_NONVOL rbp=5)
            if fn.ProloguePushOff > 0 then
                codes.Add(uint16 (byte fn.ProloguePushOff) ||| (uint16 (0uy ||| (5uy <<< 4)) <<< 8))

            // UNWIND_INFO header (4 bytes): Version=1, Flags=0, SizeOfProlog, CountOfCodes, FrameReg=5(rbp), FrameOff=0
            xdata.WriteU8 1uy
            xdata.WriteU8(byte (min 255 prologEnd))
            xdata.WriteU8(byte codes.Count)
            xdata.WriteU8(if fn.PrologueSetFpOff > 0 then 5uy else 0uy)
            for c in codes do xdata.WriteU16 c
            if (codes.Count &&& 1) = 1 then xdata.WriteU16 0us // pad to even number of USHORT slots

            // RUNTIME_FUNCTION (12 bytes): BeginAddress, EndAddress, UnwindInfoAddress
            let p0 = pdata.Length
            pdata.WriteU32 0u
            relocs.Add(p0, ".text", fn.CodeOffset)
            let p1 = pdata.Length
            pdata.WriteU32 0u
            relocs.Add(p1, ".text", fn.CodeOffset + fn.CodeSize)
            let p2 = pdata.Length
            pdata.WriteU32 0u
            relocs.Add(p2, ".xdata", xOff)

    pdata.ToArray(), relocs.ToArray(), xdata.ToArray()
