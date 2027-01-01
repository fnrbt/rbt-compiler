/// Pure freestanding ELF64 relocatable object (`.o`) writer for x86-64 and ARM64.
///
/// Emits complete, spec-compliant ELF64 objects with:
///   - `.text`, `.rodata`, `.data`, `.tdata`, `.tbss` (TLS)
///   - `.rela.text` (PIE-safe PC32/PLT32/GOTPCREL/TPOFF32 on x86-64;
///     CALL26/ADR_PREL_PG_HI21/ADD_ABS_LO12_NC/TLSLE on ARM64)
///   - `.rela.rodata`, `.rela.data`
///   - `.eh_frame` + `.rela.eh_frame` (DWARF CIE/FDE unwind tables)
///   - `.debug_line` + `.rela.debug_line`, `.debug_info` + `.rela.debug_info`, `.debug_abbrev`
///   - `.symtab`, `.strtab`, `.shstrtab`, `.note.GNU-stack`
///
/// 100% `#if RBT -warnaserror` clean (zero System.IO, zero BCL-only deps).
module Js.Asm.ElfWriter

open System
open System.Collections.Generic
open Js.Asm.Target
open Js.Asm.BackendInterface
open Js.Asm.AotObject
open Js.Asm.DwarfEmit

/// Optional ELF emission inputs (DWARF debug/unwind metadata + TLS sections + weak symbols).
type ElfWriteOptions = {
    Debug: DebugInfoBundle option
    Tdata: byte[]
    TbssSize: int
    WeakSymbols: string[]
}

let defaultOptions : ElfWriteOptions =
    { Debug = None
      Tdata = [||]
      TbssSize = 0
      WeakSymbols = [||] }

// ELF64 constants
[<Literal>]
let private ET_REL = 1us
[<Literal>]
let private EM_X86_64 = 62us
[<Literal>]
let private EM_AARCH64 = 183us

[<Literal>]
let private SHT_NULL = 0u
[<Literal>]
let private SHT_PROGBITS = 1u
[<Literal>]
let private SHT_SYMTAB = 2u
[<Literal>]
let private SHT_STRTAB = 3u
[<Literal>]
let private SHT_RELA = 4u
[<Literal>]
let private SHT_NOBITS = 8u

[<Literal>]
let private SHF_WRITE = 0x1UL
[<Literal>]
let private SHF_ALLOC = 0x2UL
[<Literal>]
let private SHF_EXECINSTR = 0x4UL
[<Literal>]
let private SHF_TLS = 0x400UL

[<Literal>]
let private STB_LOCAL = 0uy
[<Literal>]
let private STB_GLOBAL = 1uy
[<Literal>]
let private STB_WEAK = 2uy

[<Literal>]
let private STT_NOTYPE = 0uy
[<Literal>]
let private STT_OBJECT = 1uy
[<Literal>]
let private STT_FUNC = 2uy
[<Literal>]
let private STT_SECTION = 3uy
[<Literal>]
let private STT_TLS = 6uy

// x86-64 relocation types
[<Literal>]
let private R_X86_64_64 = 1u
[<Literal>]
let private R_X86_64_PC32 = 2u
[<Literal>]
let private R_X86_64_PLT32 = 4u
[<Literal>]
let private R_X86_64_GOTPCREL = 9u
[<Literal>]
let private R_X86_64_32 = 10u
[<Literal>]
let private R_X86_64_TPOFF32 = 23u

// AArch64 relocation types
[<Literal>]
let private R_AARCH64_ABS64 = 257u
[<Literal>]
let private R_AARCH64_ABS32 = 258u
[<Literal>]
let private R_AARCH64_PREL32 = 261u
[<Literal>]
let private R_AARCH64_ADR_PREL_PG_HI21 = 275u
[<Literal>]
let private R_AARCH64_ADD_ABS_LO12_NC = 277u
[<Literal>]
let private R_AARCH64_CALL26 = 283u
[<Literal>]
let private R_AARCH64_ADR_GOT_PAGE = 311u
[<Literal>]
let private R_AARCH64_LD64_GOT_LO12_NC = 312u
[<Literal>]
let private R_AARCH64_TLSLE_ADD_TPREL_HI12 = 549u
[<Literal>]
let private R_AARCH64_TLSLE_ADD_TPREL_LO12_NC = 551u

type private ElfSection = {
    Name: string
    Type: uint32
    Flags: uint64
    Data: byte[]
    VirtualSize: uint64
    Link: uint32
    Info: uint32
    Addralign: uint64
    Entsize: uint64
}

type private ElfSym = {
    Name: string
    Bind: byte
    Type: byte
    Shndx: uint16
    Value: uint64
    Size: uint64
}

type private ElfRela = {
    Offset: uint64
    SymIdx: uint32
    RelType: uint32
    Addend: int64
}

let private encodeRelaSection (relas: ResizeArray<ElfRela>) : byte[] =
    let b = GrowBuf(relas.Count * 24)
    for r in relas do
        b.WriteU64 r.Offset
        b.WriteU64((uint64 r.SymIdx <<< 32) ||| uint64 r.RelType)
        b.WriteI64 r.Addend
    b.ToArray()

/// Write a relocatable ELF64 `.o` file directly from an `AotModule` with optional
/// DWARF v4 `.debug_line`/`.debug_info`/`.debug_abbrev`, `.eh_frame`, and TLS sections.
let writeObjectWithOptions (opts: ElfWriteOptions) (m: AotModule) : byte[] =
    if m.Arch <> X64 && m.Arch <> Arm64 then
        failwithf "ElfWriter: unsupported arch %A (expected X64 or Arm64)" m.Arch
    let isArm64 = m.Arch = Arm64
    let machine = if isArm64 then EM_AARCH64 else EM_X86_64

    // Copy .text so PIE-safe Abs64 rewrites never mutate caller's AotModule.Text
    let textBytes = Array.copy m.Text
    let rodataBytes = Array.copy m.Rodata
    let dataBytes = Array.copy m.Data
    let tdataBytes = Array.copy opts.Tdata

    // Identify defined symbols & section membership
#if RBT
    let definedByName = Dictionary<string, SymbolDef>()
#else
    let definedByName = Dictionary<string, SymbolDef>(StringComparer.Ordinal)
#endif
    for s in m.Symbols do
        definedByName.[s.Name] <- s

    // Build section list (index 0 = SHT_NULL)
    let sections = ResizeArray<ElfSection>(16)
    let addSec (s: ElfSection) : int =
        let idx = sections.Count
        sections.Add s
        idx

    ignore (addSec { Name = ""; Type = SHT_NULL; Flags = 0UL; Data = [||]; VirtualSize = 0UL; Link = 0u; Info = 0u; Addralign = 0UL; Entsize = 0UL })

    let textIdx =
        addSec { Name = ".text"; Type = SHT_PROGBITS; Flags = SHF_ALLOC ||| SHF_EXECINSTR; Data = textBytes; VirtualSize = uint64 textBytes.Length; Link = 0u; Info = 0u; Addralign = 16UL; Entsize = 0UL }
    let rodataIdx =
        if rodataBytes.Length > 0 || (m.Symbols |> Array.exists (fun s -> s.Section = ".rodata")) then
            addSec { Name = ".rodata"; Type = SHT_PROGBITS; Flags = SHF_ALLOC; Data = rodataBytes; VirtualSize = uint64 rodataBytes.Length; Link = 0u; Info = 0u; Addralign = 16UL; Entsize = 0UL }
        else -1
    let dataIdx =
        if dataBytes.Length > 0 || (m.Symbols |> Array.exists (fun s -> s.Section = ".data")) then
            addSec { Name = ".data"; Type = SHT_PROGBITS; Flags = SHF_ALLOC ||| SHF_WRITE; Data = dataBytes; VirtualSize = uint64 dataBytes.Length; Link = 0u; Info = 0u; Addralign = 16UL; Entsize = 0UL }
        else -1
    let tdataIdx =
        if tdataBytes.Length > 0 || (m.Symbols |> Array.exists (fun s -> s.Section = ".tdata")) then
            addSec { Name = ".tdata"; Type = SHT_PROGBITS; Flags = SHF_ALLOC ||| SHF_WRITE ||| SHF_TLS; Data = tdataBytes; VirtualSize = uint64 tdataBytes.Length; Link = 0u; Info = 0u; Addralign = 16UL; Entsize = 0UL }
        else -1
    let tbssIdx =
        if opts.TbssSize > 0 || (m.Symbols |> Array.exists (fun s -> s.Section = ".tbss")) then
            addSec { Name = ".tbss"; Type = SHT_NOBITS; Flags = SHF_ALLOC ||| SHF_WRITE ||| SHF_TLS; Data = [||]; VirtualSize = uint64 (max 1 opts.TbssSize); Link = 0u; Info = 0u; Addralign = 16UL; Entsize = 0UL }
        else -1

    // Build .eh_frame (always emitted if any .text functions exist!)
    let unwindFuncs =
        match opts.Debug with
        | Some dbg when dbg.UnwindFuncs.Length > 0 -> dbg.UnwindFuncs
        | _ -> defaultUnwindFuncs m.Arch m.Symbols

    let ehFrameBytes, ehFrameRelocs =
        if unwindFuncs.Length > 0 then buildEhFrame m.Arch unwindFuncs
        else [||], [||]
    let ehFrameIdx =
        if ehFrameBytes.Length > 0 then
            addSec { Name = ".eh_frame"; Type = SHT_PROGBITS; Flags = SHF_ALLOC; Data = ehFrameBytes; VirtualSize = uint64 ehFrameBytes.Length; Link = 0u; Info = 0u; Addralign = 8UL; Entsize = 0UL }
        else -1

    // Build DWARF v4 .debug_line + .debug_info + .debug_abbrev when debug info is present
    let hasDebugLines =
        match opts.Debug with
        | Some dbg -> dbg.LineEntries.Length > 0 || dbg.SourceFiles.Length > 0
        | None -> false

    let debugLineBytes, debugLineRelocs, debugInfoBytes, debugInfoRelocs, debugAbbrevBytes =
        if hasDebugLines then
            let dbg = opts.Debug.Value
            let dl, dlRel = buildDebugLine m.Arch textBytes.Length dbg.SourceFiles dbg.LineEntries
            let unitName = if dbg.SourceFiles.Length > 0 then dbg.SourceFiles.[0] else "module.c"
            let di, diRel, da = buildDebugInfo textBytes.Length unitName unwindFuncs
            dl, dlRel, di, diRel, da
        else [||], [||], [||], [||], [||]

    let debugLineIdx =
        if debugLineBytes.Length > 0 then
            addSec { Name = ".debug_line"; Type = SHT_PROGBITS; Flags = 0UL; Data = debugLineBytes; VirtualSize = uint64 debugLineBytes.Length; Link = 0u; Info = 0u; Addralign = 1UL; Entsize = 0UL }
        else -1
    let debugAbbrevIdx =
        if debugAbbrevBytes.Length > 0 then
            addSec { Name = ".debug_abbrev"; Type = SHT_PROGBITS; Flags = 0UL; Data = debugAbbrevBytes; VirtualSize = uint64 debugAbbrevBytes.Length; Link = 0u; Info = 0u; Addralign = 1UL; Entsize = 0UL }
        else -1
    let debugInfoIdx =
        if debugInfoBytes.Length > 0 then
            addSec { Name = ".debug_info"; Type = SHT_PROGBITS; Flags = 0UL; Data = debugInfoBytes; VirtualSize = uint64 debugInfoBytes.Length; Link = 0u; Info = 0u; Addralign = 1UL; Entsize = 0UL }
        else -1

    let sectionIdxOf (secName: string) : int =
        match secName with
        | ".text" -> textIdx
        | ".rodata" -> rodataIdx
        | ".data" -> dataIdx
        | ".tdata" -> tdataIdx
        | ".tbss" -> tbssIdx
        | ".eh_frame" -> ehFrameIdx
        | ".debug_line" -> debugLineIdx
        | ".debug_abbrev" -> debugAbbrevIdx
        | ".debug_info" -> debugInfoIdx
        | _ -> -1

    // ---- Build Symbol Table (ELF rule: ALL STB_LOCAL first, then STB_GLOBAL!) ----
    let localSyms = ResizeArray<ElfSym>()
    let globalSyms = ResizeArray<ElfSym>()
    // Symbol 0: STN_UNDEF
    localSyms.Add { Name = ""; Bind = STB_LOCAL; Type = STT_NOTYPE; Shndx = 0us; Value = 0UL; Size = 0UL }

    // Section symbols (STB_LOCAL, STT_SECTION)
    let secSymIdx = Dictionary<int, uint32>()
    for si = 1 to sections.Count - 1 do
        let symIdx = uint32 localSyms.Count
        secSymIdx.[si] <- symIdx
        localSyms.Add { Name = ""; Bind = STB_LOCAL; Type = STT_SECTION; Shndx = uint16 si; Value = 0UL; Size = 0UL }

    // Partition module symbols into local vs global
#if RBT
    let symNameToLocalIdx = Dictionary<string, int>()
    let symNameToGlobalIdx = Dictionary<string, int>()
    let weakSet = HashSet<string>()
#else
    let symNameToLocalIdx = Dictionary<string, int>(StringComparer.Ordinal)
    let symNameToGlobalIdx = Dictionary<string, int>(StringComparer.Ordinal)
    let weakSet = HashSet<string>(StringComparer.Ordinal)
#endif
    for w in opts.WeakSymbols do weakSet.Add w |> ignore
    for s in m.Symbols do
        let shIdx = sectionIdxOf s.Section
        if shIdx > 0 then
            let stype =
                match s.Section with
                | ".text" -> STT_FUNC
                | ".tdata" | ".tbss" -> STT_TLS
                | _ -> STT_OBJECT
            if s.IsExported then
                if not (symNameToGlobalIdx.ContainsKey s.Name) then
                    symNameToGlobalIdx.[s.Name] <- globalSyms.Count
                    globalSyms.Add
                        { Name = s.Name
                          Bind = if weakSet.Contains s.Name then STB_WEAK else STB_GLOBAL
                          Type = stype
                          Shndx = uint16 shIdx
                          Value = uint64 s.Offset
                          Size = uint64 s.Size }
            else
                if not (symNameToLocalIdx.ContainsKey s.Name) then
                    symNameToLocalIdx.[s.Name] <- localSyms.Count
                    localSyms.Add
                        { Name = s.Name
                          Bind = STB_LOCAL
                          Type = stype
                          Shndx = uint16 shIdx
                          Value = uint64 s.Offset
                          Size = uint64 s.Size }

    // Collect undefined external symbols referenced by relocations
    let ensureSym (name: string) =
        if not (symNameToLocalIdx.ContainsKey name) && not (symNameToGlobalIdx.ContainsKey name) then
            symNameToGlobalIdx.[name] <- globalSyms.Count
            globalSyms.Add
                { Name = name
                  Bind = STB_GLOBAL
                  Type = STT_NOTYPE
                  Shndx = 0us
                  Value = 0UL
                  Size = 0UL }

    for r in m.Relocations do ensureSym r.Symbol
    for r in m.DataRelocations do ensureSym r.Symbol

    let firstGlobalIdx = localSyms.Count
    let allSyms = Array.zeroCreate<ElfSym> (firstGlobalIdx + globalSyms.Count)
    for i = 0 to firstGlobalIdx - 1 do allSyms.[i] <- localSyms.[i]
    for i = 0 to globalSyms.Count - 1 do allSyms.[firstGlobalIdx + i] <- globalSyms.[i]

    let resolveSymIdx (name: string) : uint32 =
        match symNameToLocalIdx.TryGetValue name with
        | true, idx -> uint32 idx
        | _ ->
            match symNameToGlobalIdx.TryGetValue name with
            | true, gidx -> uint32 (firstGlobalIdx + gidx)
            | _ -> 0u

    // ---- Build .rela.text (with PIE-safe Abs64 lowering on x86-64 & ARM64!) ----
    let textRelas = ResizeArray<ElfRela>(m.Relocations.Length)
    for r in m.Relocations do
        let symIdx = resolveSymIdx r.Symbol
        let isLocalDefined = definedByName.ContainsKey r.Symbol
        if isArm64 then
            match r.Kind with
            | CallRel ->
                textRelas.Add { Offset = uint64 r.Site.Pos; SymIdx = symIdx; RelType = R_AARCH64_CALL26; Addend = r.Addend }
            | LeaRel ->
                textRelas.Add { Offset = uint64 r.Site.Pos; SymIdx = symIdx; RelType = R_AARCH64_ADR_PREL_PG_HI21; Addend = r.Addend }
            | Abs64 ->
                let pos = r.Site.Pos
                if pos = r.Offset && pos >= 0 && pos + 16 <= textBytes.Length && (pos &&& 3) = 0 then
                    // Rewrite 16B MovImm64Fixed in-place to ADRP + ADD (or ADRP + LDR GOT for externals) + NOP + NOP!
                    let w0 = Js.Asm.Arm64Asm.readWord textBytes pos
                    let rd = int (w0 &&& 31u)
                    Js.Asm.Arm64Asm.writeWord textBytes pos (Js.Asm.Arm64Asm.adrp rd 0L)
                    if isLocalDefined || r.Addend <> 0L then
                        Js.Asm.Arm64Asm.writeWord textBytes (pos + 4) (Js.Asm.Arm64Asm.addImm true rd rd 0)
                        textRelas.Add { Offset = uint64 pos; SymIdx = symIdx; RelType = R_AARCH64_ADR_PREL_PG_HI21; Addend = r.Addend }
                        textRelas.Add { Offset = uint64 (pos + 4); SymIdx = symIdx; RelType = R_AARCH64_ADD_ABS_LO12_NC; Addend = r.Addend }
                    else
                        Js.Asm.Arm64Asm.writeWord textBytes (pos + 4) (Js.Asm.Arm64Asm.ldrX rd rd 0)
                        textRelas.Add { Offset = uint64 pos; SymIdx = symIdx; RelType = R_AARCH64_ADR_GOT_PAGE; Addend = 0L }
                        textRelas.Add { Offset = uint64 (pos + 4); SymIdx = symIdx; RelType = R_AARCH64_LD64_GOT_LO12_NC; Addend = 0L }
                    Js.Asm.Arm64Asm.writeWord textBytes (pos + 8) (Js.Asm.Arm64Asm.nop ())
                    Js.Asm.Arm64Asm.writeWord textBytes (pos + 12) (Js.Asm.Arm64Asm.nop ())
                else
                    textRelas.Add { Offset = uint64 pos; SymIdx = symIdx; RelType = R_AARCH64_ABS64; Addend = r.Addend }
            | Arm64TlsHi12 ->
                textRelas.Add { Offset = uint64 r.Site.Pos; SymIdx = symIdx; RelType = R_AARCH64_TLSLE_ADD_TPREL_HI12; Addend = r.Addend }
            | Arm64TlsLo12 ->
                textRelas.Add { Offset = uint64 r.Site.Pos; SymIdx = symIdx; RelType = R_AARCH64_TLSLE_ADD_TPREL_LO12_NC; Addend = r.Addend }
            | TlsTpoff32 ->
                failwith "ElfWriter: TlsTpoff32 is x86-64 only"
        else
            match r.Kind with
            | CallRel ->
                textRelas.Add { Offset = uint64 r.Site.Pos; SymIdx = symIdx; RelType = R_X86_64_PLT32; Addend = r.Addend - 4L }
            | LeaRel ->
                textRelas.Add { Offset = uint64 r.Site.Pos; SymIdx = symIdx; RelType = R_X86_64_PC32; Addend = r.Addend - 4L }
            | TlsTpoff32 ->
                textRelas.Add { Offset = uint64 r.Site.Pos; SymIdx = symIdx; RelType = R_X86_64_TPOFF32; Addend = r.Addend }
            | Abs64 ->
                // Rewrite 10B movabs into PIE-safe 7B `lea/mov [rip+disp32]` + 3B NOP!
                let pos = r.Site.Pos
                if pos = r.Offset && pos >= 0 && pos + 10 <= textBytes.Length &&
                   (textBytes.[pos] &&& 0xFEuy) = 0x48uy && (textBytes.[pos + 1] &&& 0xF8uy) = 0xB8uy then
                    let reg = (int (textBytes.[pos] &&& 1uy) <<< 3) ||| int (textBytes.[pos + 1] &&& 7uy)
                    let useGot = (not isLocalDefined) && r.Addend = 0L
                    textBytes.[pos] <- if reg >= 8 then 0x4Cuy else 0x48uy
                    textBytes.[pos + 1] <- if useGot then 0x8Buy else 0x8Duy
                    textBytes.[pos + 2] <- byte (((reg &&& 7) <<< 3) ||| 5)
                    textBytes.[pos + 3] <- 0uy
                    textBytes.[pos + 4] <- 0uy
                    textBytes.[pos + 5] <- 0uy
                    textBytes.[pos + 6] <- 0uy
                    textBytes.[pos + 7] <- 0x0Fuy
                    textBytes.[pos + 8] <- 0x1Fuy
                    textBytes.[pos + 9] <- 0x00uy
                    let rtype = if useGot then R_X86_64_GOTPCREL else R_X86_64_PC32
                    textRelas.Add { Offset = uint64 (pos + 3); SymIdx = symIdx; RelType = rtype; Addend = r.Addend - 4L }
                else
                    textRelas.Add { Offset = uint64 (pos + 2); SymIdx = symIdx; RelType = R_X86_64_64; Addend = r.Addend }
            | Arm64TlsHi12 | Arm64TlsLo12 ->
                failwith "ElfWriter: ARM64 TLS reloc on x86-64"

    // ---- Build .rela.rodata & .rela.data ----
    let roRelas = ResizeArray<ElfRela>()
    let dataRelas = ResizeArray<ElfRela>()
    let abs64RelType = if isArm64 then R_AARCH64_ABS64 else R_X86_64_64
    let abs32RelType = if isArm64 then R_AARCH64_ABS32 else R_X86_64_32
    let pc32RelType = if isArm64 then R_AARCH64_PREL32 else R_X86_64_PC32

    for dr in m.DataRelocations do
        let rela = { Offset = uint64 dr.Offset; SymIdx = resolveSymIdx dr.Symbol; RelType = abs64RelType; Addend = dr.Addend }
        if dr.Section = ".rodata" then roRelas.Add rela
        elif dr.Section = ".data" then dataRelas.Add rela

    // ---- Build .strtab, .symtab, .rela.* sections, .note.GNU-stack, .shstrtab ----
    let strtab = GrowBuf(256)
    strtab.WriteU8 0uy
    let symNameOffs = Array.zeroCreate<uint32> allSyms.Length
    for i = 0 to allSyms.Length - 1 do
        if allSyms.[i].Name.Length = 0 then
            symNameOffs.[i] <- 0u
        else
            symNameOffs.[i] <- uint32 strtab.Length
            strtab.WriteCString allSyms.[i].Name
    let strtabBytes = strtab.ToArray()

    let symtabBuf = GrowBuf(allSyms.Length * 24)
    for i = 0 to allSyms.Length - 1 do
        let s = allSyms.[i]
        symtabBuf.WriteU32 symNameOffs.[i]
        symtabBuf.WriteU8((s.Bind <<< 4) ||| (s.Type &&& 0x0Fuy))
        symtabBuf.WriteU8 0uy // st_other = STV_DEFAULT
        symtabBuf.WriteU16 s.Shndx
        symtabBuf.WriteU64 s.Value
        symtabBuf.WriteU64 s.Size
    let symtabBytes = symtabBuf.ToArray()

    let strtabIdx =
        addSec { Name = ".strtab"; Type = SHT_STRTAB; Flags = 0UL; Data = strtabBytes; VirtualSize = uint64 strtabBytes.Length; Link = 0u; Info = 0u; Addralign = 1UL; Entsize = 0UL }
    let symtabIdx =
        addSec { Name = ".symtab"; Type = SHT_SYMTAB; Flags = 0UL; Data = symtabBytes; VirtualSize = uint64 symtabBytes.Length; Link = uint32 strtabIdx; Info = uint32 firstGlobalIdx; Addralign = 8UL; Entsize = 24UL }

    let addRelaSec (name: string) (targetSecIdx: int) (relas: ResizeArray<ElfRela>) =
        if targetSecIdx > 0 && relas.Count > 0 then
            let bytes = encodeRelaSection relas
            ignore (addSec { Name = name; Type = SHT_RELA; Flags = 0UL; Data = bytes; VirtualSize = uint64 bytes.Length; Link = uint32 symtabIdx; Info = uint32 targetSecIdx; Addralign = 8UL; Entsize = 24UL })

    addRelaSec ".rela.text" textIdx textRelas
    addRelaSec ".rela.rodata" rodataIdx roRelas
    addRelaSec ".rela.data" dataIdx dataRelas

    if ehFrameIdx > 0 && ehFrameRelocs.Length > 0 then
        let ehRelas = ResizeArray<ElfRela>(ehFrameRelocs.Length)
        let textSym = secSymIdx.[textIdx]
        for (off, funcOff) in ehFrameRelocs do
            ehRelas.Add { Offset = uint64 off; SymIdx = textSym; RelType = pc32RelType; Addend = funcOff }
        addRelaSec ".rela.eh_frame" ehFrameIdx ehRelas

    if debugLineIdx > 0 && debugLineRelocs.Length > 0 then
        let dlRelas = ResizeArray<ElfRela>(debugLineRelocs.Length)
        let textSym = secSymIdx.[textIdx]
        for (off, textOff) in debugLineRelocs do
            dlRelas.Add { Offset = uint64 off; SymIdx = textSym; RelType = abs64RelType; Addend = textOff }
        addRelaSec ".rela.debug_line" debugLineIdx dlRelas

    if debugInfoIdx > 0 && debugInfoRelocs.Length > 0 then
        let diRelas = ResizeArray<ElfRela>(debugInfoRelocs.Length)
        for r in debugInfoRelocs do
            let tgtSec = sectionIdxOf r.TargetSection
            if tgtSec > 0 then
                let tgtSym = secSymIdx.[tgtSec]
                let rtype = if r.Is64 then abs64RelType else abs32RelType
                diRelas.Add { Offset = uint64 r.Offset; SymIdx = tgtSym; RelType = rtype; Addend = r.Addend }
        addRelaSec ".rela.debug_info" debugInfoIdx diRelas

    // Non-executable stack note (silences linker executable-stack warning)
    ignore (addSec { Name = ".note.GNU-stack"; Type = SHT_PROGBITS; Flags = 0UL; Data = [||]; VirtualSize = 0UL; Link = 0u; Info = 0u; Addralign = 1UL; Entsize = 0UL })

    // .shstrtab
    let shstrtabIdx = sections.Count
    let shstr = GrowBuf(256)
    shstr.WriteU8 0uy
    let secNameOffs = Array.zeroCreate<uint32> (sections.Count + 1)
    for i = 1 to sections.Count - 1 do
        secNameOffs.[i] <- uint32 shstr.Length
        shstr.WriteCString sections.[i].Name
    secNameOffs.[shstrtabIdx] <- uint32 shstr.Length
    shstr.WriteCString ".shstrtab"
    let shstrBytes = shstr.ToArray()
    ignore (addSec { Name = ".shstrtab"; Type = SHT_STRTAB; Flags = 0UL; Data = shstrBytes; VirtualSize = uint64 shstrBytes.Length; Link = 0u; Info = 0u; Addralign = 1UL; Entsize = 0UL })

    // ---- Assemble final ELF64 binary ----
    let out = GrowBuf(4096)
    // Reserve 64-byte Elf64_Ehdr
    for _ = 1 to 64 do out.WriteU8 0uy

    let secOffsets = Array.zeroCreate<uint64> sections.Count
    for i = 1 to sections.Count - 1 do
        let s = sections.[i]
        if s.Type = SHT_NOBITS then
            secOffsets.[i] <- uint64 out.Length
        else
            let al = max 1 (int s.Addralign)
            out.PadTo(al, 0uy)
            secOffsets.[i] <- uint64 out.Length
            out.WriteBytes s.Data

    // Section header table (8-byte aligned)
    out.PadTo(8, 0uy)
    let shoff = uint64 out.Length
    for i = 0 to sections.Count - 1 do
        let s = sections.[i]
        out.WriteU32 secNameOffs.[i]
        out.WriteU32 s.Type
        out.WriteU64 s.Flags
        out.WriteU64 0UL // sh_addr
        out.WriteU64 secOffsets.[i]
        out.WriteU64 s.VirtualSize
        out.WriteU32 s.Link
        out.WriteU32 s.Info
        out.WriteU64 s.Addralign
        out.WriteU64 s.Entsize

    let bytes = out.ToArray()
    // Patch Elf64_Ehdr at offset 0
    let w16 off (v: uint16) =
        bytes.[off] <- byte (v &&& 0xFFus)
        bytes.[off + 1] <- byte ((v >>> 8) &&& 0xFFus)
    let w32 off (v: uint32) =
        bytes.[off] <- byte (v &&& 0xFFu)
        bytes.[off + 1] <- byte ((v >>> 8) &&& 0xFFu)
        bytes.[off + 2] <- byte ((v >>> 16) &&& 0xFFu)
        bytes.[off + 3] <- byte ((v >>> 24) &&& 0xFFu)
    let w64 off (v: uint64) =
        for k = 0 to 7 do bytes.[off + k] <- byte ((v >>> (k * 8)) &&& 0xFFUL)

    bytes.[0] <- 0x7Fuy; bytes.[1] <- byte 'E'; bytes.[2] <- byte 'L'; bytes.[3] <- byte 'F'
    bytes.[4] <- 2uy // ELFCLASS64
    bytes.[5] <- 1uy // ELFDATA2LSB
    bytes.[6] <- 1uy // EV_CURRENT
    bytes.[7] <- 0uy // ELFOSABI_NONE
    w16 16 ET_REL
    w16 18 machine
    w32 20 1u        // e_version
    w64 24 0UL       // e_entry
    w64 32 0UL       // e_phoff
    w64 40 shoff     // e_shoff
    w32 48 0u        // e_flags
    w16 52 64us      // e_ehsize
    w16 54 0us       // e_phentsize
    w16 56 0us       // e_phnum
    w16 58 64us      // e_shentsize
    w16 60 (uint16 sections.Count)
    w16 62 (uint16 shstrtabIdx)
    bytes

/// Write a relocatable ELF64 `.o` file with default `.eh_frame` unwind tables.
let writeObject (m: AotModule) : byte[] =
    writeObjectWithOptions defaultOptions m
