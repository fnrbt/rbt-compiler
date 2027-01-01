/// Pure freestanding PE/COFF relocatable object (`.obj`) writer for x86-64 and ARM64.
///
/// Emits valid COFF objects with:
///   - `.text`, `.rdata`, `.data`
///   - `.pdata` + `.xdata` (Win64 SEH unwind tables for compiled functions)
///   - `.debug_line` (DWARF v4 line table when debug info is supplied)
///   - COFF symbol table + string table + COFF relocations
///
/// 100% `#if RBT -warnaserror` clean (zero System.IO, zero BCL-only deps).
module Js.Asm.CoffWriter

open System
open System.Collections.Generic
open Js.Asm.Target
open Js.Asm.AotObject
open Js.Asm.DwarfEmit

[<Literal>]
let private IMAGE_FILE_MACHINE_AMD64 = 0x8664us
[<Literal>]
let private IMAGE_FILE_MACHINE_ARM64 = 0xAA64us

[<Literal>]
let private IMAGE_SCN_CNT_CODE = 0x00000020u
[<Literal>]
let private IMAGE_SCN_CNT_INITIALIZED_DATA = 0x00000040u
[<Literal>]
let private IMAGE_SCN_MEM_DISCARDABLE = 0x02000000u
[<Literal>]
let private IMAGE_SCN_MEM_EXECUTE = 0x20000000u
[<Literal>]
let private IMAGE_SCN_MEM_READ = 0x40000000u
[<Literal>]
let private IMAGE_SCN_MEM_WRITE = 0x80000000u
[<Literal>]
let private IMAGE_SCN_ALIGN_4BYTES = 0x00300000u
[<Literal>]
let private IMAGE_SCN_ALIGN_8BYTES = 0x00400000u
[<Literal>]
let private IMAGE_SCN_ALIGN_16BYTES = 0x00500000u

[<Literal>]
let private IMAGE_REL_AMD64_ADDR64 = 0x0001us
[<Literal>]
let private IMAGE_REL_AMD64_ADDR32NB = 0x0003us
[<Literal>]
let private IMAGE_REL_AMD64_REL32 = 0x0004us

[<Literal>]
let private IMAGE_REL_ARM64_ADDR32NB = 0x0002us
[<Literal>]
let private IMAGE_REL_ARM64_BRANCH26 = 0x0003us
[<Literal>]
let private IMAGE_REL_ARM64_ADDR64 = 0x000Eus

[<Literal>]
let private IMAGE_SYM_CLASS_EXTERNAL = 2uy
[<Literal>]
let private IMAGE_SYM_CLASS_STATIC = 3uy

type private CoffReloc = {
    VirtualAddress: uint32
    SymbolTableIndex: uint32
    RelocType: uint16
}

type private CoffSection = {
    Name: string
    Data: byte[]
    Characteristics: uint32
    Relocs: ResizeArray<CoffReloc>
}

type private CoffSym = {
    Name: string
    Value: uint32
    SectionNumber: int16
    Type: uint16
    StorageClass: byte
}

/// Write a relocatable PE/COFF `.obj` file directly from an `AotModule` with optional
/// Win64 `.pdata`/`.xdata` unwind tables and `.debug_line`.
let writeObjectWithOptions (debugOpt: DebugInfoBundle option) (m: AotModule) : byte[] =
    if m.Arch <> X64 && m.Arch <> Arm64 then
        failwithf "CoffWriter: unsupported arch %A (expected X64 or Arm64)" m.Arch
    let isArm64 = m.Arch = Arm64
    let machine = if isArm64 then IMAGE_FILE_MACHINE_ARM64 else IMAGE_FILE_MACHINE_AMD64

    let textBytes = Array.copy m.Text
    let rdataBytes = Array.copy m.Rodata
    let dataBytes = Array.copy m.Data

    let sections = ResizeArray<CoffSection>(8)
    let addSec (name: string) (data: byte[]) (chars: uint32) : int =
        sections.Add { Name = name; Data = data; Characteristics = chars; Relocs = ResizeArray() }
        sections.Count // COFF section numbers are 1-based!

    let textSec = addSec ".text" textBytes (IMAGE_SCN_CNT_CODE ||| IMAGE_SCN_MEM_EXECUTE ||| IMAGE_SCN_MEM_READ ||| IMAGE_SCN_ALIGN_16BYTES)
    let rdataSec =
        if rdataBytes.Length > 0 then
            addSec ".rdata" rdataBytes (IMAGE_SCN_CNT_INITIALIZED_DATA ||| IMAGE_SCN_MEM_READ ||| IMAGE_SCN_ALIGN_16BYTES)
        else 0
    let dataSec =
        if dataBytes.Length > 0 then
            addSec ".data" dataBytes (IMAGE_SCN_CNT_INITIALIZED_DATA ||| IMAGE_SCN_MEM_READ ||| IMAGE_SCN_MEM_WRITE ||| IMAGE_SCN_ALIGN_16BYTES)
        else 0

    let unwindFuncs =
        match debugOpt with
        | Some dbg when dbg.UnwindFuncs.Length > 0 -> dbg.UnwindFuncs
        | _ -> defaultUnwindFuncs m.Arch m.Symbols

    let pdataBytes, pdataRelocs, xdataBytes =
        if not isArm64 && unwindFuncs.Length > 0 then buildWin64PdataXdata unwindFuncs
        else [||], [||], [||]

    let xdataSec =
        if xdataBytes.Length > 0 then
            addSec ".xdata" xdataBytes (IMAGE_SCN_CNT_INITIALIZED_DATA ||| IMAGE_SCN_MEM_READ ||| IMAGE_SCN_ALIGN_4BYTES)
        else 0
    let pdataSec =
        if pdataBytes.Length > 0 then
            addSec ".pdata" pdataBytes (IMAGE_SCN_CNT_INITIALIZED_DATA ||| IMAGE_SCN_MEM_READ ||| IMAGE_SCN_ALIGN_4BYTES)
        else 0

    let debugLineBytes, debugLineRelocs =
        match debugOpt with
        | Some dbg when dbg.LineEntries.Length > 0 || dbg.SourceFiles.Length > 0 ->
            buildDebugLine m.Arch textBytes.Length dbg.SourceFiles dbg.LineEntries
        | _ -> [||], [||]

    let debugLineSec =
        if debugLineBytes.Length > 0 then
            addSec ".debug_line" debugLineBytes (IMAGE_SCN_CNT_INITIALIZED_DATA ||| IMAGE_SCN_MEM_READ ||| IMAGE_SCN_MEM_DISCARDABLE ||| IMAGE_SCN_ALIGN_4BYTES)
        else 0

    // Symbol table
    let syms = ResizeArray<CoffSym>()
#if RBT
    let symIdxByName = Dictionary<string, uint32>()
#else
    let symIdxByName = Dictionary<string, uint32>(StringComparer.Ordinal)
#endif
    let addSym (s: CoffSym) : uint32 =
        let idx = uint32 syms.Count
        syms.Add s
        idx

    // Section symbols
    let secSymByNum = Dictionary<int, uint32>()
    for i = 0 to sections.Count - 1 do
        let secNum = i + 1
        let idx = addSym { Name = sections.[i].Name; Value = 0u; SectionNumber = int16 secNum; Type = 0us; StorageClass = IMAGE_SYM_CLASS_STATIC }
        secSymByNum.[secNum] <- idx

    let secNumOf (secName: string) : int =
        match secName with
        | ".text" -> textSec
        | ".rodata" | ".rdata" -> rdataSec
        | ".data" -> dataSec
        | ".xdata" -> xdataSec
        | ".pdata" -> pdataSec
        | _ -> 0

    for s in m.Symbols do
        let sn = secNumOf s.Section
        if sn > 0 && not (symIdxByName.ContainsKey s.Name) then
            let idx =
                addSym
                    { Name = s.Name
                      Value = uint32 s.Offset
                      SectionNumber = int16 sn
                      Type = if s.Section = ".text" then 0x20us else 0us
                      StorageClass = if s.IsExported then IMAGE_SYM_CLASS_EXTERNAL else IMAGE_SYM_CLASS_STATIC }
            symIdxByName.[s.Name] <- idx

    let resolveOrAddExtern (name: string) : uint32 =
        match symIdxByName.TryGetValue name with
        | true, idx -> idx
        | _ ->
            let idx = addSym { Name = name; Value = 0u; SectionNumber = 0s; Type = 0us; StorageClass = IMAGE_SYM_CLASS_EXTERNAL }
            symIdxByName.[name] <- idx
            idx

    let writeI32LE (b: byte[]) (off: int) (v: int32) =
        b.[off] <- byte (v &&& 0xFF)
        b.[off + 1] <- byte ((v >>> 8) &&& 0xFF)
        b.[off + 2] <- byte ((v >>> 16) &&& 0xFF)
        b.[off + 3] <- byte ((v >>> 24) &&& 0xFF)

    let writeI64LE (b: byte[]) (off: int) (v: int64) =
        for k = 0 to 7 do b.[off + k] <- byte ((v >>> (k * 8)) &&& 0xFFL)

    // .text relocations
    let textRelocList = sections.[textSec - 1].Relocs
    for r in m.Relocations do
        let sidx = resolveOrAddExtern r.Symbol
        if isArm64 then
            match r.Kind with
            | CallRel ->
                textRelocList.Add { VirtualAddress = uint32 r.Site.Pos; SymbolTableIndex = sidx; RelocType = IMAGE_REL_ARM64_BRANCH26 }
            | Abs64 ->
                textRelocList.Add { VirtualAddress = uint32 r.Site.Pos; SymbolTableIndex = sidx; RelocType = IMAGE_REL_ARM64_ADDR64 }
            | _ -> ()
        else
            match r.Kind with
            | CallRel | LeaRel ->
                if r.Addend <> 0L && r.Site.Pos + 4 <= textBytes.Length then
                    writeI32LE textBytes r.Site.Pos (int32 r.Addend)
                textRelocList.Add { VirtualAddress = uint32 r.Site.Pos; SymbolTableIndex = sidx; RelocType = IMAGE_REL_AMD64_REL32 }
            | Abs64 ->
                let immOff = r.Site.Pos + 2
                if r.Addend <> 0L && immOff + 8 <= textBytes.Length then
                    writeI64LE textBytes immOff r.Addend
                textRelocList.Add { VirtualAddress = uint32 immOff; SymbolTableIndex = sidx; RelocType = IMAGE_REL_AMD64_ADDR64 }
            | _ -> ()

    // Data relocations
    let addr64Type = if isArm64 then IMAGE_REL_ARM64_ADDR64 else IMAGE_REL_AMD64_ADDR64
    let addr32NbType = if isArm64 then IMAGE_REL_ARM64_ADDR32NB else IMAGE_REL_AMD64_ADDR32NB
    for dr in m.DataRelocations do
        let sn = secNumOf dr.Section
        if sn > 0 then
            let sec = sections.[sn - 1]
            if dr.Addend <> 0L && dr.Offset + 8 <= sec.Data.Length then
                writeI64LE sec.Data dr.Offset dr.Addend
            sec.Relocs.Add { VirtualAddress = uint32 dr.Offset; SymbolTableIndex = resolveOrAddExtern dr.Symbol; RelocType = addr64Type }

    // .pdata relocations (IMAGE_REL_AMD64_ADDR32NB)
    if pdataSec > 0 then
        let pSec = sections.[pdataSec - 1]
        for (pOff, tgtSecName, tgtOff) in pdataRelocs do
            let tsn = secNumOf tgtSecName
            if tsn > 0 then
                writeI32LE pSec.Data pOff tgtOff
                pSec.Relocs.Add { VirtualAddress = uint32 pOff; SymbolTableIndex = secSymByNum.[tsn]; RelocType = addr32NbType }

    // .debug_line relocations
    if debugLineSec > 0 then
        let dlSec = sections.[debugLineSec - 1]
        for (dlOff, textOff) in debugLineRelocs do
            if textOff <> 0L && dlOff + 8 <= dlSec.Data.Length then
                writeI64LE dlSec.Data dlOff textOff
            dlSec.Relocs.Add { VirtualAddress = uint32 dlOff; SymbolTableIndex = secSymByNum.[textSec]; RelocType = addr64Type }

    // Build COFF string table (starts with 4-byte total size including itself)
    let strtab = GrowBuf(128)
    strtab.WriteU32 4u
    let internLongName (name: string) : uint32 =
        let off = uint32 strtab.Length
        strtab.WriteCString name
        off

    // Section name encoding (<= 8 chars inline, else "/offset" in string table)
    let secName8 = Array.zeroCreate<byte[]> sections.Count
    for i = 0 to sections.Count - 1 do
        let n = sections.[i].Name
        let raw = Array.zeroCreate<byte> 8
        if n.Length <= 8 then
            for k = 0 to n.Length - 1 do raw.[k] <- byte n.[k]
        else
            let off = internLongName n
            let s = "/" + string off
            for k = 0 to min 7 (s.Length - 1) do raw.[k] <- byte s.[k]
        secName8.[i] <- raw

    // Symbol name encoding
    let symName8 = Array.zeroCreate<byte[]> syms.Count
    for i = 0 to syms.Count - 1 do
        let n = syms.[i].Name
        let raw = Array.zeroCreate<byte> 8
        if n.Length <= 8 then
            for k = 0 to n.Length - 1 do raw.[k] <- byte n.[k]
        else
            let off = internLongName n
            // Zeroes in first 4 bytes, string table offset in bytes 4..7
            raw.[4] <- byte (off &&& 0xFFu)
            raw.[5] <- byte ((off >>> 8) &&& 0xFFu)
            raw.[6] <- byte ((off >>> 16) &&& 0xFFu)
            raw.[7] <- byte ((off >>> 24) &&& 0xFFu)
        symName8.[i] <- raw

    strtab.PatchU32(0, uint32 strtab.Length)

    // Lay out COFF binary: 20-byte header + N*40-byte section headers + section data + relocs + symtab + strtab
    let out = GrowBuf(2048)
    let headerSize = 20 + sections.Count * 40
    for _ = 1 to headerSize do out.WriteU8 0uy

    let secDataOffs = Array.zeroCreate<uint32> sections.Count
    let secRelocOffs = Array.zeroCreate<uint32> sections.Count
    for i = 0 to sections.Count - 1 do
        let s = sections.[i]
        if s.Data.Length > 0 then
            out.PadTo(4, 0uy)
            secDataOffs.[i] <- uint32 out.Length
            out.WriteBytes s.Data
        if s.Relocs.Count > 0 then
            secRelocOffs.[i] <- uint32 out.Length
            for r in s.Relocs do
                out.WriteU32 r.VirtualAddress
                out.WriteU32 r.SymbolTableIndex
                out.WriteU16 r.RelocType

    let symtabOff = uint32 out.Length
    for i = 0 to syms.Count - 1 do
        let s = syms.[i]
        out.WriteBytes symName8.[i]
        out.WriteU32 s.Value
        out.WriteU16(uint16 s.SectionNumber)
        out.WriteU16 s.Type
        out.WriteU8 s.StorageClass
        out.WriteU8 0uy // NumberOfAuxSymbols
    out.WriteBytes(strtab.ToArray())

    let bytes = out.ToArray()
    let w16 off (v: uint16) =
        bytes.[off] <- byte (v &&& 0xFFus)
        bytes.[off + 1] <- byte ((v >>> 8) &&& 0xFFus)
    let w32 off (v: uint32) =
        bytes.[off] <- byte (v &&& 0xFFu)
        bytes.[off + 1] <- byte ((v >>> 8) &&& 0xFFu)
        bytes.[off + 2] <- byte ((v >>> 16) &&& 0xFFu)
        bytes.[off + 3] <- byte ((v >>> 24) &&& 0xFFu)

    // COFF File Header (20 bytes)
    w16 0 machine
    w16 2 (uint16 sections.Count)
    w32 4 0u         // TimeDateStamp (deterministic = 0)
    w32 8 symtabOff
    w32 12 (uint32 syms.Count)
    w16 16 0us       // SizeOfOptionalHeader
    w16 18 0us       // Characteristics

    // Section Headers (40 bytes each)
    for i = 0 to sections.Count - 1 do
        let off = 20 + i * 40
        let s = sections.[i]
        for k = 0 to 7 do bytes.[off + k] <- secName8.[i].[k]
        w32 (off + 8) 0u                        // VirtualSize (0 in .obj)
        w32 (off + 12) 0u                       // VirtualAddress
        w32 (off + 16) (uint32 s.Data.Length)   // SizeOfRawData
        w32 (off + 20) secDataOffs.[i]          // PointerToRawData
        w32 (off + 24) secRelocOffs.[i]         // PointerToRelocations
        w32 (off + 28) 0u                       // PointerToLinenumbers
        w16 (off + 32) (uint16 s.Relocs.Count)  // NumberOfRelocations
        w16 (off + 34) 0us                      // NumberOfLinenumbers
        w32 (off + 36) s.Characteristics

    bytes

/// Write a relocatable PE/COFF `.obj` file with default Win64 `.pdata`/`.xdata` unwind tables.
let writeObject (m: AotModule) : byte[] =
    writeObjectWithOptions None m
