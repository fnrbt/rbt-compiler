/// Relocatable AOT object representation, binary GC stack-map table codec,
/// and dead-code-eliminating static bundle linker.
module Js.Asm.AotObject

open System
open System.Collections.Generic
open System.IO
open System.Text
open Js.Asm.BackendInterface

/// Relocation kind emitted by symbolic code generation.
type RelocKind =
    | CallRel
    | LeaRel
    | Abs64

/// Symbolic relocation inside a `.text` buffer.
[<Struct>]
type SymbolReloc = {
    /// Start offset of the instruction inside `.text` (relative to module `.text` base).
    Offset: int
    /// Target-neutral patch site (`Site.Pos` is relative to module `.text` base).
    Site: Site
    Kind: RelocKind
    Symbol: string
    Addend: int64
}

/// Defined symbol within an `AotModule`.
type SymbolDef = {
    Name: string
    /// Section name, typically `".text"` or `".rodata"`.
    Section: string
    Offset: int
    Size: int
    IsExported: bool
}

/// Static safepoint descriptor mapping a code offset (typically the return PC
/// immediately following a safepoint call) to frame root-slot metadata.
type SafepointRecord = {
    CodeOffset: int
    FrameSize: int
    BaseOffset: int
    SlotCount: int
    BitmapWords: uint64[]
    ArgsArea: bool
}

/// Static GC table entry for one compiled function.
type FuncGcTableEntry = {
    Name: string
    CodeOffset: int
    CodeSize: int
    FrameSize: int
    Safepoints: SafepointRecord[]
}

/// An 8-byte absolute address stored in a data section (`.rodata` or `.data`):
/// the linker writes `address(Symbol) + Addend` at `Offset` (little-endian),
/// e.g. the slots of a function table or a pointer-valued global.
type DataReloc = {
    /// `".rodata"` or `".data"`.
    Section: string
    /// Offset of the 8-byte slot inside the module's `Section` bytes.
    Offset: int
    Symbol: string
    Addend: int64
}

/// Position-independent, relocatable AOT compilation artifact.
type AotModule = {
    Arch: Js.Asm.Target.Arch
    Text: byte[]
    Rodata: byte[]
    /// Writable initialized data (`.data` symbols). Empty for producers that
    /// emit none (the JIT path and plain function modules).
    Data: byte[]
    Symbols: SymbolDef[]
    /// Relocations inside `.text`.
    Relocations: SymbolReloc[]
    /// Absolute 8-byte relocations inside `.rodata` / `.data`.
    DataRelocations: DataReloc[]
    GcTable: FuncGcTableEntry[]
}

/// A module with no sections, symbols or relocations.
let emptyModule (arch: Js.Asm.Target.Arch) : AotModule =
    { Arch = arch
      Text = [||]
      Rodata = [||]
      Data = [||]
      Symbols = [||]
      Relocations = [||]
      DataRelocations = [||]
      GcTable = [||] }

let private sectionBytes (m: AotModule) (section: string) =
    match section with
    | ".text" -> m.Text
    | ".rodata" -> m.Rodata
    | ".data" -> m.Data
    | other -> failwithf "AotObject: unknown section '%s'" other

[<Literal>]
let private GcTableMagic = "RBTGCTB1"

[<Literal>]
let private GcTableVersion = 1u

/// Look up the safepoint record at an exact `.text`-relative PC offset using binary search.
let findSafepoint (entries: FuncGcTableEntry[]) (pcOffset: int) : SafepointRecord option =
    let rec findFunc lo hi =
        if lo > hi then None
        else
            let mid = lo + (hi - lo) / 2
            let f = entries.[mid]
            if pcOffset < f.CodeOffset then findFunc lo (mid - 1)
            elif pcOffset >= f.CodeOffset + f.CodeSize then findFunc (mid + 1) hi
            else Some f
    let rec findSp (sps: SafepointRecord[]) lo hi =
        if lo > hi then None
        else
            let mid = lo + (hi - lo) / 2
            let sp = sps.[mid]
            if pcOffset < sp.CodeOffset then findSp sps lo (mid - 1)
            elif pcOffset > sp.CodeOffset then findSp sps (mid + 1) hi
            else Some sp
    if entries.Length = 0 then None
    else
        match findFunc 0 (entries.Length - 1) with
        | None -> None
        | Some f -> findSp f.Safepoints 0 (f.Safepoints.Length - 1)

/// Serialize sorted `FuncGcTableEntry` records into a compact deterministic
/// little-endian binary section (`RBTGCTB1`).
let serializeGcTable (entries: FuncGcTableEntry[]) : byte[] =
    let sortedFuncs =
        entries
        |> Array.map (fun e ->
            { e with Safepoints = e.Safepoints |> Array.sortBy (fun sp -> sp.CodeOffset) })
        |> Array.sortBy (fun e -> e.CodeOffset)
    let allSafepoints = ResizeArray<SafepointRecord>()
    let spStartByFunc = Array.zeroCreate<int> sortedFuncs.Length
    for i = 0 to sortedFuncs.Length - 1 do
        spStartByFunc.[i] <- allSafepoints.Count
        allSafepoints.AddRange sortedFuncs.[i].Safepoints

    let bitmapWords = ResizeArray<uint64>()
    let bitmapStartBySp = Array.zeroCreate<int> allSafepoints.Count
    for i = 0 to allSafepoints.Count - 1 do
        bitmapStartBySp.[i] <- bitmapWords.Count
        bitmapWords.AddRange allSafepoints.[i].BitmapWords

    use stringMs = new MemoryStream()
    let nameOffsets = Array.zeroCreate<int * int> sortedFuncs.Length
    for i = 0 to sortedFuncs.Length - 1 do
        let nameBytes = Encoding.UTF8.GetBytes sortedFuncs.[i].Name
        nameOffsets.[i] <- (int stringMs.Position, nameBytes.Length)
        stringMs.Write(nameBytes, 0, nameBytes.Length)
    let stringBytes = stringMs.ToArray()

    use ms = new MemoryStream()
    use bw = new BinaryWriter(ms, Encoding.UTF8, true)
    bw.Write(Encoding.ASCII.GetBytes GcTableMagic)
    bw.Write GcTableVersion
    bw.Write(uint32 sortedFuncs.Length)
    bw.Write(uint32 allSafepoints.Count)
    bw.Write(uint32 bitmapWords.Count)
    bw.Write(uint32 stringBytes.Length)

    for i = 0 to sortedFuncs.Length - 1 do
        let f = sortedFuncs.[i]
        let nameOff, nameLen = nameOffsets.[i]
        bw.Write f.CodeOffset
        bw.Write f.CodeSize
        bw.Write f.FrameSize
        bw.Write spStartByFunc.[i]
        bw.Write f.Safepoints.Length
        bw.Write nameOff
        bw.Write nameLen

    for i = 0 to allSafepoints.Count - 1 do
        let sp = allSafepoints.[i]
        bw.Write sp.CodeOffset
        bw.Write sp.FrameSize
        bw.Write sp.BaseOffset
        bw.Write sp.SlotCount
        bw.Write(if sp.ArgsArea then 1u else 0u)
        bw.Write bitmapStartBySp.[i]
        bw.Write sp.BitmapWords.Length

    for w in bitmapWords do
        bw.Write w
    bw.Write stringBytes
    bw.Flush()
    ms.ToArray()

/// Deserialize a binary GC stack-map table produced by `serializeGcTable`.
let deserializeGcTable (bytes: byte[]) : FuncGcTableEntry[] =
    use ms = new MemoryStream(bytes, false)
    use br = new BinaryReader(ms, Encoding.UTF8, false)
    let magic = Encoding.ASCII.GetString(br.ReadBytes(8))
    if magic <> GcTableMagic then
        failwithf "AotObject.deserializeGcTable: invalid magic '%s'" magic
    let version = br.ReadUInt32()
    if version <> GcTableVersion then
        failwithf "AotObject.deserializeGcTable: unsupported version %d" version
    let funcCount = int (br.ReadUInt32())
    let totalSps = int (br.ReadUInt32())
    let totalBitmapWords = int (br.ReadUInt32())
    let stringLen = int (br.ReadUInt32())

    let rawFuncs =
        Array.init funcCount (fun _ ->
            struct (br.ReadInt32(), br.ReadInt32(), br.ReadInt32(), br.ReadInt32(), br.ReadInt32(), br.ReadInt32(), br.ReadInt32()))
    let rawSps =
        Array.init totalSps (fun _ ->
            struct (br.ReadInt32(), br.ReadInt32(), br.ReadInt32(), br.ReadInt32(), br.ReadUInt32(), br.ReadInt32(), br.ReadInt32()))
    let bitmapWords = Array.init totalBitmapWords (fun _ -> br.ReadUInt64())
    let stringBytes = br.ReadBytes(stringLen)

    rawFuncs
    |> Array.map (fun struct (codeOff, codeSize, frameSize, spStart, spCount, nameOff, nameLen) ->
        let name = Encoding.UTF8.GetString(stringBytes, nameOff, nameLen)
        let sps =
            Array.init spCount (fun j ->
                let struct (spCodeOff, spFrame, spBase, spSlots, flags, bmStart, bmCount) = rawSps.[spStart + j]
                let words = Array.sub bitmapWords bmStart bmCount
                { CodeOffset = spCodeOff
                  FrameSize = spFrame
                  BaseOffset = spBase
                  SlotCount = spSlots
                  BitmapWords = words
                  ArgsArea = (flags &&& 1u) <> 0u })
        { Name = name
          CodeOffset = codeOff
          CodeSize = codeSize
          FrameSize = frameSize
          Safepoints = sps })

let private alignUp (value: int) (alignment: int) =
    if alignment <= 1 then value
    else ((value + alignment - 1) / alignment) * alignment

type private LinkedUnit = {
    Module: AotModule
    Def: SymbolDef
    Relocs: SymbolReloc list
    DataRelocs: DataReloc list
    GcEntry: FuncGcTableEntry option
}

/// Statically link one or more compatible `AotModule`s, retaining only symbols
/// transitively reachable from `entryRoots`. Intra-bundle `.text` `CallRel`/`LeaRel`
/// references are patched; unresolved external symbols and `.rodata`/`.data`
/// references remain as adjusted `Relocations`. `.rodata`/`.data` symbols are
/// kept when reachable, and their `DataRelocations` are rebased (and followed
/// for reachability, so a function table keeps the functions it names).
let linkStatic (modules: AotModule list) (entryRoots: string list) : AotModule =
    match modules with
    | [] -> emptyModule Js.Asm.Target.current
    | first :: rest ->
        let arch = first.Arch
        for m in rest do
            if m.Arch <> arch then
                failwithf "AotObject.linkStatic: cannot link %A module with %A module" m.Arch arch
        let masm = Js.Asm.Masm.forTarget arch

        let unitsByName = Dictionary<string, LinkedUnit>(StringComparer.Ordinal)
        for m in modules do
            let gcByName =
                m.GcTable
                |> Array.map (fun g -> g.Name, g)
                |> dict
            for sym in m.Symbols do
                let symRelocs =
                    m.Relocations
                    |> Array.filter (fun r ->
                        sym.Section = ".text"
                        && r.Offset >= sym.Offset
                        && r.Offset < sym.Offset + sym.Size)
                    |> Array.toList
                let symDataRelocs =
                    m.DataRelocations
                    |> Array.filter (fun r ->
                        r.Section = sym.Section
                        && r.Offset >= sym.Offset
                        && r.Offset < sym.Offset + sym.Size)
                    |> Array.toList
                let gcEntry =
                    if sym.Section = ".text" then
                        match gcByName.TryGetValue sym.Name with
                        | true, g -> Some g
                        | _ -> None
                    else
                        None
                unitsByName.[sym.Name] <-
                    { Module = m
                      Def = sym
                      Relocs = symRelocs
                      DataRelocs = symDataRelocs
                      GcEntry = gcEntry }

        // BFS from entry roots for dead-code elimination.
        let reachable = ResizeArray<LinkedUnit>()
        let seen = HashSet<string>(StringComparer.Ordinal)
        let queue = Queue<string>()
        for root in entryRoots do
            if seen.Add root then queue.Enqueue root
        while queue.Count > 0 do
            let name = queue.Dequeue()
            match unitsByName.TryGetValue name with
            | true, u ->
                reachable.Add u
                for r in u.Relocs do
                    if seen.Add r.Symbol then
                        queue.Enqueue r.Symbol
                for r in u.DataRelocs do
                    if seen.Add r.Symbol then
                        queue.Enqueue r.Symbol
            | false, _ -> ()

        // Lay out reachable .text and .rodata units.
        let textUnits = reachable |> Seq.filter (fun u -> u.Def.Section = ".text") |> Seq.toArray

        let codeAlign = max 1 masm.InstrAlign
        use textMs = new MemoryStream()
        let newTextOff = Dictionary<string, int>(StringComparer.Ordinal)
        let outSymbols = ResizeArray<SymbolDef>()
        let outGc = ResizeArray<FuncGcTableEntry>()

        for u in textUnits do
            let alignedOff = alignUp (int textMs.Position) codeAlign
            let pad = alignedOff - int textMs.Position
            if pad > 0 then
                textMs.Write(masm.Nops pad, 0, pad)
            newTextOff.[u.Def.Name] <- alignedOff
            textMs.Write(u.Module.Text, u.Def.Offset, u.Def.Size)
            outSymbols.Add { u.Def with Offset = alignedOff }
            match u.GcEntry with
            | Some gc ->
                let delta = alignedOff - gc.CodeOffset
                let sps =
                    gc.Safepoints
                    |> Array.map (fun sp -> { sp with CodeOffset = sp.CodeOffset + delta })
                outGc.Add { gc with CodeOffset = alignedOff; Safepoints = sps }
            | None -> ()

        let outDataRelocs = ResizeArray<DataReloc>()
        let layoutData (section: string) =
            use ms = new MemoryStream()
            for u in reachable do
                if u.Def.Section = section then
                    let alignedOff = alignUp (int ms.Position) 8
                    let pad = alignedOff - int ms.Position
                    if pad > 0 then
                        ms.Write(Array.zeroCreate<byte> pad, 0, pad)
                    ms.Write(sectionBytes u.Module section, u.Def.Offset, u.Def.Size)
                    outSymbols.Add { u.Def with Offset = alignedOff }
                    for r in u.DataRelocs do
                        outDataRelocs.Add { r with Offset = r.Offset - u.Def.Offset + alignedOff }
            ms.ToArray()
        let linkedRodata = layoutData ".rodata"
        let linkedData = layoutData ".data"

        let linkedText = textMs.ToArray()
        let outRelocs = ResizeArray<SymbolReloc>()

        for u in textUnits do
            let unitNewBase = newTextOff.[u.Def.Name]
            let delta = unitNewBase - u.Def.Offset
            for r in u.Relocs do
                let newOffset = r.Offset + delta
                let newSitePos = r.Site.Pos + delta
                let newSite = { r.Site with Pos = newSitePos }
                match r.Kind, newTextOff.TryGetValue r.Symbol with
                | (CallRel | LeaRel), (true, targetOff) ->
                    masm.PatchSite(linkedText, 0, newSite, int64 newSitePos, int64 targetOff + r.Addend)
                | _ ->
                    outRelocs.Add { r with Offset = newOffset; Site = newSite }

        { Arch = arch
          Text = linkedText
          Rodata = linkedRodata
          Data = linkedData
          Symbols = outSymbols.ToArray()
          Relocations = outRelocs.ToArray()
          DataRelocations = outDataRelocs.ToArray()
          GcTable = outGc.ToArray() |> Array.sortBy (fun g -> g.CodeOffset) }
