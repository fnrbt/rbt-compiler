/// Relocatable AOT object representation, binary GC stack-map table codec,
/// and dead-code-eliminating static bundle linker.
module Js.Asm.AotObject

open System
open System.Collections.Generic
#if !RBT
open System.IO
open System.Text
#endif
open Js.Asm.BackendInterface

#if RBT
let private asciiBytes (s: string) : byte[] =
    let arr = Array.zeroCreate<byte> s.Length
    for i = 0 to s.Length - 1 do arr.[i] <- byte s.[i]
    arr

let private utf8Encode (s: string) : byte[] =
    let out = ResizeArray<byte>(s.Length)
    let mutable i = 0
    while i < s.Length do
        let c = int s.[i]
        if c < 0x80 then
            out.Add(byte c)
            i <- i + 1
        elif c < 0x800 then
            out.Add(byte (0xC0 ||| (c >>> 6)))
            out.Add(byte (0x80 ||| (c &&& 0x3F)))
            i <- i + 1
        elif c >= 0xD800 && c <= 0xDBFF && i + 1 < s.Length then
            let lo = int s.[i + 1]
            let cp = 0x10000 + ((c - 0xD800) <<< 10) + (lo - 0xDC00)
            out.Add(byte (0xF0 ||| (cp >>> 18)))
            out.Add(byte (0x80 ||| ((cp >>> 12) &&& 0x3F)))
            out.Add(byte (0x80 ||| ((cp >>> 6) &&& 0x3F)))
            out.Add(byte (0x80 ||| (cp &&& 0x3F)))
            i <- i + 2
        else
            out.Add(byte (0xE0 ||| (c >>> 12)))
            out.Add(byte (0x80 ||| ((c >>> 6) &&& 0x3F)))
            out.Add(byte (0x80 ||| (c &&& 0x3F)))
            i <- i + 1
    out.ToArray()

let private utf8Decode (bytes: byte[]) (offset: int) (count: int) : string =
    let chars = ResizeArray<char>(count)
    let mutable i = offset
    let stop = offset + count
    while i < stop do
        let b0 = int bytes.[i]
        if b0 < 0x80 then
            chars.Add(char b0)
            i <- i + 1
        elif (b0 &&& 0xE0) = 0xC0 && i + 1 < stop then
            let cp = ((b0 &&& 0x1F) <<< 6) ||| (int bytes.[i + 1] &&& 0x3F)
            chars.Add(char cp)
            i <- i + 2
        elif (b0 &&& 0xF0) = 0xE0 && i + 2 < stop then
            let cp = ((b0 &&& 0x0F) <<< 12) ||| ((int bytes.[i + 1] &&& 0x3F) <<< 6) ||| (int bytes.[i + 2] &&& 0x3F)
            chars.Add(char cp)
            i <- i + 3
        elif (b0 &&& 0xF8) = 0xF0 && i + 3 < stop then
            let cp = ((b0 &&& 0x07) <<< 18) ||| ((int bytes.[i + 1] &&& 0x3F) <<< 12) ||| ((int bytes.[i + 2] &&& 0x3F) <<< 6) ||| (int bytes.[i + 3] &&& 0x3F)
            let v = cp - 0x10000
            chars.Add(char (0xD800 + (v >>> 10)))
            chars.Add(char (0xDC00 + (v &&& 0x3FF)))
            i <- i + 4
        else
            chars.Add('\uFFFD')
            i <- i + 1
    System.String(chars.ToArray())

type private ByteBuf(?initialCapacity: int) =
    let data = ResizeArray<byte>(defaultArg initialCapacity 64)
    member _.Length = data.Count
    member _.WriteByte(v: byte) = data.Add v
    member _.WriteBytes(bs: byte[], off: int, len: int) =
        for i = 0 to len - 1 do data.Add bs.[off + i]
    member this.WriteBytes(bs: byte[]) = this.WriteBytes(bs, 0, bs.Length)
    member _.WriteInt32(v: int32) =
        data.Add(byte v)
        data.Add(byte (v >>> 8))
        data.Add(byte (v >>> 16))
        data.Add(byte (v >>> 24))
    member _.WriteUInt32(v: uint32) =
        data.Add(byte v)
        data.Add(byte (v >>> 8))
        data.Add(byte (v >>> 16))
        data.Add(byte (v >>> 24))
    member _.WriteInt64(v: int64) =
        for i = 0 to 7 do data.Add(byte (v >>> (i * 8)))
    member _.WriteUInt64(v: uint64) =
        for i = 0 to 7 do data.Add(byte (v >>> (i * 8)))
    member _.ToArray() = data.ToArray()

type private ByteReader(bytes: byte[]) =
    let mutable pos = 0
    member _.Position = pos
    member _.Length = bytes.Length
    member _.ReadByte() =
        let v = bytes.[pos]
        pos <- pos + 1
        v
    member _.ReadBytes(n: int) =
        let out = Array.zeroCreate<byte> n
        for i = 0 to n - 1 do out.[i] <- bytes.[pos + i]
        pos <- pos + n
        out
    member _.ReadUInt32() =
        let v =
            uint32 bytes.[pos]
            ||| (uint32 bytes.[pos + 1] <<< 8)
            ||| (uint32 bytes.[pos + 2] <<< 16)
            ||| (uint32 bytes.[pos + 3] <<< 24)
        pos <- pos + 4
        v
    member this.ReadInt32() = int32 (this.ReadUInt32())
    member _.ReadUInt64() =
        let mutable v = 0UL
        for i = 0 to 7 do v <- v ||| (uint64 bytes.[pos + i] <<< (i * 8))
        pos <- pos + 8
        v
    member this.ReadInt64() = int64 (this.ReadUInt64())
#endif

/// Relocation kind emitted by symbolic code generation.
type RelocKind =
    | CallRel
    | LeaRel
    | Abs64
    /// x86-64 Local-Exec TLS offset (`R_X86_64_TPOFF32`, 32-bit signed immediate at `Site.Pos`).
    | TlsTpoff32
    /// ARM64 Local-Exec TLS high 12 bits (`R_AARCH64_TLSLE_ADD_TPREL_HI12` at `Site.Pos`).
    | Arm64TlsHi12
    /// ARM64 Local-Exec TLS low 12 bits (`R_AARCH64_TLSLE_ADD_TPREL_LO12_NC` at `Site.Pos`).
    | Arm64TlsLo12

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

/// Symbol flag bits serialized in `RBTAOTM1` v3 symbol records.
[<Literal>]
let SymbolFlagExported = 0x01uy

[<Literal>]
let SymbolFlagNoAllocSysV = 0x02uy

[<Literal>]
let SymbolFlagNoAllocSysVHelper = 0x04uy

/// Scalar argument/return classification for `[<NoAllocSysV>]` entry stubs.
type SysVScalarKind =
    | SysVFloat64
    | SysVInt64
    | SysVVoid

/// Metadata describing a compiler-verified `[<NoAllocSysV>]` export.
type NoAllocSysVSpec = {
    InternalLabel: string
    ExportName: string
    ParamKinds: SysVScalarKind list
    RetKind: SysVScalarKind
}

/// Defined symbol within an `AotModule`.
type SymbolDef = {
    Name: string
    /// Section name, typically `".text"` or `".rodata"`.
    Section: string
    Offset: int
    Size: int
    IsExported: bool
    /// True when the symbol is a compiler-verified heap-independent, allocation-free
    /// System V AMD64 entry point safe for foreign callers. Implies `IsExported`.
    IsNoAllocSysV: bool
    /// True when the symbol is an internal helper transitively reachable from a
    /// `NoAllocSysV` entry point and verified allocation-free and heap-independent.
    IsNoAllocSysVHelper: bool
    /// Required start alignment of the symbol's unit in its section, in bytes (a power of two).
    /// 0 or 1: no requirement. `linkStatic` pads so the unit starts at a multiple of it.
    Align: int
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

/// Kind of slot in a Pure-PIC `.got` table (`RBTAOTM1` v4).
type GotEntryKind =
    /// External symbol address (`resolve(Symbol) + Addend`), e.g. runtime helpers,
    /// cross-module exports, or `__rbt_functable`.
    | GotSymbolAddr
    /// Per-instance 8-byte value `int64 funcBase <<< 3` (`__rbt_dyn_func_base`).
    | GotDynFuncBase
    /// Per-instance 8-byte value `8L + int64 litOff` (`__rbt_dyn_lit_base`).
    | GotDynLitBase
    /// Caller-supplied per-instance 8-byte value (e.g. `__rbt_dinah_pic_base`, `__rbt_dinah_mod_ctx`).
    | GotCallerSlot

/// One 8-byte slot in a Pure-PIC module's `.got` table.
type GotEntry = {
    Kind: GotEntryKind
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
    /// Relocations inside `.text`. Always empty when `IsPurePic = true`.
    Relocations: SymbolReloc[]
    /// Absolute 8-byte relocations inside `.rodata` / `.data`.
    DataRelocations: DataReloc[]
    GcTable: FuncGcTableEntry[]
    /// True when `.text` has been lowered to immutable Pure-PIC with a data-side `.got`.
    IsPurePic: bool
    /// Page-aligned `.rodata` offset from `.text` base (0 when `IsPurePic = false`).
    PicRoOffset: int
    /// Page-aligned `.got` offset from `.text` base (0 when `IsPurePic = false`).
    PicGotOffset: int
    /// Ordered `.got` slot table (empty when `IsPurePic = false`).
    GotEntries: GotEntry[]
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
      GcTable = [||]
      IsPurePic = false
      PicRoOffset = 0
      PicGotOffset = 0
      GotEntries = [||] }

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

/// The two binary searches require disjoint function extents and unique
/// return PCs inside each extent. Check this before publishing a table.
let validateGcTable (textLength: int) (entries: FuncGcTableEntry[]) =
    let mutable previousEnd = 0
    for f in entries do
        if String.IsNullOrEmpty f.Name || f.CodeOffset < previousEnd || f.CodeSize <= 0 ||
           f.CodeOffset > textLength - f.CodeSize || f.FrameSize < 0 then
            failwithf "Invalid GC function '%s': start=%d size=%d frame=%d previousEnd=%d textLength=%d"
                f.Name f.CodeOffset f.CodeSize f.FrameSize previousEnd textLength
        previousEnd <- f.CodeOffset + f.CodeSize
        let mutable previousPc = f.CodeOffset - 1
        for sp in f.Safepoints do
            if sp.CodeOffset <= previousPc || sp.CodeOffset >= previousEnd then
                failwithf "Invalid safepoint PC %d in '%s' [%d,%d), previous PC %d"
                    sp.CodeOffset f.Name f.CodeOffset previousEnd previousPc
            if sp.FrameSize <> f.FrameSize || sp.SlotCount < 0 ||
               int64 sp.BitmapWords.Length <> (int64 sp.SlotCount + 63L) / 64L then
                failwithf "Invalid root map in '%s' at PC %d" f.Name sp.CodeOffset
            previousPc <- sp.CodeOffset

let private encodeGcTable textLength (entries: FuncGcTableEntry[]) : byte[] =
    // The emitter already supplies sorted tables. Preserve canonical order
    // for callers constructing their own without copying the common case.
    let orderedBy key (xs: 'a[]) =
        let mutable i = 1
        while i < xs.Length && key xs.[i - 1] <= key xs.[i] do i <- i + 1
        i >= xs.Length
    let orderedPoints (f: FuncGcTableEntry) =
        orderedBy (fun (sp: SafepointRecord) -> sp.CodeOffset) f.Safepoints
    let sortedFuncs =
        if orderedBy (fun (f: FuncGcTableEntry) -> f.CodeOffset) entries && Array.forall orderedPoints entries then entries
        else
            let sorted = entries |> Array.sortBy (fun f -> f.CodeOffset)
            for i = 0 to sorted.Length - 1 do
                let f = sorted.[i]
                if not (orderedPoints f) then
                    sorted.[i] <- { f with Safepoints = Array.sortBy (fun sp -> sp.CodeOffset) f.Safepoints }
            sorted
    validateGcTable textLength sortedFuncs
    let spCount = sortedFuncs |> Array.sumBy (fun f -> f.Safepoints.Length)

    let bitmapWords = ResizeArray<uint64>()
    // v1 references slices, not a stream. First occurrence determines the
    // offset, independent of dictionary enumeration or object identity.
#if RBT
    let seenBitmaps = ResizeArray<uint64[] * int>()
    let findBitmap (words: uint64[]) =
        let mutable found = -1
        let mutable k = 0
        while found < 0 && k < seenBitmaps.Count do
            let (w, start) = seenBitmaps.[k]
            if w.Length = words.Length then
                let mutable eq = true
                let mutable j = 0
                while eq && j < w.Length do
                    if w.[j] <> words.[j] then eq <- false
                    j <- j + 1
                if eq then found <- start
            k <- k + 1
        found
    let bitmapStartBySp = Array.zeroCreate<int> spCount
    let mutable index = 0
    let nameBytesArr = Array.zeroCreate<byte[]> sortedFuncs.Length
    let mutable stringLength = 0
    for fi = 0 to sortedFuncs.Length - 1 do
        let f = sortedFuncs.[fi]
        let nb = utf8Encode f.Name
        nameBytesArr.[fi] <- nb
        stringLength <- stringLength + nb.Length
        for sp in f.Safepoints do
            let words = sp.BitmapWords
            let existing = findBitmap words
            if existing >= 0 then
                bitmapStartBySp.[index] <- existing
            else
                let start = bitmapWords.Count
                seenBitmaps.Add(words, start)
                bitmapStartBySp.[index] <- start
                for w in words do bitmapWords.Add w
            index <- index + 1

    let bw = ByteBuf(28 * (1 + sortedFuncs.Length + spCount) + 8 * bitmapWords.Count + stringLength)
    bw.WriteBytes(asciiBytes GcTableMagic)
    bw.WriteUInt32 GcTableVersion
    bw.WriteUInt32(uint32 sortedFuncs.Length)
    bw.WriteUInt32(uint32 spCount)
    bw.WriteUInt32(uint32 bitmapWords.Count)
    bw.WriteUInt32(uint32 stringLength)

    let mutable nameOff = 0
    index <- 0
    for fi = 0 to sortedFuncs.Length - 1 do
        let f = sortedFuncs.[fi]
        let nameLen = nameBytesArr.[fi].Length
        bw.WriteInt32 f.CodeOffset
        bw.WriteInt32 f.CodeSize
        bw.WriteInt32 f.FrameSize
        bw.WriteInt32 index
        bw.WriteInt32 f.Safepoints.Length
        bw.WriteInt32 nameOff
        bw.WriteInt32 nameLen
        nameOff <- nameOff + nameLen
        index <- index + f.Safepoints.Length

    index <- 0
    for f in sortedFuncs do
        for sp in f.Safepoints do
            bw.WriteInt32 sp.CodeOffset
            bw.WriteInt32 sp.FrameSize
            bw.WriteInt32 sp.BaseOffset
            bw.WriteInt32 sp.SlotCount
            bw.WriteUInt32(if sp.ArgsArea then 1u else 0u)
            bw.WriteInt32 bitmapStartBySp.[index]
            bw.WriteInt32 sp.BitmapWords.Length
            index <- index + 1
    for w in bitmapWords do bw.WriteUInt64 w
    for nb in nameBytesArr do bw.WriteBytes nb
    bw.ToArray()
#else
    let starts = Dictionary<uint64[], int>(HashIdentity.Structural)
    let bitmapStartBySp = Array.zeroCreate<int> spCount
    let mutable index = 0
    let mutable stringLength = 0
    for f in sortedFuncs do
        stringLength <- stringLength + Encoding.UTF8.GetByteCount f.Name
        for sp in f.Safepoints do
            let words = sp.BitmapWords
            match starts.TryGetValue words with
            | true, start -> bitmapStartBySp.[index] <- start
            | _ ->
                starts.Add(words, bitmapWords.Count)
                bitmapStartBySp.[index] <- bitmapWords.Count
                bitmapWords.AddRange words
            index <- index + 1

    let bytes = Array.zeroCreate<byte> (28 * (1 + sortedFuncs.Length + spCount) + 8 * bitmapWords.Count + stringLength)
    use ms = new MemoryStream(bytes, true)
    use bw = new BinaryWriter(ms, Encoding.UTF8, true)
    bw.Write(Encoding.ASCII.GetBytes GcTableMagic)
    bw.Write GcTableVersion
    bw.Write(uint32 sortedFuncs.Length)
    bw.Write(uint32 spCount)
    bw.Write(uint32 bitmapWords.Count)
    bw.Write(uint32 stringLength)

    let stringStart = bytes.Length - stringLength
    let mutable nameOff = 0
    index <- 0
    for f in sortedFuncs do
        let nameLen = Encoding.UTF8.GetBytes(f.Name, 0, f.Name.Length, bytes, stringStart + nameOff)
        bw.Write f.CodeOffset
        bw.Write f.CodeSize
        bw.Write f.FrameSize
        bw.Write index
        bw.Write f.Safepoints.Length
        bw.Write nameOff
        bw.Write nameLen
        nameOff <- nameOff + nameLen
        index <- index + f.Safepoints.Length

    index <- 0
    for f in sortedFuncs do
        for sp in f.Safepoints do
            bw.Write sp.CodeOffset
            bw.Write sp.FrameSize
            bw.Write sp.BaseOffset
            bw.Write sp.SlotCount
            bw.Write(if sp.ArgsArea then 1u else 0u)
            bw.Write bitmapStartBySp.[index]
            bw.Write sp.BitmapWords.Length
            index <- index + 1
    for w in bitmapWords do bw.Write w
    bw.Flush()
    bytes
#endif

/// Serialize a compact deterministic little-endian section (`RBTGCTB1`).
let serializeGcTable entries = encodeGcTable Int32.MaxValue entries

let private decodeGcTable textLength (bytes: byte[]) : FuncGcTableEntry[] =
#if RBT
    let br = ByteReader(bytes)
    let magic = utf8Decode (br.ReadBytes 8) 0 8
    let remaining () = int64 (br.Length - br.Position)
#else
    use ms = new MemoryStream(bytes, false)
    use br = new BinaryReader(ms, Encoding.UTF8, false)
    let magic = Encoding.ASCII.GetString(br.ReadBytes(8))
    let remaining () = ms.Length - ms.Position
#endif
    if magic <> GcTableMagic then
        failwithf "AotObject.deserializeGcTable: invalid magic '%s'" magic
    let version = br.ReadUInt32()
    if version <> GcTableVersion then
        failwithf "AotObject.deserializeGcTable: unsupported version %d" version
    let funcCount = int (br.ReadUInt32())
    let totalSps = int (br.ReadUInt32())
    let totalBitmapWords = int (br.ReadUInt32())
    let stringLen = int (br.ReadUInt32())
    if funcCount < 0 || totalSps < 0 || totalBitmapWords < 0 || stringLen < 0 ||
       28L * (int64 funcCount + int64 totalSps) + 8L * int64 totalBitmapWords + int64 stringLen <> remaining () then
        failwith "AotObject: invalid GC section lengths"

    let rawFuncs =
        Array.init funcCount (fun _ ->
            struct (br.ReadInt32(), br.ReadInt32(), br.ReadInt32(), br.ReadInt32(), br.ReadInt32(), br.ReadInt32(), br.ReadInt32()))
    let rawSps =
        Array.init totalSps (fun _ ->
            struct (br.ReadInt32(), br.ReadInt32(), br.ReadInt32(), br.ReadInt32(), br.ReadUInt32(), br.ReadInt32(), br.ReadInt32()))
    let bitmapWords = Array.init totalBitmapWords (fun _ -> br.ReadUInt64())
    let stringBytes = br.ReadBytes(stringLen)

    let mutable nextSp = 0
    let entries = rawFuncs |> Array.map (fun struct (codeOff, codeSize, frameSize, spStart, spCount, nameOff, nameLen) ->
        if spStart <> nextSp || spCount < 0 || spStart > totalSps - spCount ||
           nameOff < 0 || nameLen <= 0 || nameOff > stringLen - nameLen then
            failwithf "AotObject: invalid GC slices at function offset %d" codeOff
        nextSp <- spStart + spCount
#if RBT
        let name = utf8Decode stringBytes nameOff nameLen
#else
        let name = Encoding.UTF8.GetString(stringBytes, nameOff, nameLen)
#endif
        let sps =
            Array.init spCount (fun j ->
                let struct (spCodeOff, spFrame, spBase, spSlots, flags, bmStart, bmCount) = rawSps.[spStart + j]
                if flags > 1u || bmStart < 0 || bmCount < 0 || bmStart > totalBitmapWords - bmCount ||
                   spSlots < 0 || int64 bmCount <> (int64 spSlots + 63L) / 64L then
                    failwithf "AotObject: invalid GC bitmap or flags at PC %d" spCodeOff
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
    if nextSp <> totalSps then failwith "AotObject: unowned GC safepoints"
    validateGcTable textLength entries
    entries

/// Deserialize a binary GC stack-map table produced by `serializeGcTable`.
let deserializeGcTable bytes = decodeGcTable Int32.MaxValue bytes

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
        let archName a =
            match a with
            | Js.Asm.Target.X64 -> "X64"
            | Js.Asm.Target.Arm64 -> "Arm64"
            | Js.Asm.Target.Ppc64BE -> "Ppc64BE"
            | Js.Asm.Target.Ppc32BE -> "Ppc32BE"
        for m in rest do
            if m.Arch <> arch then
                failwithf "AotObject.linkStatic: cannot link %s module with %s module" (archName m.Arch) (archName arch)
        let masm = Js.Asm.Masm.forTarget arch

#if RBT
        let unitsByName = Dictionary<string, LinkedUnit>()
        for m in modules do
            let gcByName = Dictionary<string, FuncGcTableEntry>()
            for g in m.GcTable do gcByName.[g.Name] <- g
#else
        let unitsByName = Dictionary<string, LinkedUnit>(StringComparer.Ordinal)
        for m in modules do
            let gcByName =
                m.GcTable
                |> Array.map (fun g -> g.Name, g)
                |> dict
#endif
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
#if RBT
        let seen = HashSet<string>()
        let queue = ResizeArray<string>()
        let mutable qHead = 0
        for root in entryRoots do
            if seen.Add root then queue.Add root
        while qHead < queue.Count do
            let name = queue.[qHead]
            qHead <- qHead + 1
            match unitsByName.TryGetValue name with
            | true, u ->
                reachable.Add u
                for r in u.Relocs do
                    if seen.Add r.Symbol then
                        queue.Add r.Symbol
                for r in u.DataRelocs do
                    if seen.Add r.Symbol then
                        queue.Add r.Symbol
            | false, _ -> ()

        // Lay out reachable .text and .rodata units.
        let textUnitsList = ResizeArray<LinkedUnit>()
        for u in reachable do
            if u.Def.Section = ".text" then textUnitsList.Add u
        let textUnits = textUnitsList.ToArray()

        let codeAlign = max 1 masm.InstrAlign
        let textMs = ByteBuf(256)
        let newTextOff = Dictionary<string, int>()
        let outSymbols = ResizeArray<SymbolDef>()
        let outGc = ResizeArray<FuncGcTableEntry>()

        for u in textUnits do
            let alignedOff = alignUp (alignUp textMs.Length codeAlign) u.Def.Align
            let pad = alignedOff - textMs.Length
            if pad > 0 then
                textMs.WriteBytes(masm.Nops pad, 0, pad)
            newTextOff.[u.Def.Name] <- alignedOff
            textMs.WriteBytes(u.Module.Text, u.Def.Offset, u.Def.Size)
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
            let ms = ByteBuf(64)
            for u in reachable do
                if u.Def.Section = section then
                    let alignedOff = alignUp (alignUp ms.Length 8) u.Def.Align
                    let pad = alignedOff - ms.Length
                    if pad > 0 then
                        ms.WriteBytes(Array.zeroCreate<byte> pad, 0, pad)
                    ms.WriteBytes(sectionBytes u.Module section, u.Def.Offset, u.Def.Size)
                    outSymbols.Add { u.Def with Offset = alignedOff }
                    for r in u.DataRelocs do
                        outDataRelocs.Add { r with Offset = r.Offset - u.Def.Offset + alignedOff }
            ms.ToArray()
#else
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
            let alignedOff = alignUp (alignUp (int textMs.Position) codeAlign) u.Def.Align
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
                    let alignedOff = alignUp (alignUp (int ms.Position) 8) u.Def.Align
                    let pad = alignedOff - int ms.Position
                    if pad > 0 then
                        ms.Write(Array.zeroCreate<byte> pad, 0, pad)
                    ms.Write(sectionBytes u.Module section, u.Def.Offset, u.Def.Size)
                    outSymbols.Add { u.Def with Offset = alignedOff }
                    for r in u.DataRelocs do
                        outDataRelocs.Add { r with Offset = r.Offset - u.Def.Offset + alignedOff }
            ms.ToArray()
#endif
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

        let gcTable = outGc.ToArray() |> Array.sortBy (fun g -> g.CodeOffset)
        validateGcTable linkedText.Length gcTable
        { Arch = arch
          Text = linkedText
          Rodata = linkedRodata
          Data = linkedData
          Symbols = outSymbols.ToArray()
          Relocations = outRelocs.ToArray()
          DataRelocations = outDataRelocs.ToArray()
          GcTable = gcTable
          IsPurePic = false
          PicRoOffset = 0
          PicGotOffset = 0
          GotEntries = [||] }

// ============================================================================
// Pure-PIC + .got lowering (x86-64): zero load-time .text relocations
// ============================================================================

type private PicPatchAction =
    | PatchLocalText of SymbolReloc * targetOff: int
    | PatchLocalRodata of SymbolReloc * roOff: int
    | PatchCallPlt of SymbolReloc * pltIdx: int
    | PatchLeaGot of SymbolReloc * gotSlot: int
    | PatchLoadGot of SymbolReloc * gotSlot: int

let private gotSlotKindForPerInstance (sym: string) : GotEntryKind =
    if sym = "__rbt_dyn_func_base" then GotDynFuncBase
    elif sym = "__rbt_dyn_lit_base" then GotDynLitBase
    else GotCallerSlot

let private archNameOf =
    function
    | Js.Asm.Target.X64 -> "X64"
    | Js.Asm.Target.Arm64 -> "Arm64"
    | Js.Asm.Target.Ppc64BE -> "Ppc64BE"
    | Js.Asm.Target.Ppc32BE -> "Ppc32BE"

let private relocKindNameOf =
    function
    | CallRel -> "CallRel"
    | LeaRel -> "LeaRel"
    | Abs64 -> "Abs64"
    | TlsTpoff32 -> "TlsTpoff32"
    | Arm64TlsHi12 -> "Arm64TlsHi12"
    | Arm64TlsLo12 -> "Arm64TlsLo12"

let private siteKindNameOf =
    function
    | ShortBranch -> "ShortBranch"
    | TinyBranch -> "TinyBranch"
    | LongBranch -> "LongBranch"
    | AddressOf -> "AddressOf"
    | Imm64 -> "Imm64"

/// Lower an x86-64 or ARM64 `AotModule` into an immutable Pure-PIC module with zero `.text`
/// relocations and a data-side `.got` table placed at a fixed page-aligned offset
/// after `.text` and `.rodata`.
///
/// - x86-64:
///   - Internal `.text` / `.rodata` refs are resolved at compile time to RIP-relative
///     displacements (10-byte `movabs` is rewritten in-place to 7-byte `lea [rip+disp32]`
///     + 3-byte NOP so function extents and safepoint return PCs never shift).
///   - Per-instance value slots (`perInstanceSlots`) are placed in `.got` and addressed
///     via `lea reg, [rip+disp32]`.
///   - External `CallRel` sites jump through an immutable 8-byte PLT stub; `Abs64`/`LeaRel`
///     load from `.got` via `mov reg, [rip+disp32]`.
/// - ARM64:
///   - Internal `.text` / `.rodata` / per-instance `.got` `MovImm64Fixed` (16B) sites are
///     rewritten in-place to `ADRP Xd, page; ADD Xd, Xd, #lo12; NOP; NOP` (preserving exact
///     function extents and safepoint return PCs!).
///   - External `MovImm64Fixed` (16B) sites are rewritten in-place to
///     `ADRP Xd, got_page; LDR Xd, [Xd, #got_lo12]; NOP; NOP`.
///   - Local `CallRel` (`BL`) / `LeaRel` (`ADR`) are patched directly; external `CallRel`
///     sites branch to an immutable 16-byte ARM64 PLT veneer (`ADRP x16; LDR x16; BR x16; NOP`).
let lowerToPurePicGot (perInstanceSlots: string list) (m: AotModule) : AotModule =
    if m.Arch <> Js.Asm.Target.X64 && m.Arch <> Js.Asm.Target.Arm64 then
        failwithf "AotObject.lowerToPurePicGot: expected X64 or Arm64 module, got %s" (archNameOf m.Arch)
    if m.IsPurePic then m
    else
        let isArm64 = m.Arch = Js.Asm.Target.Arm64
#if RBT
        let symByName = Dictionary<string, SymbolDef>()
#else
        let symByName = Dictionary<string, SymbolDef>(StringComparer.Ordinal)
#endif
        for s in m.Symbols do
            symByName.[s.Name] <- s

        let gotList = ResizeArray<GotEntry>()
#if RBT
        let internGot (kind: GotEntryKind) (sym: string) (addend: int64) : int =
            let mutable found = -1
            let mutable i = 0
            while found < 0 && i < gotList.Count do
                let g = gotList.[i]
                if g.Kind = kind && g.Symbol = sym && g.Addend = addend then found <- i
                i <- i + 1
            if found >= 0 then found
            else
                let idx = gotList.Count
                gotList.Add { Kind = kind; Symbol = sym; Addend = addend }
                idx
#else
        let gotIndex = Dictionary<struct (GotEntryKind * string * int64), int>()
        let internGot (kind: GotEntryKind) (sym: string) (addend: int64) : int =
            let key = struct (kind, sym, addend)
            match gotIndex.TryGetValue key with
            | true, idx -> idx
            | false, _ ->
                let idx = gotList.Count
                gotList.Add { Kind = kind; Symbol = sym; Addend = addend }
                gotIndex.Add(key, idx)
                idx
#endif

#if RBT
        let perInstanceSet = HashSet<string>()
#else
        let perInstanceSet = HashSet<string>(StringComparer.Ordinal)
#endif
        for slotSym in perInstanceSlots do
            if perInstanceSet.Add slotSym then
                internGot (gotSlotKindForPerInstance slotSym) slotSym 0L |> ignore

        let pltList = ResizeArray<int>() // pltIdx -> gotSlot
        let pltIndex = Dictionary<int, int>() // gotSlot -> pltIdx
        let internPlt (gotSlot: int) : int =
            match pltIndex.TryGetValue gotSlot with
            | true, idx -> idx
            | false, _ ->
                let idx = pltList.Count
                pltList.Add gotSlot
                pltIndex.Add(gotSlot, idx)
                idx

        let actions = ResizeArray<PicPatchAction>(m.Relocations.Length)
        for r in m.Relocations do
            if perInstanceSet.Contains r.Symbol then
                if r.Addend <> 0L then
                    failwithf "AotObject.lowerToPurePicGot: per-instance slot '%s' has non-zero addend %d" r.Symbol r.Addend
                match r.Kind, r.Site.Kind with
                | (Abs64, Imm64) | (LeaRel, AddressOf) ->
                    let slot = internGot (gotSlotKindForPerInstance r.Symbol) r.Symbol 0L
                    actions.Add(PatchLeaGot(r, slot))
                | _ ->
                    failwithf "AotObject.lowerToPurePicGot: unsupported reloc %s/%s for per-instance slot '%s'" (relocKindNameOf r.Kind) (siteKindNameOf r.Site.Kind) r.Symbol
            elif r.Symbol = "__rbt_functable" then
                if r.Addend <> 0L then
                    failwithf "AotObject.lowerToPurePicGot: __rbt_functable has non-zero addend %d" r.Addend
                match r.Kind, r.Site.Kind with
                | (Abs64, Imm64) | (LeaRel, AddressOf) ->
                    let slot = internGot GotSymbolAddr "__rbt_functable" 0L
                    actions.Add(PatchLoadGot(r, slot))
                | _ ->
                    failwithf "AotObject.lowerToPurePicGot: unsupported reloc %s/%s for __rbt_functable" (relocKindNameOf r.Kind) (siteKindNameOf r.Site.Kind)
            else
                match symByName.TryGetValue r.Symbol with
                | true, def when def.Section = ".text" ->
                    let inBounds =
                        def.Size > 0 && r.Addend >= -(int64 def.Offset) && r.Addend < int64 (m.Text.Length - def.Offset)
                    if not inBounds then
                        failwithf "AotObject.lowerToPurePicGot: local .text ref '%s'+%d out of bounds" r.Symbol r.Addend
                    actions.Add(PatchLocalText(r, def.Offset + int r.Addend))
                | true, def when def.Section = ".rodata" ->
                    if r.Kind = CallRel then
                        failwithf "AotObject.lowerToPurePicGot: CallRel to .rodata symbol '%s'" r.Symbol
                    let inBounds =
                        if def.Size = 0 then r.Addend = 0L && def.Offset >= 0 && def.Offset <= m.Rodata.Length
                        else r.Addend >= -(int64 def.Offset) && r.Addend < int64 (m.Rodata.Length - def.Offset)
                    if not inBounds then
                        failwithf "AotObject.lowerToPurePicGot: local .rodata ref '%s'+%d out of bounds" r.Symbol r.Addend
                    actions.Add(PatchLocalRodata(r, def.Offset + int r.Addend))
                | true, def ->
                    failwithf "AotObject.lowerToPurePicGot: dynamic Pure-PIC module cannot reference %s symbol '%s'" def.Section r.Symbol
                | false, _ ->
                    let slot = internGot GotSymbolAddr r.Symbol r.Addend
                    match r.Kind, r.Site.Kind with
                    | CallRel, LongBranch ->
                        if m.GcTable.Length > 0 && r.Symbol = "gc_collect" then
                            if (findSafepoint m.GcTable (r.Site.Pos + 4)).IsNone then
                                failwithf "AotObject.lowerToPurePicGot: gc_collect call at .text+%d missing GC safepoint at ret PC %d" r.Offset (r.Site.Pos + 4)
                        let pltIdx = internPlt slot
                        actions.Add(PatchCallPlt(r, pltIdx))
                    | Abs64, Imm64 | LeaRel, AddressOf ->
                        actions.Add(PatchLoadGot(r, slot))
                    | _ ->
                        failwithf "AotObject.lowerToPurePicGot: unsupported external reloc %s/%s for '%s'" (relocKindNameOf r.Kind) (siteKindNameOf r.Site.Kind) r.Symbol

        let origTextLen = m.Text.Length
        let pltBase = alignUp origTextLen 16
        let pltStride = if isArm64 then 16 else 8
        let finalTextLen = if pltList.Count = 0 then origTextLen else pltBase + pltList.Count * pltStride
        let roOff = alignUp (max 1 finalTextLen) 4096
        let gotOff = alignUp (roOff + m.Rodata.Length) 4096

        let finalText = Array.zeroCreate<byte> finalTextLen
        for i = 0 to origTextLen - 1 do finalText.[i] <- m.Text.[i]

        if isArm64 then
            // Fill padding between origTextLen and pltBase with ARM64 NOPs
            let mutable p = origTextLen
            while p + 4 <= finalTextLen do
                Js.Asm.Arm64Asm.writeWord finalText p (Js.Asm.Arm64Asm.nop ())
                p <- p + 4

            let emitAdrpAddr (pos: int) (rd: int) (targetOff: int) (loadFromGot: bool) =
                let pcPage = int64 pos &&& ~~~0xFFFL
                let tgtPage = int64 targetOff &&& ~~~0xFFFL
                let pageDelta = tgtPage - pcPage
                let pageOff = targetOff &&& 0xFFF
                Js.Asm.Arm64Asm.writeWord finalText pos (Js.Asm.Arm64Asm.adrp rd pageDelta)
                if loadFromGot then
                    if (pageOff &&& 7) <> 0 then
                        failwithf "AotObject.lowerToPurePicGot(ARM64): GOT slot offset %d not 8-byte aligned" targetOff
                    Js.Asm.Arm64Asm.writeWord finalText (pos + 4) (Js.Asm.Arm64Asm.ldrX rd rd pageOff)
                else
                    Js.Asm.Arm64Asm.writeWord finalText (pos + 4) (Js.Asm.Arm64Asm.addImm true rd rd pageOff)

            let patchArm64MovImm64 (r: SymbolReloc) (targetOff: int) (loadFromGot: bool) =
                let pos = r.Site.Pos
                if pos <> r.Offset || pos < 0 || pos > origTextLen - 16 || (pos &&& 3) <> 0 then
                    failwithf "AotObject.lowerToPurePicGot(ARM64): invalid MovImm64Fixed site at .text+%d (%s)" pos r.Symbol
                let w0 = Js.Asm.Arm64Asm.readWord finalText pos
                let rd = int (w0 &&& 31u)
                emitAdrpAddr pos rd targetOff loadFromGot
                Js.Asm.Arm64Asm.writeWord finalText (pos + 8) (Js.Asm.Arm64Asm.nop ())
                Js.Asm.Arm64Asm.writeWord finalText (pos + 12) (Js.Asm.Arm64Asm.nop ())

            // Emit immutable 16-byte ARM64 PLT veneers: ADRP x16; LDR x16, [x16, #off]; BR x16; NOP
            for pltIdx = 0 to pltList.Count - 1 do
                let gotSlot = pltList.[pltIdx]
                let stubOff = pltBase + pltIdx * 16
                emitAdrpAddr stubOff 16 (gotOff + gotSlot * 8) true
                Js.Asm.Arm64Asm.writeWord finalText (stubOff + 8) (Js.Asm.Arm64Asm.br 16)
                Js.Asm.Arm64Asm.writeWord finalText (stubOff + 12) (Js.Asm.Arm64Asm.nop ())

            for act in actions do
                match act with
                | PatchCallPlt(r, pltIdx) ->
                    let stubOff = pltBase + pltIdx * 16
                    Js.Asm.Arm64Asm.patchPcRel finalText r.Site.Pos (stubOff - r.Site.Pos)
                | PatchLocalText(r, targetOff) ->
                    match r.Kind, r.Site.Kind with
                    | CallRel, (LongBranch | ShortBranch | TinyBranch)
                    | LeaRel, AddressOf ->
                        Js.Asm.Arm64Asm.patchPcRel finalText r.Site.Pos (targetOff - r.Site.Pos)
                    | Abs64, Imm64 ->
                        patchArm64MovImm64 r targetOff false
                    | _ ->
                        failwithf "AotObject.lowerToPurePicGot(ARM64): unsupported local .text reloc %s/%s for '%s'" (relocKindNameOf r.Kind) (siteKindNameOf r.Site.Kind) r.Symbol
                | PatchLocalRodata(r, roSymOff) ->
                    let targetOff = roOff + roSymOff
                    match r.Kind, r.Site.Kind with
                    | LeaRel, AddressOf ->
                        Js.Asm.Arm64Asm.patchPcRel finalText r.Site.Pos (targetOff - r.Site.Pos)
                    | Abs64, Imm64 ->
                        patchArm64MovImm64 r targetOff false
                    | _ ->
                        failwithf "AotObject.lowerToPurePicGot(ARM64): unsupported local .rodata reloc %s/%s for '%s'" (relocKindNameOf r.Kind) (siteKindNameOf r.Site.Kind) r.Symbol
                | PatchLeaGot(r, slot) ->
                    let targetOff = gotOff + slot * 8
                    match r.Kind, r.Site.Kind with
                    | LeaRel, AddressOf ->
                        Js.Asm.Arm64Asm.patchPcRel finalText r.Site.Pos (targetOff - r.Site.Pos)
                    | Abs64, Imm64 ->
                        patchArm64MovImm64 r targetOff false
                    | _ ->
                        failwithf "AotObject.lowerToPurePicGot(ARM64): unsupported GOT LEA reloc %s/%s for '%s'" (relocKindNameOf r.Kind) (siteKindNameOf r.Site.Kind) r.Symbol
                | PatchLoadGot(r, slot) ->
                    let targetOff = gotOff + slot * 8
                    match r.Kind, r.Site.Kind with
                    | Abs64, Imm64 ->
                        patchArm64MovImm64 r targetOff true
                    | _ ->
                        failwithf "AotObject.lowerToPurePicGot(ARM64): unsupported GOT load reloc %s/%s for '%s'" (relocKindNameOf r.Kind) (siteKindNameOf r.Site.Kind) r.Symbol
        else
            for i = origTextLen to finalTextLen - 1 do finalText.[i] <- 0xCCuy

            let writeI32 (buf: byte[]) (pos: int) (v: int64) (what: string) =
                if v < -2147483648L || v > 2147483647L then
                    failwithf "AotObject.lowerToPurePicGot: rel32 overflow (%d) for %s at .text+%d" v what pos
                let i = int v
                buf.[pos] <- byte (i &&& 0xFF)
                buf.[pos + 1] <- byte ((i >>> 8) &&& 0xFF)
                buf.[pos + 2] <- byte ((i >>> 16) &&& 0xFF)
                buf.[pos + 3] <- byte ((i >>> 24) &&& 0xFF)

            let patchMovAbsToRip (r: SymbolReloc) (opcode: byte) (targetOff: int) =
                let pos = r.Site.Pos
                if pos <> r.Offset || pos < 0 || pos > origTextLen - 10 ||
                   (finalText.[pos] &&& 0xFEuy) <> 0x48uy || (finalText.[pos + 1] &&& 0xF8uy) <> 0xB8uy then
                    failwithf "AotObject.lowerToPurePicGot: expected movabs for Abs64 at .text+%d (%s)" pos r.Symbol
                let reg = (int (finalText.[pos] &&& 1uy) <<< 3) ||| int (finalText.[pos + 1] &&& 7uy)
                finalText.[pos] <- if reg >= 8 then 0x4Cuy else 0x48uy
                finalText.[pos + 1] <- opcode
                finalText.[pos + 2] <- byte (((reg &&& 7) <<< 3) ||| 5)
                writeI32 finalText (pos + 3) (int64 targetOff - int64 (pos + 7)) r.Symbol
                finalText.[pos + 7] <- 0x0Fuy
                finalText.[pos + 8] <- 0x1Fuy
                finalText.[pos + 9] <- 0x00uy

            // Emit immutable 8-byte PLT stubs: jmp qword ptr [rip + disp32]; int3; int3
            for pltIdx = 0 to pltList.Count - 1 do
                let gotSlot = pltList.[pltIdx]
                let stubOff = pltBase + pltIdx * 8
                finalText.[stubOff] <- 0xFFuy
                finalText.[stubOff + 1] <- 0x25uy
                let disp = int64 (gotOff + gotSlot * 8) - int64 (stubOff + 6)
                writeI32 finalText (stubOff + 2) disp gotList.[gotSlot].Symbol

            for act in actions do
                match act with
                | PatchCallPlt(r, pltIdx) ->
                    let stubOff = pltBase + pltIdx * 8
                    writeI32 finalText r.Site.Pos (int64 stubOff - int64 (r.Site.Pos + 4)) r.Symbol
                | PatchLocalText(r, targetOff) ->
                    match r.Kind, r.Site.Kind with
                    | CallRel, ShortBranch | CallRel, TinyBranch ->
                        let disp = int64 targetOff - int64 (r.Site.Pos + 1)
                        if disp < -128L || disp > 127L then
                            failwithf "AotObject.lowerToPurePicGot: short branch overflow (%d) to '%s'" disp r.Symbol
                        finalText.[r.Site.Pos] <- byte (int disp &&& 0xFF)
                    | CallRel, LongBranch | LeaRel, AddressOf ->
                        writeI32 finalText r.Site.Pos (int64 targetOff - int64 (r.Site.Pos + 4)) r.Symbol
                    | Abs64, Imm64 ->
                        patchMovAbsToRip r 0x8Duy targetOff
                    | _ ->
                        failwithf "AotObject.lowerToPurePicGot: unsupported local .text reloc %s/%s for '%s'" (relocKindNameOf r.Kind) (siteKindNameOf r.Site.Kind) r.Symbol
                | PatchLocalRodata(r, roSymOff) ->
                    let targetOff = roOff + roSymOff
                    match r.Kind, r.Site.Kind with
                    | LeaRel, AddressOf ->
                        writeI32 finalText r.Site.Pos (int64 targetOff - int64 (r.Site.Pos + 4)) r.Symbol
                    | Abs64, Imm64 ->
                        patchMovAbsToRip r 0x8Duy targetOff
                    | _ ->
                        failwithf "AotObject.lowerToPurePicGot: unsupported local .rodata reloc %s/%s for '%s'" (relocKindNameOf r.Kind) (siteKindNameOf r.Site.Kind) r.Symbol
                | PatchLeaGot(r, slot) ->
                    let targetOff = gotOff + slot * 8
                    match r.Kind, r.Site.Kind with
                    | LeaRel, AddressOf ->
                        writeI32 finalText r.Site.Pos (int64 targetOff - int64 (r.Site.Pos + 4)) r.Symbol
                    | Abs64, Imm64 ->
                        patchMovAbsToRip r 0x8Duy targetOff
                    | _ ->
                        failwithf "AotObject.lowerToPurePicGot: unsupported GOT LEA reloc %s/%s for '%s'" (relocKindNameOf r.Kind) (siteKindNameOf r.Site.Kind) r.Symbol
                | PatchLoadGot(r, slot) ->
                    let targetOff = gotOff + slot * 8
                    match r.Kind, r.Site.Kind with
                    | Abs64, Imm64 ->
                        patchMovAbsToRip r 0x8Buy targetOff
                    | LeaRel, AddressOf ->
                        let pos = r.Site.Pos
                        if pos < 3 || pos > origTextLen - 4 ||
                           (finalText.[pos - 3] &&& 0xFBuy) <> 0x48uy ||
                           finalText.[pos - 2] <> 0x8Duy ||
                           (finalText.[pos - 1] &&& 0xC7uy) <> 0x05uy then
                            failwithf "AotObject.lowerToPurePicGot: expected RIP-relative lea for LeaRel at .text+%d (%s)" pos r.Symbol
                        finalText.[pos - 2] <- 0x8Buy
                        writeI32 finalText pos (int64 targetOff - int64 (pos + 4)) r.Symbol
                    | _ ->
                        failwithf "AotObject.lowerToPurePicGot: unsupported GOT load reloc %s/%s for '%s'" (relocKindNameOf r.Kind) (siteKindNameOf r.Site.Kind) r.Symbol

        validateGcTable finalText.Length m.GcTable
        { m with
            Text = finalText
            Relocations = [||]
            IsPurePic = true
            PicRoOffset = roOff
            PicGotOffset = gotOff
            GotEntries = gotList.ToArray() }

// ============================================================================
// On-disk module file ("RBTAOTM1")
// ============================================================================
//
// A self-contained, deterministic little-endian container for one `AotModule`,
// so a separate tool (a static linker or image writer for a freestanding
// target) can consume compiler output without loading this assembly.
//
//   magic   "RBTAOTM1" (8 bytes), u32 version (= 3), u32 arch (0 X64, 1 Arm64)
//   u32     section count; per section: str name, u32 alignment (at least the
//           largest symbol alignment in it),
//           u32 byte length, bytes. Written: ".text", ".rodata", ".data";
//           readers skip names they do not know.
//   u32     symbol count; per symbol: str name, str section, i32 offset,
//           i32 size, u8 flags (bit 0 exported, bit 1 NoAllocSysV, bit 2 NoAllocSysVHelper; version 3),
//           u32 alignment (0/1 none; versions 2+)
//   u32     .text relocation count; per relocation: i32 offset (instruction
//           start), u8 site kind (0 ShortBranch, 1 LongBranch, 2 AddressOf,
//           3 Imm64), i32 site pos, u8 kind (0 CallRel, 1 LeaRel, 2 Abs64),
//           str symbol, i64 addend
//   u32     data relocation count; per relocation: str section, i32 offset,
//           str symbol, i64 addend (an 8-byte absolute address)
//   u32     GC table byte length, then the `RBTGCTB1` table (`serializeGcTable`)
//
// `str` = u32 UTF-8 byte length + bytes. Offsets are relative to their section.
// Patch semantics are the module architecture's `IMasm.PatchSite` (x64:
// rel32 = target - (site + 4) for LongBranch/AddressOf; an Imm64 site's
// 8 bytes start at site + 2).

[<Literal>]
let private ModuleFileMagic = "RBTAOTM1"

[<Literal>]
let ModuleFileVersion = 3u

[<Literal>]
let ModuleFilePurePicVersion = 4u

[<Literal>]
let ModuleFlagPurePic = 1u

let private gotKindCode =
    function
    | GotSymbolAddr -> 0uy
    | GotDynFuncBase -> 1uy
    | GotDynLitBase -> 2uy
    | GotCallerSlot -> 3uy

let private gotKindOfCode =
    function
    | 0uy -> GotSymbolAddr
    | 1uy -> GotDynFuncBase
    | 2uy -> GotDynLitBase
    | 3uy -> GotCallerSlot
    | b -> failwithf "AotObject.readModule: unknown GOT entry kind %d" b

let private siteKindCode =
    function
    | ShortBranch -> 0uy
    | LongBranch -> 1uy
    | AddressOf -> 2uy
    | Imm64 -> 3uy
    | TinyBranch -> 4uy

let private siteKindOfCode =
    function
    | 0uy -> ShortBranch
    | 1uy -> LongBranch
    | 2uy -> AddressOf
    | 3uy -> Imm64
    | 4uy -> TinyBranch
    | b -> failwithf "AotObject.readModule: unknown site kind %d" b

let private relocKindCode =
    function
    | CallRel -> 0uy
    | LeaRel -> 1uy
    | Abs64 -> 2uy
    | TlsTpoff32 -> 3uy
    | Arm64TlsHi12 -> 4uy
    | Arm64TlsLo12 -> 5uy

let private relocKindOfCode =
    function
    | 0uy -> CallRel
    | 1uy -> LeaRel
    | 2uy -> Abs64
    | 3uy -> TlsTpoff32
    | 4uy -> Arm64TlsHi12
    | 5uy -> Arm64TlsLo12
    | b -> failwithf "AotObject.readModule: unknown relocation kind %d" b

/// Serialize a module to the `RBTAOTM1` file format (deterministic).
/// Legacy relocatable modules write version 3; Pure-PIC `.got` modules write version 4.
let writeModule (m: AotModule) : byte[] =
    if m.IsPurePic then
        if m.Relocations.Length <> 0 then
            failwithf "AotObject.writeModule: Pure-PIC module has %d .text relocations (expected 0)" m.Relocations.Length
        let expectRo = alignUp (max 1 m.Text.Length) 4096
        let expectGot = alignUp (expectRo + m.Rodata.Length) 4096
        if m.PicRoOffset <> expectRo || m.PicGotOffset <> expectGot then
            failwithf "AotObject.writeModule: invalid Pure-PIC layout roOff=%d (expect %d) gotOff=%d (expect %d)"
                m.PicRoOffset expectRo m.PicGotOffset expectGot
#if RBT
    let bw = ByteBuf(256)
    let str (s: string) =
        let b = utf8Encode s
        bw.WriteUInt32(uint32 b.Length)
        bw.WriteBytes b
    bw.WriteBytes(asciiBytes ModuleFileMagic)
    bw.WriteUInt32(if m.IsPurePic then ModuleFilePurePicVersion else ModuleFileVersion)
    bw.WriteUInt32(
        match m.Arch with
        | Js.Asm.Target.X64 -> 0u
        | Js.Asm.Target.Arm64 -> 1u
        // 2u reserved for Arm32M
        | Js.Asm.Target.Ppc64BE -> 3u
        | Js.Asm.Target.Ppc32BE -> 4u
    )
    if m.IsPurePic then
        bw.WriteUInt32 ModuleFlagPurePic
        bw.WriteUInt32(uint32 m.PicRoOffset)
        bw.WriteUInt32(uint32 m.PicGotOffset)
    let sectionAlign (section: string) (least: int) =
        let mutable a = least
        for s in m.Symbols do
            if s.Section = section && s.Align > a then a <- s.Align
        uint32 a
    let sections =
        [ ".text", sectionAlign ".text" 16, m.Text
          ".rodata", sectionAlign ".rodata" 8, m.Rodata
          ".data", sectionAlign ".data" 8, m.Data ]
    bw.WriteUInt32(uint32 sections.Length)
    for name, align, bytes in sections do
        str name
        bw.WriteUInt32 align
        bw.WriteUInt32(uint32 bytes.Length)
        bw.WriteBytes bytes
    bw.WriteUInt32(uint32 m.Symbols.Length)
    for s in m.Symbols do
        if s.IsNoAllocSysV && not s.IsExported then
            failwithf "AotObject.writeModule: symbol '%s' is NoAllocSysV without Exported" s.Name
        if s.IsNoAllocSysV && s.IsNoAllocSysVHelper then
            failwithf "AotObject.writeModule: symbol '%s' cannot be both NoAllocSysV and NoAllocSysVHelper" s.Name
        str s.Name
        str s.Section
        bw.WriteInt32 s.Offset
        bw.WriteInt32 s.Size
        let flags =
            (if s.IsExported then SymbolFlagExported else 0uy)
            ||| (if s.IsNoAllocSysV then SymbolFlagNoAllocSysV else 0uy)
            ||| (if s.IsNoAllocSysVHelper then SymbolFlagNoAllocSysVHelper else 0uy)
        bw.WriteByte flags
        bw.WriteUInt32(uint32 (max 0 s.Align))
    bw.WriteUInt32(uint32 m.Relocations.Length)
    for r in m.Relocations do
        bw.WriteInt32 r.Offset
        bw.WriteByte(siteKindCode r.Site.Kind)
        bw.WriteInt32 r.Site.Pos
        bw.WriteByte(relocKindCode r.Kind)
        str r.Symbol
        bw.WriteInt64 r.Addend
    bw.WriteUInt32(uint32 m.DataRelocations.Length)
    for r in m.DataRelocations do
        str r.Section
        bw.WriteInt32 r.Offset
        str r.Symbol
        bw.WriteInt64 r.Addend
    if m.IsPurePic then
        bw.WriteUInt32(uint32 m.GotEntries.Length)
        for g in m.GotEntries do
            bw.WriteByte(gotKindCode g.Kind)
            str g.Symbol
            bw.WriteInt64 g.Addend
    let gc = if m.GcTable.Length = 0 then [||] else encodeGcTable m.Text.Length m.GcTable
    bw.WriteUInt32(uint32 gc.Length)
    bw.WriteBytes gc
    bw.ToArray()
#else
    use ms = new MemoryStream()
    use bw = new BinaryWriter(ms, Encoding.UTF8, true)
    let str (s: string) =
        let b = Encoding.UTF8.GetBytes s
        bw.Write(uint32 b.Length)
        bw.Write b
    bw.Write(Encoding.ASCII.GetBytes ModuleFileMagic)
    bw.Write(if m.IsPurePic then ModuleFilePurePicVersion else ModuleFileVersion)
    bw.Write(
        match m.Arch with
        | Js.Asm.Target.X64 -> 0u
        | Js.Asm.Target.Arm64 -> 1u
        // 2u reserved for Arm32M
        | Js.Asm.Target.Ppc64BE -> 3u
        | Js.Asm.Target.Ppc32BE -> 4u
    )
    if m.IsPurePic then
        bw.Write ModuleFlagPurePic
        bw.Write(uint32 m.PicRoOffset)
        bw.Write(uint32 m.PicGotOffset)
    let sectionAlign (section: string) (least: int) =
        m.Symbols |> Array.fold (fun a s -> if s.Section = section then max a s.Align else a) least |> uint32
    let sections =
        [ ".text", sectionAlign ".text" 16, m.Text
          ".rodata", sectionAlign ".rodata" 8, m.Rodata
          ".data", sectionAlign ".data" 8, m.Data ]
    bw.Write(uint32 sections.Length)
    for name, align, bytes in sections do
        str name
        bw.Write align
        bw.Write(uint32 bytes.Length)
        bw.Write bytes
    bw.Write(uint32 m.Symbols.Length)
    for s in m.Symbols do
        if s.IsNoAllocSysV && not s.IsExported then
            failwithf "AotObject.writeModule: symbol '%s' is NoAllocSysV without Exported" s.Name
        if s.IsNoAllocSysV && s.IsNoAllocSysVHelper then
            failwithf "AotObject.writeModule: symbol '%s' cannot be both NoAllocSysV and NoAllocSysVHelper" s.Name
        str s.Name
        str s.Section
        bw.Write s.Offset
        bw.Write s.Size
        let flags =
            (if s.IsExported then SymbolFlagExported else 0uy)
            ||| (if s.IsNoAllocSysV then SymbolFlagNoAllocSysV else 0uy)
            ||| (if s.IsNoAllocSysVHelper then SymbolFlagNoAllocSysVHelper else 0uy)
        bw.Write flags
        bw.Write(uint32 (max 0 s.Align))
    bw.Write(uint32 m.Relocations.Length)
    for r in m.Relocations do
        bw.Write r.Offset
        bw.Write(siteKindCode r.Site.Kind)
        bw.Write r.Site.Pos
        bw.Write(relocKindCode r.Kind)
        str r.Symbol
        bw.Write r.Addend
    bw.Write(uint32 m.DataRelocations.Length)
    for r in m.DataRelocations do
        str r.Section
        bw.Write r.Offset
        str r.Symbol
        bw.Write r.Addend
    if m.IsPurePic then
        bw.Write(uint32 m.GotEntries.Length)
        for g in m.GotEntries do
            bw.Write(gotKindCode g.Kind)
            str g.Symbol
            bw.Write g.Addend
    let gc = if m.GcTable.Length = 0 then [||] else encodeGcTable m.Text.Length m.GcTable
    bw.Write(uint32 gc.Length)
    bw.Write gc
    bw.Flush()
    ms.ToArray()
#endif

/// Read a module written by `writeModule`. Unknown sections are skipped.
let readModule (bytes: byte[]) : AotModule =
#if RBT
    let br = ByteReader(bytes)
    let str () =
        let n = int (br.ReadUInt32())
        utf8Decode (br.ReadBytes n) 0 n
    let magic = utf8Decode (br.ReadBytes 8) 0 8
    let remaining () = int64 (br.Length - br.Position)
#else
    use ms = new MemoryStream(bytes, false)
    use br = new BinaryReader(ms, Encoding.UTF8, false)
    let str () =
        let n = int (br.ReadUInt32())
        Encoding.UTF8.GetString(br.ReadBytes n)
    let magic = Encoding.ASCII.GetString(br.ReadBytes 8)
    let remaining () = ms.Length - ms.Position
#endif
    if magic <> ModuleFileMagic then
        failwithf "AotObject.readModule: invalid magic '%s'" magic
    let version = br.ReadUInt32()
    if version <> 1u && version <> 2u && version <> ModuleFileVersion && version <> ModuleFilePurePicVersion then
        failwithf "AotObject.readModule: unsupported version %d" version
    let arch =
        match br.ReadUInt32() with
        | 0u -> Js.Asm.Target.X64
        | 1u -> Js.Asm.Target.Arm64
        // 2u reserved for Arm32M
        | 3u -> Js.Asm.Target.Ppc64BE
        | 4u -> Js.Asm.Target.Ppc32BE
        | a -> failwithf "AotObject.readModule: unknown arch %d" a
    let isPurePic, picRoOff, picGotOff =
        if version >= ModuleFilePurePicVersion then
            let flags = br.ReadUInt32()
            let roOff = int (br.ReadUInt32())
            let gotOff = int (br.ReadUInt32())
            if flags <> ModuleFlagPurePic then
                failwithf "AotObject.readModule: invalid v4 module flags 0x%x" flags
            true, roOff, gotOff
        else
            false, 0, 0
    let mutable text = [||]
    let mutable rodata = [||]
    let mutable data = [||]
    let nSections = int (br.ReadUInt32())
    for _ in 1 .. nSections do
        let name = str ()
        let _align = br.ReadUInt32()
        let bytes = br.ReadBytes(int (br.ReadUInt32()))
        match name with
        | ".text" -> text <- bytes
        | ".rodata" -> rodata <- bytes
        | ".data" -> data <- bytes
        | _ -> ()
    if isPurePic then
        let expectRo = alignUp (max 1 text.Length) 4096
        let expectGot = alignUp (expectRo + rodata.Length) 4096
        if picRoOff <> expectRo || picGotOff <> expectGot then
            failwithf "AotObject.readModule: invalid Pure-PIC offsets roOff=%d (expect %d) gotOff=%d (expect %d)"
                picRoOff expectRo picGotOff expectGot
    let symbols =
        Array.init (int (br.ReadUInt32())) (fun _ ->
            let name = str ()
            let section = str ()
            let offset = br.ReadInt32()
            let size = br.ReadInt32()
            let flags = br.ReadByte()
            let align = if version >= 2u then int (br.ReadUInt32()) else 0
            if version < 3u then
                if flags > 1uy then
                    failwithf "AotObject.readModule: invalid v%d symbol flags 0x%02x for '%s'" version flags name
            else
                if flags <> 0uy && flags <> 1uy && flags <> 3uy && flags <> 4uy && flags <> 5uy then
                    failwithf "AotObject.readModule: invalid v3 symbol flags 0x%02x for '%s'" flags name
            let exported = (flags &&& SymbolFlagExported) <> 0uy
            let noAllocSysV = version >= 3u && (flags &&& SymbolFlagNoAllocSysV) <> 0uy
            let noAllocSysVHelper = version >= 3u && (flags &&& SymbolFlagNoAllocSysVHelper) <> 0uy
            { Name = name; Section = section; Offset = offset; Size = size; IsExported = exported; IsNoAllocSysV = noAllocSysV; IsNoAllocSysVHelper = noAllocSysVHelper; Align = align })
    let relocs =
        Array.init (int (br.ReadUInt32())) (fun _ ->
            let offset = br.ReadInt32()
            let siteKind = siteKindOfCode (br.ReadByte())
            let sitePos = br.ReadInt32()
            let kind = relocKindOfCode (br.ReadByte())
            let symbol = str ()
            let addend = br.ReadInt64()
            ({ Offset = offset
               Site = { Kind = siteKind; Pos = sitePos }
               Kind = kind
               Symbol = symbol
               Addend = addend } : SymbolReloc))
    if isPurePic && relocs.Length <> 0 then
        failwithf "AotObject.readModule: Pure-PIC v4 module has %d .text relocations (must be 0)" relocs.Length
    let dataRelocs =
        Array.init (int (br.ReadUInt32())) (fun _ ->
            let section = str ()
            let offset = br.ReadInt32()
            let symbol = str ()
            let addend = br.ReadInt64()
            ({ Section = section; Offset = offset; Symbol = symbol; Addend = addend } : DataReloc))
    let gotEntries =
        if isPurePic then
            Array.init (int (br.ReadUInt32())) (fun _ ->
                let kind = gotKindOfCode (br.ReadByte())
                let symbol = str ()
                let addend = br.ReadInt64()
                if kind <> GotSymbolAddr && addend <> 0L then
                    failwithf "AotObject.readModule: non-zero addend %d for GOT slot '%s'" addend symbol
                { Kind = kind; Symbol = symbol; Addend = addend })
        else [||]
    let gcLen = int (br.ReadUInt32())
    if int64 gcLen <> remaining () then failwith "AotObject: invalid GC table length"
    let gcTable = if gcLen = 0 then [||] else decodeGcTable text.Length (br.ReadBytes gcLen)
    { Arch = arch
      Text = text
      Rodata = rodata
      Data = data
      Symbols = symbols
      Relocations = relocs
      DataRelocations = dataRelocs
      GcTable = gcTable
      IsPurePic = isPurePic
      PicRoOffset = picRoOff
      PicGotOffset = picGotOff
      GotEntries = gotEntries }
