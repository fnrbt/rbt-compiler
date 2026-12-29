module Js.CompilerWorker.RjsAbi

open System
open System.Text

// ============================================================================
// RJS1 Flat Little-Endian Binary ABI (RJSR Request / RJSP Response, Version 1)
//
// Pure, zero-reflection, zero-Marshal, zero-OS wire codec shared identically
// between Linux and rbt-os (UmSandbox) hosts and the isolated Js.CompilerWorker
// NativeAOT component.
// ============================================================================

[<Literal>]
let RequestMagic = 0x52534A52u // "RJSR"

[<Literal>]
let ResponseMagic = 0x50534A52u // "RJSP"

[<Literal>]
let AbiVersion = 1u

[<Literal>]
let RequestHeaderSize = 272

[<Literal>]
let ResponseHeaderSize = 208

// Request kinds
[<Literal>]
let KindClassicScript = 0u
[<Literal>]
let KindPageScript = 1u
[<Literal>]
let KindEsModuleGraph = 2u
[<Literal>]
let KindLazyFunctionBody = 3u
[<Literal>]
let KindTierSite = 4u
[<Literal>]
let ReqFlagTierProbes = 256u
[<Literal>]
let ReqFlagSeedDelta = 512u
[<Literal>]
let ReqFlagCallFeedback = 1024u
[<Literal>]
let CallFeedbackDescriptor = 8u

// Request flags
[<Literal>]
let ReqFlagDeferFunctionBodies = 1u
[<Literal>]
let ReqFlagCacheEntry = 2u
[<Literal>]
let ReqFlagEmitActivationStubs = 4u
[<Literal>]
let ReqFlagEmitSourcePositions = 8u
[<Literal>]
let ReqFlagFailOnUnsupported = 16u
[<Literal>]
let ReqFlagStackCacheEnabled = 32u
[<Literal>]
let ReqFlagResetCaches = 64u
[<Literal>]
let ReqFlagSourceInShm = 128u

// Module entry flags
[<Literal>]
let ModFlagSourceInShm = 1u

// Response flags (carried in upper 16 bits of header word 0x0C)
[<Literal>]
let RespFlagCodeInShm = 1u

// Response status codes
[<Literal>]
let StatusOk = 0u
[<Literal>]
let StatusBadRequest = 1u
[<Literal>]
let StatusParseError = 2u
[<Literal>]
let StatusModuleError = 3u
[<Literal>]
let StatusUnsupportedJsIr = 4u
[<Literal>]
let StatusMissingBuiltin = 5u
[<Literal>]
let StatusInternalError = 6u

// Target architectures
[<Literal>]
let ArchX86_64 = 0u
[<Literal>]
let ArchArm64 = 1u

// Record sizes (bytes)
[<Literal>]
let ModuleEntrySize = 32
[<Literal>]
let ModuleEdgeSize = 16
[<Literal>]
let BuiltinEntrySize = 24
[<Literal>]
let ImportSlotEntrySize = 16
[<Literal>]
let NameSymbolInSize = 24
[<Literal>]
let WordCacheEntrySize = 16
[<Literal>]
let GlobalIcEntrySize = 16

[<Literal>]
let RelocSize = 24
[<Literal>]
let FuncSlotPatchSize = 32
[<Literal>]
let NameSymbolOutSize = 24
[<Literal>]
let IcSlotPatchSize = 24
[<Literal>]
let ShapeHeaderPatchSize = 32
[<Literal>]
let ShapePropPatchSize = 24
[<Literal>]
let LazyStubMetaSize = 32
[<Literal>]
let CodeBlockPosSize = 24
[<Literal>]
let PosEntrySize = 16
[<Literal>]
let ModuleExportSize = 24

// ---- Request types ---------------------------------------------------------

type RjsModuleEntry = {
    Url: string
    BaseUrl: string
    SourceUtf8: byte[]
    SourceId: uint32
    ShmSourceOffset: uint32
    ShmSourceLength: uint32
}

type RjsModuleEdge = {
    ImporterIdx: uint32
    TargetIdx: uint32
    Specifier: string
}

type RjsBuiltinEntry = {
    Name: string
    Flags: uint32 // bit 0 = LowLevelNoGc
    AddressVa: uint64
}

type RjsImportSlotEntry = {
    Key: string
    SlotIndex: uint32
}

type RjsNameSymbolIn = {
    SymbolId: uint32
    StringBits: uint32
    Hash: int64
    Name: string
}

type RjsWordCacheEntry = {
    WordKey: uint64
    WordVa: uint64
}

type RjsGlobalIcEntry = {
    Name: string
    IcSlotVa: uint64
}

type RjsCompileRequest = {
    Kind: uint32
    Flags: uint32
    TargetArch: uint32
    CodeVaCursor: uint64
    DataVaCursor: uint64
    HeapBaseVa: uint64
    PermBaseVa: uint64
    PermFreeCursor: uint32
    NextFuncIdx: uint32
    NextSourceId: uint32
    NextIcSlotIndex: uint32
    NextShapeCounter: uint64
    FuncTableBaseVa: uint64
    FuncMetaBaseVa: uint64
    ActivationCountVa: uint64
    IcDataBaseVa: uint64
    ShapeTableBaseVa: uint64
    ImportTableBaseVa: uint64
    GlobalLexicalEpochVa: uint64
    IcSlowGetVa: uint64
    TypeErrorThrowVa: uint64
    GcTrampolineVa: uint64
    TypeErrorDiagBaseVa: uint64
    ComputedKeyWriteFlagVa: uint64
    TypedArrayFastCacheVa: uint64
    NextSymbolId: uint32
    EntryModuleIndex: uint32
    SourceShmBytes: uint32
    Modules: RjsModuleEntry[]
    Edges: RjsModuleEdge[]
    Builtins: RjsBuiltinEntry[]
    ImportSlots: RjsImportSlotEntry[]
    NameSymbols: RjsNameSymbolIn[]
    WordCache: RjsWordCacheEntry[]
    GlobalIcs: RjsGlobalIcEntry[]
}

// ---- Response types --------------------------------------------------------

type RjsReloc = {
    SiteKind: byte    // 0=ShortBranch, 1=LongBranch, 2=AddressOf, 3=Imm64
    TargetKind: byte  // 0=CodeOffset, 1=RoDataOffset, 2=PermOffset, 3=AbsoluteVa
    CodeOffset: uint32
    TargetValue: uint64
}

type RjsFuncSlotPatch = {
    FtIdx: uint32
    FormalLenFlags: int32
    CodeVa: uint64
    SourceLenUnits: uint32
    SourceVa: uint64
}

type RjsNameSymbolOut = {
    SymbolId: uint32
    StringBits: uint32
    Hash: int64
    Flags: uint32
}

type RjsIcSlotPatch = {
    SlotIndex: uint32
    NameMagic: uint32
    NameStrBits: uint32
    PropHash: int64
}

type RjsShapeHeaderPatch = {
    ShapeId: int64
    TableIndex: uint32
    Flags: uint32
    SlotCount: uint32
    PropCount: uint32
    FirstPropIdx: uint32
    OverflowStart: uint32
}

type RjsShapePropPatch = {
    NameHash: int64
    SlotIndex: int32
    NameStrBits: uint32
    NameSymbol: int32
}

type RjsLazyStubMeta = {
    FtIdx: uint32
    SourceId: uint32
    SourceStart: uint32
    SourceEnd: uint32
    Flags: uint32
    Name: string
    StubCodeOffset: uint32
}

/// RJS1 deferred compilation records: flags=0 denotes a lazy body. Tier
/// probes (bit 0) carry site, function and loop IDs instead of a source span.
/// Bit 1 selects OSR, bit 2 requests an execution witness.
let tierDescriptor (site:int) (funcId:int) (ftIdx:int) (loop:int option) (threshold:int) trace : RjsLazyStubMeta =
    { FtIdx = uint32 ftIdx; SourceId = uint32 site; SourceStart = uint32 funcId
      SourceEnd = uint32 (defaultArg loop 0); Name = ""; StubCodeOffset = uint32 threshold
      Flags = 1u ||| (if loop.IsSome then 2u else 0u) ||| (if trace then 4u else 0u) }
type RjsCodeBlockPos = {
    StartVa: uint64
    Length: uint32
    Name: string
    FirstPosIdx: uint32
}

type RjsPosEntry = {
    CodeOffset: uint32
    SourceId: uint32
    Line: uint32
    Column: uint32
}

type RjsModuleExport = {
    ModuleIdx: uint32
    ExtName: string
    LocalName: string
}

type RjsCompileResponse = {
    Status: uint32
    ErrorMessage: string
    UnsupportedCount: uint32
    WordCount: uint32
    EntryVa: uint64
    EntryCodeOffset: uint32
    NewPermFreeCursor: uint32
    NewNextFuncIdx: uint32
    NewNextSourceId: uint32
    NewNextIcSlotIndex: uint32
    NewNextSymbolId: uint32
    NewNextShapeCounter: uint64
    CodeInShm: bool
    CodeByteLength: uint32
    CodeBytes: byte[]
    RoDataBytes: byte[]
    PermBytes: byte[]
    Relocs: RjsReloc[]
    FuncSlots: RjsFuncSlotPatch[]
    NameSymbols: RjsNameSymbolOut[]
    IcSlots: RjsIcSlotPatch[]
    Shapes: RjsShapeHeaderPatch[]
    ShapeProps: RjsShapePropPatch[]
    ImportSlots: RjsImportSlotEntry[]
    WordCache: RjsWordCacheEntry[]
    GlobalIcs: RjsGlobalIcEntry[]
    LazyStubs: RjsLazyStubMeta[]
    CodeBlocks: RjsCodeBlockPos[]
    PosEntries: RjsPosEntry[]
    ModuleExports: RjsModuleExport[]
}

// ---- Low-level LE binary helpers -------------------------------------------

let private align8 (n: int) : int = (n + 7) &&& (~~~7)

let private writeU8 (buf: byte[]) (off: int) (v: byte) =
    buf.[off] <- v

let private writeU32 (buf: byte[]) (off: int) (v: uint32) =
    buf.[off]     <- byte (v &&& 0xFFu)
    buf.[off + 1] <- byte ((v >>> 8) &&& 0xFFu)
    buf.[off + 2] <- byte ((v >>> 16) &&& 0xFFu)
    buf.[off + 3] <- byte ((v >>> 24) &&& 0xFFu)

let private writeI32 (buf: byte[]) (off: int) (v: int32) =
    writeU32 buf off (uint32 v)

let private writeU64 (buf: byte[]) (off: int) (v: uint64) =
    writeU32 buf off (uint32 (v &&& 0xFFFFFFFFUL))
    writeU32 buf (off + 4) (uint32 (v >>> 32))

let private writeI64 (buf: byte[]) (off: int) (v: int64) =
    writeU64 buf off (uint64 v)

let private readU32 (buf: byte[]) (off: int) : uint32 =
    uint32 buf.[off]
    ||| (uint32 buf.[off + 1] <<< 8)
    ||| (uint32 buf.[off + 2] <<< 16)
    ||| (uint32 buf.[off + 3] <<< 24)

let private readI32 (buf: byte[]) (off: int) : int32 =
    int32 (readU32 buf off)

let private readU64 (buf: byte[]) (off: int) : uint64 =
    uint64 (readU32 buf off) ||| (uint64 (readU32 buf (off + 4)) <<< 32)

let private readI64 (buf: byte[]) (off: int) : int64 =
    int64 (readU64 buf off)

type private StringPool () =
    let bytes = ResizeArray<byte>()
    member _.AddBytes (data: byte[]) : struct (uint32 * uint32) =
        let src = if isNull data then Array.empty else data
        let off = uint32 bytes.Count
        if src.Length > 0 then
            bytes.AddRange(src)
        struct (off, uint32 src.Length)
    member this.AddString (s: string) : struct (uint32 * uint32) =
        if String.IsNullOrEmpty s then struct (0u, 0u)
        else this.AddBytes(Encoding.UTF8.GetBytes s)
    member _.ToArray () : byte[] = bytes.ToArray()

let private checkSection (bufLen: int) (headerSize: int) (secOff: uint32) (secCount: uint32) (recSize: int) (label: string) : Result<struct (int * int), string> =
    if secCount = 0u then
        if secOff = 0u then Ok (struct (0, 0))
        elif uint64 secOff > uint64 bufLen || uint64 secOff < uint64 headerSize then
            Error (label + ": invalid offset for empty section")
        else Ok (struct (int secOff, 0))
    else
        let off64 = uint64 secOff
        let bytes64 = uint64 secCount * uint64 recSize
        if (off64 &&& 7UL) <> 0UL then
            Error (label + ": section offset not 8-byte aligned")
        elif off64 < uint64 headerSize || off64 > uint64 bufLen then
            Error (label + ": section offset out of bounds")
        elif bytes64 > uint64 bufLen - off64 then
            Error (label + ": section length overflows buffer")
        elif uint64 secCount > uint64 Int32.MaxValue then
            Error (label + ": section count overflows int32")
        else
            Ok (struct (int off64, int secCount))

let private checkBlob (bufLen: int) (headerSize: int) (secOff: uint32) (secLen: uint32) (label: string) : Result<struct (int * int), string> =
    if secLen = 0u then
        if secOff = 0u then Ok (struct (0, 0))
        elif uint64 secOff > uint64 bufLen || uint64 secOff < uint64 headerSize then
            Error (label + ": invalid offset for empty blob")
        else Ok (struct (int secOff, 0))
    else
        let off64 = uint64 secOff
        let len64 = uint64 secLen
        if (off64 &&& 7UL) <> 0UL then
            Error (label + ": blob offset not 8-byte aligned")
        elif off64 < uint64 headerSize || off64 > uint64 bufLen then
            Error (label + ": blob offset out of bounds")
        elif len64 > uint64 bufLen - off64 then
            Error (label + ": blob length overflows buffer")
        else
            Ok (struct (int off64, int len64))

let private readSliceBytes (buf: byte[]) (strBase: int) (strLen: int) (relOff: uint32) (len: uint32) (label: string) : Result<byte[], string> =
    if len = 0u then
        Ok Array.empty
    else
        let o = uint64 relOff
        let l = uint64 len
        if o > uint64 strLen || l > uint64 strLen - o then
            Error (label + ": string slice out of bounds")
        else
            let out = Array.zeroCreate<byte> (int l)
            Buffer.BlockCopy(buf, strBase + int o, out, 0, int l)
            Ok out

let private readSliceStr (buf: byte[]) (strBase: int) (strLen: int) (relOff: uint32) (len: uint32) (label: string) : Result<string, string> =
    if len = 0u then
        Ok ""
    else
        let o = uint64 relOff
        let l = uint64 len
        if o > uint64 strLen || l > uint64 strLen - o then
            Error (label + ": string slice out of bounds")
        else
            Ok (Encoding.UTF8.GetString(buf, strBase + int o, int l))

let private allocSection (cursor: byref<int>) (count: int) (recSize: int) : uint32 =
    if count <= 0 then 0u
    else
        cursor <- align8 cursor
        let off = uint32 cursor
        cursor <- cursor + count * recSize
        off

let private allocBlob (cursor: byref<int>) (len: int) : uint32 =
    if len <= 0 then 0u
    else
        cursor <- align8 cursor
        let off = uint32 cursor
        cursor <- cursor + len
        off

// ---- Request encode / decode -----------------------------------------------

let encodeRequest (req: RjsCompileRequest) : byte[] =
    let pool = StringPool()
    let mods = if isNull req.Modules then Array.empty else req.Modules
    let edges = if isNull req.Edges then Array.empty else req.Edges
    let builtins = if isNull req.Builtins then Array.empty else req.Builtins
    let imports = if isNull req.ImportSlots then Array.empty else req.ImportSlots
    let syms = if isNull req.NameSymbols then Array.empty else req.NameSymbols
    let words = if isNull req.WordCache then Array.empty else req.WordCache
    let gics = if isNull req.GlobalIcs then Array.empty else req.GlobalIcs

    let reqSourceShm = (req.Flags &&& ReqFlagSourceInShm) <> 0u
    let modStrs = mods |> Array.map (fun m ->
        let inShm = reqSourceShm && m.ShmSourceLength > 0u
        let srcSlice =
            if inShm then struct (m.ShmSourceOffset, m.ShmSourceLength)
            else pool.AddBytes m.SourceUtf8
        struct (pool.AddString m.Url, pool.AddString m.BaseUrl, srcSlice, inShm))
    let edgeStrs = edges |> Array.map (fun e -> pool.AddString e.Specifier)
    let builtinStrs = builtins |> Array.map (fun b -> pool.AddString b.Name)
    let importStrs = imports |> Array.map (fun imp -> pool.AddString imp.Key)
    let symStrs = syms |> Array.map (fun s -> pool.AddString s.Name)
    let gicStrs = gics |> Array.map (fun g -> pool.AddString g.Name)
    let strBytes = pool.ToArray()

    let mutable cur = RequestHeaderSize
    let modsOff = allocSection &cur mods.Length ModuleEntrySize
    let edgesOff = allocSection &cur edges.Length ModuleEdgeSize
    let builtinsOff = allocSection &cur builtins.Length BuiltinEntrySize
    let importsOff = allocSection &cur imports.Length ImportSlotEntrySize
    let symsOff = allocSection &cur syms.Length NameSymbolInSize
    let wordsOff = allocSection &cur words.Length WordCacheEntrySize
    let gicsOff = allocSection &cur gics.Length GlobalIcEntrySize
    let stringsOff = allocBlob &cur strBytes.Length
    let totalBytes = align8 cur

    let buf = Array.zeroCreate<byte> totalBytes
    // Header (272 bytes)
    writeU32 buf 0x00 RequestMagic
    writeU32 buf 0x04 AbiVersion
    writeU32 buf 0x08 (uint32 totalBytes)
    writeU32 buf 0x0C req.Kind
    writeU32 buf 0x10 req.Flags
    writeU32 buf 0x14 req.TargetArch
    writeU64 buf 0x18 req.CodeVaCursor
    writeU64 buf 0x20 req.DataVaCursor
    writeU64 buf 0x28 req.HeapBaseVa
    writeU64 buf 0x30 req.PermBaseVa
    writeU32 buf 0x38 req.PermFreeCursor
    writeU32 buf 0x3C req.NextFuncIdx
    writeU32 buf 0x40 req.NextSourceId
    writeU32 buf 0x44 req.NextIcSlotIndex
    writeU64 buf 0x48 req.NextShapeCounter
    writeU64 buf 0x50 req.FuncTableBaseVa
    writeU64 buf 0x58 req.FuncMetaBaseVa
    writeU64 buf 0x60 req.ActivationCountVa
    writeU64 buf 0x68 req.IcDataBaseVa
    writeU64 buf 0x70 req.ShapeTableBaseVa
    writeU64 buf 0x78 req.ImportTableBaseVa
    writeU64 buf 0x80 req.GlobalLexicalEpochVa
    writeU64 buf 0x88 req.IcSlowGetVa
    writeU64 buf 0x90 req.TypeErrorThrowVa
    writeU64 buf 0x98 req.GcTrampolineVa
    writeU64 buf 0xA0 req.TypeErrorDiagBaseVa
    writeU64 buf 0xA8 req.ComputedKeyWriteFlagVa
    writeU64 buf 0xB0 req.TypedArrayFastCacheVa
    writeU32 buf 0xB8 req.NextSymbolId
    writeU32 buf 0xBC req.EntryModuleIndex
    writeU32 buf 0xC0 modsOff
    writeU32 buf 0xC4 (uint32 mods.Length)
    writeU32 buf 0xC8 edgesOff
    writeU32 buf 0xCC (uint32 edges.Length)
    writeU32 buf 0xD0 builtinsOff
    writeU32 buf 0xD4 (uint32 builtins.Length)
    writeU32 buf 0xD8 importsOff
    writeU32 buf 0xDC (uint32 imports.Length)
    writeU32 buf 0xE0 symsOff
    writeU32 buf 0xE4 (uint32 syms.Length)
    writeU32 buf 0xE8 wordsOff
    writeU32 buf 0xEC (uint32 words.Length)
    writeU32 buf 0xF0 gicsOff
    writeU32 buf 0xF4 (uint32 gics.Length)
    writeU32 buf 0xF8 stringsOff
    writeU32 buf 0xFC (uint32 strBytes.Length)
    writeU32 buf 0x100 req.SourceShmBytes
    writeU32 buf 0x104 0u
    writeU64 buf 0x108 0UL

    for i = 0 to mods.Length - 1 do
        let p = int modsOff + i * ModuleEntrySize
        let struct (struct (uO, uL), struct (bO, bL), struct (sO, sL), inShm) = modStrs.[i]
        writeU32 buf p uO
        writeU32 buf (p + 4) uL
        writeU32 buf (p + 8) bO
        writeU32 buf (p + 12) bL
        writeU32 buf (p + 16) sO
        writeU32 buf (p + 20) sL
        writeU32 buf (p + 24) mods.[i].SourceId
        writeU32 buf (p + 28) (if inShm then ModFlagSourceInShm else 0u)

    for i = 0 to edges.Length - 1 do
        let p = int edgesOff + i * ModuleEdgeSize
        let struct (sO, sL) = edgeStrs.[i]
        writeU32 buf p edges.[i].ImporterIdx
        writeU32 buf (p + 4) edges.[i].TargetIdx
        writeU32 buf (p + 8) sO
        writeU32 buf (p + 12) sL

    for i = 0 to builtins.Length - 1 do
        let p = int builtinsOff + i * BuiltinEntrySize
        let struct (nO, nL) = builtinStrs.[i]
        writeU32 buf p nO
        writeU32 buf (p + 4) nL
        writeU32 buf (p + 8) builtins.[i].Flags
        writeU32 buf (p + 12) 0u
        writeU64 buf (p + 16) builtins.[i].AddressVa

    for i = 0 to imports.Length - 1 do
        let p = int importsOff + i * ImportSlotEntrySize
        let struct (kO, kL) = importStrs.[i]
        writeU32 buf p kO
        writeU32 buf (p + 4) kL
        writeU32 buf (p + 8) imports.[i].SlotIndex
        writeU32 buf (p + 12) 0u

    for i = 0 to syms.Length - 1 do
        let p = int symsOff + i * NameSymbolInSize
        let struct (nO, nL) = symStrs.[i]
        writeU32 buf p syms.[i].SymbolId
        writeU32 buf (p + 4) syms.[i].StringBits
        writeI64 buf (p + 8) syms.[i].Hash
        writeU32 buf (p + 16) nO
        writeU32 buf (p + 20) nL

    for i = 0 to words.Length - 1 do
        let p = int wordsOff + i * WordCacheEntrySize
        writeU64 buf p words.[i].WordKey
        writeU64 buf (p + 8) words.[i].WordVa

    for i = 0 to gics.Length - 1 do
        let p = int gicsOff + i * GlobalIcEntrySize
        let struct (nO, nL) = gicStrs.[i]
        writeU32 buf p nO
        writeU32 buf (p + 4) nL
        writeU64 buf (p + 8) gics.[i].IcSlotVa

    if strBytes.Length > 0 then
        Buffer.BlockCopy(strBytes, 0, buf, int stringsOff, strBytes.Length)
    buf

let readFeedback (buf:byte[]) add =
    let count = readU32 buf 0x10c
    if count > 128u then invalidArg "buf" "too many call observations"
    match checkSection (int (readU32 buf 8)) RequestHeaderSize (readU32 buf 0x108) count 8 "feedback" with
    | Error msg -> invalidArg "buf" msg
    | Ok (struct (start,n)) ->
        for i = 0 to n-1 do
            let p = start + 8*i
            add (int (readU32 buf p)) (int (readU32 buf (p+4)))

let decodeRequest (buf: byte[]) : Result<RjsCompileRequest, string> =
    if isNull buf || buf.Length < RequestHeaderSize then
        Error "RJSR: buffer truncated (< 272 bytes)"
    elif readU32 buf 0x00 <> RequestMagic then
        Error "RJSR: bad magic"
    elif readU32 buf 0x04 <> AbiVersion then
        Error "RJSR: unsupported ABI version"
    else
        let total = readU32 buf 0x08
        if uint64 total < uint64 RequestHeaderSize || uint64 total > uint64 buf.Length then
            Error "RJSR: totalBytes out of bounds"
        else
            let tLen = int total
            match
                checkSection tLen RequestHeaderSize (readU32 buf 0xC0) (readU32 buf 0xC4) ModuleEntrySize "modules",
                checkSection tLen RequestHeaderSize (readU32 buf 0xC8) (readU32 buf 0xCC) ModuleEdgeSize "edges",
                checkSection tLen RequestHeaderSize (readU32 buf 0xD0) (readU32 buf 0xD4) BuiltinEntrySize "builtins",
                checkSection tLen RequestHeaderSize (readU32 buf 0xD8) (readU32 buf 0xDC) ImportSlotEntrySize "importSlots",
                checkSection tLen RequestHeaderSize (readU32 buf 0xE0) (readU32 buf 0xE4) NameSymbolInSize "nameSymbols",
                checkSection tLen RequestHeaderSize (readU32 buf 0xE8) (readU32 buf 0xEC) WordCacheEntrySize "wordCache",
                checkSection tLen RequestHeaderSize (readU32 buf 0xF0) (readU32 buf 0xF4) GlobalIcEntrySize "globalIcs",
                checkBlob    tLen RequestHeaderSize (readU32 buf 0xF8) (readU32 buf 0xFC) "strings"
            with
            | Error e, _, _, _, _, _, _, _
            | _, Error e, _, _, _, _, _, _
            | _, _, Error e, _, _, _, _, _
            | _, _, _, Error e, _, _, _, _
            | _, _, _, _, Error e, _, _, _
            | _, _, _, _, _, Error e, _, _
            | _, _, _, _, _, _, Error e, _
            | _, _, _, _, _, _, _, Error e -> Error ("RJSR: " + e)
            | Ok (struct (modsO, modsN)),
              Ok (struct (edgesO, edgesN)),
              Ok (struct (builtinsO, builtinsN)),
              Ok (struct (importsO, importsN)),
              Ok (struct (symsO, symsN)),
              Ok (struct (wordsO, wordsN)),
              Ok (struct (gicsO, gicsN)),
              Ok (struct (strBase, strLen)) ->
                let reqFlags = readU32 buf 0x10
                let sourceShmBytes = readU32 buf 0x100
                let mutable err : string option = None
                if uint64 sourceShmBytes > uint64 Int32.MaxValue then
                    err <- Some "RJSR: sourceShmBytes out of bounds"
                let mods = Array.zeroCreate<RjsModuleEntry> modsN
                let mutable i = 0
                while i < modsN && err.IsNone do
                    let p = modsO + i * ModuleEntrySize
                    let modFlags = readU32 buf (p + 28)
                    let sO = readU32 buf (p + 16)
                    let sL = readU32 buf (p + 20)
                    match
                        readSliceStr buf strBase strLen (readU32 buf p)       (readU32 buf (p + 4))  "module.url",
                        readSliceStr buf strBase strLen (readU32 buf (p + 8)) (readU32 buf (p + 12)) "module.baseUrl"
                    with
                    | Ok u, Ok b ->
                        if (modFlags &&& ModFlagSourceInShm) <> 0u then
                            if (reqFlags &&& ReqFlagSourceInShm) = 0u then
                                err <- Some "RJSR: module.source SHM flag set without ReqFlagSourceInShm"
                            elif uint64 sO > uint64 sourceShmBytes || uint64 sL > uint64 sourceShmBytes - uint64 sO then
                                err <- Some "RJSR: module.source SHM slice out of bounds"
                            else
                                mods.[i] <- { Url = u; BaseUrl = b; SourceUtf8 = Array.empty; SourceId = readU32 buf (p + 24); ShmSourceOffset = sO; ShmSourceLength = sL }
                        else
                            match readSliceBytes buf strBase strLen sO sL "module.source" with
                            | Ok s ->
                                mods.[i] <- { Url = u; BaseUrl = b; SourceUtf8 = s; SourceId = readU32 buf (p + 24); ShmSourceOffset = 0u; ShmSourceLength = 0u }
                            | Error e -> err <- Some ("RJSR: " + e)
                    | Error e, _ | _, Error e -> err <- Some ("RJSR: " + e)
                    i <- i + 1

                let edges = Array.zeroCreate<RjsModuleEdge> edgesN
                i <- 0
                while i < edgesN && err.IsNone do
                    let p = edgesO + i * ModuleEdgeSize
                    match readSliceStr buf strBase strLen (readU32 buf (p + 8)) (readU32 buf (p + 12)) "edge.spec" with
                    | Ok sp ->
                        edges.[i] <- {
                            ImporterIdx = readU32 buf p
                            TargetIdx = readU32 buf (p + 4)
                            Specifier = sp
                        }
                    | Error e -> err <- Some ("RJSR: " + e)
                    i <- i + 1

                let builtins = Array.zeroCreate<RjsBuiltinEntry> builtinsN
                i <- 0
                while i < builtinsN && err.IsNone do
                    let p = builtinsO + i * BuiltinEntrySize
                    match readSliceStr buf strBase strLen (readU32 buf p) (readU32 buf (p + 4)) "builtin.name" with
                    | Ok nm ->
                        builtins.[i] <- { Name = nm; Flags = readU32 buf (p + 8); AddressVa = readU64 buf (p + 16) }
                    | Error e -> err <- Some ("RJSR: " + e)
                    i <- i + 1

                let imports = Array.zeroCreate<RjsImportSlotEntry> importsN
                i <- 0
                while i < importsN && err.IsNone do
                    let p = importsO + i * ImportSlotEntrySize
                    match readSliceStr buf strBase strLen (readU32 buf p) (readU32 buf (p + 4)) "importSlot.key" with
                    | Ok k -> imports.[i] <- { Key = k; SlotIndex = readU32 buf (p + 8) }
                    | Error e -> err <- Some ("RJSR: " + e)
                    i <- i + 1

                let syms = Array.zeroCreate<RjsNameSymbolIn> symsN
                i <- 0
                while i < symsN && err.IsNone do
                    let p = symsO + i * NameSymbolInSize
                    match readSliceStr buf strBase strLen (readU32 buf (p + 16)) (readU32 buf (p + 20)) "nameSymbol.name" with
                    | Ok nm ->
                        syms.[i] <- {
                            SymbolId = readU32 buf p
                            StringBits = readU32 buf (p + 4)
                            Hash = readI64 buf (p + 8)
                            Name = nm
                        }
                    | Error e -> err <- Some ("RJSR: " + e)
                    i <- i + 1

                let words = Array.zeroCreate<RjsWordCacheEntry> wordsN
                for j = 0 to wordsN - 1 do
                    let p = wordsO + j * WordCacheEntrySize
                    words.[j] <- { WordKey = readU64 buf p; WordVa = readU64 buf (p + 8) }

                let gics = Array.zeroCreate<RjsGlobalIcEntry> gicsN
                i <- 0
                while i < gicsN && err.IsNone do
                    let p = gicsO + i * GlobalIcEntrySize
                    match readSliceStr buf strBase strLen (readU32 buf p) (readU32 buf (p + 4)) "globalIc.name" with
                    | Ok nm -> gics.[i] <- { Name = nm; IcSlotVa = readU64 buf (p + 8) }
                    | Error e -> err <- Some ("RJSR: " + e)
                    i <- i + 1

                match err with
                | Some e -> Error e
                | None ->
                    Ok {
                        Kind = readU32 buf 0x0C
                        Flags = readU32 buf 0x10
                        TargetArch = readU32 buf 0x14
                        CodeVaCursor = readU64 buf 0x18
                        DataVaCursor = readU64 buf 0x20
                        HeapBaseVa = readU64 buf 0x28
                        PermBaseVa = readU64 buf 0x30
                        PermFreeCursor = readU32 buf 0x38
                        NextFuncIdx = readU32 buf 0x3C
                        NextSourceId = readU32 buf 0x40
                        NextIcSlotIndex = readU32 buf 0x44
                        NextShapeCounter = readU64 buf 0x48
                        FuncTableBaseVa = readU64 buf 0x50
                        FuncMetaBaseVa = readU64 buf 0x58
                        ActivationCountVa = readU64 buf 0x60
                        IcDataBaseVa = readU64 buf 0x68
                        ShapeTableBaseVa = readU64 buf 0x70
                        ImportTableBaseVa = readU64 buf 0x78
                        GlobalLexicalEpochVa = readU64 buf 0x80
                        IcSlowGetVa = readU64 buf 0x88
                        TypeErrorThrowVa = readU64 buf 0x90
                        GcTrampolineVa = readU64 buf 0x98
                        TypeErrorDiagBaseVa = readU64 buf 0xA0
                        ComputedKeyWriteFlagVa = readU64 buf 0xA8
                        TypedArrayFastCacheVa = readU64 buf 0xB0
                        NextSymbolId = readU32 buf 0xB8
                        EntryModuleIndex = readU32 buf 0xBC
                        SourceShmBytes = sourceShmBytes
                        Modules = mods
                        Edges = edges
                        Builtins = builtins
                        ImportSlots = imports
                        NameSymbols = syms
                        WordCache = words
                        GlobalIcs = gics
                    }

// ---- Response encode / decode ----------------------------------------------

let encodeResponse (resp: RjsCompileResponse) : byte[] =
    let pool = StringPool()
    let struct (errOff, errLen) = pool.AddString resp.ErrorMessage
    let code = if isNull resp.CodeBytes then Array.empty else resp.CodeBytes
    let roData = if isNull resp.RoDataBytes then Array.empty else resp.RoDataBytes
    let perm = if isNull resp.PermBytes then Array.empty else resp.PermBytes
    let relocs = if isNull resp.Relocs then Array.empty else resp.Relocs
    let funcs = if isNull resp.FuncSlots then Array.empty else resp.FuncSlots
    let syms = if isNull resp.NameSymbols then Array.empty else resp.NameSymbols
    let ics = if isNull resp.IcSlots then Array.empty else resp.IcSlots
    let shapes = if isNull resp.Shapes then Array.empty else resp.Shapes
    let sprops = if isNull resp.ShapeProps then Array.empty else resp.ShapeProps
    let imports = if isNull resp.ImportSlots then Array.empty else resp.ImportSlots
    let words = if isNull resp.WordCache then Array.empty else resp.WordCache
    let gics = if isNull resp.GlobalIcs then Array.empty else resp.GlobalIcs
    let stubs = if isNull resp.LazyStubs then Array.empty else resp.LazyStubs
    let blocks = if isNull resp.CodeBlocks then Array.empty else resp.CodeBlocks
    let poss = if isNull resp.PosEntries then Array.empty else resp.PosEntries
    let exps = if isNull resp.ModuleExports then Array.empty else resp.ModuleExports

    let importStrs = imports |> Array.map (fun x -> pool.AddString x.Key)
    let gicStrs = gics |> Array.map (fun x -> pool.AddString x.Name)
    let stubStrs = stubs |> Array.map (fun x -> pool.AddString x.Name)
    let blockStrs = blocks |> Array.map (fun x -> pool.AddString x.Name)
    let expStrs = exps |> Array.map (fun x -> struct (pool.AddString x.ExtName, pool.AddString x.LocalName))
    let strBytes = pool.ToArray()

    let mutable cur = ResponseHeaderSize
    let codeOff = if resp.CodeInShm then 0u else allocBlob &cur code.Length
    let codeWireLen = if resp.CodeInShm then resp.CodeByteLength else uint32 code.Length
    let respFlags = if resp.CodeInShm then RespFlagCodeInShm else 0u
    let rawStatus = (resp.Status &&& 0xFFFFu) ||| ((respFlags &&& 0xFFFFu) <<< 16)
    let roDataOff = allocBlob &cur roData.Length
    let permOff = allocBlob &cur perm.Length
    let relocsOff = allocSection &cur relocs.Length RelocSize
    let funcsOff = allocSection &cur funcs.Length FuncSlotPatchSize
    let symsOff = allocSection &cur syms.Length NameSymbolOutSize
    let icsOff = allocSection &cur ics.Length IcSlotPatchSize
    let shapesOff = allocSection &cur shapes.Length ShapeHeaderPatchSize
    let spropsOff = allocSection &cur sprops.Length ShapePropPatchSize
    let importsOff = allocSection &cur imports.Length ImportSlotEntrySize
    let wordsOff = allocSection &cur words.Length WordCacheEntrySize
    let gicsOff = allocSection &cur gics.Length GlobalIcEntrySize
    let stubsOff = allocSection &cur stubs.Length LazyStubMetaSize
    let blocksOff = allocSection &cur blocks.Length CodeBlockPosSize
    let possOff = allocSection &cur poss.Length PosEntrySize
    let expsOff = allocSection &cur exps.Length ModuleExportSize
    let stringsOff = allocBlob &cur strBytes.Length
    let totalBytes = align8 cur

    let buf = Array.zeroCreate<byte> totalBytes
    // Header (208 bytes)
    writeU32 buf 0x00 ResponseMagic
    writeU32 buf 0x04 AbiVersion
    writeU32 buf 0x08 (uint32 totalBytes)
    writeU32 buf 0x0C rawStatus
    writeU32 buf 0x10 errOff
    writeU32 buf 0x14 errLen
    writeU32 buf 0x18 resp.UnsupportedCount
    writeU32 buf 0x1C resp.WordCount
    writeU64 buf 0x20 resp.EntryVa
    writeU32 buf 0x28 resp.EntryCodeOffset
    writeU32 buf 0x2C resp.NewPermFreeCursor
    writeU32 buf 0x30 resp.NewNextFuncIdx
    writeU32 buf 0x34 resp.NewNextSourceId
    writeU32 buf 0x38 resp.NewNextIcSlotIndex
    writeU32 buf 0x3C resp.NewNextSymbolId
    writeU64 buf 0x40 resp.NewNextShapeCounter
    writeU32 buf 0x48 codeOff
    writeU32 buf 0x4C codeWireLen
    writeU32 buf 0x50 roDataOff
    writeU32 buf 0x54 (uint32 roData.Length)
    writeU32 buf 0x58 permOff
    writeU32 buf 0x5C (uint32 perm.Length)
    writeU32 buf 0x60 relocsOff
    writeU32 buf 0x64 (uint32 relocs.Length)
    writeU32 buf 0x68 funcsOff
    writeU32 buf 0x6C (uint32 funcs.Length)
    writeU32 buf 0x70 symsOff
    writeU32 buf 0x74 (uint32 syms.Length)
    writeU32 buf 0x78 icsOff
    writeU32 buf 0x7C (uint32 ics.Length)
    writeU32 buf 0x80 shapesOff
    writeU32 buf 0x84 (uint32 shapes.Length)
    writeU32 buf 0x88 spropsOff
    writeU32 buf 0x8C (uint32 sprops.Length)
    writeU32 buf 0x90 importsOff
    writeU32 buf 0x94 (uint32 imports.Length)
    writeU32 buf 0x98 wordsOff
    writeU32 buf 0x9C (uint32 words.Length)
    writeU32 buf 0xA0 gicsOff
    writeU32 buf 0xA4 (uint32 gics.Length)
    writeU32 buf 0xA8 stubsOff
    writeU32 buf 0xAC (uint32 stubs.Length)
    writeU32 buf 0xB0 blocksOff
    writeU32 buf 0xB4 (uint32 blocks.Length)
    writeU32 buf 0xB8 possOff
    writeU32 buf 0xBC (uint32 poss.Length)
    writeU32 buf 0xC0 expsOff
    writeU32 buf 0xC4 (uint32 exps.Length)
    writeU32 buf 0xC8 stringsOff
    writeU32 buf 0xCC (uint32 strBytes.Length)

    if not resp.CodeInShm && code.Length > 0 then Buffer.BlockCopy(code, 0, buf, int codeOff, code.Length)
    if roData.Length > 0 then Buffer.BlockCopy(roData, 0, buf, int roDataOff, roData.Length)
    if perm.Length > 0 then Buffer.BlockCopy(perm, 0, buf, int permOff, perm.Length)

    for i = 0 to relocs.Length - 1 do
        let p = int relocsOff + i * RelocSize
        writeU8  buf p relocs.[i].SiteKind
        writeU8  buf (p + 1) relocs.[i].TargetKind
        writeU32 buf (p + 4) relocs.[i].CodeOffset
        writeU64 buf (p + 8) relocs.[i].TargetValue
        writeU64 buf (p + 16) 0UL

    for i = 0 to funcs.Length - 1 do
        let p = int funcsOff + i * FuncSlotPatchSize
        writeU32 buf p funcs.[i].FtIdx
        writeI32 buf (p + 4) funcs.[i].FormalLenFlags
        writeU64 buf (p + 8) funcs.[i].CodeVa
        writeU32 buf (p + 16) funcs.[i].SourceLenUnits
        writeU32 buf (p + 20) 0u
        writeU64 buf (p + 24) funcs.[i].SourceVa

    for i = 0 to syms.Length - 1 do
        let p = int symsOff + i * NameSymbolOutSize
        writeU32 buf p syms.[i].SymbolId
        writeU32 buf (p + 4) syms.[i].StringBits
        writeI64 buf (p + 8) syms.[i].Hash
        writeU32 buf (p + 16) syms.[i].Flags
        writeU32 buf (p + 20) 0u

    for i = 0 to ics.Length - 1 do
        let p = int icsOff + i * IcSlotPatchSize
        writeU32 buf p ics.[i].SlotIndex
        writeU32 buf (p + 4) ics.[i].NameMagic
        writeU32 buf (p + 8) ics.[i].NameStrBits
        writeU32 buf (p + 12) 0u
        writeI64 buf (p + 16) ics.[i].PropHash

    for i = 0 to shapes.Length - 1 do
        let p = int shapesOff + i * ShapeHeaderPatchSize
        writeI64 buf p shapes.[i].ShapeId
        writeU32 buf (p + 8) shapes.[i].TableIndex
        writeU32 buf (p + 12) shapes.[i].Flags
        writeU32 buf (p + 16) shapes.[i].SlotCount
        writeU32 buf (p + 20) shapes.[i].PropCount
        writeU32 buf (p + 24) shapes.[i].FirstPropIdx
        writeU32 buf (p + 28) shapes.[i].OverflowStart

    for i = 0 to sprops.Length - 1 do
        let p = int spropsOff + i * ShapePropPatchSize
        writeI64 buf p sprops.[i].NameHash
        writeI32 buf (p + 8) sprops.[i].SlotIndex
        writeU32 buf (p + 12) sprops.[i].NameStrBits
        writeI32 buf (p + 16) sprops.[i].NameSymbol
        writeU32 buf (p + 20) 0u

    for i = 0 to imports.Length - 1 do
        let p = int importsOff + i * ImportSlotEntrySize
        let struct (kO, kL) = importStrs.[i]
        writeU32 buf p kO
        writeU32 buf (p + 4) kL
        writeU32 buf (p + 8) imports.[i].SlotIndex
        writeU32 buf (p + 12) 0u

    for i = 0 to words.Length - 1 do
        let p = int wordsOff + i * WordCacheEntrySize
        writeU64 buf p words.[i].WordKey
        writeU64 buf (p + 8) words.[i].WordVa

    for i = 0 to gics.Length - 1 do
        let p = int gicsOff + i * GlobalIcEntrySize
        let struct (nO, nL) = gicStrs.[i]
        writeU32 buf p nO
        writeU32 buf (p + 4) nL
        writeU64 buf (p + 8) gics.[i].IcSlotVa

    for i = 0 to stubs.Length - 1 do
        let p = int stubsOff + i * LazyStubMetaSize
        let struct (nO, nL) = stubStrs.[i]
        writeU32 buf p stubs.[i].FtIdx
        writeU32 buf (p + 4) stubs.[i].SourceId
        writeU32 buf (p + 8) stubs.[i].SourceStart
        writeU32 buf (p + 12) stubs.[i].SourceEnd
        writeU32 buf (p + 16) stubs.[i].Flags
        writeU32 buf (p + 20) nO
        writeU32 buf (p + 24) nL
        writeU32 buf (p + 28) stubs.[i].StubCodeOffset

    for i = 0 to blocks.Length - 1 do
        let p = int blocksOff + i * CodeBlockPosSize
        let struct (nO, nL) = blockStrs.[i]
        writeU64 buf p blocks.[i].StartVa
        writeU32 buf (p + 8) blocks.[i].Length
        writeU32 buf (p + 12) nO
        writeU32 buf (p + 16) nL
        writeU32 buf (p + 20) blocks.[i].FirstPosIdx

    for i = 0 to poss.Length - 1 do
        let p = int possOff + i * PosEntrySize
        writeU32 buf p poss.[i].CodeOffset
        writeU32 buf (p + 4) poss.[i].SourceId
        writeU32 buf (p + 8) poss.[i].Line
        writeU32 buf (p + 12) poss.[i].Column

    for i = 0 to exps.Length - 1 do
        let p = int expsOff + i * ModuleExportSize
        let struct (struct (eO, eL), struct (lO, lL)) = expStrs.[i]
        writeU32 buf p exps.[i].ModuleIdx
        writeU32 buf (p + 4) eO
        writeU32 buf (p + 8) eL
        writeU32 buf (p + 12) lO
        writeU32 buf (p + 16) lL
        writeU32 buf (p + 20) 0u

    if strBytes.Length > 0 then
        Buffer.BlockCopy(strBytes, 0, buf, int stringsOff, strBytes.Length)
    buf

let decodeResponse (buf: byte[]) : Result<RjsCompileResponse, string> =
    if isNull buf || buf.Length < ResponseHeaderSize then
        Error "RJSP: buffer truncated (< 208 bytes)"
    elif readU32 buf 0x00 <> ResponseMagic then
        Error "RJSP: bad magic"
    elif readU32 buf 0x04 <> AbiVersion then
        Error "RJSP: unsupported ABI version"
    else
        let total = readU32 buf 0x08
        if uint64 total < uint64 ResponseHeaderSize || uint64 total > uint64 buf.Length then
            Error "RJSP: totalBytes out of bounds"
        else
            let tLen = int total
            let rawStatus = readU32 buf 0x0C
            let status = rawStatus &&& 0xFFFFu
            let respFlags = (rawStatus >>> 16) &&& 0xFFFFu
            let codeInShm = (respFlags &&& RespFlagCodeInShm) <> 0u
            let codeCheck =
                if codeInShm then
                    let cOff = readU32 buf 0x48
                    let cLen = readU32 buf 0x4C
                    if cOff <> 0u || uint64 cLen > 64UL * 1024UL * 1024UL then
                        Error "code: invalid SHM code offset/length"
                    else
                        Ok (struct (0, int cLen))
                else
                    checkBlob tLen ResponseHeaderSize (readU32 buf 0x48) (readU32 buf 0x4C) "code"
            let checks = [|
                codeCheck
                checkBlob    tLen ResponseHeaderSize (readU32 buf 0x50) (readU32 buf 0x54) "roData"
                checkBlob    tLen ResponseHeaderSize (readU32 buf 0x58) (readU32 buf 0x5C) "perm"
                checkSection tLen ResponseHeaderSize (readU32 buf 0x60) (readU32 buf 0x64) RelocSize "relocs"
                checkSection tLen ResponseHeaderSize (readU32 buf 0x68) (readU32 buf 0x6C) FuncSlotPatchSize "funcSlots"
                checkSection tLen ResponseHeaderSize (readU32 buf 0x70) (readU32 buf 0x74) NameSymbolOutSize "nameSymbols"
                checkSection tLen ResponseHeaderSize (readU32 buf 0x78) (readU32 buf 0x7C) IcSlotPatchSize "icSlots"
                checkSection tLen ResponseHeaderSize (readU32 buf 0x80) (readU32 buf 0x84) ShapeHeaderPatchSize "shapes"
                checkSection tLen ResponseHeaderSize (readU32 buf 0x88) (readU32 buf 0x8C) ShapePropPatchSize "shapeProps"
                checkSection tLen ResponseHeaderSize (readU32 buf 0x90) (readU32 buf 0x94) ImportSlotEntrySize "importSlots"
                checkSection tLen ResponseHeaderSize (readU32 buf 0x98) (readU32 buf 0x9C) WordCacheEntrySize "wordCache"
                checkSection tLen ResponseHeaderSize (readU32 buf 0xA0) (readU32 buf 0xA4) GlobalIcEntrySize "globalIcs"
                checkSection tLen ResponseHeaderSize (readU32 buf 0xA8) (readU32 buf 0xAC) LazyStubMetaSize "lazyStubs"
                checkSection tLen ResponseHeaderSize (readU32 buf 0xB0) (readU32 buf 0xB4) CodeBlockPosSize "codeBlocks"
                checkSection tLen ResponseHeaderSize (readU32 buf 0xB8) (readU32 buf 0xBC) PosEntrySize "posEntries"
                checkSection tLen ResponseHeaderSize (readU32 buf 0xC0) (readU32 buf 0xC4) ModuleExportSize "moduleExports"
                checkBlob    tLen ResponseHeaderSize (readU32 buf 0xC8) (readU32 buf 0xCC) "strings"
            |]
            let mutable firstErr : string option = None
            for c in checks do
                match c with
                | Error e when firstErr.IsNone -> firstErr <- Some ("RJSP: " + e)
                | _ -> ()
            match firstErr with
            | Some e -> Error e
            | None ->
                let unwrap = function Ok v -> v | Error _ -> struct (0, 0)
                let struct (codeO, codeL) = unwrap checks.[0]
                let struct (roO, roL) = unwrap checks.[1]
                let struct (permO, permL) = unwrap checks.[2]
                let struct (relocsO, relocsN) = unwrap checks.[3]
                let struct (funcsO, funcsN) = unwrap checks.[4]
                let struct (symsO, symsN) = unwrap checks.[5]
                let struct (icsO, icsN) = unwrap checks.[6]
                let struct (shapesO, shapesN) = unwrap checks.[7]
                let struct (spropsO, spropsN) = unwrap checks.[8]
                let struct (importsO, importsN) = unwrap checks.[9]
                let struct (wordsO, wordsN) = unwrap checks.[10]
                let struct (gicsO, gicsN) = unwrap checks.[11]
                let struct (stubsO, stubsN) = unwrap checks.[12]
                let struct (blocksO, blocksN) = unwrap checks.[13]
                let struct (possO, possN) = unwrap checks.[14]
                let struct (expsO, expsN) = unwrap checks.[15]
                let struct (strBase, strLen) = unwrap checks.[16]

                let copyBlob off len =
                    if len = 0 then Array.empty
                    else
                        let dst = Array.zeroCreate<byte> len
                        Buffer.BlockCopy(buf, off, dst, 0, len)
                        dst

                let mutable err : string option = None
                let errMsg =
                    match readSliceStr buf strBase strLen (readU32 buf 0x10) (readU32 buf 0x14) "error" with
                    | Ok s -> s
                    | Error e -> err <- Some ("RJSP: " + e); ""

                let relocs = Array.init relocsN (fun i ->
                    let p = relocsO + i * RelocSize
                    { SiteKind = buf.[p]; TargetKind = buf.[p + 1]; CodeOffset = readU32 buf (p + 4); TargetValue = readU64 buf (p + 8) })
                let funcs = Array.init funcsN (fun i ->
                    let p = funcsO + i * FuncSlotPatchSize
                    { FtIdx = readU32 buf p; FormalLenFlags = readI32 buf (p + 4); CodeVa = readU64 buf (p + 8); SourceLenUnits = readU32 buf (p + 16); SourceVa = readU64 buf (p + 24) })
                let syms = Array.init symsN (fun i ->
                    let p = symsO + i * NameSymbolOutSize
                    { SymbolId = readU32 buf p; StringBits = readU32 buf (p + 4); Hash = readI64 buf (p + 8); Flags = readU32 buf (p + 16) })
                let ics = Array.init icsN (fun i ->
                    let p = icsO + i * IcSlotPatchSize
                    { SlotIndex = readU32 buf p; NameMagic = readU32 buf (p + 4); NameStrBits = readU32 buf (p + 8); PropHash = readI64 buf (p + 16) })
                let shapes = Array.init shapesN (fun i ->
                    let p = shapesO + i * ShapeHeaderPatchSize
                    { ShapeId = readI64 buf p; TableIndex = readU32 buf (p + 8); Flags = readU32 buf (p + 12); SlotCount = readU32 buf (p + 16); PropCount = readU32 buf (p + 20); FirstPropIdx = readU32 buf (p + 24); OverflowStart = readU32 buf (p + 28) })
                let sprops = Array.init spropsN (fun i ->
                    let p = spropsO + i * ShapePropPatchSize
                    { NameHash = readI64 buf p; SlotIndex = readI32 buf (p + 8); NameStrBits = readU32 buf (p + 12); NameSymbol = readI32 buf (p + 16) })

                let imports = Array.zeroCreate<RjsImportSlotEntry> importsN
                let mutable i = 0
                while i < importsN && err.IsNone do
                    let p = importsO + i * ImportSlotEntrySize
                    match readSliceStr buf strBase strLen (readU32 buf p) (readU32 buf (p + 4)) "importSlot.key" with
                    | Ok k -> imports.[i] <- { Key = k; SlotIndex = readU32 buf (p + 8) }
                    | Error e -> err <- Some ("RJSP: " + e)
                    i <- i + 1

                let words = Array.init wordsN (fun j ->
                    let p = wordsO + j * WordCacheEntrySize
                    { WordKey = readU64 buf p; WordVa = readU64 buf (p + 8) })

                let gics = Array.zeroCreate<RjsGlobalIcEntry> gicsN
                i <- 0
                while i < gicsN && err.IsNone do
                    let p = gicsO + i * GlobalIcEntrySize
                    match readSliceStr buf strBase strLen (readU32 buf p) (readU32 buf (p + 4)) "globalIc.name" with
                    | Ok nm -> gics.[i] <- { Name = nm; IcSlotVa = readU64 buf (p + 8) }
                    | Error e -> err <- Some ("RJSP: " + e)
                    i <- i + 1

                let stubs = Array.zeroCreate<RjsLazyStubMeta> stubsN
                i <- 0
                while i < stubsN && err.IsNone do
                    let p = stubsO + i * LazyStubMetaSize
                    match readSliceStr buf strBase strLen (readU32 buf (p + 20)) (readU32 buf (p + 24)) "lazyStub.name" with
                    | Ok nm ->
                        stubs.[i] <- {
                            FtIdx = readU32 buf p
                            SourceId = readU32 buf (p + 4)
                            SourceStart = readU32 buf (p + 8)
                            SourceEnd = readU32 buf (p + 12)
                            Flags = readU32 buf (p + 16)
                            Name = nm
                            StubCodeOffset = readU32 buf (p + 28)
                        }
                    | Error e -> err <- Some ("RJSP: " + e)
                    i <- i + 1

                let blocks = Array.zeroCreate<RjsCodeBlockPos> blocksN
                i <- 0
                while i < blocksN && err.IsNone do
                    let p = blocksO + i * CodeBlockPosSize
                    match readSliceStr buf strBase strLen (readU32 buf (p + 12)) (readU32 buf (p + 16)) "codeBlock.name" with
                    | Ok nm ->
                        blocks.[i] <- {
                            StartVa = readU64 buf p
                            Length = readU32 buf (p + 8)
                            Name = nm
                            FirstPosIdx = readU32 buf (p + 20)
                        }
                    | Error e -> err <- Some ("RJSP: " + e)
                    i <- i + 1

                let poss = Array.init possN (fun j ->
                    let p = possO + j * PosEntrySize
                    { CodeOffset = readU32 buf p; SourceId = readU32 buf (p + 4); Line = readU32 buf (p + 8); Column = readU32 buf (p + 12) })

                let exps = Array.zeroCreate<RjsModuleExport> expsN
                i <- 0
                while i < expsN && err.IsNone do
                    let p = expsO + i * ModuleExportSize
                    match
                        readSliceStr buf strBase strLen (readU32 buf (p + 4))  (readU32 buf (p + 8))  "export.extName",
                        readSliceStr buf strBase strLen (readU32 buf (p + 12)) (readU32 buf (p + 16)) "export.localName"
                    with
                    | Ok en, Ok ln ->
                        exps.[i] <- { ModuleIdx = readU32 buf p; ExtName = en; LocalName = ln }
                    | Error e, _ | _, Error e -> err <- Some ("RJSP: " + e)
                    i <- i + 1

                match err with
                | Some e -> Error e
                | None ->
                    Ok {
                        Status = status
                        ErrorMessage = errMsg
                        UnsupportedCount = readU32 buf 0x18
                        WordCount = readU32 buf 0x1C
                        EntryVa = readU64 buf 0x20
                        EntryCodeOffset = readU32 buf 0x28
                        NewPermFreeCursor = readU32 buf 0x2C
                        NewNextFuncIdx = readU32 buf 0x30
                        NewNextSourceId = readU32 buf 0x34
                        NewNextIcSlotIndex = readU32 buf 0x38
                        NewNextSymbolId = readU32 buf 0x3C
                        NewNextShapeCounter = readU64 buf 0x40
                        CodeInShm = codeInShm
                        CodeByteLength = uint32 codeL
                        CodeBytes = if codeInShm then Array.empty else copyBlob codeO codeL
                        RoDataBytes = copyBlob roO roL
                        PermBytes = copyBlob permO permL
                        Relocs = relocs
                        FuncSlots = funcs
                        NameSymbols = syms
                        IcSlots = ics
                        Shapes = shapes
                        ShapeProps = sprops
                        ImportSlots = imports
                        WordCache = words
                        GlobalIcs = gics
                        LazyStubs = stubs
                        CodeBlocks = blocks
                        PosEntries = poss
                        ModuleExports = exps
                    }
