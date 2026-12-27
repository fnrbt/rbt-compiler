#load "RjsAbi.fs"

open System
open System.Text
open Js.CompilerWorker.RjsAbi

let mutable passed = 0
let mutable failed = 0

let check (name: string) (cond: bool) =
    if cond then
        passed <- passed + 1
    else
        failed <- failed + 1
        printfn "FAIL: %s" name

let putU32 (b: byte[]) (off: int) (v: uint32) =
    b.[off] <- byte (v &&& 0xFFu)
    b.[off + 1] <- byte ((v >>> 8) &&& 0xFFu)
    b.[off + 2] <- byte ((v >>> 16) &&& 0xFFu)
    b.[off + 3] <- byte ((v >>> 24) &&& 0xFFu)

let baseReq (kind: uint32) : RjsCompileRequest = {
    Kind = kind
    Flags = ReqFlagDeferFunctionBodies ||| ReqFlagEmitSourcePositions
    TargetArch = ArchX86_64
    CodeVaCursor = 0x460004000000UL
    DataVaCursor = 0x560008000000UL
    HeapBaseVa = 0x500000001000UL
    PermBaseVa = 0x500040000000UL
    PermFreeCursor = 0x200u
    NextFuncIdx = 42u
    NextSourceId = 7u
    NextIcSlotIndex = 128u
    NextShapeCounter = 99UL
    FuncTableBaseVa = 0x520000000000UL
    FuncMetaBaseVa = 0x528000000000UL
    ActivationCountVa = 0x500100014000UL
    IcDataBaseVa = 0x560070000000UL
    ShapeTableBaseVa = 0x560080000000UL
    ImportTableBaseVa = 0x530000400000UL
    GlobalLexicalEpochVa = 0x560090000000UL
    IcSlowGetVa = 0x460001001000UL
    TypeErrorThrowVa = 0x460001002000UL
    GcTrampolineVa = 0x460001003000UL
    TypeErrorDiagBaseVa = 0x500100000000UL
    ComputedKeyWriteFlagVa = 0x500100800130UL
    TypedArrayFastCacheVa = 0x500122000000UL
    NextSymbolId = 512u
    EntryModuleIndex = 0u
    SourceShmBytes = 0u
    Modules = [|
        { Url = "https://excalidraw.com/app.js"; BaseUrl = "https://excalidraw.com/"; SourceUtf8 = Encoding.UTF8.GetBytes("export const x = 1;"); SourceId = 7u; ShmSourceOffset = 0u; ShmSourceLength = 0u }
    |]
    Edges = Array.empty
    Builtins = [|
        { Name = "op_add"; Flags = 1u; AddressVa = 0x460000010000UL }
    |]
    ImportSlots = [|
        { Key = "baseline:lazy_compile"; SlotIndex = 135u }
    |]
    NameSymbols = [|
        { SymbolId = 1u; StringBits = 0x1234u; Hash = -42L; Name = "length" }
    |]
    WordCache = [|
        { WordKey = 0xCAFEBABE12345678UL; WordVa = 0x460002000000UL }
    |]
    GlobalIcs = [|
        { Name = "window"; IcSlotVa = 0x560070001000UL }
    |]
}

// 1. ClassicScript round-trip
let rClassic = { baseReq KindClassicScript with Edges = Array.empty }
let eClassic = encodeRequest rClassic
check "ClassicScript header aligned" (eClassic.Length >= RequestHeaderSize && eClassic.Length % 8 = 0)
match decodeRequest eClassic with
| Error e -> check ("ClassicScript decode: " + e) false
| Ok d ->
    check "ClassicScript fields" (
        d.Kind = KindClassicScript
        && d.Flags = rClassic.Flags
        && d.CodeVaCursor = rClassic.CodeVaCursor
        && d.Modules.Length = 1
        && d.Modules.[0].Url = "https://excalidraw.com/app.js"
        && Encoding.UTF8.GetString(d.Modules.[0].SourceUtf8) = "export const x = 1;"
        && d.Builtins.[0].Name = "op_add"
        && d.Builtins.[0].Flags = 1u
        && d.ImportSlots.[0].Key = "baseline:lazy_compile"
        && d.NameSymbols.[0].Hash = -42L
        && d.WordCache.[0].WordKey = 0xCAFEBABE12345678UL
        && d.GlobalIcs.[0].Name = "window")

// 2. PageScript empty tables round-trip
let rPage = {
    baseReq KindPageScript with
        Builtins = Array.empty
        ImportSlots = Array.empty
        NameSymbols = Array.empty
        WordCache = Array.empty
        GlobalIcs = Array.empty
}
match decodeRequest (encodeRequest rPage) with
| Error e -> check ("PageScript decode: " + e) false
| Ok d ->
    check "PageScript empty tables" (
        d.Kind = KindPageScript
        && d.Modules.Length = 1
        && d.Builtins.Length = 0
        && d.ImportSlots.Length = 0
        && d.NameSymbols.Length = 0
        && d.WordCache.Length = 0
        && d.GlobalIcs.Length = 0)

// 3. EsModuleGraph multi-module round-trip
let rMod = {
    baseReq KindEsModuleGraph with
        EntryModuleIndex = 1u
        Modules = [|
            { Url = "https://excalidraw.com/dep.js"; BaseUrl = "https://excalidraw.com/"; SourceUtf8 = Encoding.UTF8.GetBytes("export const a = 42;"); SourceId = 7u; ShmSourceOffset = 0u; ShmSourceLength = 0u }
            { Url = "https://excalidraw.com/main.js"; BaseUrl = "https://excalidraw.com/"; SourceUtf8 = Encoding.UTF8.GetBytes("import {a} from './dep.js'; export default a;"); SourceId = 8u; ShmSourceOffset = 0u; ShmSourceLength = 0u }
        |]
        Edges = [|
            { ImporterIdx = 1u; TargetIdx = 0u; Specifier = "./dep.js" }
        |]
}
match decodeRequest (encodeRequest rMod) with
| Error e -> check ("EsModuleGraph decode: " + e) false
| Ok d ->
    check "EsModuleGraph modules & edges" (
        d.Kind = KindEsModuleGraph
        && d.EntryModuleIndex = 1u
        && d.Modules.Length = 2
        && d.Modules.[1].SourceId = 8u
        && d.Edges.Length = 1
        && d.Edges.[0].ImporterIdx = 1u
        && d.Edges.[0].TargetIdx = 0u
        && d.Edges.[0].Specifier = "./dep.js")

// 4. Full Response round-trip (every section populated)
let fullResp : RjsCompileResponse = {
    Status = StatusOk
    ErrorMessage = ""
    UnsupportedCount = 0u
    WordCount = 3u
    EntryVa = 0x460004000100UL
    EntryCodeOffset = 0x100u
    NewPermFreeCursor = 0x240u
    NewNextFuncIdx = 45u
    NewNextSourceId = 9u
    NewNextIcSlotIndex = 132u
    NewNextSymbolId = 514u
    NewNextShapeCounter = 101UL
    CodeInShm = false
    CodeByteLength = 6u
    CodeBytes = [| 0x55uy; 0x48uy; 0x89uy; 0xE5uy; 0x5Duy; 0xC3uy |]
    RoDataBytes = [| 1uy; 2uy; 3uy; 4uy; 5uy |]
    PermBytes = [| 0xAAuy; 0xBBuy; 0xCCuy |]
    Relocs = [| { SiteKind = 3uy; TargetKind = 1uy; CodeOffset = 2u; TargetValue = 0x04UL } |]
    FuncSlots = [| { FtIdx = 42u; FormalLenFlags = 0x60002; CodeVa = 0x460004000000UL; SourceLenUnits = 19u; SourceVa = 0x560008000000UL } |]
    NameSymbols = [| { SymbolId = 512u; StringBits = 0x40000200u; Hash = 0x1122334455667788L; Flags = 0u } |]
    IcSlots = [| { SlotIndex = 128u; NameMagic = 0x344E4943u; NameStrBits = 0x40000200u; PropHash = -99L } |]
    Shapes = [| { ShapeId = 0x6402L; TableIndex = 0x64u; Flags = 1u; SlotCount = 2u; PropCount = 1u; FirstPropIdx = 0u; OverflowStart = 0u } |]
    ShapeProps = [| { NameHash = -99L; SlotIndex = 0; NameStrBits = 0x40000200u; NameSymbol = 512 } |]
    ImportSlots = [| { Key = "baseline:tier_compile"; SlotIndex = 136u } |]
    WordCache = [| { WordKey = 999UL; WordVa = 0x460004000080UL } |]
    GlobalIcs = [| { Name = "document"; IcSlotVa = 0x560070002000UL } |]
    LazyStubs = [| { FtIdx = 43u; SourceId = 7u; SourceStart = 10u; SourceEnd = 55u; Flags = 5u; Name = "render"; StubCodeOffset = 0x200u } |]
    CodeBlocks = [| { StartVa = 0x460004000000UL; Length = 6u; Name = "main"; FirstPosIdx = 0u } |]
    PosEntries = [| { CodeOffset = 0u; SourceId = 7u; Line = 1u; Column = 1u } |]
    ModuleExports = [| { ModuleIdx = 1u; ExtName = "default"; LocalName = "a" } |]
}
let eResp = encodeResponse fullResp
check "Response header aligned" (eResp.Length >= ResponseHeaderSize && eResp.Length % 8 = 0)
match decodeResponse eResp with
| Error e -> check ("Response decode: " + e) false
| Ok d ->
    check "Response full fields" (
        d.Status = StatusOk
        && d.WordCount = 3u
        && d.EntryVa = fullResp.EntryVa
        && d.CodeBytes = fullResp.CodeBytes
        && d.RoDataBytes = fullResp.RoDataBytes
        && d.PermBytes = fullResp.PermBytes
        && d.Relocs = fullResp.Relocs
        && d.FuncSlots = fullResp.FuncSlots
        && d.NameSymbols = fullResp.NameSymbols
        && d.IcSlots = fullResp.IcSlots
        && d.Shapes = fullResp.Shapes
        && d.ShapeProps = fullResp.ShapeProps
        && d.ImportSlots = fullResp.ImportSlots
        && d.WordCache = fullResp.WordCache
        && d.GlobalIcs = fullResp.GlobalIcs
        && d.LazyStubs = fullResp.LazyStubs
        && d.CodeBlocks = fullResp.CodeBlocks
        && d.PosEntries = fullResp.PosEntries
        && d.ModuleExports = fullResp.ModuleExports)

// 5. Error response round-trip
let errResp = {
    fullResp with
        Status = StatusParseError
        ErrorMessage = "Unexpected token ';' at line 3"
        EntryVa = 0UL
        CodeBytes = Array.empty
}
match decodeResponse (encodeResponse errResp) with
| Error e -> check ("Error response decode: " + e) false
| Ok d ->
    check "Error response message" (d.Status = StatusParseError && d.ErrorMessage = "Unexpected token ';' at line 3" && d.CodeBytes.Length = 0)

// 6. Negative bounds-check tests (Request & Response)
let isErr = function Error _ -> true | Ok _ -> false

check "reject null request" (isErr (decodeRequest null))
check "reject truncated request" (isErr (decodeRequest (Array.zeroCreate 100)))

let badMagicReq = Array.copy eClassic
badMagicReq.[0] <- 0xFFuy
check "reject bad request magic" (isErr (decodeRequest badMagicReq))

let badVerReq = Array.copy eClassic
putU32 badVerReq 0x04 99u
check "reject bad request version" (isErr (decodeRequest badVerReq))

let badTotalReq = Array.copy eClassic
putU32 badTotalReq 0x08 (uint32 (eClassic.Length + 16))
check "reject overflowing request totalBytes" (isErr (decodeRequest badTotalReq))

let badSecOffReq = Array.copy eClassic
putU32 badSecOffReq 0xC0 0x101u // unaligned offset
putU32 badSecOffReq 0xC4 1u
check "reject unaligned request section" (isErr (decodeRequest badSecOffReq))

let badSecCntReq = Array.copy eClassic
putU32 badSecCntReq 0xC4 0x40000000u // overflow count * 32
check "reject overflowing request section count" (isErr (decodeRequest badSecCntReq))

let badStrReq = Array.copy eClassic
putU32 badStrReq 0xFC 4u // shrink stringsBytes so slice overflows
check "reject bad request string slice" (isErr (decodeRequest badStrReq))

check "reject null response" (isErr (decodeResponse null))
check "reject truncated response" (isErr (decodeResponse (Array.zeroCreate 64)))

let badMagicResp = Array.copy eResp
badMagicResp.[0] <- 0x00uy
check "reject bad response magic" (isErr (decodeResponse badMagicResp))

let badVerResp = Array.copy eResp
putU32 badVerResp 0x04 2u
check "reject bad response version" (isErr (decodeResponse badVerResp))

let badCodeResp = Array.copy eResp
putU32 badCodeResp 0x4C 999999u
check "reject overflowing response code blob" (isErr (decodeResponse badCodeResp))

let badStrResp = Array.copy eResp
putU32 badStrResp 0xCC 2u
check "reject bad response string slice" (isErr (decodeResponse badStrResp))

printfn "RjsAbiTests: %d passed, %d failed" passed failed
if failed > 0 then exit 1
