/// Zero-Codegen Shape-Based F# (.rbo) <-> Dinah Interop ("FSM1") binary metadata descriptor.
///
/// Emits a compact, immutable binary descriptor table in `.rodata` exported as `__rbt_fsharp_meta`
/// with zero generated binding code and zero `.text` thunks. Every identifier keeps its exact F#
/// spelling (zero case-renaming, zero synthetic `isX`/`asX` symbols).
module Js.FSharpBackend.MetaEmit

open System
open System.IO
open System.Text
open System.Collections.Generic
open System.Security.Cryptography

[<Literal>]
let MetaSymbol = "__rbt_fsharp_meta"

[<Literal>]
let Magic = 0x314D5346u // "FSM1"

[<Literal>]
let Version = 1us

[<Literal>]
let FlagExactCaseSelectors = 1us

// TypeTable tag bytes
[<Literal>]
let TagUnit = 0x01uy
[<Literal>]
let TagBool = 0x02uy
[<Literal>]
let TagInt32 = 0x03uy
[<Literal>]
let TagInt64 = 0x04uy
[<Literal>]
let TagUInt32 = 0x05uy
[<Literal>]
let TagUInt64 = 0x06uy
[<Literal>]
let TagFloat64 = 0x07uy
[<Literal>]
let TagString = 0x08uy
[<Literal>]
let TagBytes = 0x09uy
[<Literal>]
let TagDynVal = 0x0Auy
[<Literal>]
let TagOption = 0x0Buy
[<Literal>]
let TagArray = 0x0Cuy
[<Literal>]
let TagRecord = 0x0Duy
[<Literal>]
let TagUnion = 0x0Euy
[<Literal>]
let TagClosure = 0x0Fuy

// FieldDesc flags (packed in the `isMutable` byte)
[<Literal>]
let FieldFlagMutable = 0x01uy
[<Literal>]
let FieldFlagScannedSlot = 0x02uy

// Record flags (packed in the `isStruct` byte)
[<Literal>]
let RecordFlagStruct = 0x01uy
[<Literal>]
let RecordFlagEverySlotScanned = 0x02uy
[<Literal>]
let RecordFlagClass = 0x04uy

// FuncDesc / Closure callFlags bits
[<Literal>]
let CallFlagCurried = 0x0001us
[<Literal>]
let CallFlagRetIsFloat = 0x0002us
[<Literal>]
let CallFlagInstanceMethod = 0x0004us
[<Literal>]
let CallFlagPropertyGetter = 0x0008us
[<Literal>]
let CallFlagPropertySetter = 0x0010us
[<Literal>]
let CallFlagHasUnitParam = 0x0020us

[<Literal>]
let NoSingletonSym = 0xFFFFFFFFu

[<Literal>]
let NoFuncSymIdx = 0xFFFFFFFFu

// Heap record header constants matching LowCodeGen.fs & TypedPtr.fs
[<Literal>]
let HeapRecordTag = 10u // Js.QuoteLang.TypedPtr.Offsets.HeapRecordTag (HeapTags.FSharpAggregate)
[<Literal>]
let HeapMagicStandard = 0x42u
[<Literal>]
let HeapRecordDataOffset = 8

/// Compute exact 64-bit `gcHeader` (low 32 bits = heap record header, high 32 bits = 32-bit GC root mask)
/// and 8-byte aligned `allocBytes` matching `LowCodeGen.heapRecordLayout` for `RecordSlots`.
let computeRecordHeaderAndSize (slotCount: int) (rootMask32: uint32) : uint64 * uint32 =
    let gcSlotCount = uint32 (slotCount + 1)
    let header32 = HeapRecordTag ||| (HeapMagicStandard <<< 8) ||| (gcSlotCount <<< 16)
    let gcHeader = uint64 header32 ||| (uint64 rootMask32 <<< 32)
    let allocBytes = uint32 (((HeapRecordDataOffset + slotCount * 4) + 7) &&& ~~~7)
    gcHeader, allocBytes

type FieldDesc =
    { NameStr: uint16
      ByteOff: uint16
      TypeId: uint16
      Flags: byte }

let mkField nameStr byteOff typeId flags : FieldDesc =
    { NameStr = nameStr; ByteOff = byteOff; TypeId = typeId; Flags = flags }

type CaseDesc =
    { NameStr: uint16
      Tag: uint16
      IsSingleton: byte
      SingletonSymIdx: uint32
      GcHeader: uint64
      AllocBytes: uint32
      Fields: FieldDesc[] }

let mkCase nameStr tag isSingleton singletonSymIdx gcHeader allocBytes fields : CaseDesc =
    { NameStr = nameStr; Tag = tag; IsSingleton = isSingleton; SingletonSymIdx = singletonSymIdx; GcHeader = gcHeader; AllocBytes = allocBytes; Fields = fields }

type TypeDesc =
    | Unit
    | Bool
    | Int32
    | Int64
    | UInt32
    | UInt64
    | Float64
    | String
    | Bytes
    | DynVal
    | Option of inner: uint16
    | Array of elem: uint16 * elemSize: uint16 * isRefElem: byte
    | Record of
        nameStr: uint16 *
        abiHash: byte[] *
        gcHeader: uint64 *
        allocBytes: uint32 *
        flags: byte *
        fields: FieldDesc[]
    | Union of
        nameStr: uint16 *
        abiHash: byte[] *
        tagByteOff: uint16 *
        cases: CaseDesc[]
    | Closure of
        paramTypes: uint16[] *
        retType: uint16 *
        callFlags: uint16

type FuncDesc =
    { ModNameStr: uint16
      NameStr: uint16
      SymNameStr: uint16
      SymIdx: uint32
      ParamTypes: uint16[]
      RetType: uint16
      CallFlags: uint16 }

type MetaModule =
    { Flags: uint16
      AbiHash: byte[]
      Strings: string[]
      Types: TypeDesc[]
      Funcs: FuncDesc[] }

// ============================================================================
// Deterministic structural SHA-256 AbiHash computation
// ============================================================================

let private writeStrCanonical (bw: BinaryWriter) (s: string) =
    let bytes = Encoding.UTF8.GetBytes s
    bw.Write(uint16 bytes.Length)
    bw.Write(bytes)

let rec private writeTypeCanonical (bw: BinaryWriter) (strings: string[]) (types: TypeDesc[]) (visiting: HashSet<int>) (tid: uint16) =
    let idx = int tid
    if idx < 0 || idx >= types.Length then
        bw.Write(0xFFuy)
    elif visiting.Contains idx then
        // Break recursive cycles deterministically by nominal type name.
        bw.Write(0xFEuy)
        match types.[idx] with
        | Record(nameStr, _, _, _, _, _) -> writeStrCanonical bw strings.[int nameStr]
        | Union(nameStr, _, _, _) -> writeStrCanonical bw strings.[int nameStr]
        | _ -> bw.Write(uint16 idx)
    else
        visiting.Add idx |> ignore
        match types.[idx] with
        | Unit -> bw.Write TagUnit
        | Bool -> bw.Write TagBool
        | Int32 -> bw.Write TagInt32
        | Int64 -> bw.Write TagInt64
        | UInt32 -> bw.Write TagUInt32
        | UInt64 -> bw.Write TagUInt64
        | Float64 -> bw.Write TagFloat64
        | String -> bw.Write TagString
        | Bytes -> bw.Write TagBytes
        | DynVal -> bw.Write TagDynVal
        | Option inner ->
            bw.Write TagOption
            writeTypeCanonical bw strings types visiting inner
        | Array(elem, elemSize, isRefElem) ->
            bw.Write TagArray
            bw.Write elemSize
            bw.Write isRefElem
            writeTypeCanonical bw strings types visiting elem
        | Record(nameStr, _, gcHeader, allocBytes, flags, fields) ->
            bw.Write TagRecord
            writeStrCanonical bw strings.[int nameStr]
            bw.Write gcHeader
            bw.Write allocBytes
            bw.Write flags
            bw.Write(uint16 fields.Length)
            for f in fields do
                writeStrCanonical bw strings.[int f.NameStr]
                bw.Write f.ByteOff
                bw.Write f.Flags
                writeTypeCanonical bw strings types visiting f.TypeId
        | Union(nameStr, _, tagByteOff, cases) ->
            bw.Write TagUnion
            writeStrCanonical bw strings.[int nameStr]
            bw.Write tagByteOff
            bw.Write(uint16 cases.Length)
            for c in cases do
                writeStrCanonical bw strings.[int c.NameStr]
                bw.Write c.Tag
                bw.Write c.IsSingleton
                bw.Write c.GcHeader
                bw.Write c.AllocBytes
                bw.Write(uint16 c.Fields.Length)
                for f in c.Fields do
                    writeStrCanonical bw strings.[int f.NameStr]
                    bw.Write f.ByteOff
                    bw.Write f.Flags
                    writeTypeCanonical bw strings types visiting f.TypeId
        | Closure(paramTypes, retType, callFlags) ->
            bw.Write TagClosure
            bw.Write callFlags
            bw.Write(uint16 paramTypes.Length)
            for p in paramTypes do
                writeTypeCanonical bw strings types visiting p
            writeTypeCanonical bw strings types visiting retType
        visiting.Remove idx |> ignore

/// Compute the 32-byte structural SHA-256 AbiHash for a single type in `types`.
/// Independent of string-table / type-table indices so identical types in different `.rbo`s
/// produce the exact same 32-byte hash for zero-copy cross-`.rbo` shape unification.
let computeTypeAbiHash (strings: string[]) (types: TypeDesc[]) (typeId: uint16) : byte[] =
    use ms = new MemoryStream()
    use bw = new BinaryWriter(ms, Encoding.UTF8, true)
    bw.Write(Encoding.ASCII.GetBytes("FSM1-TYPE"))
    writeTypeCanonical bw strings types (HashSet<int>()) typeId
    bw.Flush()
    SHA256.HashData(ms.ToArray())

/// Populate all per-type `abiHash` fields (on `Record` and `Union`) and compute the overall
/// 32-byte module `AbiHash` over the canonical `TypeTable` + `FuncTable`.
let finalizeHashes (meta: MetaModule) : MetaModule =
    let types = Array.copy meta.Types
    for i = 0 to types.Length - 1 do
        match types.[i] with
        | Record(nameStr, _, gcHeader, allocBytes, flags, fields) ->
            let h = computeTypeAbiHash meta.Strings types (uint16 i)
            types.[i] <- Record(nameStr, h, gcHeader, allocBytes, flags, fields)
        | Union(nameStr, _, tagByteOff, cases) ->
            let h = computeTypeAbiHash meta.Strings types (uint16 i)
            types.[i] <- Union(nameStr, h, tagByteOff, cases)
        | _ -> ()
    use ms = new MemoryStream()
    use bw = new BinaryWriter(ms, Encoding.UTF8, true)
    bw.Write(Encoding.ASCII.GetBytes("FSM1-MOD"))
    bw.Write Version
    bw.Write meta.Flags
    bw.Write(uint16 types.Length)
    for i = 0 to types.Length - 1 do
        writeTypeCanonical bw meta.Strings types (HashSet<int>()) (uint16 i)
    bw.Write(uint16 meta.Funcs.Length)
    for f in meta.Funcs do
        writeStrCanonical bw meta.Strings.[int f.ModNameStr]
        writeStrCanonical bw meta.Strings.[int f.NameStr]
        bw.Write f.CallFlags
        bw.Write(uint16 f.ParamTypes.Length)
        for p in f.ParamTypes do
            writeTypeCanonical bw meta.Strings types (HashSet<int>()) p
        writeTypeCanonical bw meta.Strings types (HashSet<int>()) f.RetType
    bw.Flush()
    let modHash = SHA256.HashData(ms.ToArray())
    { meta with AbiHash = modHash; Types = types }

// ============================================================================
// Binary FSM1 Encoder & Decoder
// ============================================================================

let private writeField (bw: BinaryWriter) (f: FieldDesc) =
    bw.Write f.NameStr
    bw.Write f.ByteOff
    bw.Write f.TypeId
    bw.Write f.Flags

let private readField (br: BinaryReader) : FieldDesc =
    let nameStr = br.ReadUInt16()
    let byteOff = br.ReadUInt16()
    let typeId = br.ReadUInt16()
    let flags = br.ReadByte()
    { NameStr = nameStr; ByteOff = byteOff; TypeId = typeId; Flags = flags }

let encode (meta: MetaModule) : byte[] =
    let meta =
        if isNull meta.AbiHash || meta.AbiHash.Length <> 32 then finalizeHashes meta
        else meta
    use ms = new MemoryStream()
    use bw = new BinaryWriter(ms, Encoding.UTF8, true)
    // Header (48 bytes)
    bw.Write Magic                            // +0x00 u32
    bw.Write Version                          // +0x04 u16
    bw.Write meta.Flags                       // +0x06 u16
    bw.Write meta.AbiHash                     // +0x08 byte[32]
    bw.Write(uint16 meta.Strings.Length)      // +0x28 u16
    bw.Write(uint16 meta.Types.Length)        // +0x2A u16
    bw.Write(uint16 meta.Funcs.Length)        // +0x2C u16
    bw.Write 0us                              // +0x2E u16 reserved

    // StringTable
    for s in meta.Strings do
        let bytes = Encoding.UTF8.GetBytes s
        if bytes.Length > 65535 then failwithf "FSM1: string exceeds u16 length: %d" bytes.Length
        bw.Write(uint16 bytes.Length)
        bw.Write bytes

    // TypeTable
    for t in meta.Types do
        match t with
        | Unit -> bw.Write TagUnit
        | Bool -> bw.Write TagBool
        | Int32 -> bw.Write TagInt32
        | Int64 -> bw.Write TagInt64
        | UInt32 -> bw.Write TagUInt32
        | UInt64 -> bw.Write TagUInt64
        | Float64 -> bw.Write TagFloat64
        | String -> bw.Write TagString
        | Bytes -> bw.Write TagBytes
        | DynVal -> bw.Write TagDynVal
        | Option inner ->
            bw.Write TagOption
            bw.Write inner
        | Array(elem, elemSize, isRefElem) ->
            bw.Write TagArray
            bw.Write elem
            bw.Write elemSize
            bw.Write isRefElem
        | Record(nameStr, abiHash, gcHeader, allocBytes, flags, fields) ->
            bw.Write TagRecord
            bw.Write nameStr
            if isNull abiHash || abiHash.Length <> 32 then failwith "FSM1: Record abiHash must be 32 bytes"
            bw.Write abiHash
            bw.Write gcHeader
            bw.Write allocBytes
            bw.Write flags
            bw.Write(uint16 fields.Length)
            for f in fields do writeField bw f
        | Union(nameStr, abiHash, tagByteOff, cases) ->
            bw.Write TagUnion
            bw.Write nameStr
            if isNull abiHash || abiHash.Length <> 32 then failwith "FSM1: Union abiHash must be 32 bytes"
            bw.Write abiHash
            bw.Write tagByteOff
            bw.Write(uint16 cases.Length)
            for c in cases do
                bw.Write c.NameStr
                bw.Write c.Tag
                bw.Write c.IsSingleton
                bw.Write c.SingletonSymIdx
                bw.Write c.GcHeader
                bw.Write c.AllocBytes
                bw.Write(uint16 c.Fields.Length)
                for f in c.Fields do writeField bw f
        | Closure(paramTypes, retType, callFlags) ->
            bw.Write TagClosure
            bw.Write(uint16 paramTypes.Length)
            for p in paramTypes do bw.Write p
            bw.Write retType
            bw.Write callFlags

    // FuncTable
    for f in meta.Funcs do
        bw.Write f.ModNameStr
        bw.Write f.NameStr
        bw.Write f.SymNameStr
        bw.Write f.SymIdx
        bw.Write(uint16 f.ParamTypes.Length)
        for p in f.ParamTypes do bw.Write p
        bw.Write f.RetType
        bw.Write f.CallFlags

    bw.Flush()
    ms.ToArray()

let decode (bytes: byte[]) : MetaModule =
    if isNull bytes || bytes.Length < 48 then
        failwith "FSM1: buffer shorter than 48-byte header"
    use ms = new MemoryStream(bytes)
    use br = new BinaryReader(ms, Encoding.UTF8)
    let magic = br.ReadUInt32()
    if magic <> Magic then failwithf "FSM1: bad magic 0x%08X" magic
    let ver = br.ReadUInt16()
    if ver <> Version then failwithf "FSM1: unsupported version %d" ver
    let flags = br.ReadUInt16()
    let abiHash = br.ReadBytes 32
    let strCount = int (br.ReadUInt16())
    let typeCount = int (br.ReadUInt16())
    let funcCount = int (br.ReadUInt16())
    let _reserved = br.ReadUInt16()

    let strings = Array.zeroCreate<string> strCount
    for i = 0 to strCount - 1 do
        let n = int (br.ReadUInt16())
        strings.[i] <- Encoding.UTF8.GetString(br.ReadBytes n)

    let types = Array.zeroCreate<TypeDesc> typeCount
    for i = 0 to typeCount - 1 do
        match br.ReadByte() with
        | TagUnit -> types.[i] <- Unit
        | TagBool -> types.[i] <- Bool
        | TagInt32 -> types.[i] <- Int32
        | TagInt64 -> types.[i] <- Int64
        | TagUInt32 -> types.[i] <- UInt32
        | TagUInt64 -> types.[i] <- UInt64
        | TagFloat64 -> types.[i] <- Float64
        | TagString -> types.[i] <- String
        | TagBytes -> types.[i] <- Bytes
        | TagDynVal -> types.[i] <- DynVal
        | TagOption -> types.[i] <- Option(br.ReadUInt16())
        | TagArray ->
            let elem = br.ReadUInt16()
            let elemSize = br.ReadUInt16()
            let isRef = br.ReadByte()
            types.[i] <- Array(elem, elemSize, isRef)
        | TagRecord ->
            let nameStr = br.ReadUInt16()
            let hash = br.ReadBytes 32
            let gcHeader = br.ReadUInt64()
            let allocBytes = br.ReadUInt32()
            let rFlags = br.ReadByte()
            let fCount = int (br.ReadUInt16())
            let fields = Array.init fCount (fun _ -> readField br)
            types.[i] <- Record(nameStr, hash, gcHeader, allocBytes, rFlags, fields)
        | TagUnion ->
            let nameStr = br.ReadUInt16()
            let hash = br.ReadBytes 32
            let tagByteOff = br.ReadUInt16()
            let cCount = int (br.ReadUInt16())
            let cases =
                Array.init cCount (fun _ ->
                    let cName = br.ReadUInt16()
                    let cTag = br.ReadUInt16()
                    let isSing = br.ReadByte()
                    let singSym = br.ReadUInt32()
                    let gcHdr = br.ReadUInt64()
                    let allocB = br.ReadUInt32()
                    let fCount = int (br.ReadUInt16())
                    let fields = Array.init fCount (fun _ -> readField br)
                    { NameStr = cName
                      Tag = cTag
                      IsSingleton = isSing
                      SingletonSymIdx = singSym
                      GcHeader = gcHdr
                      AllocBytes = allocB
                      Fields = fields })
            types.[i] <- Union(nameStr, hash, tagByteOff, cases)
        | TagClosure ->
            let pCount = int (br.ReadUInt16())
            let ps = Array.init pCount (fun _ -> br.ReadUInt16())
            let ret = br.ReadUInt16()
            let cFlags = br.ReadUInt16()
            types.[i] <- Closure(ps, ret, cFlags)
        | other -> failwithf "FSM1: unknown TypeTag 0x%02X at index %d" other i

    let funcs =
        Array.init funcCount (fun _ ->
            let modStr = br.ReadUInt16()
            let nameStr = br.ReadUInt16()
            let symNameStr = br.ReadUInt16()
            let symIdx = br.ReadUInt32()
            let pCount = int (br.ReadUInt16())
            let ps = Array.init pCount (fun _ -> br.ReadUInt16())
            let ret = br.ReadUInt16()
            let cFlags = br.ReadUInt16()
            { ModNameStr = modStr
              NameStr = nameStr
              SymNameStr = symNameStr
              SymIdx = symIdx
              ParamTypes = ps
              RetType = ret
              CallFlags = cFlags })

    { Flags = flags
      AbiHash = abiHash
      Strings = strings
      Types = types
      Funcs = funcs }
