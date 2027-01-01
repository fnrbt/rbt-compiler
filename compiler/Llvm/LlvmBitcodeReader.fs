namespace Rbt.Compiler.Llvm

// =============================================================================
// Rbt.Compiler.Llvm.LlvmBitcodeReader — Pure-F# Freestanding LLVM Bitcode
//                                       v3.7 .. v21 Bitstream & IR Decoder
// =============================================================================
// Supports:
//   - LLVM 3.7 (DXIL SM 6.x): typed pointers, v0/v1 value IDs, VALUE_SYMTAB
//   - LLVM 14..21 (Clang/Clang++/Rustc/Apple Metal AIR 2.x):
//     opaque pointers (TYPE_CODE_OPAQUE_POINTER = 25), v2 STRTAB_BLOCK,
//     Darwin bitcode wrapper (0x0B17C0DE), METADATA_STRINGS (35), forward refs,
//     MODULE_CODE_ALIAS (9/14), CST_CODE_CE_GEP (12/20/21/24/26),
//     modern CALL / INVOKE / LOAD / STORE / GEP / ALLOCA / SWITCH / FREEZE.
//   - Apple .metallib (MTLB & Universal Fat) and DXBC/DXIL slice extractors.
// 100% #if RBT clean (zero BCL-only deps, zero System.IO).
// =============================================================================

open System
open System.Collections.Generic
open Rbt.Compiler.Llvm.LlvmCompat
open Rbt.Compiler.Llvm.LlvmOpcodes

module LlvmBitcodeReader =

    // =========================================================================
    // 1. Standard LLVM Bitstream Block IDs
    // =========================================================================

    [<Literal>]
    let private BlockInfoId = 0
    [<Literal>]
    let private ModuleBlockId = 8
    [<Literal>]
    let private ParamAttrBlockId = 9
    [<Literal>]
    let private ParamAttrGroupBlockId = 10
    [<Literal>]
    let private ConstantsBlockId = 11
    [<Literal>]
    let private FunctionBlockId = 12
    [<Literal>]
    let private IdentificationBlockId = 13
    [<Literal>]
    let private ValueSymtabBlockId = 14
    [<Literal>]
    let private MetadataBlockId = 15
    [<Literal>]
    let private TypeBlockNewId = 17
    [<Literal>]
    let private StrtabBlockId = 23

    // =========================================================================
    // 2. Low-Level Bitstream Cursor & Abbreviation Engine
    // =========================================================================

    let private char6Table = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789._"

    type private BitCursor(data: byte[], startByte: int, endByte: int) =
        let baseBit = startByte * 8
        let mutable bitPos = startByte * 8
        let mutable endBit = endByte * 8

        member _.BitPos with get() = bitPos and set v = bitPos <- v
        member _.EndBit with get() = endBit and set v = endBit <- v
        member _.AtEnd = bitPos >= endBit

        member _.ReadBits(n: int) : uint64 =
            if n <= 0 then 0UL
            else
                let mutable v = 0UL
                let mutable shift = 0
                let mutable rem = n
                while rem > 0 do
                    let byteIdx = bitPos >>> 3
                    let bitOff = bitPos &&& 7
                    let avail = 8 - bitOff
                    let take = if rem < avail then rem else avail
                    let b = if byteIdx >= 0 && byteIdx < data.Length then uint64 data.[byteIdx] else 0UL
                    let mask = (1UL <<< take) - 1UL
                    v <- v ||| (((b >>> bitOff) &&& mask) <<< shift)
                    bitPos <- bitPos + take
                    shift <- shift + take
                    rem <- rem - take
                v

        member this.ReadVbr(width: int) : uint64 =
            if width <= 1 then 0UL
            else
                let mutable v = 0UL
                let mutable shift = 0
                let contBit = 1UL <<< (width - 1)
                let mask = contBit - 1UL
                let mutable more = true
                let mutable iters = 0
                while more && iters < 16 do
                    let piece = this.ReadBits(width)
                    v <- v ||| ((piece &&& mask) <<< shift)
                    if (piece &&& contBit) = 0UL then
                        more <- false
                    else
                        shift <- shift + (width - 1)
                    iters <- iters + 1
                v

        member _.Align32() =
            let r = (bitPos - baseBit) &&& 31
            if r <> 0 then bitPos <- bitPos + (32 - r)

        member this.ReadBlob() : byte[] =
            let len = int (this.ReadVbr(6))
            this.Align32()
            let byteOff = bitPos >>> 3
            let actual =
                if byteOff < 0 || byteOff >= data.Length then 0
                elif byteOff + len > data.Length then data.Length - byteOff
                else len
            let out = Array.zeroCreate<byte> actual
            for i = 0 to actual - 1 do
                out.[i] <- data.[byteOff + i]
            bitPos <- bitPos + len * 8
            this.Align32()
            out

    let private decodeSignRotated (v: uint64) : int64 =
        if (v &&& 1UL) = 0UL then
            int64 (v >>> 1)
        elif v = 1UL then
            -9223372036854775807L - 1L
        else
            -(int64 (v >>> 1))

    type private AbbrevOp =
        | AbLit of uint64
        | AbFixed of int
        | AbVbr of int
        | AbArray
        | AbChar6
        | AbBlob

    type private BsEvent =
        | BsRecord of code: int * ops: uint64[] * blob: byte[] option
        | BsSubBlock of blockId: int * events: BsEvent[]

    let private parseBitstream (bytes: byte[]) (sliceStart: int) (sliceLen: int) : Result<BsEvent[], string> =
        if sliceStart < 0 || sliceLen < 4 || sliceStart + sliceLen > bytes.Length then
            Error "LLVM bitcode slice out of bounds"
        else
            let mutable bcStart = sliceStart
            let mutable bcEnd = sliceStart + sliceLen
            // Optional 20-byte Darwin / Metal bitcode wrapper (0x0B17C0DE LE)
            if bcEnd - bcStart >= 20 && readU32LE bytes bcStart = 0x0B17C0DEu then
                let innerOff = int (readU32LE bytes (bcStart + 8))
                let innerSize = int (readU32LE bytes (bcStart + 12))
                if innerOff >= 20 && innerSize >= 4 && bcStart + innerOff + innerSize <= bcEnd then
                    bcStart <- bcStart + innerOff
                    bcEnd <- bcStart + innerSize
                elif innerOff >= 20 && bcStart + innerOff < bcEnd then
                    bcStart <- bcStart + innerOff

            if bcEnd - bcStart < 4 ||
               bytes.[bcStart] <> 0x42uy || bytes.[bcStart + 1] <> 0x43uy ||
               bytes.[bcStart + 2] <> 0xC0uy || bytes.[bcStart + 3] <> 0xDEuy then
                Error "Invalid LLVM bitcode magic (expected BC\\xC0\\xDE)"
            else
                let cur = BitCursor(bytes, bcStart + 4, bcEnd)
                let blockInfoAbbrevs = Dictionary<int, ResizeArray<AbbrevOp[]>>()

                let getBlockInfoAbbrevs (bid: int) =
                    match blockInfoAbbrevs.TryGetValue bid with
                    | true, xs -> xs
                    | _ ->
                        let xs = ResizeArray<AbbrevOp[]>()
                        blockInfoAbbrevs.[bid] <- xs
                        xs

                let readScalarOp (op: AbbrevOp) : uint64 =
                    match op with
                    | AbLit v -> v
                    | AbFixed w -> cur.ReadBits(w)
                    | AbVbr w -> cur.ReadVbr(w)
                    | AbChar6 ->
                        let idx = int (cur.ReadBits(6))
                        uint64 (int char6Table.[idx &&& 63])
                    | AbArray | AbBlob -> 0UL

                let rec readBlock (blockId: int) (abbrevWidth: int) (depth: int) : BsEvent[] =
                    if depth > 64 then [||]
                    else
                        let abbrevs = ResizeArray<AbbrevOp[]>()
                        match blockInfoAbbrevs.TryGetValue blockId with
                        | true, biList ->
                            for i = 0 to biList.Count - 1 do abbrevs.Add(biList.[i])
                        | _ -> ()
                        let events = ResizeArray<BsEvent>()
                        let mutable curBiBlockId = -1
                        let mutable doneBlock = false
                        while not doneBlock && not cur.AtEnd do
                            let entryId = int (cur.ReadBits(abbrevWidth))
                            match entryId with
                            | 0 -> // END_BLOCK
                                cur.Align32()
                                doneBlock <- true
                            | 1 -> // ENTER_SUBBLOCK
                                let subBid = int (cur.ReadVbr(8))
                                let subAw = int (cur.ReadVbr(4))
                                cur.Align32()
                                let subWords = int (cur.ReadBits(32))
                                let subEnd = cur.BitPos + subWords * 32
                                let savedEnd = cur.EndBit
                                let clampedEnd = if subEnd < savedEnd then subEnd else savedEnd
                                cur.EndBit <- clampedEnd
                                let subEvents = readBlock subBid subAw (depth + 1)
                                cur.BitPos <- clampedEnd
                                cur.EndBit <- savedEnd
                                events.Add(BsSubBlock(subBid, subEvents))
                            | 2 -> // DEFINE_ABBREV
                                let numOps = int (cur.ReadVbr(5))
                                let ops = Array.zeroCreate<AbbrevOp> numOps
                                for i = 0 to numOps - 1 do
                                    let isLit = cur.ReadBits(1)
                                    if isLit <> 0UL then
                                        ops.[i] <- AbLit(cur.ReadVbr(8))
                                    else
                                        let enc = int (cur.ReadBits(3))
                                        match enc with
                                        | 1 -> ops.[i] <- AbFixed(int (cur.ReadVbr(5)))
                                        | 2 -> ops.[i] <- AbVbr(int (cur.ReadVbr(5)))
                                        | 3 -> ops.[i] <- AbArray
                                        | 4 -> ops.[i] <- AbChar6
                                        | 5 -> ops.[i] <- AbBlob
                                        | _ -> ops.[i] <- AbLit 0UL
                                if blockId = BlockInfoId && curBiBlockId >= 0 then
                                    (getBlockInfoAbbrevs curBiBlockId).Add(ops)
                                else
                                    abbrevs.Add(ops)
                            | 3 -> // UNABBREV_RECORD
                                let code = int (cur.ReadVbr(6))
                                let numOps = int (cur.ReadVbr(6))
                                let ops = Array.zeroCreate<uint64> numOps
                                for i = 0 to numOps - 1 do ops.[i] <- cur.ReadVbr(6)
                                if blockId = BlockInfoId && code = 1 && ops.Length > 0 then
                                    curBiBlockId <- int ops.[0]
                                events.Add(BsRecord(code, ops, None))
                            | _ ->
                                let abIdx = entryId - 4
                                if abIdx >= 0 && abIdx < abbrevs.Count then
                                    let ab = abbrevs.[abIdx]
                                    let vals = ResizeArray<uint64>()
                                    let mutable blobOpt : byte[] option = None
                                    let mutable i = 0
                                    while i < ab.Length do
                                        match ab.[i] with
                                        | AbArray ->
                                            let cnt = int (cur.ReadVbr(6))
                                            if i + 1 < ab.Length then
                                                let eltOp = ab.[i + 1]
                                                i <- i + 1
                                                for _ = 0 to cnt - 1 do
                                                    vals.Add(readScalarOp eltOp)
                                        | AbBlob ->
                                            blobOpt <- Some (cur.ReadBlob())
                                        | op ->
                                            vals.Add(readScalarOp op)
                                        i <- i + 1
                                    if vals.Count > 0 then
                                        let code = int vals.[0]
                                        let ops = Array.init (vals.Count - 1) (fun k -> vals.[k + 1])
                                        if blockId = BlockInfoId && code = 1 && ops.Length > 0 then
                                            curBiBlockId <- int ops.[0]
                                        events.Add(BsRecord(code, ops, blobOpt))
                                else
                                    doneBlock <- true
                        events.ToArray()

                Ok (readBlock -1 2 0)

    // =========================================================================
    // 3. TYPE_BLOCK, CONSTANTS_BLOCK, METADATA_BLOCK Decoders
    // =========================================================================

    let private decodeAlign (encoded: uint64) : int =
        let v = int encoded
        if v <= 0 then 0
        elif v >= 30 then 1 <<< 29
        else 1 <<< (v - 1)

    let private parseTypeBlock (events: BsEvent[]) : LlvmType[] =
        // Support forward references inside TYPE_BLOCK (e.g. recursive typed-pointer structs)
        // by recording struct definitions and resolving after slot table is populated.
        let raw = ResizeArray<LlvmType>()
        let getTy (idx: int) = if idx >= 0 && idx < raw.Count then raw.[idx] else TyOpaque
        let mutable pendingStructName = ""
        for ev in events do
            match ev with
            | BsRecord(code, ops, _) ->
                match code with
                | 1 -> () // TYPE_CODE_NUMENTRY
                | 2 -> raw.Add(TyVoid)
                | 3 -> raw.Add(TyFloat)
                | 4 -> raw.Add(TyDouble)
                | 5 -> raw.Add(TyLabel)
                | 6 ->
                    // TYPE_CODE_OPAQUE (may consume pendingStructName)
                    if pendingStructName.Length > 0 then
                        raw.Add(TyStruct(pendingStructName, false, [||]))
                        pendingStructName <- ""
                    else
                        raw.Add(TyOpaque)
                | 7 -> raw.Add(TyInt(if ops.Length > 0 then int ops.[0] else 32))
                | 8 -> // TYPE_CODE_POINTER
                    let pt = if ops.Length > 0 then Some (getTy (int ops.[0])) else None
                    let asp = if ops.Length > 1 then int ops.[1] else 0
                    raw.Add(TyPtr(pt, asp))
                | 9 -> // TYPE_CODE_FUNCTION_OLD: [vararg, ignored, ret, params...]
                    let isVar = ops.Length > 0 && ops.[0] <> 0UL
                    let ret = if ops.Length > 2 then getTy (int ops.[2]) else TyVoid
                    let pCnt = if ops.Length > 3 then ops.Length - 3 else 0
                    let ps = Array.init pCnt (fun i -> getTy (int ops.[3 + i]))
                    raw.Add(TyFunc(ret, ps, isVar))
                | 10 -> raw.Add(TyHalf)
                | 11 -> // TYPE_CODE_ARRAY
                    let n = if ops.Length > 0 then int ops.[0] else 0
                    let elt = if ops.Length > 1 then getTy (int ops.[1]) else TyVoid
                    raw.Add(TyArray(n, elt))
                | 12 -> // TYPE_CODE_VECTOR
                    let n = if ops.Length > 0 then int ops.[0] else 1
                    let elt = if ops.Length > 1 then getTy (int ops.[1]) else TyVoid
                    raw.Add(TyVec(n, elt))
                | 13 -> raw.Add(TyDouble) // TYPE_CODE_X86_FP80 fallback
                | 14 -> raw.Add(TyDouble) // TYPE_CODE_FP128 fallback
                | 15 -> raw.Add(TyDouble) // TYPE_CODE_PPC_FP128 fallback
                | 16 -> raw.Add(TyMetadata)
                | 17 -> raw.Add(TyInt 64) // TYPE_CODE_X86_MMX
                | 18 -> // TYPE_CODE_STRUCT_ANON
                    let packed = ops.Length > 0 && ops.[0] <> 0UL
                    let fCnt = if ops.Length > 1 then ops.Length - 1 else 0
                    let fs = Array.init fCnt (fun i -> getTy (int ops.[1 + i]))
                    raw.Add(TyStruct("", packed, fs))
                | 19 -> // TYPE_CODE_STRUCT_NAME (does not allocate type slot)
                    pendingStructName <- opsToAscii ops 0
                | 20 -> // TYPE_CODE_STRUCT_NAMED
                    let packed = ops.Length > 0 && ops.[0] <> 0UL
                    let fCnt = if ops.Length > 1 then ops.Length - 1 else 0
                    let fs = Array.init fCnt (fun i -> getTy (int ops.[1 + i]))
                    raw.Add(TyStruct(pendingStructName, packed, fs))
                    pendingStructName <- ""
                | 21 -> // TYPE_CODE_FUNCTION: [vararg, ret, params...]
                    let isVar = ops.Length > 0 && ops.[0] <> 0UL
                    let ret = if ops.Length > 1 then getTy (int ops.[1]) else TyVoid
                    let pCnt = if ops.Length > 2 then ops.Length - 2 else 0
                    let ps = Array.init pCnt (fun i -> getTy (int ops.[2 + i]))
                    raw.Add(TyFunc(ret, ps, isVar))
                | 22 -> raw.Add(TyToken)
                | 23 -> raw.Add(TyBFloat)
                | 24 -> raw.Add(TyOpaque) // TYPE_CODE_X86_AMX
                | 25 -> // TYPE_CODE_OPAQUE_POINTER (LLVM 15+)
                    let asp = if ops.Length > 0 then int ops.[0] else 0
                    raw.Add(TyPtr(None, asp))
                | 26 -> raw.Add(TyOpaque) // TYPE_CODE_TARGET_TYPE
                | _ -> raw.Add(TyOpaque)
            | BsSubBlock _ -> ()
        raw.ToArray()

    let private parseConstantsBlock
        (events: BsEvent[])
        (types: LlvmType[])
        (values: ResizeArray<LlvmValueDef>) =
        let getTy (idx: int) = if idx >= 0 && idx < types.Length then types.[idx] else TyVoid
        let mutable curTy = TyVoid
        for ev in events do
            match ev with
            | BsRecord(code, ops, _) ->
                match code with
                | 1 -> // CST_CODE_SETTYPE
                    if ops.Length > 0 then curTy <- getTy (int ops.[0])
                | 2 -> // CST_CODE_NULL
                    values.Add(VConst(CZero curTy))
                | 3 -> // CST_CODE_UNDEF
                    values.Add(VConst(CUndef curTy))
                | 4 -> // CST_CODE_INTEGER
                    let v = if ops.Length > 0 then decodeSignRotated ops.[0] else 0L
                    let bits = match curTy with TyInt b -> b | _ -> 32
                    if bits > 64 then
                        let hi = if v < 0L then 0xFFFFFFFFFFFFFFFFUL else 0UL
                        values.Add(VConst(CInt128(uint64 v, hi)))
                    else
                        values.Add(VConst(CInt(bits, v)))
                | 5 -> // CST_CODE_WIDE_INTEGER
                    let lo = if ops.Length > 0 then decodeSignRotated ops.[0] else 0L
                    let hi = if ops.Length > 1 then decodeSignRotated ops.[1] else 0L
                    let bits = match curTy with TyInt b -> b | _ -> 128
                    if bits > 64 then
                        values.Add(VConst(CInt128(uint64 lo, uint64 hi)))
                    else
                        values.Add(VConst(CInt(bits, lo)))
                | 6 -> // CST_CODE_FLOAT
                    let raw = if ops.Length > 0 then ops.[0] else 0UL
                    match curTy with
                    | TyHalf ->
                        let f = f16BitsToF32 (uint16 raw)
                        values.Add(VConst(CFloat32(singleToUInt32Bits f, f)))
                    | TyBFloat ->
                        let f = bf16BitsToF32 (uint16 raw)
                        values.Add(VConst(CFloat32(singleToUInt32Bits f, f)))
                    | TyFloat ->
                        let u32 = uint32 raw
                        values.Add(VConst(CFloat32(u32, uint32BitsToSingle u32)))
                    | TyDouble ->
                        values.Add(VConst(CFloat64(raw, uint64BitsToDouble raw)))
                    | _ ->
                        let u32 = uint32 raw
                        values.Add(VConst(CFloat32(u32, uint32BitsToSingle u32)))
                | 7 -> // CST_CODE_AGGREGATE
                    let ids = Array.init ops.Length (fun i -> int ops.[i])
                    values.Add(VConst(CAggregate(curTy, ids)))
                | 8 -> // CST_CODE_STRING
                    values.Add(VConst(CString(opsToBytes ops 0 false)))
                | 9 -> // CST_CODE_CSTRING
                    values.Add(VConst(CString(opsToBytes ops 0 true)))
                | 10 -> // CST_CODE_CE_BINOP: [opcode, opval0, opval1, (flags?)]
                    let op = if ops.Length > 0 then int ops.[0] else 0
                    let a = if ops.Length > 1 then int ops.[1] else 0
                    let b = if ops.Length > 2 then int ops.[2] else 0
                    values.Add(VConst(CExprBinOp(op, a, b, curTy)))
                | 11 -> // CST_CODE_CE_CAST: [opcode, opty, opval]
                    let op = if ops.Length > 0 then int ops.[0] else 0
                    let src = if ops.Length > 2 then int ops.[2] else 0
                    values.Add(VConst(CExprCast(op, src, curTy)))
                | 12 | 20 -> // CST_CODE_CE_GEP_OLD / INBOUNDS_GEP
                    let mutable pos = 0
                    let mutable elemTy = curTy
                    let inb = (code = 20)
                    if ops.Length - pos >= 3 && (ops.Length - pos) % 2 = 1 then
                        elemTy <- getTy (int ops.[pos])
                        pos <- pos + 1
                    let baseVal = if pos + 1 < ops.Length then int ops.[pos + 1] else 0
                    pos <- pos + 2
                    let idxList = ResizeArray<int>()
                    while pos + 1 < ops.Length do
                        idxList.Add(int ops.[pos + 1])
                        pos <- pos + 2
                    values.Add(VConst(CExprGep(inb, elemTy, baseVal, idxList.ToArray(), curTy)))
                | 21 -> // CST_CODE_BLOCKADDRESS: [fnty, fnval, bb#]
                    let fnVal = if ops.Length > 1 then int ops.[1] else -1
                    let bbIdx = if ops.Length > 2 then int ops.[2] else 0
                    values.Add(VConst(CBlockAddress(fnVal, bbIdx)))
                | 24 | 26 -> // CST_CODE_CE_GEP (24) / CST_CODE_CE_GEP_WITH_INRANGE (26) (LLVM 15+)
                    // [elemTy, flags, (inrange_lo, inrange_hi if 26), baseTy, baseVal, idxTy0, idxVal0, ...]
                    let mutable pos = 0
                    let elemTy = if pos < ops.Length then getTy (int ops.[pos]) else curTy
                    pos <- pos + 1
                    let flags = if pos < ops.Length then ops.[pos] else 0UL
                    pos <- pos + 1
                    let inb = (flags &&& 1UL) <> 0UL
                    if code = 26 then pos <- pos + 2 // skip inrange APInt bounds (simple encoding)
                    let baseVal = if pos + 1 < ops.Length then int ops.[pos + 1] else 0
                    pos <- pos + 2
                    let idxList = ResizeArray<int>()
                    while pos + 1 < ops.Length do
                        idxList.Add(int ops.[pos + 1])
                        pos <- pos + 2
                    values.Add(VConst(CExprGep(inb, elemTy, baseVal, idxList.ToArray(), curTy)))
                | 13 -> // CST_CODE_CE_SELECT: [opval0, opval1, opval2]
                    let c = if ops.Length > 0 then int ops.[0] else 0
                    let t = if ops.Length > 1 then int ops.[1] else 0
                    let f = if ops.Length > 2 then int ops.[2] else 0
                    values.Add(VConst(CExprSelect(c, t, f, curTy)))
                | 17 -> // CST_CODE_CE_CMP: [opty, opval0, opval1, pred]
                    let opTy = if ops.Length > 0 then getTy (int ops.[0]) else TyInt 32
                    let a = if ops.Length > 1 then int ops.[1] else 0
                    let b = if ops.Length > 2 then int ops.[2] else 0
                    let pred = if ops.Length > 3 then int ops.[3] else 0
                    values.Add(VConst(CExprCmp(LlvmType.isFloatOrFloatVec opTy, pred, a, b)))
                | 22 -> // CST_CODE_DATA
                    values.Add(VConst(CDataVec(curTy, ops)))
                | 25 -> // CST_CODE_POISON
                    values.Add(VConst(CPoison curTy))
                | 27 -> // CST_CODE_DSO_LOCAL_EQUIVALENT: [valTy, val]
                    let v = if ops.Length > 1 then int ops.[1] else 0
                    values.Add(VConst(CExprCast(CastBitCast, v, curTy)))
                | _ ->
                    // Inline asm, blockaddress, etc. still occupy a constant value ID slot!
                    values.Add(VConst(CUndef curTy))
            | BsSubBlock _ -> ()

    let private parseMetadataBlock
        (events: BsEvent[])
        (types: LlvmType[])
        (mds: ResizeArray<LlvmMetadata>)
        (namedMds: Dictionary<string, int[]>) =
        let getTy (idx: int) = if idx >= 0 && idx < types.Length then types.[idx] else TyVoid
        let mutable pendingName = ""
        for ev in events do
            match ev with
            | BsRecord(code, ops, blobOpt) ->
                match code with
                | 1 -> mds.Add(MdString(opsToAscii ops 0))
                | 2 ->
                    let ty = if ops.Length > 0 then getTy (int ops.[0]) else TyVoid
                    let vid = if ops.Length > 1 then int ops.[1] else 0
                    mds.Add(MdValue(ty, vid))
                | 3 ->
                    let refs = Array.init ops.Length (fun i -> int ops.[i] - 1)
                    mds.Add(MdNode refs)
                | 4 -> pendingName <- opsToAscii ops 0
                | 6 ->
                    let cnt = ops.Length / 2
                    let refs = Array.zeroCreate<int> cnt
                    for i = 0 to cnt - 1 do refs.[i] <- int ops.[i * 2 + 1]
                    mds.Add(MdNode refs)
                | 9 ->
                    let refs = Array.init ops.Length (fun i -> int ops.[i] - 1)
                    mds.Add(MdDistinctNode refs)
                | 10 ->
                    let refs = Array.init ops.Length (fun i -> int ops.[i])
                    namedMds.[pendingName] <- refs
                    pendingName <- ""
                | 12 -> // METADATA_LOCATION: [isDistinct, line, col, scope(+1), ...]
                    let line = if ops.Length > 1 then int ops.[1] else 0
                    let col = if ops.Length > 2 then int ops.[2] else 0
                    let scope = if ops.Length > 3 then int ops.[3] - 1 else -1
                    mds.Add(MdLocation(line, col, scope))
                | 16 -> // METADATA_FILE: [isDistinct, filename(+1), directory(+1), ...]
                    let fnMd = if ops.Length > 1 then int ops.[1] - 1 else -1
                    let dirMd = if ops.Length > 2 then int ops.[2] - 1 else -1
                    mds.Add(MdFile(fnMd, dirMd))
                | 17 -> // METADATA_COMPILE_UNIT: [isDistinct, lang, file(+1), ...]
                    let fileMd = if ops.Length > 2 then int ops.[2] - 1 else -1
                    mds.Add(MdCompileUnit fileMd)
                | 18 -> // METADATA_SUBPROGRAM: [isDistinct, scope(+1), name(+1), linkageName(+1), file(+1), line, ...]
                    let scopeMd = if ops.Length > 1 then int ops.[1] - 1 else -1
                    let nameMd = if ops.Length > 2 then int ops.[2] - 1 else -1
                    let fileMd = if ops.Length > 4 then int ops.[4] - 1 else -1
                    let line = if ops.Length > 5 then int ops.[5] else 0
                    mds.Add(MdSubprogram(scopeMd, nameMd, fileMd, line))
                | 19 -> // METADATA_LEXICAL_BLOCK: [isDistinct, scope(+1), file(+1), line, col]
                    let scopeMd = if ops.Length > 1 then int ops.[1] - 1 else -1
                    let fileMd = if ops.Length > 2 then int ops.[2] - 1 else -1
                    let line = if ops.Length > 3 then int ops.[3] else 0
                    mds.Add(MdLexicalBlock(scopeMd, fileMd, line))
                | 20 -> // METADATA_LEXICAL_BLOCK_FILE: [isDistinct, scope(+1), file(+1), discriminator]
                    let scopeMd = if ops.Length > 1 then int ops.[1] - 1 else -1
                    let fileMd = if ops.Length > 2 then int ops.[2] - 1 else -1
                    mds.Add(MdLexicalBlock(scopeMd, fileMd, 0))
                | 35 -> // METADATA_STRINGS
                    if ops.Length >= 2 then
                        let count = int ops.[0]
                        let strOff = int ops.[1]
                        match blobOpt with
                        | Some blob ->
                            let bc = BitCursor(blob, 0, if strOff <= blob.Length then strOff else blob.Length)
                            let mutable sPos = strOff
                            for _ = 0 to count - 1 do
                                let slen = int (bc.ReadVbr(6))
                                let s = bytesToAscii blob sPos slen
                                sPos <- sPos + slen
                                mds.Add(MdString s)
                        | None -> ()
                | 7 | 11 | 38 | 39 | 40 -> ()
                | _ -> mds.Add(MdNull)
            | BsSubBlock _ -> ()

    let private parseParamAttrGroupBlock
        (events: BsEvent[])
        (types: LlvmType[])
        (groups: Dictionary<int, int * LlvmParamAttr>) =
        let getTy (idx: int) = if idx >= 0 && idx < types.Length then types.[idx] else TyVoid
        for ev in events do
            match ev with
            | BsRecord(3, ops, _) when ops.Length >= 2 -> // PARAMATTR_GROUP_CODE_ENTRY
                let grpId = int ops.[0]
                let paramIdx = int (int32 (uint32 ops.[1]))
                let mutable byValTy : LlvmType option = None
                let mutable sretTy : LlvmType option = None
                let mutable k = 2
                while k < ops.Length do
                    let kind = int ops.[k]
                    k <- k + 1
                    match kind with
                    | 0 -> // Enum attr: [0, key]
                        if k < ops.Length then
                            let key = int ops.[k]
                            if key = 3 then byValTy <- Some TyVoid
                            elif key = 28 then sretTy <- Some TyVoid
                            k <- k + 1
                    | 1 -> // Int attr: [1, key, val]
                        k <- k + 2
                    | 3 -> // String attr: null-terminated
                        while k < ops.Length && ops.[k] <> 0UL do k <- k + 1
                        k <- k + 1
                    | 4 -> // String + value attr: two null-terminated strings
                        while k < ops.Length && ops.[k] <> 0UL do k <- k + 1
                        k <- k + 1
                        while k < ops.Length && ops.[k] <> 0UL do k <- k + 1
                        k <- k + 1
                    | 5 -> // Type attr (no explicit type): [5, key]
                        if k < ops.Length then
                            let key = int ops.[k]
                            if key = 3 then byValTy <- Some TyVoid
                            elif key = 28 then sretTy <- Some TyVoid
                            k <- k + 1
                    | 6 -> // Type attr (with explicit type): [6, key, tyIdx]
                        if k + 1 < ops.Length then
                            let key = int ops.[k]
                            let ty = getTy (int ops.[k + 1])
                            if key = 3 then byValTy <- Some ty
                            elif key = 28 then sretTy <- Some ty
                        k <- k + 2
                    | _ ->
                        // Unknown attr encoding (ConstantRange etc.): stop scanning this group safely
                        k <- ops.Length
                groups.[grpId] <- (paramIdx, { ByValTy = byValTy; SRetTy = sretTy })
            | _ -> ()

    let private parseParamAttrBlock
        (events: BsEvent[])
        (groups: Dictionary<int, int * LlvmParamAttr>)
        (attrLists: ResizeArray<Dictionary<int, LlvmParamAttr>>) =
        for ev in events do
            match ev with
            | BsRecord(2, ops, _) -> // PARAMATTR_CODE_ENTRY: [grpId0, grpId1, ...]
                let m = Dictionary<int, LlvmParamAttr>()
                for i = 0 to ops.Length - 1 do
                    let gid = int ops.[i]
                    match groups.TryGetValue gid with
                    | true, (pIdx, attr) when pIdx >= 1 ->
                        // Param indices in PARAMATTR_GROUP are 1-based for args (0 = return, -1 = func)
                        m.[pIdx - 1] <- attr
                    | _ -> ()
                attrLists.Add m
            | BsRecord(1, _, _) -> // PARAMATTR_CODE_ENTRY_OLD
                attrLists.Add(Dictionary<int, LlvmParamAttr>())
            | _ -> ()

    let private extractParamAttrs (attrLists: ResizeArray<Dictionary<int, LlvmParamAttr>>) (attrListIdx1: int) (argCount: int) : LlvmParamAttr[] =
        if attrListIdx1 <= 0 || attrListIdx1 > attrLists.Count || argCount <= 0 then [||]
        else
            let d = attrLists.[attrListIdx1 - 1]
            if d.Count = 0 then [||]
            else
                Array.init argCount (fun i ->
                    match d.TryGetValue i with
                    | true, a -> a
                    | _ -> LlvmAst.emptyParamAttr)

    let private resolveDebugFileIdx
        (mds: LlvmMetadata[])
        (fileIdxByMd: Dictionary<int, int>)
        (scopeMd0: int) : int =
        let mutable cur = scopeMd0
        let mutable depth = 0
        let mutable found = -1
        while found < 0 && depth < 16 && cur >= 0 && cur < mds.Length do
            match mds.[cur] with
            | MdFile _ ->
                match fileIdxByMd.TryGetValue cur with
                | true, fi -> found <- fi
                | _ -> depth <- 16
            | MdSubprogram(scopeMd, _, fileMd, _) ->
                match fileIdxByMd.TryGetValue fileMd with
                | true, fi -> found <- fi
                | _ -> cur <- scopeMd
            | MdLexicalBlock(scopeMd, fileMd, _) ->
                match fileIdxByMd.TryGetValue fileMd with
                | true, fi -> found <- fi
                | _ -> cur <- scopeMd
            | MdCompileUnit fileMd ->
                match fileIdxByMd.TryGetValue fileMd with
                | true, fi -> found <- fi
                | _ -> depth <- 16
            | MdLocation(_, _, scopeMd) ->
                cur <- scopeMd
            | _ -> depth <- 16
            depth <- depth + 1
        found

    // =========================================================================
    // 4. FUNCTION_BLOCK Decoder
    // =========================================================================

    let private parseFunctionBlock
        (fn: LlvmFunc)
        (events: BsEvent[])
        (version: int)
        (types: LlvmType[])
        (globals: LlvmGlobal[])
        (aliases: LlvmAlias[])
        (funcs: LlvmFunc[])
        (modValues: ResizeArray<LlvmValueDef>)
        (attrLists: ResizeArray<Dictionary<int, LlvmParamAttr>>)
        (mds: LlvmMetadata[])
        (fileIdxByMd: Dictionary<int, int>) =
        let getTy (idx: int) = if idx >= 0 && idx < types.Length then types.[idx] else TyVoid
        let values = ResizeArray<LlvmValueDef>(modValues.Count + fn.ParamTys.Length + 64)
        for i = 0 to modValues.Count - 1 do values.Add(modValues.[i])
        for i = 0 to fn.ParamTys.Length - 1 do values.Add(VParam(i, fn.ParamTys.[i]))

        let useRelativeIds = version >= 1
        let mutable nextValueId = values.Count

        let ensureValueSlot (id: int) (ty: LlvmType) =
            if id >= 0 then
                while values.Count <= id do
                    values.Add(VForward TyVoid)
                match values.[id] with
                | VForward TyVoid -> values.[id] <- VForward ty
                | _ -> ()

        let getValTy (id: int) : LlvmType =
            if id >= 0 && id < values.Count then LlvmAst.valueDefType values.[id] globals aliases funcs
            else TyVoid

        let mutable p = 0

        let readValAndTy (ops: uint64[]) : int * LlvmType =
            if p >= ops.Length then 0, TyVoid
            else
                let raw = ops.[p]
                p <- p + 1
                if useRelativeIds then
                    let rel = int32 (uint32 raw)
                    let id = nextValueId - rel
                    if rel <= 0 then
                        let ty =
                            if p < ops.Length then
                                let t = getTy (int ops.[p])
                                p <- p + 1
                                t
                            else TyVoid
                        ensureValueSlot id ty
                        id, ty
                    else
                        id, getValTy id
                else
                    let id = int raw
                    if id >= nextValueId then
                        let ty =
                            if p < ops.Length then
                                let t = getTy (int ops.[p])
                                p <- p + 1
                                t
                            else TyVoid
                        ensureValueSlot id ty
                        id, ty
                    else
                        id, getValTy id

        let readValWithKnownTy (ops: uint64[]) (expectedTy: LlvmType) : int =
            if p >= ops.Length then 0
            else
                let raw = ops.[p]
                p <- p + 1
                if useRelativeIds then
                    let rel = int32 (uint32 raw)
                    let id = nextValueId - rel
                    if rel <= 0 then ensureValueSlot id expectedTy
                    id
                else
                    let id = int raw
                    if id >= nextValueId then ensureValueSlot id expectedTy
                    id

        let assignInstrValue (ty: LlvmType) : int =
            let id = nextValueId
            nextValueId <- nextValueId + 1
            while values.Count <= id do values.Add(VForward TyVoid)
            values.[id] <- VInstr ty
            id

        let mutable numBlocks = 1
        let bbInstrs = ResizeArray<ResizeArray<LlvmInst>>()
        let bbTerms = ResizeArray<LlvmTerm>()
        let ensureBlocks (n: int) =
            let count = if n < 1 then 1 else n
            while bbInstrs.Count < count do
                bbInstrs.Add(ResizeArray<LlvmInst>())
                bbTerms.Add(TUnreachable)
        ensureBlocks 1

        let mutable curBB = 0
        let mutable totalInstrs = 0
        let mutable lastInst : LlvmInst option = None
        let mutable lastDebugLoc = LlvmAst.noDebugLoc

        let emitInst (resId: int) (resTy: LlvmType) (op: LlvmInstOp) =
            ensureBlocks (curBB + 1)
            let ins = { Index = totalInstrs; ResultValId = resId; ResultTy = resTy; Op = op; DebugLoc = LlvmAst.noDebugLoc }
            totalInstrs <- totalInstrs + 1
            bbInstrs.[curBB].Add(ins)
            lastInst <- Some ins

        let emitTerm (term: LlvmTerm) =
            ensureBlocks (curBB + 1)
            bbTerms.[curBB] <- term
            curBB <- curBB + 1
            lastInst <- None

        for ev in events do
            match ev with
            | BsSubBlock(subBid, subEvents) ->
                match subBid with
                | ConstantsBlockId ->
                    let before = values.Count
                    parseConstantsBlock subEvents types values
                    let added = values.Count - before
                    nextValueId <- nextValueId + added
                | ValueSymtabBlockId ->
                    for sev in subEvents do
                        match sev with
                        | BsRecord(1, sops, _) when sops.Length >= 2 ->
                            fn.ValueNames.[int sops.[0]] <- opsToAscii sops 1
                        | _ -> ()
                | _ -> ()
            | BsRecord(code, ops, _) ->
                match code with
                | 1 -> // FUNC_CODE_DECLAREBLOCKS
                    if ops.Length > 0 then
                        numBlocks <- int ops.[0]
                        ensureBlocks numBlocks
                | 2 -> // FUNC_CODE_INST_BINOP: [lhs, (lhsTy?), rhs, opcode, (flags?)]
                    p <- 0
                    let lhs, lty = readValAndTy ops
                    let rhs = readValWithKnownTy ops lty
                    let binOp = if p < ops.Length then int ops.[p] else 0
                    p <- p + 1
                    let flags = if p < ops.Length then int ops.[p] else 0
                    let resId = assignInstrValue lty
                    emitInst resId lty (IBinOp(binOp, lhs, rhs, flags))
                | 3 -> // FUNC_CODE_INST_CAST: [val, (srcTy?), dstTy, castOp]
                    p <- 0
                    let src, _ = readValAndTy ops
                    let dstTy = if p < ops.Length then getTy (int ops.[p]) else TyVoid
                    p <- p + 1
                    let castOp = if p < ops.Length then int ops.[p] else 0
                    let resId = assignInstrValue dstTy
                    emitInst resId dstTy (ICast(castOp, src, dstTy))
                | 4 | 30 -> // FUNC_CODE_INST_GEP_OLD / INBOUNDS_GEP_OLD (LLVM 3.7)
                    p <- 0
                    let basePtr, baseTy = readValAndTy ops
                    let elemTy = LlvmType.unwrapPtrPointee baseTy
                    let idxs = ResizeArray<int>()
                    while p < ops.Length do
                        let iv, _ = readValAndTy ops
                        idxs.Add(iv)
                    let mutable curT = elemTy
                    for k = 1 to idxs.Count - 1 do
                        match curT with
                        | TyArray(_, e) | TyVec(_, e) -> curT <- e
                        | TyStruct(_, _, fs) ->
                            let fi =
                                if idxs.[k] >= 0 && idxs.[k] < values.Count then
                                    match values.[idxs.[k]] with
                                    | VConst(CInt(_, v)) -> int v
                                    | _ -> 0
                                else 0
                            curT <- if fi >= 0 && fi < fs.Length then fs.[fi] else TyOpaque
                        | _ -> ()
                    let asp = match baseTy with TyPtr(_, a) -> a | _ -> 0
                    let resTy = TyPtr(Some curT, asp)
                    let resId = assignInstrValue resTy
                    emitInst resId resTy (IGep((code = 30), elemTy, basePtr, idxs.ToArray()))
                | 43 -> // FUNC_CODE_INST_GEP (LLVM 3.8+): [inbounds, srcElemTy, basePtr, idx0, ...]
                    if ops.Length >= 3 then
                        let inbounds = (ops.[0] &&& 1UL) <> 0UL
                        let elemTy = getTy (int ops.[1])
                        p <- 2
                        let basePtr, baseTy = readValAndTy ops
                        let idxs = ResizeArray<int>()
                        while p < ops.Length do
                            let iv, _ = readValAndTy ops
                            idxs.Add(iv)
                        let mutable curT = elemTy
                        for k = 1 to idxs.Count - 1 do
                            match curT with
                            | TyArray(_, e) | TyVec(_, e) -> curT <- e
                            | TyStruct(_, _, fs) ->
                                let fi =
                                    if idxs.[k] >= 0 && idxs.[k] < values.Count then
                                        match values.[idxs.[k]] with
                                        | VConst(CInt(_, v)) -> int v
                                        | _ -> 0
                                    else 0
                                curT <- if fi >= 0 && fi < fs.Length then fs.[fi] else TyOpaque
                            | _ -> ()
                        let asp = match baseTy with TyPtr(_, a) -> a | _ -> 0
                        let resTy = TyPtr(Some curT, asp)
                        let resId = assignInstrValue resTy
                        emitInst resId resTy (IGep(inbounds, elemTy, basePtr, idxs.ToArray()))
                | 5 -> // FUNC_CODE_INST_SELECT: [tVal, (ty?), fVal, cond(known i1)]
                    p <- 0
                    let tv, ty = readValAndTy ops
                    let fv = readValWithKnownTy ops ty
                    let cond = readValWithKnownTy ops (TyInt 1)
                    let resId = assignInstrValue ty
                    emitInst resId ty (ISelect(cond, tv, fv))
                | 29 -> // FUNC_CODE_INST_VSELECT: [tVal, (ty?), fVal, cond, (condTy?)]
                    p <- 0
                    let tv, ty = readValAndTy ops
                    let fv = readValWithKnownTy ops ty
                    let cond, _ = readValAndTy ops
                    let resId = assignInstrValue ty
                    emitInst resId ty (ISelect(cond, tv, fv))
                | 6 -> // FUNC_CODE_INST_EXTRACTELT: [vec, idx]
                    p <- 0
                    let vec, vty = readValAndTy ops
                    let idx, _ = readValAndTy ops
                    let ety = match vty with TyVec(_, e) -> e | _ -> vty
                    let resId = assignInstrValue ety
                    emitInst resId ety (IExtractElt(vec, idx))
                | 7 -> // FUNC_CODE_INST_INSERTELT: [vec, elt, idx]
                    p <- 0
                    let vec, vty = readValAndTy ops
                    let ety = match vty with TyVec(_, e) -> e | _ -> vty
                    let elt = readValWithKnownTy ops ety
                    let idx, _ = readValAndTy ops
                    let resId = assignInstrValue vty
                    emitInst resId vty (IInsertElt(vec, elt, idx))
                | 8 -> // FUNC_CODE_INST_SHUFFLEVEC: [v1, v2, mask]
                    p <- 0
                    let v1, vty = readValAndTy ops
                    let v2 = readValWithKnownTy ops vty
                    let maskVal, maskTy = readValAndTy ops
                    let ety = match vty with TyVec(_, e) -> e | _ -> vty
                    let outN = match maskTy with TyVec(n, _) -> n | _ -> 4
                    let resTy = TyVec(outN, ety)
                    let resId = assignInstrValue resTy
                    emitInst resId resTy (IShuffleVec(v1, v2, maskVal))
                | 9 | 28 -> // FUNC_CODE_INST_CMP / CMP2: [lhs, rhs, pred, (fmf?)]
                    p <- 0
                    let lhs, lty = readValAndTy ops
                    let rhs = readValWithKnownTy ops lty
                    let pred = if p < ops.Length then int ops.[p] else 0
                    let isFloat = LlvmType.isFloatOrFloatVec lty
                    let resTy =
                        match lty with
                        | TyVec(n, _) -> TyVec(n, TyInt 1)
                        | _ -> TyInt 1
                    let resId = assignInstrValue resTy
                    emitInst resId resTy (ICmp(isFloat, pred, lhs, rhs))
                | 10 -> // FUNC_CODE_INST_RET
                    if ops.Length = 0 then
                        emitTerm (TRet None)
                    else
                        p <- 0
                        let rv, _ = readValAndTy ops
                        emitTerm (TRet (Some rv))
                | 11 -> // FUNC_CODE_INST_BR
                    if ops.Length = 1 then
                        emitTerm (TBr (int ops.[0]))
                    elif ops.Length >= 3 then
                        let tBB = int ops.[0]
                        let fBB = int ops.[1]
                        p <- 2
                        let cond = readValWithKnownTy ops (TyInt 1)
                        emitTerm (TCondBr(cond, tBB, fBB))
                | 12 -> // FUNC_CODE_INST_SWITCH
                    if ops.Length >= 3 then
                        let rawOp0 = ops.[0]
                        let condTy = getTy (int (rawOp0 &&& 0xFFFFUL))
                        p <- 1
                        let condVal = readValWithKnownTy ops condTy
                        let defaultBB = int ops.[p]
                        p <- p + 1
                        let cases = ResizeArray<int64 * int>()
                        // Standard LLVM switch encoding: pairs of (constValId, targetBB)
                        // Note: case constValIds are absolute value IDs in LLVM bitcode!
                        while p + 1 < ops.Length do
                            let cValId = int ops.[p]
                            let tgtBB = int ops.[p + 1]
                            p <- p + 2
                            let cv =
                                if cValId >= 0 && cValId < values.Count then
                                    match values.[cValId] with
                                    | VConst(CInt(_, v)) -> v
                                    | VConst(CZero _) -> 0L
                                    | _ -> int64 cValId
                                else int64 cValId
                            cases.Add(cv, tgtBB)
                        emitTerm (TSwitch(condVal, defaultBB, cases.ToArray()))
                | 13 -> // FUNC_CODE_INST_INVOKE: [attr, ccInfo, normalBB, unwindBB, (fnty?), callee, args...]
                    if ops.Length >= 5 then
                        let attrListIdx = int ops.[0]
                        p <- 1
                        let ccInfo = ops.[p]
                        p <- p + 1
                        let normalBB = int ops.[p]
                        p <- p + 1
                        let unwindBB = int ops.[p]
                        p <- p + 1
                        let explicitFnTy =
                            if (ccInfo &&& (1UL <<< 13)) <> 0UL && p < ops.Length then
                                let t = getTy (int ops.[p])
                                p <- p + 1
                                Some t
                            else None
                        let calleeVal, calleeTy = readValAndTy ops
                        let resolvedFnTy =
                            match explicitFnTy with
                            | Some (TyFunc _ as ft) -> Some ft
                            | _ ->
                                match LlvmType.unwrapPtrPointee calleeTy with
                                | TyFunc _ as ft -> Some ft
                                | _ -> None
                        let paramTys =
                            match resolvedFnTy with
                            | Some (TyFunc(_, pts, _)) -> pts
                            | _ -> [||]
                        let args = ResizeArray<int>()
                        let mutable ai = 0
                        while p < ops.Length do
                            if ai < paramTys.Length then
                                match paramTys.[ai] with
                                | TyMetadata ->
                                    args.Add(int ops.[p])
                                    p <- p + 1
                                | pt ->
                                    args.Add(readValWithKnownTy ops pt)
                            else
                                let av, _ = readValAndTy ops
                                args.Add(av)
                            ai <- ai + 1
                        let retTy =
                            match resolvedFnTy with
                            | Some (TyFunc(rt, _, _)) -> rt
                            | _ -> TyVoid
                        let resId =
                            match retTy with
                            | TyVoid -> -1
                            | _ -> assignInstrValue retTy
                        let argArr = args.ToArray()
                        let callAttrs = extractParamAttrs attrLists attrListIdx argArr.Length
                        emitTerm (TInvoke(calleeVal, resolvedFnTy, argArr, callAttrs, resId, retTy, normalBB, unwindBB))
                | 15 | 39 -> // FUNC_CODE_INST_UNREACHABLE (15) / RESUME (39)
                    emitTerm TUnreachable
                | 31 -> // FUNC_CODE_INST_INDIRECTBR: [opty, addrVal, destBB0, destBB1, ...]
                    if ops.Length >= 2 then
                        let addrTy = getTy (int ops.[0])
                        p <- 1
                        let addrVal = readValWithKnownTy ops addrTy
                        let dests = ResizeArray<int>()
                        while p < ops.Length do
                            dests.Add(int ops.[p])
                            p <- p + 1
                        emitTerm (TIndirectBr(addrVal, dests.ToArray()))
                | 16 -> // FUNC_CODE_INST_PHI: [ty, (val_signed_rel, bb)...]
                    if ops.Length >= 1 then
                        let ty = getTy (int ops.[0])
                        let pairCnt = (ops.Length - 1) / 2
                        let inc = Array.zeroCreate<int * int> pairCnt
                        for k = 0 to pairCnt - 1 do
                            let rawVal = ops.[1 + k * 2]
                            let bb = int ops.[2 + k * 2]
                            let vid =
                                if useRelativeIds then
                                    let delta = int (decodeSignRotated rawVal)
                                    nextValueId - delta
                                else
                                    int rawVal
                            if vid >= nextValueId then ensureValueSlot vid ty
                            inc.[k] <- (vid, bb)
                        let resId = assignInstrValue ty
                        emitInst resId ty (IPhi(ty, inc))
                | 19 -> // FUNC_CODE_INST_ALLOCA: [ty, sizeTy, sizeVal(abs), alignFlags]
                    if ops.Length >= 4 then
                        let rawTy = getTy (int ops.[0])
                        let sizeValId = int ops.[2]
                        let alignFlags = ops.[3]
                        let explicitType = (alignFlags &&& ((1UL <<< 5) ||| (1UL <<< 6))) <> 0UL
                        let elemTy = if explicitType then rawTy else LlvmType.unwrapPtrPointee rawTy
                        let resTy = TyPtr(Some elemTy, 0)
                        // Align encoding: low 5 bits (0..4) + optional high bits (8..10)
                        let alignEnc = (alignFlags &&& 0x1FUL) ||| ((alignFlags >>> 3) &&& 0xE0UL)
                        let align = decodeAlign alignEnc
                        // Check whether countVal is a constant 1 (standard fixed alloca)
                        let countOpt =
                            if sizeValId >= 0 && sizeValId < values.Count then
                                match values.[sizeValId] with
                                | VConst(CInt(_, 1L)) -> None
                                | _ -> Some sizeValId
                            else None
                        let resId = assignInstrValue resTy
                        emitInst resId resTy (IAlloca(elemTy, countOpt, align))
                | 20 | 41 -> // FUNC_CODE_INST_LOAD (20) / LOADATOMIC (41)
                    p <- 0
                    let ptrVal, ptrTy = readValAndTy ops
                    let isAtomic = (code = 41)
                    let minTrailing = if isAtomic then 4 else 2
                    let resTy =
                        if ops.Length - p > minTrailing then
                            let t = getTy (int ops.[p])
                            p <- p + 1
                            t
                        else
                            LlvmType.unwrapPtrPointee ptrTy
                    let alignEnc = if p < ops.Length then ops.[p] else 0UL
                    p <- p + 1
                    let isVol = p < ops.Length && ops.[p] <> 0UL
                    p <- p + 1
                    let atomicOrder =
                        if isAtomic then
                            if p < ops.Length then int ops.[p] else 6
                        else 0
                    let resId = assignInstrValue resTy
                    emitInst resId resTy (ILoad(ptrVal, resTy, decodeAlign alignEnc, isVol || isAtomic, atomicOrder))
                | 23 -> // FUNC_CODE_INST_VAARG: [valistTy, valistVal, resTy]
                    if ops.Length >= 3 then
                        let vaListTy = getTy (int ops.[0])
                        p <- 1
                        let vaListVal = readValWithKnownTy ops vaListTy
                        let resTy = if p < ops.Length then getTy (int ops.[p]) else TyInt 64
                        let resId = assignInstrValue resTy
                        emitInst resId resTy (IVaArg(vaListVal, resTy))
                | 24 | 44 | 42 | 45 -> // STORE_OLD (24) / STORE (44) / STOREATOMIC_OLD (42) / STOREATOMIC (45)
                    p <- 0
                    let ptrVal, ptrTy = readValAndTy ops
                    let isAtomic = (code = 42 || code = 45)
                    let valId =
                        if code = 44 || code = 45 then
                            let v, _ = readValAndTy ops
                            v
                        else
                            readValWithKnownTy ops (LlvmType.unwrapPtrPointee ptrTy)
                    let alignEnc = if p < ops.Length then ops.[p] else 0UL
                    p <- p + 1
                    let isVol = p < ops.Length && ops.[p] <> 0UL
                    p <- p + 1
                    let atomicOrder =
                        if isAtomic then
                            if p < ops.Length then int ops.[p] else 6
                        else 0
                    emitInst -1 TyVoid (IStore(ptrVal, valId, decodeAlign alignEnc, isVol || isAtomic, atomicOrder))
                | 26 -> // FUNC_CODE_INST_EXTRACTVAL: [agg, idx0, ...]
                    p <- 0
                    let agg, aggTy = readValAndTy ops
                    let idxs = Array.init (ops.Length - p) (fun k -> int ops.[p + k])
                    let mutable curT = aggTy
                    for idx in idxs do
                        match curT with
                        | TyStruct(_, _, fs) -> curT <- if idx >= 0 && idx < fs.Length then fs.[idx] else TyOpaque
                        | TyArray(_, e) | TyVec(_, e) -> curT <- e
                        | _ -> ()
                    let resId = assignInstrValue curT
                    emitInst resId curT (IExtractVal(agg, idxs))
                | 27 -> // FUNC_CODE_INST_INSERTVAL: [agg, elt, idx0, ...]
                    p <- 0
                    let agg, aggTy = readValAndTy ops
                    let elt, _ = readValAndTy ops
                    let idxs = Array.init (ops.Length - p) (fun k -> int ops.[p + k])
                    let resId = assignInstrValue aggTy
                    emitInst resId aggTy (IInsertVal(agg, elt, idxs))
                | 33 -> // FUNC_CODE_DEBUG_LOC_AGAIN
                    match lastInst with
                    | Some ins when lastDebugLoc.Line > 0 -> ins.DebugLoc <- lastDebugLoc
                    | _ -> ()
                | 34 -> // FUNC_CODE_INST_CALL
                    if ops.Length >= 3 then
                        let attrListIdx = int ops.[0]
                        p <- 1
                        let ccInfo = ops.[p]
                        p <- p + 1
                        // Bit 17 = hasFastMathFlags (precedes explicit fnTy!)
                        if (ccInfo &&& (1UL <<< 17)) <> 0UL && p < ops.Length then
                            p <- p + 1
                        let explicitFnTy =
                            if (ccInfo &&& (1UL <<< 15)) <> 0UL && p < ops.Length then
                                let t = getTy (int ops.[p])
                                p <- p + 1
                                Some t
                            else None
                        let calleeVal, calleeTy = readValAndTy ops
                        let resolvedFnTy =
                            match explicitFnTy with
                            | Some (TyFunc _ as ft) -> Some ft
                            | _ ->
                                match LlvmType.unwrapPtrPointee calleeTy with
                                | TyFunc _ as ft -> Some ft
                                | _ -> None
                        let paramTys =
                            match resolvedFnTy with
                            | Some (TyFunc(_, pts, _)) -> pts
                            | _ -> [||]
                        let args = ResizeArray<int>()
                        let mutable ai = 0
                        while p < ops.Length do
                            if ai < paramTys.Length then
                                match paramTys.[ai] with
                                | TyMetadata ->
                                    args.Add(int ops.[p])
                                    p <- p + 1
                                | pt ->
                                    args.Add(readValWithKnownTy ops pt)
                            else
                                let av, _ = readValAndTy ops
                                args.Add(av)
                            ai <- ai + 1
                        let retTy =
                            match resolvedFnTy with
                            | Some (TyFunc(rt, _, _)) -> rt
                            | _ -> TyVoid
                        let resId =
                            match retTy with
                            | TyVoid -> -1
                            | _ -> assignInstrValue retTy
                        let argArr = args.ToArray()
                        let callAttrs = extractParamAttrs attrLists attrListIdx argArr.Length
                        emitInst resId retTy (ICall(calleeVal, resolvedFnTy, argArr, callAttrs))
                | 35 -> // FUNC_CODE_DEBUG_LOC: [line, col, scope(+1), inlinedAt(+1), ...]
                    if ops.Length >= 3 then
                        let line = int ops.[0]
                        let col = int ops.[1]
                        let scopeMd = int ops.[2] - 1
                        let fIdx = resolveDebugFileIdx mds fileIdxByMd scopeMd
                        let loc = { FileIdx = (if fIdx >= 0 then fIdx else 0); Line = line; Column = col }
                        lastDebugLoc <- loc
                        match lastInst with
                        | Some ins when line > 0 -> ins.DebugLoc <- loc
                        | _ -> ()
                | 36 -> // FUNC_CODE_INST_FENCE: [ordering, syncScope]
                    let order = if ops.Length > 0 then int ops.[0] else 6
                    emitInst -1 TyVoid (IFence order)
                | 38 | 52 | 59 -> // ATOMICRMW_OLD (38) / ATOMICRMW_OLD2 (52) / ATOMICRMW (59, LLVM 11-18)
                    p <- 0
                    let ptrVal, ptrTy = readValAndTy ops
                    let valId, valTy =
                        if code = 52 || code = 59 then readValAndTy ops
                        else
                            let et = LlvmType.unwrapPtrPointee ptrTy
                            readValWithKnownTy ops et, et
                    let binOp = if p < ops.Length then int ops.[p] else RmwAdd
                    p <- p + 1
                    // next ops: isVol, ordering, syncScope, (align?)
                    if p < ops.Length then p <- p + 1 // skip isVol
                    let order = if p < ops.Length then int ops.[p] else 6
                    let resId = assignInstrValue valTy
                    emitInst resId valTy (IAtomicRmw(binOp, ptrVal, valId, order))
                | 37 | 46 -> // CMPXCHG_OLD (37) / CMPXCHG (46)
                    p <- 0
                    let ptrVal, ptrTy = readValAndTy ops
                    let cmpVal, valTy =
                        if code = 46 then readValAndTy ops
                        else
                            let et = LlvmType.unwrapPtrPointee ptrTy
                            readValWithKnownTy ops et, et
                    let newVal = readValWithKnownTy ops valTy
                    if p < ops.Length then p <- p + 1 // skip isVol
                    let succOrder = if p < ops.Length then int ops.[p] else 6
                    p <- p + 1
                    if p < ops.Length then p <- p + 1 // skip syncScope
                    let failOrder = if p < ops.Length then int ops.[p] else succOrder
                    p <- p + 1
                    let isWeak = p < ops.Length && ops.[p] <> 0UL
                    let resTy = TyStruct("", false, [| valTy; TyInt 1 |])
                    let resId = assignInstrValue resTy
                    emitInst resId resTy (ICmpXchg(ptrVal, cmpVal, newVal, succOrder, failOrder, isWeak))
                | 40 | 47 -> // FUNC_CODE_INST_LANDINGPAD_OLD (40) / LANDINGPAD (47): allocate value slot so subsequent IDs stay aligned!
                    if ops.Length >= 1 then
                        let lpTy = getTy (int ops.[0])
                        ignore (assignInstrValue lpTy)
                | 56 -> // FUNC_CODE_INST_UNOP: [val, opcode, (fmf?)]
                    p <- 0
                    let src, sty = readValAndTy ops
                    let uop = if p < ops.Length then int ops.[p] else 0
                    p <- p + 1
                    let flags = if p < ops.Length then int ops.[p] else 0
                    let resId = assignInstrValue sty
                    emitInst resId sty (IUnOp(uop, src, flags))
                | 58 -> // FUNC_CODE_INST_FREEZE: [val, (ty?)]
                    p <- 0
                    let src, sty = readValAndTy ops
                    let resId = assignInstrValue sty
                    emitInst resId sty (IFreeze src)
                | _ -> ()

        let finalCount =
            if bbInstrs.Count > numBlocks && bbInstrs.[bbInstrs.Count - 1].Count = 0 then numBlocks
            else bbInstrs.Count
        fn.Blocks <- Array.init finalCount (fun i -> { Index = i; Instrs = bbInstrs.[i].ToArray(); Term = bbTerms.[i] })
        fn.Values <- values.ToArray()
        fn.TotalInstrs <- totalInstrs

    // =========================================================================
    // 5. MODULE_BLOCK Top-Level Decoder
    // =========================================================================

    let parseBitcodeSlice (bytes: byte[]) (offset: int) (length: int) : Result<LlvmModule, string> =
        match parseBitstream bytes offset length with
        | Error e -> Error e
        | Ok topEvents ->
            let mutable strtab : byte[] = [||]
            let mutable ident = ""
            let mutable modEvents : BsEvent[] option = None

            for ev in topEvents do
                match ev with
                | BsSubBlock(IdentificationBlockId, sev) ->
                    for e in sev do
                        match e with
                        | BsRecord(1, ops, _) -> ident <- opsToAscii ops 0
                        | _ -> ()
                | BsSubBlock(StrtabBlockId, sev) ->
                    for e in sev do
                        match e with
                        | BsRecord(_, _, Some blob) -> strtab <- blob
                        | _ -> ()
                | BsSubBlock(ModuleBlockId, sev) ->
                    modEvents <- Some sev
                | _ -> ()

            match modEvents with
            | None -> Error "LLVM bitcode missing MODULE_BLOCK"
            | Some events ->
                let mutable version = 0
                let mutable triple = ""
                let mutable dataLayout = ""
                let mutable types : LlvmType[] = [||]
                let mutable sourceFilename = ""
                let sections = ResizeArray<string>()
                let globals = ResizeArray<LlvmGlobal>()
                let aliases = ResizeArray<LlvmAlias>()
                let funcs = ResizeArray<LlvmFunc>()
                let modValues = ResizeArray<LlvmValueDef>()
                let mds = ResizeArray<LlvmMetadata>()
                let namedMds = Dictionary<string, int[]>()
                let paramAttrGroups = Dictionary<int, int * LlvmParamAttr>()
                let paramAttrLists = ResizeArray<Dictionary<int, LlvmParamAttr>>()
                let funcAttrIndices = ResizeArray<int>()
                let funcBodies = ResizeArray<BsEvent[]>()
                let valueSymtab = Dictionary<int, string>()

                let getTy (idx: int) = if idx >= 0 && idx < types.Length then types.[idx] else TyVoid
                let getSection (idx: int) =
                    if idx > 0 && idx <= sections.Count then sections.[idx - 1] else ""

                for ev in events do
                    match ev with
                    | BsRecord(code, ops, _) ->
                        match code with
                        | 1 when ops.Length > 0 -> version <- int ops.[0]
                        | 2 -> triple <- opsToAscii ops 0
                        | 3 -> dataLayout <- opsToAscii ops 0
                        | 5 -> sections.Add(opsToAscii ops 0) // MODULE_CODE_SECTIONNAME
                        | 16 -> sourceFilename <- opsToAscii ops 0 // MODULE_CODE_SOURCE_FILENAME
                        | 7 -> // MODULE_CODE_GLOBALVAR
                            let mutable p = 0
                            let name =
                                if version >= 2 && ops.Length >= 2 then
                                    let s = bytesToAscii strtab (int ops.[0]) (int ops.[1])
                                    p <- 2
                                    s
                                else ""
                            let rawTy = if p < ops.Length then getTy (int ops.[p]) else TyVoid
                            p <- p + 1
                            let flags = if p < ops.Length then ops.[p] else 0UL
                            p <- p + 1
                            let initId = if p < ops.Length then int ops.[p] - 1 else -1
                            p <- p + 1
                            let linkage = if p < ops.Length then int ops.[p] else 0
                            p <- p + 1
                            let alignEnc = if p < ops.Length then ops.[p] else 0UL
                            p <- p + 1
                            let secIdx = if p < ops.Length then int ops.[p] else 0
                            p <- p + 1
                            let _visibility = if p < ops.Length then int ops.[p] else 0
                            p <- p + 1
                            let tlsMode = if p < ops.Length then int ops.[p] else 0
                            let isConst = (flags &&& 1UL) <> 0UL
                            let explicitType = (flags &&& 2UL) <> 0UL
                            let addrSpace = int (flags >>> 2)
                            let valTy = if explicitType then rawTy else LlvmType.unwrapPtrPointee rawTy
                            let vid = modValues.Count
                            let gi = globals.Count
                            globals.Add
                                { ValueId = vid
                                  Name = name
                                  ValueTy = valTy
                                  AddrSpace = addrSpace
                                  IsConst = isConst
                                  InitValId = initId
                                  Align = decodeAlign alignEnc
                                  Linkage = linkage
                                  Section = getSection secIdx
                                  ThreadLocalMode = tlsMode }
                            modValues.Add(VGlobal gi)
                        | 8 -> // MODULE_CODE_FUNCTION
                            let mutable p = 0
                            let name =
                                if version >= 2 && ops.Length >= 2 then
                                    let s = bytesToAscii strtab (int ops.[0]) (int ops.[1])
                                    p <- 2
                                    s
                                else ""
                            let rawTy = if p < ops.Length then getTy (int ops.[p]) else TyVoid
                            p <- p + 1
                            let _cc = if p < ops.Length then int ops.[p] else 0
                            p <- p + 1
                            let isProto = p < ops.Length && ops.[p] <> 0UL
                            p <- p + 1
                            let linkage = if p < ops.Length then int ops.[p] else 0
                            p <- p + 1
                            let paramAttrIdx = if p < ops.Length then int ops.[p] else 0
                            let retTy, paramTys, isVarArg =
                                match LlvmType.unwrapPtrPointee rawTy with
                                | TyFunc(rt, pts, va) -> rt, pts, va
                                | _ -> TyVoid, [||], false
                            let vid = modValues.Count
                            let fi = funcs.Count
                            funcAttrIndices.Add paramAttrIdx
                            funcs.Add
                                { ValueId = vid
                                  Name = name
                                  RetTy = retTy
                                  ParamTys = paramTys
                                  ParamAttrs = [||]
                                  IsVarArg = isVarArg
                                  IsProto = isProto
                                  Linkage = linkage
                                  Blocks = [||]
                                  Values = [||]
                                  ValueNames = Dictionary<int, string>()
                                  TotalInstrs = 0 }
                            modValues.Add(VFunc fi)
                        | 9 | 14 | 15 -> // MODULE_CODE_ALIAS_OLD (9) / ALIAS (14) / IFUNC (15)
                            // Critical: every alias/ifunc allocates a module ValueId!
                            let mutable p = 0
                            let name =
                                if version >= 2 && ops.Length >= 2 then
                                    let s = bytesToAscii strtab (int ops.[0]) (int ops.[1])
                                    p <- 2
                                    s
                                else ""
                            let rawTy = if p < ops.Length then getTy (int ops.[p]) else TyVoid
                            p <- p + 1
                            let addrSpace =
                                if code = 14 || code = 15 then
                                    let asp = if p < ops.Length then int ops.[p] else 0
                                    p <- p + 1
                                    asp
                                else 0
                            let aliaseeValId = if p < ops.Length then int ops.[p] else -1
                            let vid = modValues.Count
                            let ai = aliases.Count
                            aliases.Add
                                { ValueId = vid
                                  Name = name
                                  ValueTy = LlvmType.unwrapPtrPointee rawTy
                                  AddrSpace = addrSpace
                                  AliaseeValId = aliaseeValId }
                            modValues.Add(VAlias ai)
                        | _ -> ()
                    | BsSubBlock(subBid, subEvents) ->
                        match subBid with
                        | TypeBlockNewId ->
                            types <- parseTypeBlock subEvents
                        | ParamAttrGroupBlockId ->
                            parseParamAttrGroupBlock subEvents types paramAttrGroups
                        | ParamAttrBlockId ->
                            parseParamAttrBlock subEvents paramAttrGroups paramAttrLists
                        | ConstantsBlockId ->
                            parseConstantsBlock subEvents types modValues
                        | MetadataBlockId ->
                            parseMetadataBlock subEvents types mds namedMds
                        | ValueSymtabBlockId ->
                            for sev in subEvents do
                                match sev with
                                | BsRecord(1, sops, _) when sops.Length >= 2 ->
                                    valueSymtab.[int sops.[0]] <- opsToAscii sops 1
                                | BsRecord(3, sops, _) when sops.Length >= 3 ->
                                    valueSymtab.[int sops.[0]] <- opsToAscii sops 2
                                | _ -> ()
                        | FunctionBlockId ->
                            funcBodies.Add(subEvents)
                        | _ -> ()

                // Apply VALUE_SYMTAB names (LLVM 3.7 / DXIL)
                for i = 0 to globals.Count - 1 do
                    if globals.[i].Name.Length = 0 then
                        match valueSymtab.TryGetValue globals.[i].ValueId with
                        | true, n -> globals.[i].Name <- n
                        | _ -> ()
                for i = 0 to aliases.Count - 1 do
                    if aliases.[i].Name.Length = 0 then
                        match valueSymtab.TryGetValue aliases.[i].ValueId with
                        | true, n -> aliases.[i].Name <- n
                        | _ -> ()
                for i = 0 to funcs.Count - 1 do
                    if funcs.[i].Name.Length = 0 then
                        match valueSymtab.TryGetValue funcs.[i].ValueId with
                        | true, n -> funcs.[i].Name <- n
                        | _ -> ()

                // Resolve DIFile metadata entries into deduplicated SourceFiles table
                let mdsArr = mds.ToArray()
                let sourceFiles = ResizeArray<string>()
                let fileIdxByMd = Dictionary<int, int>()
                let filePathToIdx = Dictionary<string, int>()
                let getMdStr (id: int) : string =
                    if id >= 0 && id < mdsArr.Length then
                        match mdsArr.[id] with
                        | MdString s -> s
                        | _ -> ""
                    else ""
                for mi = 0 to mdsArr.Length - 1 do
                    match mdsArr.[mi] with
                    | MdFile(fnMd, dirMd) ->
                        let fnStr = getMdStr fnMd
                        let dirStr = getMdStr dirMd
                        let fullPath =
                            if fnStr.Length = 0 then ""
                            elif fnStr.[0] = '/' || dirStr.Length = 0 then fnStr
                            elif dirStr.[dirStr.Length - 1] = '/' then dirStr + fnStr
                            else dirStr + "/" + fnStr
                        if fullPath.Length > 0 then
                            let fidx =
                                match filePathToIdx.TryGetValue fullPath with
                                | true, idx -> idx
                                | _ ->
                                    let idx = sourceFiles.Count
                                    sourceFiles.Add fullPath
                                    filePathToIdx.[fullPath] <- idx
                                    idx
                            fileIdxByMd.[mi] <- fidx
                    | _ -> ()
                if sourceFiles.Count = 0 && sourceFilename.Length > 0 then
                    sourceFiles.Add sourceFilename

                // Populate function ParamAttrs from PARAMATTR_BLOCK
                let globalsArr = globals.ToArray()
                let aliasesArr = aliases.ToArray()
                let funcsArr =
                    Array.init funcs.Count (fun i ->
                        let f = funcs.[i]
                        let pa = extractParamAttrs paramAttrLists funcAttrIndices.[i] f.ParamTys.Length
                        { f with ParamAttrs = pa })

                let mutable bodyIdx = 0
                for i = 0 to funcsArr.Length - 1 do
                    if not funcsArr.[i].IsProto && bodyIdx < funcBodies.Count then
                        parseFunctionBlock funcsArr.[i] funcBodies.[bodyIdx] version types globalsArr aliasesArr funcsArr modValues paramAttrLists mdsArr fileIdxByMd
                        bodyIdx <- bodyIdx + 1

                Ok
                    { Version = version
                      Triple = triple
                      DataLayout = dataLayout
                      Ident = ident
                      Types = types
                      Globals = globalsArr
                      Aliases = aliasesArr
                      Functions = funcsArr
                      ModuleValues = modValues.ToArray()
                      Metadata = mdsArr
                      NamedMetadata = namedMds
                      SourceFiles = sourceFiles.ToArray() }

    let parseBitcode (bytes: byte[]) : Result<LlvmModule, string> =
        parseBitcodeSlice bytes 0 bytes.Length

    // =========================================================================
    // 6. Container Slice Extractors (Apple Metal .metallib & D3D12 DXBC/DXIL)
    // =========================================================================

    let private asciiTag4 (b: byte[]) (off: int) : string =
        if off < 0 || off + 4 > b.Length then ""
        else String([| char b.[off]; char b.[off + 1]; char b.[off + 2]; char b.[off + 3] |])

    let private parseMtlbSlices (bytes: byte[]) (baseOff: int) (totalLen: int) : Result<(int * int)[], string> =
        if totalLen < 88 || asciiTag4 bytes baseOff <> "MTLB" then
            Error "Invalid MTLB header"
        else
            let funcListOff = int (readU64LE bytes (baseOff + 24))
            let bitcodeOff = int (readU64LE bytes (baseOff + 72))
            let bitcodeSize = int (readU64LE bytes (baseOff + 80))
            if bitcodeOff < 0 || bitcodeSize <= 0 || baseOff + bitcodeOff + bitcodeSize > bytes.Length then
                Error "MTLB bitcode section out of bounds"
            else
                let slices = ResizeArray<int * int>()
                let flStart = baseOff + funcListOff
                if funcListOff >= 88 && flStart + 4 <= bytes.Length then
                    let funcCount = int (readU32LE bytes flStart)
                    let mutable pos = flStart + 4
                    let flLimit = baseOff + bitcodeOff
                    for _ = 0 to funcCount - 1 do
                        if pos + 4 <= flLimit then
                            let entrySize = int (readU32LE bytes pos)
                            let entryEnd = if pos + entrySize <= flLimit then pos + entrySize else flLimit
                            let mutable p = pos + 4
                            let mutable bcRelOff = 0
                            let mutable bcSliceSz = 0
                            let mutable inEntry = true
                            while inEntry && p + 4 <= entryEnd do
                                let tag = asciiTag4 bytes p
                                p <- p + 4
                                if tag = "ENDT" then
                                    inEntry <- false
                                elif p + 2 <= entryEnd then
                                    let tlen = int (readU16LE bytes p)
                                    p <- p + 2
                                    if p + tlen <= entryEnd then
                                        match tag with
                                        | "OFFT" when tlen >= 24 -> bcRelOff <- int (readU64LE bytes (p + 16))
                                        | "MDSZ" when tlen >= 8 -> bcSliceSz <- int (readU64LE bytes p)
                                        | _ -> ()
                                    p <- p + tlen
                                else
                                    inEntry <- false
                            if bcSliceSz > 0 && baseOff + bitcodeOff + bcRelOff + bcSliceSz <= bytes.Length then
                                slices.Add(baseOff + bitcodeOff + bcRelOff, bcSliceSz)
                            pos <- if entrySize > 4 then pos + entrySize else entryEnd
                if slices.Count > 0 then Ok (slices.ToArray())
                else Ok [| (baseOff + bitcodeOff, bitcodeSize) |]

    /// Extract LLVM bitcode (offset, length) slices from an Apple Metal `.metallib`
    /// (single MTLB or Universal Fat Mach-O container) or raw bitcode/wrapper buffer.
    let extractMetallibBitcodeSlices (bytes: byte[]) : Result<(int * int)[], string> =
        if bytes.Length < 4 then
            Error "Metallib input too short"
        elif readU32BE bytes 0 = 0xCBFEBABEu && bytes.Length >= 28 then
            let nArch = int (readU32BE bytes 4)
            let mutable found : Result<(int * int)[], string> option = None
            let mutable i = 0
            while found.IsNone && i < nArch && 8 + (i + 1) * 20 <= bytes.Length do
                let sliceOff = int (readU32BE bytes (8 + i * 20 + 8))
                let sliceSz = int (readU32BE bytes (8 + i * 20 + 12))
                if sliceOff >= 0 && sliceSz >= 88 && sliceOff + sliceSz <= bytes.Length && asciiTag4 bytes sliceOff = "MTLB" then
                    found <- Some (parseMtlbSlices bytes sliceOff sliceSz)
                i <- i + 1
            match found with
            | Some r -> r
            | None -> Error "Universal Metal library contains no valid MTLB slice"
        elif asciiTag4 bytes 0 = "MTLB" then
            parseMtlbSlices bytes 0 bytes.Length
        else
            Ok [| (0, bytes.Length) |]

    /// Extract the LLVM 3.7 DXIL bitcode (offset, length) slice from a D3D12 DXBC container.
    let extractDxbcDxilSlice (bytes: byte[]) : Result<int * int, string> =
        if bytes.Length < 32 || asciiTag4 bytes 0 <> "DXBC" then
            Error "Not a DXBC container"
        else
            let chunkCount = int (readU32LE bytes 28)
            let mutable found : (int * int) option = None
            let mutable i = 0
            while found.IsNone && i < chunkCount && 32 + (i + 1) * 4 <= bytes.Length do
                let chunkOff = int (readU32LE bytes (32 + i * 4))
                if chunkOff >= 32 && chunkOff + 8 <= bytes.Length then
                    let tag = asciiTag4 bytes chunkOff
                    let chunkLen = int (readU32LE bytes (chunkOff + 4))
                    if (tag = "DXIL" || tag = "ILDB") && chunkLen >= 24 && chunkOff + 8 + chunkLen <= bytes.Length then
                        let bcRel = int (readU32LE bytes (chunkOff + 8 + 16))
                        let bcLen = int (readU32LE bytes (chunkOff + 8 + 20))
                        let bcStart = chunkOff + 8 + 8 + bcRel
                        if bcLen >= 4 && bcStart >= 0 && bcStart + bcLen <= bytes.Length then
                            found <- Some (bcStart, bcLen)
                i <- i + 1
            match found with
            | Some s -> Ok s
            | None -> Error "DXBC container missing DXIL chunk"
