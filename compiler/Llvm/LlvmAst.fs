namespace Rbt.Compiler.Llvm

// =============================================================================
// Rbt.Compiler.Llvm.LlvmAst — Freestanding Pure-F# LLVM IR AST & Layout Engine
// =============================================================================
// 100% #if RBT clean (zero BCL-only deps, zero reflection, zero System.IO).
// Shared by:
//   - rbt-compiler (C / C++ / Rust -> LLVM .bc -> Rbt.Compiler.Core -> Native)
//   - rbt-gpu (DXIL SM 6.x & Apple Metal AIR 2.x -> Gpu.Ir)
// =============================================================================

open System
open System.Collections.Generic

module LlvmCompat =
    let inline readU16LE (b: byte[]) (off: int) : uint16 =
        uint16 b.[off] ||| (uint16 b.[off + 1] <<< 8)

    let inline readU32LE (b: byte[]) (off: int) : uint32 =
        uint32 b.[off]
        ||| (uint32 b.[off + 1] <<< 8)
        ||| (uint32 b.[off + 2] <<< 16)
        ||| (uint32 b.[off + 3] <<< 24)

    let inline readU32BE (b: byte[]) (off: int) : uint32 =
        (uint32 b.[off] <<< 24)
        ||| (uint32 b.[off + 1] <<< 16)
        ||| (uint32 b.[off + 2] <<< 8)
        ||| uint32 b.[off + 3]

    let inline readU64LE (b: byte[]) (off: int) : uint64 =
        uint64 (readU32LE b off) ||| (uint64 (readU32LE b (off + 4)) <<< 32)

    let inline writeU16LE (b: byte[]) (off: int) (v: uint16) =
        b.[off] <- byte (v &&& 0xFFus)
        b.[off + 1] <- byte ((v >>> 8) &&& 0xFFus)

    let inline writeU32LE (b: byte[]) (off: int) (v: uint32) =
        b.[off] <- byte (v &&& 0xFFu)
        b.[off + 1] <- byte ((v >>> 8) &&& 0xFFu)
        b.[off + 2] <- byte ((v >>> 16) &&& 0xFFu)
        b.[off + 3] <- byte ((v >>> 24) &&& 0xFFu)

    let inline writeU64LE (b: byte[]) (off: int) (v: uint64) =
        writeU32LE b off (uint32 v)
        writeU32LE b (off + 4) (uint32 (v >>> 32))

    let doubleToUInt64Bits (x: float) : uint64 =
        uint64 (BitConverter.DoubleToInt64Bits x)

    let uint64BitsToDouble (bits: uint64) : float =
        BitConverter.Int64BitsToDouble (int64 bits)

    let singleToInt32Bits (x: float32) : int32 =
#if RBT
        let dBits = uint64 (BitConverter.DoubleToInt64Bits(float x))
        let sign = uint32 ((dBits >>> 63) &&& 1UL) <<< 31
        let exp = int ((dBits >>> 52) &&& 0x7FFUL)
        let frac = dBits &&& 0xFFFFFFFFFFFFFUL
        let u =
            if exp = 0x7FF then
                if frac = 0UL then sign ||| 0x7F800000u
                else sign ||| 0x7FC00000u ||| uint32 (frac >>> 29)
            else
                let e32 = exp - 1023 + 127
                if e32 >= 255 then
                    sign ||| 0x7F800000u
                elif e32 <= 0 then
                    if e32 < -24 then sign
                    else
                        let mant = (1UL <<< 52) ||| frac
                        let shift = 29 + (1 - e32)
                        let q = mant >>> shift
                        let rem = mant &&& ((1UL <<< shift) - 1UL)
                        let half = 1UL <<< (shift - 1)
                        let rounded = if rem > half || (rem = half && (q &&& 1UL) <> 0UL) then q + 1UL else q
                        sign ||| uint32 rounded
                else
                    let q = frac >>> 29
                    let rem = frac &&& ((1UL <<< 29) - 1UL)
                    let half = 1UL <<< 28
                    let rounded = if rem > half || (rem = half && (q &&& 1UL) <> 0UL) then q + 1UL else q
                    if rounded >= 0x800000UL then
                        if e32 + 1 >= 255 then sign ||| 0x7F800000u
                        else sign ||| (uint32 (e32 + 1) <<< 23)
                    else
                        sign ||| (uint32 e32 <<< 23) ||| uint32 rounded
        int32 u
#else
        BitConverter.SingleToInt32Bits x
#endif

    let singleToUInt32Bits (x: float32) : uint32 =
        uint32 (singleToInt32Bits x)

    let int32BitsToSingle (bits: int32) : float32 =
#if RBT
        let u = uint32 bits
        let sign = uint64 (u >>> 31) <<< 63
        let exp = int ((u >>> 23) &&& 0xFFu)
        let frac = u &&& 0x7FFFFFu
        let dBits =
            if exp = 0 then
                if frac = 0u then sign
                else
                    let mutable f = frac
                    let mutable e = 1023 - 126
                    while (f &&& 0x800000u) = 0u do
                        f <- f <<< 1
                        e <- e - 1
                    sign ||| (uint64 e <<< 52) ||| (uint64 (f &&& 0x7FFFFFu) <<< 29)
            elif exp = 0xFF then
                sign ||| (0x7FFUL <<< 52) ||| (uint64 frac <<< 29)
            else
                sign ||| (uint64 (exp - 127 + 1023) <<< 52) ||| (uint64 frac <<< 29)
        float32 (BitConverter.Int64BitsToDouble(int64 dBits))
#else
        BitConverter.Int32BitsToSingle bits
#endif

    let uint32BitsToSingle (bits: uint32) : float32 =
        int32BitsToSingle (int32 bits)

    let f16BitsToF32 (h: uint16) : float32 =
        let sign = uint32 (h >>> 15) <<< 31
        let exp = int ((h >>> 10) &&& 0x1Fus)
        let frac = uint32 (h &&& 0x3FFus)
        let u =
            if exp = 0 then
                if frac = 0u then sign
                else
                    let mutable f = frac
                    let mutable e = 127 - 14
                    while (f &&& 0x400u) = 0u do
                        f <- f <<< 1
                        e <- e - 1
                    sign ||| (uint32 e <<< 23) ||| ((f &&& 0x3FFu) <<< 13)
            elif exp = 31 then
                if frac = 0u then sign ||| 0x7F800000u
                else sign ||| 0x7FC00000u ||| (frac <<< 13)
            else
                sign ||| (uint32 (exp - 15 + 127) <<< 23) ||| (frac <<< 13)
        uint32BitsToSingle u

    let bf16BitsToF32 (b: uint16) : float32 =
        uint32BitsToSingle (uint32 b <<< 16)

    let bytesToAscii (bs: byte[]) (off: int) (len: int) : string =
        if off < 0 || len <= 0 || off >= bs.Length then ""
        else
            let n = if off + len > bs.Length then bs.Length - off else len
            let chars = Array.zeroCreate<char> n
            for i = 0 to n - 1 do chars.[i] <- char bs.[off + i]
            String(chars)

    let opsToAscii (ops: uint64[]) (startIdx: int) : string =
        let len = ops.Length - startIdx
        if len <= 0 then ""
        else
            let chars = Array.zeroCreate<char> len
            for i = 0 to len - 1 do
                chars.[i] <- char (int (ops.[startIdx + i] &&& 0xFFUL))
            String(chars)

    let opsToBytes (ops: uint64[]) (startIdx: int) (addNull: bool) : byte[] =
        let len = if ops.Length > startIdx then ops.Length - startIdx else 0
        let out = Array.zeroCreate<byte> (len + if addNull then 1 else 0)
        for i = 0 to len - 1 do
            out.[i] <- byte (ops.[startIdx + i] &&& 0xFFUL)
        out

/// LLVM bitcode opcode, cast, comparison, and atomic constants.
module LlvmOpcodes =
    // Binary opcodes (FUNC_CODE_INST_BINOP)
    // Note: for floating-point operands, Add=FAdd, Sub=FSub, Mul=FMul, SDiv=FDiv, SRem=FRem.
    [<Literal>]
    let BinOpAdd  = 0
    [<Literal>]
    let BinOpSub  = 1
    [<Literal>]
    let BinOpMul  = 2
    [<Literal>]
    let BinOpUDiv = 3
    [<Literal>]
    let BinOpSDiv = 4
    [<Literal>]
    let BinOpURem = 5
    [<Literal>]
    let BinOpSRem = 6
    [<Literal>]
    let BinOpShl  = 7
    [<Literal>]
    let BinOpLShr = 8
    [<Literal>]
    let BinOpAShr = 9
    [<Literal>]
    let BinOpAnd  = 10
    [<Literal>]
    let BinOpOr   = 11
    [<Literal>]
    let BinOpXor  = 12

    // Unary opcodes (FUNC_CODE_INST_UNOP)
    [<Literal>]
    let UnOpFNeg = 0

    // Cast opcodes (FUNC_CODE_INST_CAST)
    [<Literal>]
    let CastTrunc         = 0
    [<Literal>]
    let CastZExt          = 1
    [<Literal>]
    let CastSExt          = 2
    [<Literal>]
    let CastFPToUI        = 3
    [<Literal>]
    let CastFPToSI        = 4
    [<Literal>]
    let CastUIToFP        = 5
    [<Literal>]
    let CastSIToFP        = 6
    [<Literal>]
    let CastFPTrunc       = 7
    [<Literal>]
    let CastFPExt         = 8
    [<Literal>]
    let CastPtrToInt      = 9
    [<Literal>]
    let CastIntToPtr      = 10
    [<Literal>]
    let CastBitCast       = 11
    [<Literal>]
    let CastAddrSpaceCast = 12

    // ICmp predicates (32..41)
    [<Literal>]
    let ICmpEQ  = 32
    [<Literal>]
    let ICmpNE  = 33
    [<Literal>]
    let ICmpUGT = 34
    [<Literal>]
    let ICmpUGE = 35
    [<Literal>]
    let ICmpULT = 36
    [<Literal>]
    let ICmpULE = 37
    [<Literal>]
    let ICmpSGT = 38
    [<Literal>]
    let ICmpSGE = 39
    [<Literal>]
    let ICmpSLT = 40
    [<Literal>]
    let ICmpSLE = 41

    // FCmp predicates (0..15)
    [<Literal>]
    let FCmpFalse = 0
    [<Literal>]
    let FCmpOEQ   = 1
    [<Literal>]
    let FCmpOGT   = 2
    [<Literal>]
    let FCmpOGE   = 3
    [<Literal>]
    let FCmpOLT   = 4
    [<Literal>]
    let FCmpOLE   = 5
    [<Literal>]
    let FCmpONE   = 6
    [<Literal>]
    let FCmpORD   = 7
    [<Literal>]
    let FCmpUNO   = 8
    [<Literal>]
    let FCmpUEQ   = 9
    [<Literal>]
    let FCmpUGT   = 10
    [<Literal>]
    let FCmpUGE   = 11
    [<Literal>]
    let FCmpULT   = 12
    [<Literal>]
    let FCmpULE   = 13
    [<Literal>]
    let FCmpUNE   = 14
    [<Literal>]
    let FCmpTrue  = 15

    // AtomicRMW binops
    [<Literal>]
    let RmwXchg = 0
    [<Literal>]
    let RmwAdd  = 1
    [<Literal>]
    let RmwSub  = 2
    [<Literal>]
    let RmwAnd  = 3
    [<Literal>]
    let RmwNand = 4
    [<Literal>]
    let RmwOr   = 5
    [<Literal>]
    let RmwXor  = 6
    [<Literal>]
    let RmwMax  = 7
    [<Literal>]
    let RmwMin  = 8
    [<Literal>]
    let RmwUMax = 9
    [<Literal>]
    let RmwUMin = 10

// =============================================================================
// Core LLVM IR AST Types
// =============================================================================

type LlvmType =
    | TyVoid
    | TyHalf
    | TyBFloat
    | TyFloat
    | TyDouble
    | TyInt of bits: int
    | TyLabel
    | TyMetadata
    | TyToken
    | TyOpaque
    | TyPtr of pointee: LlvmType option * addrSpace: int
    | TyVec of count: int * elem: LlvmType
    | TyArray of count: int * elem: LlvmType
    | TyStruct of name: string * isPacked: bool * fields: LlvmType[]
    | TyFunc of ret: LlvmType * paramTys: LlvmType[] * isVarArg: bool

module LlvmType =
    let unwrapPtrPointee (ty: LlvmType) : LlvmType =
        match ty with
        | TyPtr (Some p, _) -> p
        | _ -> ty

    let isFloatScalar (ty: LlvmType) : bool =
        match ty with
        | TyHalf | TyBFloat | TyFloat | TyDouble -> true
        | _ -> false

    let isFloatOrFloatVec (ty: LlvmType) : bool =
        match ty with
        | TyHalf | TyBFloat | TyFloat | TyDouble -> true
        | TyVec (_, (TyHalf | TyBFloat | TyFloat | TyDouble)) -> true
        | _ -> false

    let rec alignOf (ty: LlvmType) : int =
        match ty with
        | TyHalf | TyBFloat -> 2
        | TyFloat -> 4
        | TyDouble -> 8
        | TyInt bits ->
            if bits <= 8 then 1
            elif bits <= 16 then 2
            elif bits <= 32 then 4
            elif bits <= 64 then 8
            else 16
        | TyPtr _ -> 8
        | TyVec (n, e) ->
            let esz = byteSizeOf e
            let total = if n = 3 then esz * 4 else esz * n
            if total <= 1 then 1
            elif total <= 2 then 2
            elif total <= 4 then 4
            elif total <= 8 then 8
            else 16
        | TyArray (_, e) -> alignOf e
        | TyStruct (_, isPacked, fields) ->
            if isPacked then 1
            else
                let mutable m = 1
                for i = 0 to fields.Length - 1 do
                    let a = alignOf fields.[i]
                    if a > m then m <- a
                m
        | _ -> 1

    and byteSizeOf (ty: LlvmType) : int =
        match ty with
        | TyVoid | TyLabel | TyMetadata | TyToken | TyOpaque | TyFunc _ -> 0
        | TyHalf | TyBFloat -> 2
        | TyFloat -> 4
        | TyDouble -> 8
        | TyInt bits ->
            if bits <= 8 then 1
            elif bits <= 16 then 2
            elif bits <= 32 then 4
            elif bits <= 64 then 8
            else (bits + 7) / 8
        | TyPtr _ -> 8
        | TyVec (n, e) ->
            let esz = byteSizeOf e
            if n = 3 then esz * 4 else esz * n
        | TyArray (n, e) -> n * byteSizeOf e
        | TyStruct (_, isPacked, fields) ->
            let mutable off = 0
            for i = 0 to fields.Length - 1 do
                let fsz = byteSizeOf fields.[i]
                let fa = if isPacked then 1 else alignOf fields.[i]
                if fa > 1 && (off % fa) <> 0 then off <- off + (fa - (off % fa))
                off <- off + fsz
            let sa = if isPacked then 1 else alignOf ty
            if sa > 1 && (off % sa) <> 0 then off <- off + (sa - (off % sa))
            off

    /// Exact memory store/load width in bytes (LLVM DataLayout::getTypeStoreSize).
    /// Critical for non-power-of-2 bitfield integers: i24=3B, i40=5B, i48=6B, i56=7B!
    let storeSizeOf (ty: LlvmType) : int =
        match ty with
        | TyInt bits -> max 1 ((bits + 7) / 8)
        | _ -> byteSizeOf ty

    let structFieldOffset (ty: LlvmType) (fieldIdx: int) : int * LlvmType =
        match ty with
        | TyStruct (_, isPacked, fields) ->
            let mutable off = 0
            let limit =
                if fieldIdx < 0 then -1
                elif fieldIdx < fields.Length then fieldIdx
                else fields.Length - 1
            for i = 0 to limit do
                let fa = if isPacked then 1 else alignOf fields.[i]
                if fa > 1 && (off % fa) <> 0 then off <- off + (fa - (off % fa))
                if i < limit then off <- off + byteSizeOf fields.[i]
            if fieldIdx >= 0 && fieldIdx < fields.Length then off, fields.[fieldIdx]
            else off, TyVoid
        | TyArray (_, elem) -> fieldIdx * byteSizeOf elem, elem
        | TyVec (_, elem) -> fieldIdx * byteSizeOf elem, elem
        | _ -> 0, ty

type LlvmConst =
    | CZero of LlvmType
    | CUndef of LlvmType
    | CPoison of LlvmType
    | CInt of bits: int * value: int64
    | CInt128 of lo: uint64 * hi: uint64
    | CFloat32 of bits: uint32 * value: float32
    | CFloat64 of bits: uint64 * value: float
    | CAggregate of LlvmType * elemValIds: int[]
    | CDataVec of LlvmType * rawElements: uint64[]
    | CString of bytes: byte[]
    | CExprBinOp of op: int * lhs: int * rhs: int * ty: LlvmType
    | CExprCast of op: int * src: int * dstTy: LlvmType
    | CExprGep of inbounds: bool * elemTy: LlvmType * baseVal: int * indices: int[] * resTy: LlvmType
    | CExprCmp of isFloat: bool * pred: int * lhs: int * rhs: int
    | CExprSelect of cond: int * trueVal: int * falseVal: int * ty: LlvmType
    | CBlockAddress of funcValId: int * bbIdx: int

type LlvmParamAttr =
    { ByValTy: LlvmType option
      SRetTy: LlvmType option }

[<Struct>]
type LlvmDebugLoc =
    { FileIdx: int
      Line: int
      Column: int }

type LlvmMetadata =
    | MdNull
    | MdString of string
    | MdValue of ty: LlvmType * valId: int
    | MdNode of int[]
    | MdDistinctNode of int[]
    | MdFile of fileNameMd: int * dirNameMd: int
    | MdCompileUnit of fileMd: int
    | MdSubprogram of scopeMd: int * nameMd: int * fileMd: int * line: int
    | MdLexicalBlock of scopeMd: int * fileMd: int * line: int
    | MdLocation of line: int * col: int * scopeMd: int

type LlvmGlobal =
    { ValueId: int
      mutable Name: string
      ValueTy: LlvmType
      AddrSpace: int
      IsConst: bool
      InitValId: int
      Align: int
      Linkage: int
      Section: string
      ThreadLocalMode: int }

type LlvmAlias =
    { ValueId: int
      mutable Name: string
      ValueTy: LlvmType
      AddrSpace: int
      AliaseeValId: int }

type LlvmInstOp =
    | IBinOp of op: int * lhs: int * rhs: int * flags: int
    | IUnOp of op: int * src: int * flags: int
    | ICast of op: int * src: int * dstTy: LlvmType
    | ICmp of isFloat: bool * pred: int * lhs: int * rhs: int
    | ISelect of cond: int * trueVal: int * falseVal: int
    | IExtractElt of vec: int * idx: int
    | IInsertElt of vec: int * elt: int * idx: int
    | IShuffleVec of v1: int * v2: int * maskValId: int
    | IExtractVal of agg: int * indices: int[]
    | IInsertVal of agg: int * elt: int * indices: int[]
    | IAlloca of elemTy: LlvmType * countVal: int option * align: int
    | ILoad of ptrVal: int * elemTy: LlvmType * align: int * isVolatile: bool * atomicOrder: int
    | IStore of ptrVal: int * valId: int * align: int * isVolatile: bool * atomicOrder: int
    | IGep of inbounds: bool * sourceElemTy: LlvmType * basePtr: int * indices: int[]
    | IAtomicRmw of binOp: int * ptrVal: int * valId: int * order: int
    | ICmpXchg of ptrVal: int * cmpVal: int * newVal: int * succOrder: int * failOrder: int * isWeak: bool
    | IFence of order: int
    | IVaArg of vaListPtr: int * elemTy: LlvmType
    | ICall of calleeValId: int * fnTy: LlvmType option * args: int[] * argAttrs: LlvmParamAttr[]
    | IFreeze of srcVal: int
    | IPhi of ty: LlvmType * incoming: (int * int)[]

type LlvmInst =
    { Index: int
      ResultValId: int        // -1 for void instructions
      ResultTy: LlvmType
      Op: LlvmInstOp
      mutable DebugLoc: LlvmDebugLoc }

type LlvmTerm =
    | TRet of valOpt: int option
    | TBr of targetBB: int
    | TCondBr of condVal: int * trueBB: int * falseBB: int
    | TSwitch of condVal: int * defaultBB: int * cases: (int64 * int)[]
    | TIndirectBr of addrVal: int * destBBs: int[]
    | TInvoke of calleeValId: int * fnTy: LlvmType option * args: int[] * argAttrs: LlvmParamAttr[] * resultValId: int * resultTy: LlvmType * normalBB: int * unwindBB: int
    | TUnreachable

type LlvmBlock =
    { Index: int
      Instrs: LlvmInst[]
      Term: LlvmTerm }

type LlvmValueDef =
    | VGlobal of int
    | VFunc of int
    | VAlias of int
    | VConst of LlvmConst
    | VParam of paramIdx: int * ty: LlvmType
    | VInstr of ty: LlvmType
    | VForward of ty: LlvmType

type LlvmFunc =
    { ValueId: int
      mutable Name: string
      RetTy: LlvmType
      ParamTys: LlvmType[]
      ParamAttrs: LlvmParamAttr[]
      IsVarArg: bool
      IsProto: bool
      Linkage: int
      mutable Blocks: LlvmBlock[]
      mutable Values: LlvmValueDef[]
      mutable ValueNames: Dictionary<int, string>
      mutable TotalInstrs: int }

type LlvmModule =
    { Version: int
      Triple: string
      DataLayout: string
      Ident: string
      Types: LlvmType[]
      Globals: LlvmGlobal[]
      Aliases: LlvmAlias[]
      Functions: LlvmFunc[]
      ModuleValues: LlvmValueDef[]
      Metadata: LlvmMetadata[]
      NamedMetadata: Dictionary<string, int[]>
      SourceFiles: string[] }

module LlvmAst =
    let emptyParamAttr : LlvmParamAttr = { ByValTy = None; SRetTy = None }
    let noDebugLoc : LlvmDebugLoc = { FileIdx = -1; Line = 0; Column = 0 }

    let valueDefType (v: LlvmValueDef) (globals: LlvmGlobal[]) (aliases: LlvmAlias[]) (funcs: LlvmFunc[]) : LlvmType =
        match v with
        | VGlobal gi ->
            if gi >= 0 && gi < globals.Length then
                TyPtr(Some globals.[gi].ValueTy, globals.[gi].AddrSpace)
            else TyPtr(None, 0)
        | VAlias ai ->
            if ai >= 0 && ai < aliases.Length then
                TyPtr(Some aliases.[ai].ValueTy, aliases.[ai].AddrSpace)
            else TyPtr(None, 0)
        | VFunc fi ->
            if fi >= 0 && fi < funcs.Length then
                TyPtr(Some (TyFunc(funcs.[fi].RetTy, funcs.[fi].ParamTys, funcs.[fi].IsVarArg)), 0)
            else TyPtr(None, 0)
        | VConst c ->
            match c with
            | CZero t | CUndef t | CPoison t | CAggregate(t, _) | CDataVec(t, _) -> t
            | CInt(b, _) -> TyInt b
            | CInt128 _ -> TyInt 128
            | CFloat32 _ -> TyFloat
            | CFloat64 _ -> TyDouble
            | CString bs -> TyArray(bs.Length, TyInt 8)
            | CExprCast(_, _, dt) -> dt
            | CExprGep(_, _, _, _, rt) -> rt
            | CExprBinOp(_, _, _, t) -> t
            | CExprCmp _ -> TyInt 1
            | CExprSelect(_, _, _, t) -> t
            | CBlockAddress _ -> TyPtr(None, 0)
        | VParam(_, t) | VInstr t | VForward t -> t

    let instUses (op: LlvmInstOp) : int[] =
        match op with
        | IBinOp(_, a, b, _) | ICmp(_, _, a, b) | IExtractElt(a, b) | IAtomicRmw(_, a, b, _) -> [| a; b |]
        | IUnOp(_, a, _) | ICast(_, a, _) | IExtractVal(a, _) | ILoad(a, _, _, _, _) | IFreeze a | IVaArg(a, _) -> [| a |]
        | ISelect(c, t, f) | IInsertElt(c, t, f) | IShuffleVec(c, t, f) | ICmpXchg(c, t, f, _, _, _) -> [| c; t; f |]
        | IInsertVal(a, e, _) | IStore(a, e, _, _, _) -> [| a; e |]
        | IAlloca(_, Some cnt, _) -> [| cnt |]
        | IAlloca(_, None, _) | IFence _ -> [||]
        | IGep(_, _, bp, idxs) ->
            let arr = Array.zeroCreate<int> (1 + idxs.Length)
            arr.[0] <- bp
            for i = 0 to idxs.Length - 1 do arr.[1 + i] <- idxs.[i]
            arr
        | ICall(callee, _, args, _) ->
            let arr = Array.zeroCreate<int> (1 + args.Length)
            arr.[0] <- callee
            for i = 0 to args.Length - 1 do arr.[1 + i] <- args.[i]
            arr
        | IPhi(_, inc) -> Array.init inc.Length (fun i -> fst inc.[i])

    let termUses (term: LlvmTerm) : int[] =
        match term with
        | TRet (Some v) | TCondBr(v, _, _) | TSwitch(v, _, _) | TIndirectBr(v, _) -> [| v |]
        | TInvoke(callee, _, args, _, _, _, _, _) ->
            let arr = Array.zeroCreate<int> (1 + args.Length)
            arr.[0] <- callee
            for i = 0 to args.Length - 1 do arr.[1 + i] <- args.[i]
            arr
        | TRet None | TBr _ | TUnreachable -> [||]

    let termSuccs (term: LlvmTerm) : int[] =
        match term with
        | TBr t -> [| t |]
        | TCondBr(_, t, f) -> if t = f then [| t |] else [| t; f |]
        | TSwitch(_, defB, cases) ->
            let out = ResizeArray<int>(1 + cases.Length)
            let addU (x: int) =
                let mutable found = false
                for i = 0 to out.Count - 1 do if out.[i] = x then found <- true
                if not found then out.Add x
            addU defB
            for _, cb in cases do addU cb
            out.ToArray()
        | TIndirectBr(_, dests) ->
            let out = ResizeArray<int>(dests.Length)
            for d in dests do
                let mutable found = false
                for i = 0 to out.Count - 1 do if out.[i] = d then found <- true
                if not found then out.Add d
            out.ToArray()
        | TInvoke(_, _, _, _, _, _, normalBB, unwindBB) ->
            if normalBB = unwindBB then [| normalBB |] else [| normalBB; unwindBB |]
        | TRet _ | TUnreachable -> [||]
