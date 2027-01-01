namespace Rbt.Compiler.Llvm

// =============================================================================
// Rbt.Compiler.Llvm.LlvmToCore — LLVM AST -> Rbt.Compiler.Core.SsaFunc Lowering
//                                + Cytron Mem2Reg + Batch 1+2 Core Optimizer
// =============================================================================
// 100% pure freestanding F# (#if RBT clean, zero BCL-only deps).
// Pipeline:
//   1. Plan module static storage (.rodata / .data) + pointer DataRelocs.
//   2. Classify allocas (promotable scalar vs frame stack slot).
//   3. Run Cytron Mem2Reg via Rbt.Compiler.Core.Dominators + Ssa.placePhis.
//   4. Lower LLVM CFG + instructions + intrinsics -> Rbt.Compiler.Core.SsaFunc<LlvmCoreOp>.
//   5. Run Rbt.Compiler.Core.Pipeline (SCCP, InstCombine, GVN, LICM, MemOpt, DCE+CFG).
// =============================================================================

open System
open System.Collections.Generic
open Rbt.Compiler.Core
open Rbt.Compiler.Llvm.LlvmCompat
open Rbt.Compiler.Llvm.LlvmOpcodes

module LlvmRegClass =
    [<Literal>]
    let Int = 0
    [<Literal>]
    let F64 = 1
    [<Literal>]
    let F32 = 2

module LlvmBitCastTag =
    [<Literal>]
    let F32ToI32 = 1
    [<Literal>]
    let I32ToF32 = 2
    [<Literal>]
    let F64ToI64 = 3
    [<Literal>]
    let I64ToF64 = 4

[<Struct>]
type LlvmValKind =
    | VKVoid
    | VKInt of bits: int
    | VKPtr
    | VKF32
    | VKF64

type LlvmIntrinsicKind =
    | IntrinMemcpy
    | IntrinMemset
    | IntrinMemmove
    | IntrinAbs of bits: int
    | IntrinSMin of bits: int
    | IntrinSMax of bits: int
    | IntrinUMin of bits: int
    | IntrinUMax of bits: int
    | IntrinCtlz of bits: int
    | IntrinCttz of bits: int
    | IntrinCtpop of bits: int
    | IntrinBswap of bits: int
    | IntrinFshl of bits: int
    | IntrinFshr of bits: int
    | IntrinFma32
    | IntrinFma64
    | IntrinFAbs of isF64: bool
    | IntrinFSqrt of isF64: bool
    | IntrinFFloor of isF64: bool
    | IntrinFCeil of isF64: bool
    | IntrinFTrunc of isF64: bool
    | IntrinFRint of isF64: bool
    | IntrinFMin of isF64: bool
    | IntrinFMax of isF64: bool
    | IntrinCopySign of isF64: bool
    | IntrinTrap

type LlvmCoreOp =
    | INarrowBinOp of bits: int * op: int
    | ICmpExact of bits: int * pred: int
    | F32Const of bits: uint32
    | F64ConstBits of bits: uint64
    | F32BinOp of op: int
    | F32UnOp of op: int
    | FCmpExact of isF64: bool * pred: int
    | CastOp of castOp: int * srcBits: int * dstBits: int * srcIsFloat: bool * dstIsFloat: bool
    | StackAddr of slotIdx: int * byteOffset: int
    | GlobalAddr of globalIdx: int * byteOffset: int
    | FuncAddr of funcIdx: int
    | LlvmLoad of bytes: int * isFloat: bool * isVolatile: bool
    | LlvmStore of bytes: int * isFloat: bool * isVolatile: bool
    | AtomicRmw of binOp: int * bytes: int
    | CmpXchg of bytes: int
    | DirectCall of funcIdx: int * retKind: LlvmValKind * argKinds: LlvmValKind[]
    | IndirectCall of retKind: LlvmValKind * argKinds: LlvmValKind[]
    | Intrinsic of kind: LlvmIntrinsicKind
    | DynAlloca of elemSize: int * align: int

type StackSlotInfo =
    { SlotIdx: int
      ByteSize: int
      Align: int
      Escaped: bool }

type GlobalLayoutInfo =
    { GlobalIdx: int
      SymbolName: string
      Section: string   // ".rodata" or ".data"
      Offset: int
      Size: int
      Align: int
      IsConst: bool }

type GlobalDataRelocInfo =
    { Section: string
      Offset: int
      TargetSymbol: string
      Addend: int64 }

type LoweredFunc =
    { FuncIdx: int
      Name: string
      RetKind: LlvmValKind
      ParamKinds: LlvmValKind[]
      StackSlots: StackSlotInfo[]
      Ssa: SsaFunc<LlvmCoreOp> }

type LoweredModule =
    { Source: LlvmModule
      Rodata: byte[]
      Data: byte[]
      Globals: GlobalLayoutInfo[]
      DataRelocs: GlobalDataRelocInfo[]
      FuncSymbolNames: string[]
      Functions: LoweredFunc[] }

module LlvmToCore =

    // =========================================================================
    // 1. Bit-Exact Helpers & OpTraits<LlvmCoreOp> for Rbt.Compiler.Core
    // =========================================================================

    let inline maskBits (bits: int) (v: int64) : int64 =
        if bits <= 0 then 0L
        elif bits >= 64 then v
        else v &&& ((1L <<< bits) - 1L)

    let inline signExtendBits (bits: int) (v: int64) : int64 =
        if bits <= 0 then 0L
        elif bits >= 64 then v
        else
            let sh = 64 - bits
            (v <<< sh) >>> sh

    let inline private constToInt (c: ConstVal) : int64 voption =
        match c with
        | ConstVal.CInt v -> ValueSome v
        | ConstVal.CBool b -> ValueSome (if b then 1L else 0L)
        | _ -> ValueNone

    let private valKindOfType (ty: LlvmType) : LlvmValKind =
        match ty with
        | TyVoid -> VKVoid
        | TyFloat | TyHalf | TyBFloat -> VKF32
        | TyDouble -> VKF64
        | TyPtr _ -> VKPtr
        | TyInt bits -> VKInt (if bits <= 0 then 1 elif bits > 64 then 64 else bits)
        | _ -> VKInt 64

    let regClassOfType (ty: LlvmType) : int =
        match ty with
        | TyFloat | TyHalf | TyBFloat -> LlvmRegClass.F32
        | TyDouble -> LlvmRegClass.F64
        | _ -> LlvmRegClass.Int

    let regClassOfValKind (k: LlvmValKind) : int =
        match k with
        | VKF32 -> LlvmRegClass.F32
        | VKF64 -> LlvmRegClass.F64
        | _ -> LlvmRegClass.Int

    let private intrinsicEffect (k: LlvmIntrinsicKind) : EffectKind =
        match k with
        | IntrinMemcpy | IntrinMemset | IntrinMemmove | IntrinTrap -> Barrier
        | _ -> Pure

    let private intrinsicIsCommutative (k: LlvmIntrinsicKind) : bool =
        match k with
        | IntrinSMin _ | IntrinSMax _ | IntrinUMin _ | IntrinUMax _
        | IntrinFMin _ | IntrinFMax _ -> true
        | _ -> false

    let private effectOfOp (op: LlvmCoreOp) : EffectKind =
        match op with
        | INarrowBinOp(_, (BinOpSDiv | BinOpUDiv | BinOpSRem | BinOpURem)) -> MayTrap
        | LlvmLoad(_, _, isVol) -> if isVol then Barrier else ReadMemory
        | LlvmStore(_, _, isVol) -> if isVol then Barrier else WriteMemory
        | AtomicRmw _ | CmpXchg _ | DirectCall _ | IndirectCall _ | DynAlloca _ -> Barrier
        | Intrinsic k -> intrinsicEffect k
        | _ -> Pure

    let private isCommutativeOp (op: LlvmCoreOp) : bool =
        match op with
        | INarrowBinOp(_, (BinOpAdd | BinOpMul | BinOpAnd | BinOpOr | BinOpXor)) -> true
        | ICmpExact(_, (ICmpEQ | ICmpNE)) -> true
        | F32BinOp(BinOpAdd | BinOpMul) -> true
        | FCmpExact(_, (FCmpOEQ | FCmpONE | FCmpUEQ | FCmpUNE | FCmpORD | FCmpUNO)) -> true
        | Intrinsic k -> intrinsicIsCommutative k
        | _ -> false

    let private opTagOf (op: LlvmCoreOp) : int =
        match op with
        | INarrowBinOp(b, o) -> 100 + b * 16 + o
        | ICmpExact(b, p) -> 2000 + b * 64 + p
        | F32Const bits -> 10000 + int (bits &&& 0xFFFFu)
        | F64ConstBits bits -> 80000 + int (bits &&& 0xFFFFUL)
        | F32BinOp o -> 160000 + o
        | F32UnOp o -> 160100 + o
        | FCmpExact(is64, p) -> 160200 + (if is64 then 32 else 0) + p
        | CastOp(c, sb, db, sf, df) ->
            161000 + c * 4096 + (sb &&& 63) * 64 + (db &&& 63) + (if sf then 1 else 0) + (if df then 2 else 0)
        | StackAddr(s, off) -> 300000 + s * 1024 + (off &&& 1023)
        | GlobalAddr(g, off) -> 400000 + g * 1024 + (off &&& 1023)
        | FuncAddr f -> 500000 + f
        | LlvmLoad(sz, isF, isV) -> 510000 + sz * 4 + (if isF then 2 else 0) + (if isV then 1 else 0)
        | LlvmStore(sz, isF, isV) -> 510100 + sz * 4 + (if isF then 2 else 0) + (if isV then 1 else 0)
        | AtomicRmw(b, sz) -> 510200 + b * 16 + sz
        | CmpXchg sz -> 510500 + sz
        | DirectCall(fi, _, _) -> 520000 + fi
        | IndirectCall _ -> 530000
        | Intrinsic _ -> 540000
        | DynAlloca(es, al) -> 550000 + es * 16 + al

    let private evalNarrowBinOp (bits: int) (op: int) (a0: int64) (b0: int64) : int64 voption =
        let ua = uint64 (maskBits bits a0)
        let ub = uint64 (maskBits bits b0)
        let sa = signExtendBits bits a0
        let sb = signExtendBits bits b0
        let minS = -(1L <<< (bits - 1))
        match op with
        | BinOpAdd -> ValueSome (maskBits bits (sa + sb))
        | BinOpSub -> ValueSome (maskBits bits (sa - sb))
        | BinOpMul -> ValueSome (maskBits bits (sa * sb))
        | BinOpAnd -> ValueSome (maskBits bits (int64 (ua &&& ub)))
        | BinOpOr -> ValueSome (maskBits bits (int64 (ua ||| ub)))
        | BinOpXor -> ValueSome (maskBits bits (int64 (ua ^^^ ub)))
        | BinOpShl ->
            let sh = int ub
            if sh >= 0 && sh < bits then ValueSome (maskBits bits (int64 (ua <<< sh)))
            else ValueNone
        | BinOpLShr ->
            let sh = int ub
            if sh >= 0 && sh < bits then ValueSome (maskBits bits (int64 (ua >>> sh)))
            else ValueNone
        | BinOpAShr ->
            let sh = int ub
            if sh >= 0 && sh < bits then ValueSome (maskBits bits (sa >>> sh))
            else ValueNone
        | BinOpUDiv ->
            if ub <> 0UL then ValueSome (maskBits bits (int64 (ua / ub)))
            else ValueNone
        | BinOpURem ->
            if ub <> 0UL then ValueSome (maskBits bits (int64 (ua % ub)))
            else ValueNone
        | BinOpSDiv ->
            if sb <> 0L && not (sa = minS && sb = -1L) then ValueSome (maskBits bits (sa / sb))
            else ValueNone
        | BinOpSRem ->
            if sb <> 0L && not (sa = minS && sb = -1L) then ValueSome (maskBits bits (sa % sb))
            else ValueNone
        | _ -> ValueNone

    let private evalICmp (bits: int) (pred: int) (a0: int64) (b0: int64) : bool =
        let ua = uint64 (maskBits bits a0)
        let ub = uint64 (maskBits bits b0)
        let sa = signExtendBits bits a0
        let sb = signExtendBits bits b0
        match pred with
        | ICmpEQ -> ua = ub
        | ICmpNE -> ua <> ub
        | ICmpUGT -> ua > ub
        | ICmpUGE -> ua >= ub
        | ICmpULT -> ua < ub
        | ICmpULE -> ua <= ub
        | ICmpSGT -> sa > sb
        | ICmpSGE -> sa >= sb
        | ICmpSLT -> sa < sb
        | ICmpSLE -> sa <= sb
        | _ -> false

    let private evalFCmp (pred: int) (a: float) (b: float) : bool =
        let unord = SsaGraph.isFloatNan a || SsaGraph.isFloatNan b
        match pred with
        | FCmpFalse -> false
        | FCmpTrue -> true
        | FCmpORD -> not unord
        | FCmpUNO -> unord
        | FCmpOEQ -> not unord && a = b
        | FCmpOGT -> not unord && a > b
        | FCmpOGE -> not unord && a >= b
        | FCmpOLT -> not unord && a < b
        | FCmpOLE -> not unord && a <= b
        | FCmpONE -> not unord && a <> b
        | FCmpUEQ -> unord || a = b
        | FCmpUGT -> unord || a > b
        | FCmpUGE -> unord || a >= b
        | FCmpULT -> unord || a < b
        | FCmpULE -> unord || a <= b
        | FCmpUNE -> unord || a <> b
        | _ -> false

    let private evalCustomConst (op: LlvmCoreOp) (args: ConstVal[]) : ConstVal voption =
        match op with
        | INarrowBinOp(bits, bop) when args.Length = 2 ->
            match constToInt args.[0], constToInt args.[1] with
            | ValueSome a, ValueSome b ->
                match evalNarrowBinOp bits bop a b with
                | ValueSome r -> ValueSome (ConstVal.CInt r)
                | ValueNone -> ValueNone
            | _ -> ValueNone
        | ICmpExact(bits, pred) when args.Length = 2 ->
            match constToInt args.[0], constToInt args.[1] with
            | ValueSome a, ValueSome b ->
                ValueSome (ConstVal.CInt (if evalICmp bits pred a b then 1L else 0L))
            | _ -> ValueNone
        | FCmpExact(true, pred) when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CFloat a, ConstVal.CFloat b ->
                ValueSome (ConstVal.CInt (if evalFCmp pred a b then 1L else 0L))
            | _ -> ValueNone
        | CastOp(cop, sb, db, false, false) when args.Length = 1 ->
            match constToInt args.[0] with
            | ValueSome v ->
                match cop with
                | CastTrunc -> ValueSome (ConstVal.CInt (maskBits db v))
                | CastZExt -> ValueSome (ConstVal.CInt (maskBits sb v))
                | CastSExt -> ValueSome (ConstVal.CInt (maskBits db (signExtendBits sb v)))
                | CastPtrToInt | CastIntToPtr | CastBitCast | CastAddrSpaceCast ->
                    ValueSome (ConstVal.CInt (maskBits db v))
                | _ -> ValueNone
            | ValueNone -> ValueNone
        | CastOp(CastSIToFP, sb, 64, false, true) when args.Length = 1 ->
            match constToInt args.[0] with
            | ValueSome v -> ValueSome (ConstVal.CFloat (float (signExtendBits sb v)))
            | ValueNone -> ValueNone
        | CastOp(CastUIToFP, sb, 64, false, true) when args.Length = 1 ->
            match constToInt args.[0] with
            | ValueSome v -> ValueSome (ConstVal.CFloat (float (uint64 (maskBits sb v))))
            | ValueNone -> ValueNone
        | _ -> ValueNone

    let llvmOpTraits : OpTraits<LlvmCoreOp> =
        { EffectOf = effectOfOp
          IsCommutative = isCommutativeOp
          OpTag = opTagOf
          CustomEquals = fun a b -> a = b
          EvalConst = evalCustomConst
          TryFuse = fun _ _ _ -> ValueNone }

    // =========================================================================
    // 2. Global Static Data Serialization (.rodata / .data + DataRelocs)
    // =========================================================================

    let private alignUp (v: int) (a: int) : int =
        let al = if a <= 1 then 1 else a
        let r = v % al
        if r = 0 then v else v + (al - r)

    let private resolveAliasTarget (m: LlvmModule) (valId0: int) : int =
        let mutable cur = valId0
        let mutable steps = 0
        let mutable running = true
        while running && steps < 16 do
            if cur >= 0 && cur < m.ModuleValues.Length then
                match m.ModuleValues.[cur] with
                | VAlias ai when ai >= 0 && ai < m.Aliases.Length ->
                    cur <- m.Aliases.[ai].AliaseeValId
                    steps <- steps + 1
                | _ -> running <- false
            else running <- false
        cur

    let private constIntOf (values: LlvmValueDef[]) (vid: int) : int64 =
        if vid >= 0 && vid < values.Length then
            match values.[vid] with
            | VConst(CInt(_, v)) -> v
            | VConst(CZero _) -> 0L
            | _ -> 0L
        else 0L

    let private computeConstGepOffset (values: LlvmValueDef[]) (elemTy: LlvmType) (indices: int[]) : int64 =
        let mutable off = 0L
        if indices.Length > 0 then
            let idx0 = constIntOf values indices.[0]
            off <- off + idx0 * int64 (LlvmType.byteSizeOf elemTy)
            let mutable curTy = elemTy
            for k = 1 to indices.Length - 1 do
                let idx = int (constIntOf values indices.[k])
                let fOff, nextTy = LlvmType.structFieldOffset curTy idx
                off <- off + int64 fOff
                curTy <- nextTy
        off

    let rec private tryResolveConstPointer
        (m: LlvmModule)
        (globalSyms: string[])
        (funcSyms: string[])
        (valId0: int) : (string * int64) option =
        let vid = resolveAliasTarget m valId0
        if vid < 0 || vid >= m.ModuleValues.Length then None
        else
            match m.ModuleValues.[vid] with
            | VGlobal gi when gi >= 0 && gi < globalSyms.Length -> Some (globalSyms.[gi], 0L)
            | VFunc fi when fi >= 0 && fi < funcSyms.Length -> Some (funcSyms.[fi], 0L)
            | VConst(CExprCast(_, src, _)) -> tryResolveConstPointer m globalSyms funcSyms src
            | VConst(CExprGep(_, elemTy, baseVal, indices, _)) ->
                match tryResolveConstPointer m globalSyms funcSyms baseVal with
                | Some (sym, baseOff) ->
                    let delta = computeConstGepOffset m.ModuleValues elemTy indices
                    Some (sym, baseOff + delta)
                | None -> None
            | _ -> None

    let private layoutGlobals (m: LlvmModule) (funcSyms: string[]) : byte[] * byte[] * GlobalLayoutInfo[] * GlobalDataRelocInfo[] =
        let gCount = m.Globals.Length
        let usedNames = HashSet<string>()
        for fn in funcSyms do usedNames.Add fn |> ignore

        let globalSyms = Array.zeroCreate<string> gCount
        for i = 0 to gCount - 1 do
            let raw = m.Globals.[i].Name
            let baseName = if raw.Length > 0 then raw else "__llvm_g_" + string i
            let mutable cand = baseName
            let mutable suffix = 1
            while usedNames.Contains cand do
                cand <- baseName + "__" + string suffix
                suffix <- suffix + 1
            usedNames.Add cand |> ignore
            globalSyms.[i] <- cand

        // First pass: assign offsets in .rodata / .data
        let mutable roLen = 0
        let mutable rwLen = 0
        let layouts = Array.zeroCreate<GlobalLayoutInfo> gCount
        for i = 0 to gCount - 1 do
            let g = m.Globals.[i]
            let sz = max 1 (LlvmType.byteSizeOf g.ValueTy)
            let al = max (max 1 g.Align) (LlvmType.alignOf g.ValueTy)
            if g.IsConst then
                roLen <- alignUp roLen al
                layouts.[i] <-
                    { GlobalIdx = i
                      SymbolName = globalSyms.[i]
                      Section = ".rodata"
                      Offset = roLen
                      Size = sz
                      Align = al
                      IsConst = true }
                roLen <- roLen + sz
            else
                rwLen <- alignUp rwLen al
                layouts.[i] <-
                    { GlobalIdx = i
                      SymbolName = globalSyms.[i]
                      Section = ".data"
                      Offset = rwLen
                      Size = sz
                      Align = al
                      IsConst = false }
                rwLen <- rwLen + sz

        let rodata = Array.zeroCreate<byte> (alignUp roLen 8)
        let data = Array.zeroCreate<byte> (alignUp rwLen 8)
        let relocs = ResizeArray<GlobalDataRelocInfo>()

        let rec writeConstBytes (secName: string) (buf: byte[]) (off: int) (ty: LlvmType) (valId0: int) =
            let vid = resolveAliasTarget m valId0
            if vid < 0 || vid >= m.ModuleValues.Length then ()
            else
                match m.ModuleValues.[vid] with
                | VGlobal _ | VFunc _ ->
                    match tryResolveConstPointer m globalSyms funcSyms vid with
                    | Some (sym, addend) ->
                        relocs.Add { Section = secName; Offset = off; TargetSymbol = sym; Addend = addend }
                    | None -> ()
                | VConst c ->
                    match c with
                    | CZero _ | CUndef _ | CPoison _ -> ()
                    | CInt(bits, v) ->
                        let bsz = LlvmType.byteSizeOf (TyInt bits)
                        if bsz = 1 then
                            if off < buf.Length then buf.[off] <- byte v
                        elif bsz = 2 then
                            if off + 2 <= buf.Length then writeU16LE buf off (uint16 v)
                        elif bsz = 4 then
                            if off + 4 <= buf.Length then writeU32LE buf off (uint32 v)
                        elif off + 8 <= buf.Length then
                            writeU64LE buf off (uint64 v)
                    | CFloat32(bits, _) ->
                        if off + 4 <= buf.Length then writeU32LE buf off bits
                    | CFloat64(bits, _) ->
                        if off + 8 <= buf.Length then writeU64LE buf off bits
                    | CString bs ->
                        let lim = min bs.Length (buf.Length - off)
                        for k = 0 to lim - 1 do buf.[off + k] <- bs.[k]
                    | CDataVec(dty, rawElts) ->
                        let elemTy =
                            match dty with
                            | TyArray(_, e) | TyVec(_, e) -> e
                            | _ -> ty
                        let esz = LlvmType.byteSizeOf elemTy
                        for k = 0 to rawElts.Length - 1 do
                            let eo = off + k * esz
                            let v = rawElts.[k]
                            if esz = 1 && eo < buf.Length then buf.[eo] <- byte v
                            elif esz = 2 && eo + 2 <= buf.Length then writeU16LE buf eo (uint16 v)
                            elif esz = 4 && eo + 4 <= buf.Length then writeU32LE buf eo (uint32 v)
                            elif esz = 8 && eo + 8 <= buf.Length then writeU64LE buf eo v
                    | CAggregate(aty, elemIds) ->
                        match aty with
                        | TyStruct(_, _, fields) ->
                            let lim = min elemIds.Length fields.Length
                            for k = 0 to lim - 1 do
                                let fOff, fTy = LlvmType.structFieldOffset aty k
                                writeConstBytes secName buf (off + fOff) fTy elemIds.[k]
                        | TyArray(_, elemTy) | TyVec(_, elemTy) ->
                            let esz = LlvmType.byteSizeOf elemTy
                            for k = 0 to elemIds.Length - 1 do
                                writeConstBytes secName buf (off + k * esz) elemTy elemIds.[k]
                        | _ -> ()
                    | CExprGep _ | CExprCast _ ->
                        match tryResolveConstPointer m globalSyms funcSyms vid with
                        | Some (sym, addend) ->
                            relocs.Add { Section = secName; Offset = off; TargetSymbol = sym; Addend = addend }
                        | None -> ()
                    | _ -> ()
                | _ -> ()

        for i = 0 to gCount - 1 do
            let g = m.Globals.[i]
            if g.InitValId >= 0 then
                let lay = layouts.[i]
                let buf = if lay.IsConst then rodata else data
                writeConstBytes lay.Section buf lay.Offset g.ValueTy g.InitValId

        rodata, data, layouts, relocs.ToArray()

    // =========================================================================
    // 3. Intrinsic Recognition
    // =========================================================================

    type private ParsedIntrinsic =
        | PinNoOp
        | PinIdentityArg0
        | PinUSubSat of bits: int
        | PinUAddSat of bits: int
        | PinSAddSat of bits: int
        | PinSSubSat of bits: int
        | PinBitReverse of bits: int
        | PinCore of LlvmIntrinsicKind

    let private parseArbitraryBitsSuffix (name: string) (prefix: string) : int option =
        if name.StartsWith(prefix, StringComparison.Ordinal) then
            let rest = name.Substring(prefix.Length)
            if rest.Length >= 2 && rest.[0] = 'i' then
                let mutable v = 0
                let mutable i = 1
                let mutable ok = true
                while i < rest.Length && rest.[i] >= '0' && rest.[i] <= '9' do
                    v <- v * 10 + (int rest.[i] - int '0')
                    i <- i + 1
                if i = 1 || v <= 0 || v > 64 then ok <- false
                if ok then Some v else None
            else None
        else None

    let private parseBitsSuffix (name: string) (prefix: string) : int option =
        if name.StartsWith(prefix, StringComparison.Ordinal) then
            let rest = name.Substring(prefix.Length)
            if rest.StartsWith("i64", StringComparison.Ordinal) then Some 64
            elif rest.StartsWith("i32", StringComparison.Ordinal) then Some 32
            elif rest.StartsWith("i16", StringComparison.Ordinal) then Some 16
            elif rest.StartsWith("i8", StringComparison.Ordinal) then Some 8
            else None
        else None

    let private parseFloatSuffix (name: string) (prefix: string) : bool option =
        if name.StartsWith(prefix, StringComparison.Ordinal) then
            let rest = name.Substring(prefix.Length)
            if rest.StartsWith("f64", StringComparison.Ordinal) then Some true
            elif rest.StartsWith("f32", StringComparison.Ordinal) then Some false
            else None
        else None

    let private tryClassifyIntrinsic (name: string) : ParsedIntrinsic option =
        if not (name.StartsWith("llvm.", StringComparison.Ordinal)) then None
        elif name.StartsWith("llvm.lifetime.", StringComparison.Ordinal)
             || name.StartsWith("llvm.dbg.", StringComparison.Ordinal)
             || name.StartsWith("llvm.assume", StringComparison.Ordinal)
             || name.StartsWith("llvm.experimental.noalias", StringComparison.Ordinal)
             || name.StartsWith("llvm.var.annotation", StringComparison.Ordinal) then
            Some PinNoOp
        elif name.StartsWith("llvm.expect.", StringComparison.Ordinal) then
            Some PinIdentityArg0
        elif name.StartsWith("llvm.memcpy.", StringComparison.Ordinal) then Some (PinCore IntrinMemcpy)
        elif name.StartsWith("llvm.memset.", StringComparison.Ordinal) then Some (PinCore IntrinMemset)
        elif name.StartsWith("llvm.memmove.", StringComparison.Ordinal) then Some (PinCore IntrinMemmove)
        elif name = "llvm.trap" || name = "llvm.debugtrap" then Some (PinCore IntrinTrap)
        else
            match parseBitsSuffix name "llvm.abs." with
            | Some b -> Some (PinCore (IntrinAbs b))
            | None ->
            match parseBitsSuffix name "llvm.smin." with
            | Some b -> Some (PinCore (IntrinSMin b))
            | None ->
            match parseBitsSuffix name "llvm.smax." with
            | Some b -> Some (PinCore (IntrinSMax b))
            | None ->
            match parseBitsSuffix name "llvm.umin." with
            | Some b -> Some (PinCore (IntrinUMin b))
            | None ->
            match parseBitsSuffix name "llvm.umax." with
            | Some b -> Some (PinCore (IntrinUMax b))
            | None ->
            match parseBitsSuffix name "llvm.ctlz." with
            | Some b -> Some (PinCore (IntrinCtlz b))
            | None ->
            match parseBitsSuffix name "llvm.cttz." with
            | Some b -> Some (PinCore (IntrinCttz b))
            | None ->
            match parseBitsSuffix name "llvm.ctpop." with
            | Some b -> Some (PinCore (IntrinCtpop b))
            | None ->
            match parseBitsSuffix name "llvm.bswap." with
            | Some b -> Some (PinCore (IntrinBswap b))
            | None ->
            match parseBitsSuffix name "llvm.fshl." with
            | Some b -> Some (PinCore (IntrinFshl b))
            | None ->
            match parseBitsSuffix name "llvm.fshr." with
            | Some b -> Some (PinCore (IntrinFshr b))
            | None ->
            match parseBitsSuffix name "llvm.usub.sat." with
            | Some b -> Some (PinUSubSat b)
            | None ->
            match parseBitsSuffix name "llvm.uadd.sat." with
            | Some b -> Some (PinUAddSat b)
            | None ->
            match parseBitsSuffix name "llvm.sadd.sat." with
            | Some b -> Some (PinSAddSat b)
            | None ->
            match parseBitsSuffix name "llvm.ssub.sat." with
            | Some b -> Some (PinSSubSat b)
            | None ->
            match parseArbitraryBitsSuffix name "llvm.bitreverse." with
            | Some b -> Some (PinBitReverse b)
            | None ->
            match parseFloatSuffix name "llvm.fma." with
            | Some true -> Some (PinCore IntrinFma64)
            | Some false -> Some (PinCore IntrinFma32)
            | None ->
            match parseFloatSuffix name "llvm.fmuladd." with
            | Some true -> Some (PinCore IntrinFma64)
            | Some false -> Some (PinCore IntrinFma32)
            | None ->
            match parseFloatSuffix name "llvm.fabs." with
            | Some is64 -> Some (PinCore (IntrinFAbs is64))
            | None ->
            match parseFloatSuffix name "llvm.sqrt." with
            | Some is64 -> Some (PinCore (IntrinFSqrt is64))
            | None ->
            match parseFloatSuffix name "llvm.floor." with
            | Some is64 -> Some (PinCore (IntrinFFloor is64))
            | None ->
            match parseFloatSuffix name "llvm.ceil." with
            | Some is64 -> Some (PinCore (IntrinFCeil is64))
            | None ->
            match parseFloatSuffix name "llvm.trunc." with
            | Some is64 -> Some (PinCore (IntrinFTrunc is64))
            | None ->
            match parseFloatSuffix name "llvm.rint." with
            | Some is64 -> Some (PinCore (IntrinFRint is64))
            | None ->
            match parseFloatSuffix name "llvm.nearbyint." with
            | Some is64 -> Some (PinCore (IntrinFRint is64))
            | None ->
            match parseFloatSuffix name "llvm.minnum." with
            | Some is64 -> Some (PinCore (IntrinFMin is64))
            | None ->
            match parseFloatSuffix name "llvm.minimum." with
            | Some is64 -> Some (PinCore (IntrinFMin is64))
            | None ->
            match parseFloatSuffix name "llvm.maxnum." with
            | Some is64 -> Some (PinCore (IntrinFMax is64))
            | None ->
            match parseFloatSuffix name "llvm.maximum." with
            | Some is64 -> Some (PinCore (IntrinFMax is64))
            | None ->
            match parseFloatSuffix name "llvm.copysign." with
            | Some is64 -> Some (PinCore (IntrinCopySign is64))
            | None -> None

    // =========================================================================
    // 4. Function Lowering: Mem2Reg + CFG + Instructions -> SsaFunc<LlvmCoreOp>
    // =========================================================================

    let private isPromotableScalarType (ty: LlvmType) : bool =
        match ty with
        | TyInt b -> b >= 1 && b <= 64
        | TyFloat | TyDouble | TyHalf | TyBFloat | TyPtr _ -> true
        | _ -> false

    let private lowerFunction
        (m: LlvmModule)
        (funcIdx: int)
        (fn: LlvmFunc)
        (runOpt: bool) : LoweredFunc =
        let nOrig = fn.Blocks.Length
        let getValTy (vid: int) : LlvmType =
            if vid >= 0 && vid < fn.Values.Length then
                LlvmAst.valueDefType fn.Values.[vid] m.Globals m.Aliases m.Functions
            else TyVoid

        // ---- Step 1: Build original CFG & Dominators ----
        let origSuccs = DenseMap.createForBlocks nOrig
        for b = 0 to nOrig - 1 do
            let ss = LlvmAst.termSuccs fn.Blocks.[b].Term
            let filtered = ResizeArray<BlockId>(ss.Length)
            for s in ss do
                if s >= 0 && s < nOrig then filtered.Add(BlockId.ofIndex s)
            DenseMap.set origSuccs (BlockId.ofIndex b) (filtered.ToArray())

        let origCfg : CfgView =
            { Entry = if nOrig > 0 then BlockId.ofIndex 0 else BlockId.invalid
              BlockCount = nOrig
              Succs = origSuccs }
        let origDom = Dominators.compute origCfg

        // ---- Step 2: Classify allocas into promotable (mem2reg) vs stack slots ----
        let candAllocas = Dictionary<int, LlvmType>() // allocaValId -> elemTy
        let nonPromotableAllocas = ResizeArray<int * LlvmType * int * bool>() // (valId, elemTy, align, hasDynCount)

        if nOrig > 0 then
            // Only entry-block fixed-count scalar allocas are candidates for mem2reg
            for ins in fn.Blocks.[0].Instrs do
                match ins.Op with
                | IAlloca(elemTy, None, _) when ins.ResultValId >= 0 && isPromotableScalarType elemTy ->
                    candAllocas.[ins.ResultValId] <- elemTy
                | _ -> ()

        let escaped = HashSet<int>()
        if candAllocas.Count > 0 then
            for b = 0 to nOrig - 1 do
                let blk = fn.Blocks.[b]
                for ins in blk.Instrs do
                    match ins.Op with
                    | ILoad(ptrVal, loadTy, _, isVol) when candAllocas.ContainsKey ptrVal ->
                        let ety = candAllocas.[ptrVal]
                        if isVol
                           || regClassOfType loadTy <> regClassOfType ety
                           || LlvmType.byteSizeOf loadTy <> LlvmType.byteSizeOf ety then
                            escaped.Add ptrVal |> ignore
                    | IStore(ptrVal, valId, _, isVol) ->
                        if candAllocas.ContainsKey valId then escaped.Add valId |> ignore
                        if candAllocas.ContainsKey ptrVal then
                            let ety = candAllocas.[ptrVal]
                            let vty = getValTy valId
                            if isVol
                               || regClassOfType vty <> regClassOfType ety
                               || LlvmType.byteSizeOf vty <> LlvmType.byteSizeOf ety then
                                escaped.Add ptrVal |> ignore
                    | op ->
                        for u in LlvmAst.instUses op do
                            if candAllocas.ContainsKey u then escaped.Add u |> ignore
                for u in LlvmAst.termUses blk.Term do
                    if candAllocas.ContainsKey u then escaped.Add u |> ignore

        let promotedSlotOfAlloca = Dictionary<int, int>() // allocaValId -> m2rSlot
        let promotedSlotTypes = ResizeArray<LlvmType>()
        for kv in candAllocas do
            if not (escaped.Contains kv.Key) then
                let slot = promotedSlotTypes.Count
                promotedSlotOfAlloca.[kv.Key] <- slot
                promotedSlotTypes.Add kv.Value

        // Assign frame stack slots to every non-promoted static alloca
        let stackSlotOfAlloca = Dictionary<int, int>() // allocaValId -> stackSlotIdx
        let stackSlots = ResizeArray<StackSlotInfo>()
        for b = 0 to nOrig - 1 do
            for ins in fn.Blocks.[b].Instrs do
                match ins.Op with
                | IAlloca(elemTy, countOpt, reqAlign) when ins.ResultValId >= 0 ->
                    if not (promotedSlotOfAlloca.ContainsKey ins.ResultValId) then
                        match countOpt with
                        | None ->
                            let sidx = stackSlots.Count
                            let sz = max 1 (LlvmType.byteSizeOf elemTy)
                            let al = max (max 1 reqAlign) (LlvmType.alignOf elemTy)
                            stackSlotOfAlloca.[ins.ResultValId] <- sidx
                            stackSlots.Add
                                { SlotIdx = sidx
                                  ByteSize = sz
                                  Align = al
                                  Escaped = true }
                        | Some _ ->
                            nonPromotableAllocas.Add(ins.ResultValId, elemTy, reqAlign, true)
                | _ -> ()

        // ---- Step 3: VReg & Instruction Builder ----
        let mutable nextVReg = 0
        let mutable nextInstrId = 0
        let freshVReg () =
            let v = VRegId.ofIndex nextVReg
            nextVReg <- nextVReg + 1
            v
        let freshInstrId () =
            let id = InstrId.ofIndex nextInstrId
            nextInstrId <- nextInstrId + 1
            id

        // Entry-block preamble instructions (materialized constants & stack/global/func addresses)
        let entryPreamble = ResizeArray<SsaInstr<LlvmCoreOp>>()
        let emitEntry (op: CoreOp<LlvmCoreOp>) (args: VRegId[]) (rc: int) : VRegId =
            let dst = freshVReg ()
            entryPreamble.Add(SsaGraph.mkInstr llvmOpTraits (freshInstrId ()) op dst args rc)
            dst

        let constIntCache = Dictionary<int64, VRegId>()
        let getConstInt (v: int64) : VRegId =
            match constIntCache.TryGetValue v with
            | true, vr -> vr
            | _ ->
                let vr = emitEntry (Const (ConstVal.CInt v)) [||] LlvmRegClass.Int
                constIntCache.[v] <- vr
                vr

        let getConstZeroForType (ty: LlvmType) : VRegId =
            match regClassOfType ty with
            | LlvmRegClass.F64 -> emitEntry (Const (ConstVal.CFloat 0.0)) [||] LlvmRegClass.F64
            | LlvmRegClass.F32 -> emitEntry (Custom (F32Const 0u)) [||] LlvmRegClass.F32
            | _ -> getConstInt 0L

        // Allocate parameter VRegs
        let paramCount = fn.ParamTys.Length
        let paramVRegs = Array.zeroCreate<VRegId> paramCount
        let paramKinds = Array.zeroCreate<LlvmValKind> paramCount
        let paramValIdToVReg = Dictionary<int, VRegId>()
        let mutable pIdx = 0
        for vid = 0 to fn.Values.Length - 1 do
            match fn.Values.[vid] with
            | VParam(pi, pty) when pi >= 0 && pi < paramCount ->
                let vr = freshVReg ()
                paramVRegs.[pi] <- vr
                paramKinds.[pi] <- valKindOfType pty
                paramValIdToVReg.[vid] <- vr
                pIdx <- pIdx + 1
            | _ -> ()
        // Ensure any unmapped param slot gets a valid VReg
        for i = 0 to paramCount - 1 do
            if not (VRegId.isValid paramVRegs.[i]) then
                paramVRegs.[i] <- freshVReg ()
                paramKinds.[i] <- valKindOfType fn.ParamTys.[i]

        // Map LLVM value IDs -> Core VRegIds (pre-allocate for instructions, materialize constants on demand)
        let llvmValToVReg = Array.create fn.Values.Length VRegId.invalid
        for kv in paramValIdToVReg do
            llvmValToVReg.[kv.Key] <- kv.Value

        // Pre-allocate VRegs for all non-promoted instructions & invoke results
        let isPromotedLoadInst (ins: LlvmInst) : int option =
            match ins.Op with
            | ILoad(ptrVal, _, _, false) when promotedSlotOfAlloca.ContainsKey ptrVal ->
                Some promotedSlotOfAlloca.[ptrVal]
            | _ -> None

        let isPromotedStoreInst (ins: LlvmInst) : (int * int) option =
            match ins.Op with
            | IStore(ptrVal, valId, _, false) when promotedSlotOfAlloca.ContainsKey ptrVal ->
                Some (promotedSlotOfAlloca.[ptrVal], valId)
            | _ -> None

        for b = 0 to nOrig - 1 do
            let blk = fn.Blocks.[b]
            for ins in blk.Instrs do
                if ins.ResultValId >= 0 && ins.ResultValId < llvmValToVReg.Length then
                    let skipAlloc =
                        promotedSlotOfAlloca.ContainsKey ins.ResultValId
                        || (isPromotedLoadInst ins).IsSome
                    if not skipAlloc then
                        llvmValToVReg.[ins.ResultValId] <- freshVReg ()
            match blk.Term with
            | TInvoke(_, _, _, resId, _, _, _) when resId >= 0 && resId < llvmValToVReg.Length ->
                llvmValToVReg.[resId] <- freshVReg ()
            | _ -> ()

        // Materialize module/function constants & constant expressions into entryPreamble
        let rec resolveVal (vid0: int) : VRegId =
            let vid =
                if vid0 >= 0 && vid0 < fn.Values.Length then
                    match fn.Values.[vid0] with
                    | VAlias ai when ai >= 0 && ai < m.Aliases.Length ->
                        resolveAliasTarget m m.Aliases.[ai].AliaseeValId
                    | _ -> vid0
                else vid0
            if vid < 0 || vid >= llvmValToVReg.Length then
                getConstInt 0L
            elif VRegId.isValid llvmValToVReg.[vid] then
                llvmValToVReg.[vid]
            else
                let vr =
                    match fn.Values.[vid] with
                    | VGlobal gi ->
                        emitEntry (Custom (GlobalAddr(gi, 0))) [||] LlvmRegClass.Int
                    | VFunc fi ->
                        emitEntry (Custom (FuncAddr fi)) [||] LlvmRegClass.Int
                    | VConst c ->
                        materializeConst c
                    | _ ->
                        getConstInt 0L
                llvmValToVReg.[vid] <- vr
                vr

        and materializeConst (c: LlvmConst) : VRegId =
            match c with
            | CZero ty | CUndef ty | CPoison ty -> getConstZeroForType ty
            | CInt(bits, v) -> getConstInt (maskBits bits v)
            | CFloat32(bits, _) -> emitEntry (Custom (F32Const bits)) [||] LlvmRegClass.F32
            | CFloat64(bits, d) ->
                if SsaGraph.isFloatNan d || SsaGraph.isFloatNegZero d then
                    emitEntry (Custom (F64ConstBits bits)) [||] LlvmRegClass.F64
                else
                    emitEntry (Const (ConstVal.CFloat d)) [||] LlvmRegClass.F64
            | CExprCast(cop, src, dstTy) ->
                let sv = resolveVal src
                let sty = getValTy src
                let sb = match sty with TyInt b -> b | TyFloat -> 32 | _ -> 64
                let db = match dstTy with TyInt b -> b | TyFloat -> 32 | _ -> 64
                let sf = LlvmType.isFloatScalar sty
                let df = LlvmType.isFloatScalar dstTy
                if (cop = CastBitCast || cop = CastPtrToInt || cop = CastIntToPtr || cop = CastAddrSpaceCast) && not sf && not df then
                    sv
                else
                    emitEntry (Custom (CastOp(cop, sb, db, sf, df))) [| sv |] (regClassOfType dstTy)
            | CExprGep(_, elemTy, baseVal, indices, _) ->
                let bv = resolveVal baseVal
                let byteOff = computeConstGepOffset fn.Values elemTy indices
                if byteOff = 0L then bv
                else
                    // Check if baseVal is directly a GlobalAddr so we fold into GlobalAddr(gi, off)
                    let baseResolved =
                        if baseVal >= 0 && baseVal < fn.Values.Length then
                            match fn.Values.[baseVal] with
                            | VGlobal gi when byteOff >= int64 Int32.MinValue && byteOff <= int64 Int32.MaxValue ->
                                Some (emitEntry (Custom (GlobalAddr(gi, int byteOff))) [||] LlvmRegClass.Int)
                            | _ -> None
                        else None
                    match baseResolved with
                    | Some gvr -> gvr
                    | None ->
                        let ov = getConstInt byteOff
                        emitEntry Add [| bv; ov |] LlvmRegClass.Int
            | CExprBinOp(bop, a, b, ty) ->
                let av = resolveVal a
                let bv = resolveVal b
                let bits = match ty with TyInt b -> b | _ -> 64
                if bits = 64 then
                    let cop =
                        match bop with
                        | BinOpAdd -> Add | BinOpSub -> Sub | BinOpMul -> Mul
                        | BinOpAnd -> And | BinOpOr -> Or | BinOpXor -> Xor
                        | BinOpShl -> Shl | BinOpLShr -> LShr | BinOpAShr -> AShr
                        | BinOpSDiv -> SDiv | BinOpSRem -> SRem | BinOpUDiv -> UDiv | BinOpURem -> URem
                        | _ -> Add
                    emitEntry cop [| av; bv |] LlvmRegClass.Int
                else
                    emitEntry (Custom (INarrowBinOp(bits, bop))) [| av; bv |] LlvmRegClass.Int
            | CExprCmp(isF, pred, a, b) ->
                let av = resolveVal a
                let bv = resolveVal b
                if isF then
                    let is64 = match getValTy a with TyDouble -> true | _ -> false
                    emitEntry (Custom (FCmpExact(is64, pred))) [| av; bv |] LlvmRegClass.Int
                else
                    let bits = match getValTy a with TyInt w -> w | _ -> 64
                    emitEntry (Custom (ICmpExact(bits, pred))) [| av; bv |] LlvmRegClass.Int
            | CExprSelect(c, t, f, ty) ->
                let cv = resolveVal c
                let tv = resolveVal t
                let fv = resolveVal f
                emitEntry Select [| cv; tv; fv |] (regClassOfType ty)
            | _ -> getConstInt 0L

        // ---- Step 4: Cytron Mem2Reg SSA Promotion using Rbt.Compiler.Core.Ssa.placePhis ----
        let m2rSlotCount = promotedSlotTypes.Count
        let m2rPhisByBlock : ResizeArray<int * VRegId * ResizeArray<int * VRegId>>[] =
            Array.init nOrig (fun _ -> ResizeArray())
        let m2rLoadReplacement = Dictionary<int, VRegId>() // loadResultValId -> promoted VRegId

        if m2rSlotCount > 0 && nOrig > 0 then
            let defBlocks = Array.init m2rSlotCount (fun _ -> ResizeArray<BlockId>())
            let defBlockSeen = Array.init m2rSlotCount (fun _ -> DenseBitset.createForBlocks nOrig)
            for oi = 0 to origDom.DomPreorder.Length - 1 do
                let bid = origDom.DomPreorder.[oi]
                let bi = BlockId.index bid
                for ins in fn.Blocks.[bi].Instrs do
                    match isPromotedStoreInst ins with
                    | Some (slot, _) ->
                        if not (DenseBitset.contains defBlockSeen.[slot] bid) then
                            DenseBitset.add defBlockSeen.[slot] bid
                            defBlocks.[slot].Add bid
                    | None -> ()

            let defBlocksMap = DenseMap.createForVRegs m2rSlotCount
            for s = 0 to m2rSlotCount - 1 do
                DenseMap.set defBlocksMap (VRegId.ofIndex s) (defBlocks.[s].ToArray())
            let phiVarsByBlock = Ssa.placePhis origCfg origDom m2rSlotCount defBlocksMap
            let phiSlotLookup = Array.init nOrig (fun _ -> Dictionary<int, int>()) // b -> (slot -> idx in m2rPhisByBlock.[b])

            for bi = 0 to nOrig - 1 do
                let slotsAtBlock = DenseMap.getOr phiVarsByBlock (BlockId.ofIndex bi) [||]
                for sv in slotsAtBlock do
                    let slot = VRegId.index sv
                    if slot >= 0 && slot < m2rSlotCount && not (phiSlotLookup.[bi].ContainsKey slot) then
                        let vr = freshVReg ()
                        let idx = m2rPhisByBlock.[bi].Count
                        m2rPhisByBlock.[bi].Add(slot, vr, ResizeArray<int * VRegId>())
                        phiSlotLookup.[bi].[slot] <- idx

            // Iterative dominator-tree preorder renaming
            let stacks = Array.init m2rSlotCount (fun s ->
                let st = ResizeArray<VRegId>()
                st.Add(getConstZeroForType promotedSlotTypes.[s])
                st)

            let resolveForM2R (vid: int) : VRegId =
                match m2rLoadReplacement.TryGetValue vid with
                | true, vr -> vr
                | _ -> resolveVal vid

            // Frame stack for iterative DFS over origDom.DomChildren: (blockIdx, entered: bool, pushCounts: int[])
            let dfs = ResizeArray<int * bool * int[]>()
            dfs.Add(0, false, [||])
            while dfs.Count > 0 do
                let lastIdx = dfs.Count - 1
                let b, entered, pushed = dfs.[lastIdx]
                dfs.RemoveAt lastIdx
                if entered then
                    for slot = 0 to m2rSlotCount - 1 do
                        let cnt = pushed.[slot]
                        for _ = 1 to cnt do
                            let st = stacks.[slot]
                            if st.Count > 1 then st.RemoveAt(st.Count - 1)
                else
                    let pushCounts = Array.zeroCreate<int> m2rSlotCount
                    // Push promoted phis defined at start of block b
                    for i = 0 to m2rPhisByBlock.[b].Count - 1 do
                        let slot, vr, _ = m2rPhisByBlock.[b].[i]
                        stacks.[slot].Add vr
                        pushCounts.[slot] <- pushCounts.[slot] + 1

                    // Walk instructions in block b
                    for ins in fn.Blocks.[b].Instrs do
                        match isPromotedLoadInst ins with
                        | Some slot ->
                            let st = stacks.[slot]
                            let curV = st.[st.Count - 1]
                            if ins.ResultValId >= 0 then
                                m2rLoadReplacement.[ins.ResultValId] <- curV
                                if ins.ResultValId < llvmValToVReg.Length then
                                    llvmValToVReg.[ins.ResultValId] <- curV
                        | None ->
                            match isPromotedStoreInst ins with
                            | Some (slot, valId) ->
                                let vv = resolveForM2R valId
                                stacks.[slot].Add vv
                                pushCounts.[slot] <- pushCounts.[slot] + 1
                            | None -> ()

                    // Fill promoted phi operands in every successor of b
                    let succs = DenseMap.getOr origSuccs (BlockId.ofIndex b) [||]
                    for sBid in succs do
                        let si = BlockId.index sBid
                        for i = 0 to m2rPhisByBlock.[si].Count - 1 do
                            let slot, _, incList = m2rPhisByBlock.[si].[i]
                            let st = stacks.[slot]
                            incList.Add(b, st.[st.Count - 1])

                    // Push post-order cleanup, then dom children in reverse order
                    dfs.Add(b, true, pushCounts)
                    let children = DenseMap.getOr origDom.DomChildren (BlockId.ofIndex b) [||]
                    for ci = children.Length - 1 downto 0 do
                        dfs.Add(BlockId.index children.[ci], false, [||])

        // ---- Step 5: Lower Reachable Blocks, Instructions, Switches & Phis ----
        let reachableOrig = DenseBitset.createForBlocks nOrig
        for oi = 0 to origDom.RpoOrder.Length - 1 do
            DenseBitset.add reachableOrig origDom.RpoOrder.[oi]

        let ssaBlocks = ResizeArray<ResizeArray<SsaInstr<LlvmCoreOp>>>()
        let ssaPhis = ResizeArray<ResizeArray<SsaPhi>>()
        let ssaTerms = ResizeArray<SsaTerm>()
        let addBlock () : int =
            let id = ssaBlocks.Count
            ssaBlocks.Add(ResizeArray<SsaInstr<LlvmCoreOp>>())
            ssaPhis.Add(ResizeArray<SsaPhi>())
            ssaTerms.Add(Unreachable)
            id

        // Reserve block IDs 0..nOrig-1 corresponding 1:1 with original LLVM blocks
        for _ = 0 to nOrig - 1 do ignore (addBlock ())

        // Track actual Core predecessor block IDs for each original edge (origPred, origTarget)
        // so switch-expansion blocks properly feed phi incoming edges!
        let actualEdgePreds = Dictionary<struct (int * int), ResizeArray<int>>()
        let recordEdgePred (origPred: int) (origTarget: int) (actualPred: int) =
            let key = struct (origPred, origTarget)
            let lst =
                match actualEdgePreds.TryGetValue key with
                | true, xs -> xs
                | _ ->
                    let xs = ResizeArray<int>()
                    actualEdgePreds.[key] <- xs
                    xs
            let mutable found = false
            for i = 0 to lst.Count - 1 do if lst.[i] = actualPred then found <- true
            if not found then lst.Add actualPred

        // Optional flattened aggregate fields for extractvalue/insertvalue
        let aggFields = Dictionary<int, VRegId[]>()

        let emitIn (blkIdx: int) (op: CoreOp<LlvmCoreOp>) (dst: VRegId) (args: VRegId[]) (rc: int) =
            ssaBlocks.[blkIdx].Add(SsaGraph.mkInstr llvmOpTraits (freshInstrId ()) op dst args rc)

        let emitFresh (blkIdx: int) (op: CoreOp<LlvmCoreOp>) (args: VRegId[]) (rc: int) : VRegId =
            let d = freshVReg ()
            emitIn blkIdx op d args rc
            d

        let emitCallCore
            (blkIdx: int)
            (calleeValId: int)
            (fnTyOpt: LlvmType option)
            (args: int[])
            (resValId: int)
            (resTy: LlvmType) =
            let dst = if resValId >= 0 && resValId < llvmValToVReg.Length then llvmValToVReg.[resValId] else VRegId.invalid
            let retRc = regClassOfType resTy
            let resolvedCallee =
                if calleeValId >= 0 && calleeValId < fn.Values.Length then
                    match fn.Values.[calleeValId] with
                    | VAlias ai when ai >= 0 && ai < m.Aliases.Length ->
                        resolveAliasTarget m m.Aliases.[ai].AliaseeValId
                    | _ -> calleeValId
                else calleeValId

            let directFuncIdx =
                if resolvedCallee >= 0 && resolvedCallee < fn.Values.Length then
                    match fn.Values.[resolvedCallee] with
                    | VFunc fi -> Some fi
                    | _ -> None
                else None

            let handledIntrinsic =
                match directFuncIdx with
                | Some fi when fi >= 0 && fi < m.Functions.Length ->
                    match tryClassifyIntrinsic m.Functions.[fi].Name with
                    | Some PinNoOp -> true
                    | Some PinIdentityArg0 ->
                        if VRegId.isValid dst && args.Length >= 1 then
                            emitIn blkIdx Copy dst [| resolveVal args.[0] |] retRc
                        true
                    | Some (PinUSubSat bits) ->
                        if VRegId.isValid dst && args.Length >= 2 then
                            let a0 = resolveVal args.[0]
                            let a1 = resolveVal args.[1]
                            let zero = getConstInt 0L
                            let gt, diff =
                                match bits with
                                | 64 ->
                                    emitFresh blkIdx UCmpGt [| a0; a1 |] LlvmRegClass.Int,
                                    emitFresh blkIdx Sub [| a0; a1 |] LlvmRegClass.Int
                                | 32 ->
                                    emitFresh blkIdx (IntBin(IntWidth.W32, IntBinOp.UCmpGt)) [| a0; a1 |] LlvmRegClass.Int,
                                    emitFresh blkIdx (IntBin(IntWidth.W32, IntBinOp.Sub)) [| a0; a1 |] LlvmRegClass.Int
                                | 16 ->
                                    emitFresh blkIdx (IntBin(IntWidth.W16, IntBinOp.UCmpGt)) [| a0; a1 |] LlvmRegClass.Int,
                                    emitFresh blkIdx (IntBin(IntWidth.W16, IntBinOp.Sub)) [| a0; a1 |] LlvmRegClass.Int
                                | 8 ->
                                    emitFresh blkIdx (IntBin(IntWidth.W8, IntBinOp.UCmpGt)) [| a0; a1 |] LlvmRegClass.Int,
                                    emitFresh blkIdx (IntBin(IntWidth.W8, IntBinOp.Sub)) [| a0; a1 |] LlvmRegClass.Int
                                | _ ->
                                    emitFresh blkIdx (Custom (ICmpExact(bits, ICmpUGT))) [| a0; a1 |] LlvmRegClass.Int,
                                    emitFresh blkIdx (Custom (INarrowBinOp(bits, BinOpSub))) [| a0; a1 |] LlvmRegClass.Int
                            emitIn blkIdx Select dst [| gt; diff; zero |] LlvmRegClass.Int
                        true
                    | Some (PinUAddSat bits) ->
                        if VRegId.isValid dst && args.Length >= 2 then
                            let a0 = resolveVal args.[0]
                            let a1 = resolveVal args.[1]
                            let maxU = getConstInt (maskBits bits -1L)
                            let sum, ovf =
                                match bits with
                                | 64 ->
                                    let s = emitFresh blkIdx Add [| a0; a1 |] LlvmRegClass.Int
                                    s, emitFresh blkIdx UCmpLt [| s; a0 |] LlvmRegClass.Int
                                | 32 ->
                                    let s = emitFresh blkIdx (IntBin(IntWidth.W32, IntBinOp.Add)) [| a0; a1 |] LlvmRegClass.Int
                                    s, emitFresh blkIdx (IntBin(IntWidth.W32, IntBinOp.UCmpLt)) [| s; a0 |] LlvmRegClass.Int
                                | 16 ->
                                    let s = emitFresh blkIdx (IntBin(IntWidth.W16, IntBinOp.Add)) [| a0; a1 |] LlvmRegClass.Int
                                    s, emitFresh blkIdx (IntBin(IntWidth.W16, IntBinOp.UCmpLt)) [| s; a0 |] LlvmRegClass.Int
                                | 8 ->
                                    let s = emitFresh blkIdx (IntBin(IntWidth.W8, IntBinOp.Add)) [| a0; a1 |] LlvmRegClass.Int
                                    s, emitFresh blkIdx (IntBin(IntWidth.W8, IntBinOp.UCmpLt)) [| s; a0 |] LlvmRegClass.Int
                                | _ ->
                                    let s = emitFresh blkIdx (Custom (INarrowBinOp(bits, BinOpAdd))) [| a0; a1 |] LlvmRegClass.Int
                                    s, emitFresh blkIdx (Custom (ICmpExact(bits, ICmpULT))) [| s; a0 |] LlvmRegClass.Int
                            emitIn blkIdx Select dst [| ovf; maxU; sum |] LlvmRegClass.Int
                        true
                    | Some (PinSAddSat bits) ->
                        if VRegId.isValid dst && args.Length >= 2 then
                            let a0 = resolveVal args.[0]
                            let a1 = resolveVal args.[1]
                            if bits < 64 then
                                let sa = emitFresh blkIdx (SExt bits) [| a0 |] LlvmRegClass.Int
                                let sb = emitFresh blkIdx (SExt bits) [| a1 |] LlvmRegClass.Int
                                let sum = emitFresh blkIdx Add [| sa; sb |] LlvmRegClass.Int
                                let minS = getConstInt (-(1L <<< (bits - 1)))
                                let maxS = getConstInt ((1L <<< (bits - 1)) - 1L)
                                let hiClamped = emitFresh blkIdx Min [| sum; maxS |] LlvmRegClass.Int
                                let clamped = emitFresh blkIdx Max [| hiClamped; minS |] LlvmRegClass.Int
                                emitIn blkIdx (Trunc bits) dst [| clamped |] LlvmRegClass.Int
                            else
                                let zero = getConstInt 0L
                                let minS = getConstInt (-9223372036854775807L - 1L)
                                let maxS = getConstInt 9223372036854775807L
                                let sum = emitFresh blkIdx Add [| a0; a1 |] LlvmRegClass.Int
                                let x0 = emitFresh blkIdx Xor [| a0; sum |] LlvmRegClass.Int
                                let x1 = emitFresh blkIdx Xor [| a1; sum |] LlvmRegClass.Int
                                let ovfBits = emitFresh blkIdx And [| x0; x1 |] LlvmRegClass.Int
                                let ovf = emitFresh blkIdx CmpLt [| ovfBits; zero |] LlvmRegClass.Int
                                let aNeg = emitFresh blkIdx CmpLt [| a0; zero |] LlvmRegClass.Int
                                let satVal = emitFresh blkIdx Select [| aNeg; minS; maxS |] LlvmRegClass.Int
                                emitIn blkIdx Select dst [| ovf; satVal; sum |] LlvmRegClass.Int
                        true
                    | Some (PinSSubSat bits) ->
                        if VRegId.isValid dst && args.Length >= 2 then
                            let a0 = resolveVal args.[0]
                            let a1 = resolveVal args.[1]
                            if bits < 64 then
                                let sa = emitFresh blkIdx (SExt bits) [| a0 |] LlvmRegClass.Int
                                let sb = emitFresh blkIdx (SExt bits) [| a1 |] LlvmRegClass.Int
                                let diff = emitFresh blkIdx Sub [| sa; sb |] LlvmRegClass.Int
                                let minS = getConstInt (-(1L <<< (bits - 1)))
                                let maxS = getConstInt ((1L <<< (bits - 1)) - 1L)
                                let hiClamped = emitFresh blkIdx Min [| diff; maxS |] LlvmRegClass.Int
                                let clamped = emitFresh blkIdx Max [| hiClamped; minS |] LlvmRegClass.Int
                                emitIn blkIdx (Trunc bits) dst [| clamped |] LlvmRegClass.Int
                            else
                                let zero = getConstInt 0L
                                let minS = getConstInt (-9223372036854775807L - 1L)
                                let maxS = getConstInt 9223372036854775807L
                                let diff = emitFresh blkIdx Sub [| a0; a1 |] LlvmRegClass.Int
                                let x0 = emitFresh blkIdx Xor [| a0; a1 |] LlvmRegClass.Int
                                let x1 = emitFresh blkIdx Xor [| a0; diff |] LlvmRegClass.Int
                                let ovfBits = emitFresh blkIdx And [| x0; x1 |] LlvmRegClass.Int
                                let ovf = emitFresh blkIdx CmpLt [| ovfBits; zero |] LlvmRegClass.Int
                                let aNeg = emitFresh blkIdx CmpLt [| a0; zero |] LlvmRegClass.Int
                                let satVal = emitFresh blkIdx Select [| aNeg; minS; maxS |] LlvmRegClass.Int
                                emitIn blkIdx Select dst [| ovf; satVal; diff |] LlvmRegClass.Int
                        true
                    | Some (PinBitReverse bits) ->
                        if VRegId.isValid dst && args.Length >= 1 then
                            let src0 = resolveVal args.[0]
                            let x0 =
                                if bits < 64 then emitFresh blkIdx (Trunc bits) [| src0 |] LlvmRegClass.Int
                                else src0
                            let swapStage (x: VRegId) (mask: int64) (sh: int64) : VRegId =
                                let km = getConstInt mask
                                let ks = getConstInt sh
                                let lo = emitFresh blkIdx And [| x; km |] LlvmRegClass.Int
                                let loSh = emitFresh blkIdx Shl [| lo; ks |] LlvmRegClass.Int
                                let hiSh = emitFresh blkIdx LShr [| x; ks |] LlvmRegClass.Int
                                let hi = emitFresh blkIdx And [| hiSh; km |] LlvmRegClass.Int
                                emitFresh blkIdx Or [| loSh; hi |] LlvmRegClass.Int
                            let x1 = swapStage x0 0x5555555555555555L 1L
                            let x2 = swapStage x1 0x3333333333333333L 2L
                            let x3 = swapStage x2 0x0F0F0F0F0F0F0F0FL 4L
                            let x4 = swapStage x3 0x00FF00FF00FF00FFL 8L
                            let x5 = swapStage x4 0x0000FFFF0000FFFFL 16L
                            let k32 = getConstInt 32L
                            let hi32 = emitFresh blkIdx Shl [| x5; k32 |] LlvmRegClass.Int
                            let lo32 = emitFresh blkIdx LShr [| x5; k32 |] LlvmRegClass.Int
                            if bits = 64 then
                                emitIn blkIdx Or dst [| hi32; lo32 |] LlvmRegClass.Int
                            else
                                let rev64 = emitFresh blkIdx Or [| hi32; lo32 |] LlvmRegClass.Int
                                let kRem = getConstInt (int64 (64 - bits))
                                emitIn blkIdx LShr dst [| rev64; kRem |] LlvmRegClass.Int
                        true
                    | Some (PinCore ik) ->
                        match ik with
                        | IntrinMemcpy | IntrinMemset | IntrinMemmove ->
                            // LLVM memcpy/memset/memmove take (dst, src/val, len, isvolatile)
                            if args.Length >= 3 then
                                let a0 = resolveVal args.[0]
                                let a1 = resolveVal args.[1]
                                let a2 = resolveVal args.[2]
                                emitIn blkIdx (Custom (Intrinsic ik)) VRegId.invalid [| a0; a1; a2 |] LlvmRegClass.Int
                        | IntrinTrap ->
                            emitIn blkIdx (Custom (Intrinsic ik)) VRegId.invalid [||] LlvmRegClass.Int
                        | IntrinAbs _ | IntrinCtlz _ | IntrinCttz _ ->
                            // LLVM abs/ctlz/cttz take (x, is_zero_poison_i1) -> pass x
                            if VRegId.isValid dst && args.Length >= 1 then
                                emitIn blkIdx (Custom (Intrinsic ik)) dst [| resolveVal args.[0] |] retRc
                        | IntrinCtpop _ | IntrinBswap _
                        | IntrinFAbs _ | IntrinFSqrt _ | IntrinFFloor _ | IntrinFCeil _ | IntrinFTrunc _ | IntrinFRint _ ->
                            if VRegId.isValid dst && args.Length >= 1 then
                                emitIn blkIdx (Custom (Intrinsic ik)) dst [| resolveVal args.[0] |] retRc
                        | IntrinSMin _ | IntrinSMax _ | IntrinUMin _ | IntrinUMax _
                        | IntrinFMin _ | IntrinFMax _ | IntrinCopySign _ ->
                            if VRegId.isValid dst && args.Length >= 2 then
                                emitIn blkIdx (Custom (Intrinsic ik)) dst [| resolveVal args.[0]; resolveVal args.[1] |] retRc
                        | IntrinFshl _ | IntrinFshr _ | IntrinFma32 ->
                            if VRegId.isValid dst && args.Length >= 3 then
                                emitIn blkIdx (Custom (Intrinsic ik)) dst [| resolveVal args.[0]; resolveVal args.[1]; resolveVal args.[2] |] retRc
                        | IntrinFma64 ->
                            if VRegId.isValid dst && args.Length >= 3 then
                                emitIn blkIdx Fma dst [| resolveVal args.[0]; resolveVal args.[1]; resolveVal args.[2] |] LlvmRegClass.F64
                        true
                    | None -> false
                | _ -> false

            if not handledIntrinsic then
                let paramTysFromSig =
                    match fnTyOpt with
                    | Some (TyFunc(_, pts, _)) -> pts
                    | _ ->
                        match directFuncIdx with
                        | Some fi when fi >= 0 && fi < m.Functions.Length -> m.Functions.[fi].ParamTys
                        | _ -> [||]
                let argVRegs = Array.zeroCreate<VRegId> args.Length
                let argKinds = Array.zeroCreate<LlvmValKind> args.Length
                for i = 0 to args.Length - 1 do
                    argVRegs.[i] <- resolveVal args.[i]
                    let aty =
                        if i < paramTysFromSig.Length then paramTysFromSig.[i]
                        else getValTy args.[i]
                    argKinds.[i] <- valKindOfType aty
                let retKind = valKindOfType resTy
                match directFuncIdx with
                | Some fi ->
                    emitIn blkIdx (Custom (DirectCall(fi, retKind, argKinds))) dst argVRegs retRc
                | None ->
                    let calleeVr = resolveVal calleeValId
                    let allArgs = Array.zeroCreate<VRegId> (1 + args.Length)
                    allArgs.[0] <- calleeVr
                    for i = 0 to args.Length - 1 do allArgs.[1 + i] <- argVRegs.[i]
                    emitIn blkIdx (Custom (IndirectCall(retKind, argKinds))) dst allArgs retRc

        // Emit body instructions & terminators for all reachable original blocks
        for oi = 0 to origDom.RpoOrder.Length - 1 do
            let b = BlockId.index origDom.RpoOrder.[oi]
            let blk = fn.Blocks.[b]

            for ins in blk.Instrs do
                let dst =
                    if ins.ResultValId >= 0 && ins.ResultValId < llvmValToVReg.Length then
                        llvmValToVReg.[ins.ResultValId]
                    else VRegId.invalid
                let resRc = regClassOfType ins.ResultTy

                match ins.Op with
                | IPhi _ -> () // lowered in phi pass below
                | IAlloca(elemTy, countOpt, reqAlign) ->
                    if promotedSlotOfAlloca.ContainsKey ins.ResultValId then ()
                    else
                        match stackSlotOfAlloca.TryGetValue ins.ResultValId with
                        | true, sidx ->
                            emitIn b (Custom (StackAddr(sidx, 0))) dst [||] LlvmRegClass.Int
                        | _ ->
                            match countOpt with
                            | Some cntVal ->
                                let cv = resolveVal cntVal
                                let esz = max 1 (LlvmType.byteSizeOf elemTy)
                                let al = max 16 (max reqAlign (LlvmType.alignOf elemTy))
                                emitIn b (Custom (DynAlloca(esz, al))) dst [| cv |] LlvmRegClass.Int
                            | None -> ()
                | ILoad(ptrVal, elemTy, _, isVol) ->
                    if (isPromotedLoadInst ins).IsSome then ()
                    else
                        let pv = resolveVal ptrVal
                        match elemTy with
                        | TyStruct(_, _, fields) when fields.Length > 0 ->
                            let fVRs = Array.zeroCreate<VRegId> fields.Length
                            for fi = 0 to fields.Length - 1 do
                                let fOff, fTy = LlvmType.structFieldOffset elemTy fi
                                let fPtr =
                                    if fOff = 0 then pv
                                    else emitFresh b Add [| pv; getConstInt (int64 fOff) |] LlvmRegClass.Int
                                let fSz = max 1 (LlvmType.byteSizeOf fTy)
                                let fIsF = LlvmType.isFloatScalar fTy
                                fVRs.[fi] <- emitFresh b (Custom (LlvmLoad(fSz, fIsF, isVol))) [| fPtr |] (regClassOfType fTy)
                            aggFields.[ins.ResultValId] <- fVRs
                            emitIn b Copy dst [| fVRs.[0] |] (regClassOfType fields.[0])
                        | _ ->
                            let bsz = max 1 (LlvmType.byteSizeOf elemTy)
                            let isF = LlvmType.isFloatScalar elemTy
                            emitIn b (Custom (LlvmLoad(bsz, isF, isVol))) dst [| pv |] resRc
                | IStore(ptrVal, valId, _, isVol) ->
                    if (isPromotedStoreInst ins).IsSome then ()
                    else
                        let pv = resolveVal ptrVal
                        let vty = getValTy valId
                        match vty with
                        | TyStruct(_, _, fields) when fields.Length > 0 && aggFields.ContainsKey valId ->
                            let fVRs = aggFields.[valId]
                            let lim = min fields.Length fVRs.Length
                            for fi = 0 to lim - 1 do
                                let fOff, fTy = LlvmType.structFieldOffset vty fi
                                let fPtr =
                                    if fOff = 0 then pv
                                    else emitFresh b Add [| pv; getConstInt (int64 fOff) |] LlvmRegClass.Int
                                let fSz = max 1 (LlvmType.byteSizeOf fTy)
                                let fIsF = LlvmType.isFloatScalar fTy
                                emitIn b (Custom (LlvmStore(fSz, fIsF, isVol))) VRegId.invalid [| fPtr; fVRs.[fi] |] LlvmRegClass.Int
                        | _ ->
                            let vv = resolveVal valId
                            let bsz = max 1 (LlvmType.byteSizeOf vty)
                            let isF = LlvmType.isFloatScalar vty
                            emitIn b (Custom (LlvmStore(bsz, isF, isVol))) VRegId.invalid [| pv; vv |] LlvmRegClass.Int
                | IGep(_, sourceElemTy, basePtr, indices) ->
                    let mutable curPtr = resolveVal basePtr
                    let mutable constByteOff = 0L
                    let mutable curTy = sourceElemTy
                    for k = 0 to indices.Length - 1 do
                        let idxValId = indices.[k]
                        let isConstIdx, constIdxVal =
                            if idxValId >= 0 && idxValId < fn.Values.Length then
                                match fn.Values.[idxValId] with
                                | VConst(CInt(_, v)) -> true, v
                                | VConst(CZero _) -> true, 0L
                                | _ -> false, 0L
                            else false, 0L
                        if k = 0 then
                            let esz = int64 (LlvmType.byteSizeOf sourceElemTy)
                            if isConstIdx then
                                constByteOff <- constByteOff + constIdxVal * esz
                            elif esz <> 0L then
                                let iv = resolveVal idxValId
                                let ivTy = getValTy idxValId
                                let iv64 =
                                    match ivTy with
                                    | TyInt w when w < 64 ->
                                        emitFresh b (SExt w) [| iv |] LlvmRegClass.Int
                                    | _ -> iv
                                let scaled =
                                    if esz = 1L then iv64
                                    else emitFresh b Mul [| iv64; getConstInt esz |] LlvmRegClass.Int
                                curPtr <- emitFresh b Add [| curPtr; scaled |] LlvmRegClass.Int
                        else
                            match curTy with
                            | TyStruct _ ->
                                let fOff, nextTy = LlvmType.structFieldOffset curTy (int constIdxVal)
                                constByteOff <- constByteOff + int64 fOff
                                curTy <- nextTy
                            | TyArray(_, elemTy) | TyVec(_, elemTy) ->
                                let esz = int64 (LlvmType.byteSizeOf elemTy)
                                if isConstIdx then
                                    constByteOff <- constByteOff + constIdxVal * esz
                                elif esz <> 0L then
                                    let iv = resolveVal idxValId
                                    let ivTy = getValTy idxValId
                                    let iv64 =
                                        match ivTy with
                                        | TyInt w when w < 64 ->
                                            emitFresh b (SExt w) [| iv |] LlvmRegClass.Int
                                        | _ -> iv
                                    let scaled =
                                        if esz = 1L then iv64
                                        else emitFresh b Mul [| iv64; getConstInt esz |] LlvmRegClass.Int
                                    curPtr <- emitFresh b Add [| curPtr; scaled |] LlvmRegClass.Int
                                curTy <- elemTy
                            | _ -> ()
                    if constByteOff = 0L then
                        emitIn b Copy dst [| curPtr |] LlvmRegClass.Int
                    else
                        emitIn b Add dst [| curPtr; getConstInt constByteOff |] LlvmRegClass.Int
                | IBinOp(bop, lhs, rhs, _) ->
                    let lv = resolveVal lhs
                    let rv = resolveVal rhs
                    match ins.ResultTy with
                    | TyDouble ->
                        let cop =
                            match bop with
                            | BinOpAdd -> FAdd
                            | BinOpSub -> FSub
                            | BinOpMul -> FMul
                            | BinOpSDiv | BinOpUDiv -> FDiv
                            | _ -> FAdd
                        emitIn b cop dst [| lv; rv |] LlvmRegClass.F64
                    | TyFloat | TyHalf | TyBFloat ->
                        emitIn b (Custom (F32BinOp bop)) dst [| lv; rv |] LlvmRegClass.F32
                    | TyInt 64 ->
                        let cop =
                            match bop with
                            | BinOpAdd -> Add | BinOpSub -> Sub | BinOpMul -> Mul
                            | BinOpUDiv -> UDiv | BinOpSDiv -> SDiv | BinOpURem -> URem | BinOpSRem -> SRem
                            | BinOpShl -> Shl | BinOpLShr -> LShr | BinOpAShr -> AShr
                            | BinOpAnd -> And | BinOpOr -> Or | BinOpXor -> Xor
                            | _ -> Add
                        emitIn b cop dst [| lv; rv |] LlvmRegClass.Int
                    | TyInt bits ->
                        let wOpt =
                            match bits with
                            | 8 -> ValueSome IntWidth.W8
                            | 16 -> ValueSome IntWidth.W16
                            | 32 -> ValueSome IntWidth.W32
                            | _ -> ValueNone
                        let ibOpOpt =
                            match bop with
                            | BinOpAdd -> ValueSome IntBinOp.Add | BinOpSub -> ValueSome IntBinOp.Sub | BinOpMul -> ValueSome IntBinOp.Mul
                            | BinOpUDiv -> ValueSome IntBinOp.UDiv | BinOpSDiv -> ValueSome IntBinOp.SDiv
                            | BinOpURem -> ValueSome IntBinOp.URem | BinOpSRem -> ValueSome IntBinOp.SRem
                            | BinOpShl -> ValueSome IntBinOp.Shl | BinOpLShr -> ValueSome IntBinOp.LShr | BinOpAShr -> ValueSome IntBinOp.AShr
                            | BinOpAnd -> ValueSome IntBinOp.And | BinOpOr -> ValueSome IntBinOp.Or | BinOpXor -> ValueSome IntBinOp.Xor
                            | _ -> ValueNone
                        match wOpt, ibOpOpt with
                        | ValueSome w, ValueSome ibOp ->
                            emitIn b (IntBin(w, ibOp)) dst [| lv; rv |] LlvmRegClass.Int
                        | _ ->
                            emitIn b (Custom (INarrowBinOp(bits, bop))) dst [| lv; rv |] LlvmRegClass.Int
                    | _ ->
                        emitIn b Add dst [| lv; rv |] LlvmRegClass.Int
                | IUnOp(uop, src, _) ->
                    let sv = resolveVal src
                    match ins.ResultTy with
                    | TyDouble -> emitIn b FNeg dst [| sv |] LlvmRegClass.F64
                    | TyFloat | TyHalf | TyBFloat -> emitIn b (Custom (F32UnOp uop)) dst [| sv |] LlvmRegClass.F32
                    | _ -> emitIn b Neg dst [| sv |] LlvmRegClass.Int
                | ICast(cop, src, dstTy) ->
                    let sv = resolveVal src
                    let sty = getValTy src
                    let sb =
                        match sty with
                        | TyInt w -> w
                        | TyFloat | TyHalf | TyBFloat -> 32
                        | TyDouble | TyPtr _ -> 64
                        | _ -> 64
                    let db =
                        match dstTy with
                        | TyInt w -> w
                        | TyFloat | TyHalf | TyBFloat -> 32
                        | TyDouble | TyPtr _ -> 64
                        | _ -> 64
                    let sf = LlvmType.isFloatScalar sty
                    let df = LlvmType.isFloatScalar dstTy
                    if (cop = CastPtrToInt || cop = CastIntToPtr || cop = CastAddrSpaceCast || cop = CastBitCast)
                       && not sf && not df && sb = db then
                        emitIn b Copy dst [| sv |] LlvmRegClass.Int
                    elif cop = CastBitCast && sf && df && sb = db then
                        emitIn b Copy dst [| sv |] (regClassOfType dstTy)
                    elif cop = CastBitCast && sf && not df && sb = 32 && db = 32 then
                        emitIn b (BitCast LlvmBitCastTag.F32ToI32) dst [| sv |] LlvmRegClass.Int
                    elif cop = CastBitCast && not sf && df && sb = 32 && db = 32 then
                        emitIn b (BitCast LlvmBitCastTag.I32ToF32) dst [| sv |] LlvmRegClass.F32
                    elif cop = CastBitCast && sf && not df && sb = 64 && db = 64 then
                        emitIn b (BitCast LlvmBitCastTag.F64ToI64) dst [| sv |] LlvmRegClass.Int
                    elif cop = CastBitCast && not sf && df && sb = 64 && db = 64 then
                        emitIn b (BitCast LlvmBitCastTag.I64ToF64) dst [| sv |] LlvmRegClass.F64
                    elif cop = CastTrunc && not sf && not df then
                        emitIn b (Trunc db) dst [| sv |] LlvmRegClass.Int
                    elif cop = CastZExt && not sf && not df then
                        emitIn b (ZExt sb) dst [| sv |] LlvmRegClass.Int
                    elif cop = CastSExt && not sf && not df then
                        if db >= 64 then
                            emitIn b (SExt sb) dst [| sv |] LlvmRegClass.Int
                        else
                            let ext = emitFresh b (SExt sb) [| sv |] LlvmRegClass.Int
                            emitIn b (Trunc db) dst [| ext |] LlvmRegClass.Int
                    else
                        emitIn b (Custom (CastOp(cop, sb, db, sf, df))) dst [| sv |] (regClassOfType dstTy)
                | ICmp(isFloat, pred, lhs, rhs) ->
                    let lv = resolveVal lhs
                    let rv = resolveVal rhs
                    let lty = getValTy lhs
                    if isFloat then
                        let is64 = match lty with TyDouble -> true | _ -> false
                        emitIn b (Custom (FCmpExact(is64, pred))) dst [| lv; rv |] LlvmRegClass.Int
                    else
                        let bits = match lty with TyInt w -> w | _ -> 64
                        if bits = 64 then
                            match pred with
                            | ICmpEQ -> emitIn b CmpEq dst [| lv; rv |] LlvmRegClass.Int
                            | ICmpNE -> emitIn b CmpNe dst [| lv; rv |] LlvmRegClass.Int
                            | ICmpSLT -> emitIn b CmpLt dst [| lv; rv |] LlvmRegClass.Int
                            | ICmpSLE -> emitIn b CmpLe dst [| lv; rv |] LlvmRegClass.Int
                            | ICmpSGT -> emitIn b CmpGt dst [| lv; rv |] LlvmRegClass.Int
                            | ICmpSGE -> emitIn b CmpGe dst [| lv; rv |] LlvmRegClass.Int
                            | ICmpULT -> emitIn b UCmpLt dst [| lv; rv |] LlvmRegClass.Int
                            | ICmpULE -> emitIn b UCmpLe dst [| lv; rv |] LlvmRegClass.Int
                            | ICmpUGT -> emitIn b UCmpGt dst [| lv; rv |] LlvmRegClass.Int
                            | ICmpUGE -> emitIn b UCmpGe dst [| lv; rv |] LlvmRegClass.Int
                            | _ -> emitIn b (Custom (ICmpExact(64, pred))) dst [| lv; rv |] LlvmRegClass.Int
                        else
                            let wOpt =
                                match bits with
                                | 8 -> ValueSome IntWidth.W8
                                | 16 -> ValueSome IntWidth.W16
                                | 32 -> ValueSome IntWidth.W32
                                | _ -> ValueNone
                            let cmpOpOpt =
                                match pred with
                                | ICmpEQ -> ValueSome IntBinOp.CmpEq | ICmpNE -> ValueSome IntBinOp.CmpNe
                                | ICmpSLT -> ValueSome IntBinOp.CmpLt | ICmpSLE -> ValueSome IntBinOp.CmpLe
                                | ICmpSGT -> ValueSome IntBinOp.CmpGt | ICmpSGE -> ValueSome IntBinOp.CmpGe
                                | ICmpULT -> ValueSome IntBinOp.UCmpLt | ICmpULE -> ValueSome IntBinOp.UCmpLe
                                | ICmpUGT -> ValueSome IntBinOp.UCmpGt | ICmpUGE -> ValueSome IntBinOp.UCmpGe
                                | _ -> ValueNone
                            match wOpt, cmpOpOpt with
                            | ValueSome w, ValueSome cmpOp ->
                                emitIn b (IntBin(w, cmpOp)) dst [| lv; rv |] LlvmRegClass.Int
                            | _ ->
                                emitIn b (Custom (ICmpExact(bits, pred))) dst [| lv; rv |] LlvmRegClass.Int
                | ISelect(cond, tv, fv) ->
                    emitIn b Select dst [| resolveVal cond; resolveVal tv; resolveVal fv |] resRc
                | IFreeze src ->
                    emitIn b Copy dst [| resolveVal src |] resRc
                | IFence ->
                    emitIn b Fence VRegId.invalid [||] LlvmRegClass.Int
                | IAtomicRmw(binOp, ptrVal, valId) ->
                    let bsz = max 1 (LlvmType.byteSizeOf ins.ResultTy)
                    emitIn b (Custom (AtomicRmw(binOp, bsz))) dst [| resolveVal ptrVal; resolveVal valId |] LlvmRegClass.Int
                | ICmpXchg(ptrVal, cmpVal, newVal) ->
                    let vty = getValTy cmpVal
                    let bsz = max 1 (LlvmType.byteSizeOf vty)
                    let pv = resolveVal ptrVal
                    let cv = resolveVal cmpVal
                    let nv = resolveVal newVal
                    emitIn b (Custom (CmpXchg bsz)) dst [| pv; cv; nv |] LlvmRegClass.Int
                    let okVr = emitFresh b (Custom (ICmpExact(bsz * 8, ICmpEQ))) [| dst; cv |] LlvmRegClass.Int
                    aggFields.[ins.ResultValId] <- [| dst; okVr |]
                | IExtractVal(agg, idxs) ->
                    let fi = if idxs.Length > 0 then idxs.[0] else 0
                    match aggFields.TryGetValue agg with
                    | true, arr when fi >= 0 && fi < arr.Length ->
                        emitIn b Copy dst [| arr.[fi] |] resRc
                    | _ ->
                        emitIn b Copy dst [| resolveVal agg |] resRc
                | IInsertVal(agg, elt, idxs) ->
                    let fi = if idxs.Length > 0 then idxs.[0] else 0
                    let ev = resolveVal elt
                    let baseArr =
                        match aggFields.TryGetValue agg with
                        | true, arr -> Array.copy arr
                        | _ ->
                            let nFields =
                                match ins.ResultTy with
                                | TyStruct(_, _, fs) -> fs.Length
                                | TyArray(n, _) -> n
                                | _ -> fi + 1
                            Array.init (max nFields (fi + 1)) (fun _ -> getConstInt 0L)
                    if fi >= 0 && fi < baseArr.Length then baseArr.[fi] <- ev
                    aggFields.[ins.ResultValId] <- baseArr
                    emitIn b Copy dst [| baseArr.[0] |] resRc
                | ICall(calleeValId, fnTyOpt, args) ->
                    emitCallCore b calleeValId fnTyOpt args ins.ResultValId ins.ResultTy
                | IExtractElt _ | IInsertElt _ | IShuffleVec _ ->
                    emitIn b Copy dst [| getConstZeroForType ins.ResultTy |] resRc

            // Lower terminator
            match blk.Term with
            | TRet None ->
                ssaTerms.[b] <- Return ValueNone
            | TRet (Some rv) ->
                ssaTerms.[b] <- Return (ValueSome (resolveVal rv))
            | TBr t ->
                recordEdgePred b t b
                ssaTerms.[b] <- Jump (BlockId.ofIndex t)
            | TCondBr(cond, t, f) ->
                recordEdgePred b t b
                recordEdgePred b f b
                ssaTerms.[b] <- Branch(resolveVal cond, BlockId.ofIndex t, BlockId.ofIndex f)
            | TSwitch(cond, defB, cases) ->
                let cv = resolveVal cond
                let condBits = match getValTy cond with TyInt w -> w | _ -> 64
                if cases.Length = 0 then
                    recordEdgePred b defB b
                    ssaTerms.[b] <- Jump (BlockId.ofIndex defB)
                else
                    let mutable curBlk = b
                    for ci = 0 to cases.Length - 1 do
                        let cval, cbb = cases.[ci]
                        let kvr = getConstInt (maskBits condBits cval)
                        let cmpVr =
                            if condBits = 64 then
                                emitFresh curBlk CmpEq [| cv; kvr |] LlvmRegClass.Int
                            else
                                emitFresh curBlk (Custom (ICmpExact(condBits, ICmpEQ))) [| cv; kvr |] LlvmRegClass.Int
                        let nextFalse =
                            if ci = cases.Length - 1 then
                                recordEdgePred b defB curBlk
                                defB
                            else
                                addBlock ()
                        recordEdgePred b cbb curBlk
                        ssaTerms.[curBlk] <- Branch(cmpVr, BlockId.ofIndex cbb, BlockId.ofIndex nextFalse)
                        curBlk <- nextFalse
            | TInvoke(calleeValId, fnTyOpt, args, resId, resTy, normalBB, _) ->
                emitCallCore b calleeValId fnTyOpt args resId resTy
                recordEdgePred b normalBB b
                ssaTerms.[b] <- Jump (BlockId.ofIndex normalBB)
            | TUnreachable ->
                ssaTerms.[b] <- Unreachable

        // Build SsaPhis for both original LLVM IPhi instructions AND promoted mem2reg phis
        // (Must happen BEFORE prepending entryPreamble to block 0, because IPhi incoming
        //  constants may call resolveVal and append new constants to entryPreamble!)
        let expandPhiIncoming (targetBB: int) (rawIncoming: seq<int * VRegId>) : PhiIncoming[] =
            let out = ResizeArray<PhiIncoming>()
            let seenPred = HashSet<int>()
            for (origPred, vr) in rawIncoming do
                if DenseBitset.contains reachableOrig (BlockId.ofIndex origPred) then
                    match actualEdgePreds.TryGetValue(struct (origPred, targetBB)) with
                    | true, actualPreds ->
                        for ap in actualPreds do
                            if seenPred.Add ap then
                                out.Add { Pred = BlockId.ofIndex ap; Value = vr }
                    | _ -> ()
            out.ToArray()

        for oi = 0 to origDom.RpoOrder.Length - 1 do
            let b = BlockId.index origDom.RpoOrder.[oi]
            // Promoted mem2reg phis
            for i = 0 to m2rPhisByBlock.[b].Count - 1 do
                let _, phiVr, incList = m2rPhisByBlock.[b].[i]
                let incArr = expandPhiIncoming b incList
                if incArr.Length > 0 then
                    ssaPhis.[b].Add { Result = phiVr; OrigVar = phiVr; Incoming = incArr }
            // Original LLVM IPhi instructions
            for ins in fn.Blocks.[b].Instrs do
                match ins.Op with
                | IPhi(_, inc) when ins.ResultValId >= 0 && ins.ResultValId < llvmValToVReg.Length ->
                    let phiVr = llvmValToVReg.[ins.ResultValId]
                    let mapped = inc |> Array.map (fun (vid, pb) -> pb, resolveVal vid)
                    let incArr = expandPhiIncoming b mapped
                    if incArr.Length > 0 then
                        ssaPhis.[b].Add { Result = phiVr; OrigVar = phiVr; Incoming = incArr }
                | _ -> ()

        // Prepend entryPreamble to block 0 (after ALL resolveVal calls, including phis!)
        if nOrig > 0 && entryPreamble.Count > 0 then
            let combined = ResizeArray<SsaInstr<LlvmCoreOp>>(entryPreamble.Count + ssaBlocks.[0].Count)
            for i = 0 to entryPreamble.Count - 1 do combined.Add entryPreamble.[i]
            for i = 0 to ssaBlocks.[0].Count - 1 do combined.Add ssaBlocks.[0].[i]
            ssaBlocks.[0] <- combined

        // Assemble SsaFunc<LlvmCoreOp>
        let totalBlocks = ssaBlocks.Count
        let blockMap = DenseMap.createForBlocks totalBlocks
        for bi = 0 to totalBlocks - 1 do
            DenseMap.set blockMap (BlockId.ofIndex bi)
                { Id = BlockId.ofIndex bi
                  Phis = ssaPhis.[bi].ToArray()
                  Instrs = ssaBlocks.[bi].ToArray()
                  Term = ssaTerms.[bi] }

        let paramRcMap = DenseMap.createForVRegs nextVReg
        for i = 0 to paramCount - 1 do
            DenseMap.set paramRcMap paramVRegs.[i] (regClassOfValKind paramKinds.[i])

        let rawSsa : SsaFunc<LlvmCoreOp> =
            { Entry = if totalBlocks > 0 then BlockId.ofIndex 0 else BlockId.invalid
              BlockCount = totalBlocks
              VRegCount = nextVReg
              NextInstrId = nextInstrId
              Params = paramVRegs
              ParamRegClasses = paramRcMap
              Blocks = blockMap }

        // ---- Step 6: Run Rbt.Compiler.Core Batch 1+2 Optimization Pipeline ----
        let finalSsa =
            if not runOpt || totalBlocks = 0 then rawSsa
            else
                // Sound MemOpt classifier + alias predicate for LLVM memory ops!
                let memSpaceOf (isFloat: bool) (bytes: int) : int =
                    if not isFloat then 0
                    elif bytes = 8 then 1
                    else 2

                let classifyMem (ins: SsaInstr<LlvmCoreOp>) (lookupDef: VRegId -> SsaInstr<LlvmCoreOp> voption) : MemAccess =
                    match ins.Op with
                    | Custom (LlvmLoad(sz, isF, false)) when ins.Args.Length = 1 ->
                        let b, off = MemOpt.canonicalizeAddr lookupDef ins.Args.[0]
                        MemAccess.MemLoad { Base = b; Offset = off; Space = memSpaceOf isF sz; Size = sz }
                    | Custom (LlvmStore(sz, isF, false)) when ins.Args.Length = 2 ->
                        let b, off = MemOpt.canonicalizeAddr lookupDef ins.Args.[0]
                        MemAccess.MemStore ({ Base = b; Offset = off; Space = memSpaceOf isF sz; Size = sz }, ins.Args.[1])
                    | _ ->
                        match ins.Effect with
                        | ReadMemory -> MemUnknownRead
                        | WriteMemory -> MemUnknownWrite
                        | Pure | MayTrap | Barrier -> MemNone

                // Pre-check provenance of base VRegs for sound non-aliasing of distinct stack slots
                let mayAliasLlvm (a: MemLoc) (b: MemLoc) : bool =
                    if VRegId.index a.Base = VRegId.index b.Base then
                        let aSz = max 1 a.Size
                        let bSz = max 1 b.Size
                        a.Offset < b.Offset + int64 bSz && b.Offset < a.Offset + int64 aSz
                    else true

                let baseCfg = Pipeline.defaultOptConfig llvmOpTraits
                let optCfg : OptPipelineConfig<LlvmCoreOp> =
                    { baseCfg with
                        DceCfgConfig = { DceCfg.defaultConfig with CoalesceCrossClass = false }
                        MemOptConfig =
                            { MemOpt.defaultConfig<LlvmCoreOp> with
                                ClassifyAccess = ValueSome classifyMem
                                MayAlias = mayAliasLlvm }
                        VerifyAfterEveryPass = true
                        MaxFixpointIters = 4 }
                Pipeline.standardOptPipeline optCfg rawSsa

        { FuncIdx = funcIdx
          Name = fn.Name
          RetKind = valKindOfType fn.RetTy
          ParamKinds = paramKinds
          StackSlots = stackSlots.ToArray()
          Ssa = finalSsa }

    // =========================================================================
    // 5. Module Lowering Entry Point
    // =========================================================================

    let lowerModule (runOpt: bool) (m: LlvmModule) : LoweredModule =
        let funcSyms = Array.init m.Functions.Length (fun i ->
            if m.Functions.[i].Name.Length > 0 then m.Functions.[i].Name
            else "__llvm_fn_" + string i)
        let rodata, data, globalLayouts, dataRelocs = layoutGlobals m funcSyms
        let loweredFuncs = ResizeArray<LoweredFunc>()
        for i = 0 to m.Functions.Length - 1 do
            let fn = m.Functions.[i]
            if not fn.IsProto && fn.Blocks.Length > 0 then
                loweredFuncs.Add(lowerFunction m i fn runOpt)
        { Source = m
          Rodata = rodata
          Data = data
          Globals = globalLayouts
          DataRelocs = dataRelocs
          FuncSymbolNames = funcSyms
          Functions = loweredFuncs.ToArray() }
