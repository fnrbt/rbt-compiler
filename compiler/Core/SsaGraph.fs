namespace Rbt.Compiler.Core

// =============================================================================
// Rbt.Compiler.Core.SsaGraph — Freestanding Generic SSA Function Representation
// =============================================================================
// Directly reuses Rbt.Compiler.Core opaque IDs (BlockId, VRegId, InstrId),
// DenseBitset, DenseMap, CfgView, DomInfo, SsaPhi, PhiIncoming, and InstrDefUse
// so all à la carte optimization passes (SCCP, GVN, LICM, DCE/CFG, Schedule)
// operate natively on a single shared IR parameterized by target `'CustomOp`.
// =============================================================================

[<Struct; RequireQualifiedAccess>]
type ConstVal =
    | CInt of intVal: int64
    | CBool of boolVal: bool
    | CFloat of floatVal: float

[<Struct>]
type EffectKind =
    /// Pure value computation: no memory access, no side effects, cannot trap.
    | Pure
    /// Reads memory: cannot move across WriteMemory or Barrier; DCE-able if result unused.
    | ReadMemory
    /// Writes memory: DCE root, blocks reordering of memory ops.
    | WriteMemory
    /// Value computation that may trap (e.g. div/rem by zero): not speculatively hoistable.
    | MayTrap
    /// Full memory/execution/SIMT barrier (e.g. barrier, atomic, call): full fence + DCE root.
    | Barrier

[<Struct; RequireQualifiedAccess>]
type IntWidth =
    | W8
    | W16
    | W32
    | W64

[<Struct; RequireQualifiedAccess>]
type IntBinOp =
    | Add
    | Sub
    | Mul
    | SDiv
    | SRem
    | UDiv
    | URem
    | And
    | Or
    | Xor
    | Shl
    | LShr
    | AShr
    | CmpEq
    | CmpNe
    | CmpLt
    | CmpLe
    | CmpGt
    | CmpGe
    | UCmpLt
    | UCmpLe
    | UCmpGt
    | UCmpGe
    | Min
    | Max

[<Struct; RequireQualifiedAccess>]
type IntUnOp =
    | Neg
    | BitNot

type CoreOp<'CustomOp> =
    | Const of ConstVal
    | Copy
    | Add
    | Sub
    | Mul
    | SDiv
    | SRem
    | UDiv
    | URem
    | FAdd
    | FSub
    | FMul
    | FDiv
    | FNeg
    | Fma
    | Neg
    | BitNot
    | And
    | Or
    | Xor
    | Shl
    | LShr
    | AShr
    | CmpEq
    | CmpNe
    | CmpLt
    | CmpLe
    | CmpGt
    | CmpGe
    | UCmpLt
    | UCmpLe
    | UCmpGt
    | UCmpGe
    | FCmpEq
    | FCmpNe
    | FCmpLt
    | FCmpLe
    | FCmpGt
    | FCmpGe
    | Select
    | Min
    | Max
    | FMin
    | FMax
    | FClamp
    | Trunc of bits: int
    | SExt of fromBits: int
    | ZExt of fromBits: int
    | Cast of typeTag: int
    | BitCast of typeTag: int
    | IntBin of width: IntWidth * intOp: IntBinOp
    | IntUn of width: IntWidth * intOp: IntUnOp
    | Load
    | Store
    | Call of calleeTag: int
    | Fence
    | Custom of 'CustomOp

type SsaInstr<'CustomOp> =
    { Id: InstrId
      Op: CoreOp<'CustomOp>
      Dst: VRegId
      Args: VRegId[]
      Effect: EffectKind
      RegClass: int }

type SsaTerm =
    | Jump of target: BlockId
    | Branch of cond: VRegId * ifTrue: BlockId * ifFalse: BlockId
    | Return of value: VRegId voption
    | Unreachable

type SsaBlock<'CustomOp> =
    { Id: BlockId
      Phis: SsaPhi[]
      Instrs: SsaInstr<'CustomOp>[]
      Term: SsaTerm }

type SsaFunc<'CustomOp> =
    { Entry: BlockId
      BlockCount: int
      VRegCount: int
      NextInstrId: int
      Params: VRegId[]
      ParamRegClasses: DenseMap<VRegId, int>
      Blocks: DenseMap<BlockId, SsaBlock<'CustomOp>> }

type OpTraits<'CustomOp> =
    { EffectOf: 'CustomOp -> EffectKind
      IsCommutative: 'CustomOp -> bool
      OpTag: 'CustomOp -> int
      CustomEquals: 'CustomOp -> 'CustomOp -> bool
      EvalConst: 'CustomOp -> ConstVal[] -> ConstVal voption
      /// Target fusion / algebraic rewrite hook:
      /// given (op, args, defLookup) -> ValueSome (newOp, newArgs) or ValueNone.
      TryFuse: CoreOp<'CustomOp> -> VRegId[] -> (VRegId -> SsaInstr<'CustomOp> voption) -> (CoreOp<'CustomOp> * VRegId[]) voption }

module OpTraits =
    /// Default traits for functions with no custom ops (`unit`).
    let unitTraits : OpTraits<unit> =
        { EffectOf = fun () -> Barrier
          IsCommutative = fun () -> false
          OpTag = fun () -> 0
          CustomEquals = fun () () -> true
          EvalConst = fun () _ -> ValueNone
          TryFuse = fun _ _ _ -> ValueNone }

module IntWidth =
    let inline bits (w: IntWidth) : int =
        match w with
        | IntWidth.W8 -> 8
        | IntWidth.W16 -> 16
        | IntWidth.W32 -> 32
        | IntWidth.W64 -> 64

    let inline tag (w: IntWidth) : int =
        match w with
        | IntWidth.W8 -> 0
        | IntWidth.W16 -> 1
        | IntWidth.W32 -> 2
        | IntWidth.W64 -> 3

    let inline binOpTag (op: IntBinOp) : int =
        match op with
        | IntBinOp.Add -> 0 | IntBinOp.Sub -> 1 | IntBinOp.Mul -> 2
        | IntBinOp.SDiv -> 3 | IntBinOp.SRem -> 4 | IntBinOp.UDiv -> 5 | IntBinOp.URem -> 6
        | IntBinOp.And -> 7 | IntBinOp.Or -> 8 | IntBinOp.Xor -> 9
        | IntBinOp.Shl -> 10 | IntBinOp.LShr -> 11 | IntBinOp.AShr -> 12
        | IntBinOp.CmpEq -> 13 | IntBinOp.CmpNe -> 14 | IntBinOp.CmpLt -> 15
        | IntBinOp.CmpLe -> 16 | IntBinOp.CmpGt -> 17 | IntBinOp.CmpGe -> 18
        | IntBinOp.UCmpLt -> 19 | IntBinOp.UCmpLe -> 20 | IntBinOp.UCmpGt -> 21 | IntBinOp.UCmpGe -> 22
        | IntBinOp.Min -> 23 | IntBinOp.Max -> 24

    let inline unOpTag (op: IntUnOp) : int =
        match op with
        | IntUnOp.Neg -> 0 | IntUnOp.BitNot -> 1

    let inline maskU64 (w: IntWidth) : uint64 =
        match w with
        | IntWidth.W8 -> 0xFFUL
        | IntWidth.W16 -> 0xFFFFUL
        | IntWidth.W32 -> 0xFFFFFFFFUL
        | IntWidth.W64 -> 0xFFFFFFFFFFFFFFFFUL

    let inline maskI64 (w: IntWidth) : int64 = int64 (maskU64 w)

    /// Zero-extend low `fromBits` bits of `v` into a 64-bit value.
    let inline zeroExtendBits (fromBits: int) (v: int64) : int64 =
        if fromBits <= 0 then 0L
        elif fromBits >= 64 then v
        else int64 (uint64 v &&& ((1UL <<< fromBits) - 1UL))

    /// Sign-extend low `fromBits` bits of `v` into a 64-bit signed value.
    let inline signExtendBits (fromBits: int) (v: int64) : int64 =
        if fromBits <= 0 then 0L
        elif fromBits >= 64 then v
        else
            let sh = 64 - fromBits
            (v <<< sh) >>> sh

    /// Truncate/wrap `v` to unsigned `w`-bit representation (zero-extended in 64-bit container).
    let inline truncateUnsigned (w: IntWidth) (v: int64) : int64 =
        match w with
        | IntWidth.W64 -> v
        | _ -> int64 (uint64 v &&& maskU64 w)

    /// Sign-extend low `w` bits of `v` to a signed 64-bit integer.
    let inline signExtend (w: IntWidth) (v: int64) : int64 =
        match w with
        | IntWidth.W8 -> int64 (sbyte v)
        | IntWidth.W16 -> int64 (int16 v)
        | IntWidth.W32 -> int64 (int32 v)
        | IntWidth.W64 -> v

    let inline minSigned (w: IntWidth) : int64 =
        match w with
        | IntWidth.W8 -> -128L
        | IntWidth.W16 -> -32768L
        | IntWidth.W32 -> -2147483648L
        | IntWidth.W64 -> -9223372036854775807L - 1L

    /// Exact width-aware constant folding for unary integer ops.
    let evalUnOp (w: IntWidth) (op: IntUnOp) (arg: ConstVal) : ConstVal voption =
        match op, arg with
        | IntUnOp.Neg, ConstVal.CInt a ->
            ValueSome (ConstVal.CInt (truncateUnsigned w (-a)))
        | IntUnOp.BitNot, ConstVal.CInt a ->
            ValueSome (ConstVal.CInt (truncateUnsigned w (~~~a)))
        | IntUnOp.BitNot, ConstVal.CBool b ->
            ValueSome (ConstVal.CBool (not b))
        | _ -> ValueNone

    /// Exact width-aware constant folding for binary integer ops (wrapping arithmetic,
    /// narrow shift range 0 <= sh < bits, narrow signed overflow guard for minSigned / -1).
    let evalBinOp (w: IntWidth) (op: IntBinOp) (arg0: ConstVal) (arg1: ConstVal) : ConstVal voption =
        let bw = bits w
        match arg0, arg1 with
        | ConstVal.CInt rawA, ConstVal.CInt rawB ->
            let ua = uint64 rawA &&& maskU64 w
            let ub = uint64 rawB &&& maskU64 w
            let sa = signExtend w rawA
            let sb = signExtend w rawB
            match op with
            | IntBinOp.Add -> ValueSome (ConstVal.CInt (truncateUnsigned w (rawA + rawB)))
            | IntBinOp.Sub -> ValueSome (ConstVal.CInt (truncateUnsigned w (rawA - rawB)))
            | IntBinOp.Mul -> ValueSome (ConstVal.CInt (truncateUnsigned w (rawA * rawB)))
            | IntBinOp.SDiv ->
                if sb = 0L || (sa = minSigned w && sb = -1L) then ValueNone
                else ValueSome (ConstVal.CInt (truncateUnsigned w (sa / sb)))
            | IntBinOp.SRem ->
                if sb = 0L || (sa = minSigned w && sb = -1L) then ValueNone
                else ValueSome (ConstVal.CInt (truncateUnsigned w (sa % sb)))
            | IntBinOp.UDiv ->
                if ub = 0UL then ValueNone
                else ValueSome (ConstVal.CInt (int64 ((ua / ub) &&& maskU64 w)))
            | IntBinOp.URem ->
                if ub = 0UL then ValueNone
                else ValueSome (ConstVal.CInt (int64 ((ua % ub) &&& maskU64 w)))
            | IntBinOp.And -> ValueSome (ConstVal.CInt (int64 (ua &&& ub)))
            | IntBinOp.Or -> ValueSome (ConstVal.CInt (int64 (ua ||| ub)))
            | IntBinOp.Xor -> ValueSome (ConstVal.CInt (int64 (ua ^^^ ub)))
            | IntBinOp.Shl ->
                if rawB >= 0L && rawB < int64 bw then
                    ValueSome (ConstVal.CInt (int64 ((ua <<< int rawB) &&& maskU64 w)))
                else ValueNone
            | IntBinOp.LShr ->
                if rawB >= 0L && rawB < int64 bw then
                    ValueSome (ConstVal.CInt (int64 (ua >>> int rawB)))
                else ValueNone
            | IntBinOp.AShr ->
                if rawB >= 0L && rawB < int64 bw then
                    ValueSome (ConstVal.CInt (truncateUnsigned w (sa >>> int rawB)))
                else ValueNone
            | IntBinOp.CmpEq -> ValueSome (ConstVal.CBool (ua = ub))
            | IntBinOp.CmpNe -> ValueSome (ConstVal.CBool (ua <> ub))
            | IntBinOp.CmpLt -> ValueSome (ConstVal.CBool (sa < sb))
            | IntBinOp.CmpLe -> ValueSome (ConstVal.CBool (sa <= sb))
            | IntBinOp.CmpGt -> ValueSome (ConstVal.CBool (sa > sb))
            | IntBinOp.CmpGe -> ValueSome (ConstVal.CBool (sa >= sb))
            | IntBinOp.UCmpLt -> ValueSome (ConstVal.CBool (ua < ub))
            | IntBinOp.UCmpLe -> ValueSome (ConstVal.CBool (ua <= ub))
            | IntBinOp.UCmpGt -> ValueSome (ConstVal.CBool (ua > ub))
            | IntBinOp.UCmpGe -> ValueSome (ConstVal.CBool (ua >= ub))
            | IntBinOp.Min -> ValueSome (ConstVal.CInt (truncateUnsigned w (if sa < sb then sa else sb)))
            | IntBinOp.Max -> ValueSome (ConstVal.CInt (truncateUnsigned w (if sa > sb then sa else sb)))
        | ConstVal.CBool a, ConstVal.CBool b ->
            match op with
            | IntBinOp.And -> ValueSome (ConstVal.CBool (a && b))
            | IntBinOp.Or -> ValueSome (ConstVal.CBool (a || b))
            | IntBinOp.Xor -> ValueSome (ConstVal.CBool (a <> b))
            | IntBinOp.CmpEq -> ValueSome (ConstVal.CBool (a = b))
            | IntBinOp.CmpNe -> ValueSome (ConstVal.CBool (a <> b))
            | _ -> ValueNone
        | _ -> ValueNone

type VerifyError =
    | InvalidEntryBlock of entry: BlockId * blockCount: int
    | MissingBlock of block: BlockId
    | BlockIdMismatch of expected: BlockId * actual: BlockId
    | InvalidSuccessor of fromBlock: BlockId * target: BlockId * blockCount: int
    | CfgEdgeAsymmetry of fromBlock: BlockId * toBlock: BlockId
    | EntryBlockHasPhis of entry: BlockId * phiCount: int
    | InvalidVRegId of block: BlockId * context: string * vreg: VRegId * vregCount: int
    | DuplicateDefinition of vreg: VRegId * firstBlock: BlockId * secondBlock: BlockId
    | PhiMissingPredecessor of block: BlockId * phiResult: VRegId * missingPred: BlockId
    | PhiDuplicatePredecessor of block: BlockId * phiResult: VRegId * dupPred: BlockId
    | PhiInvalidPredecessor of block: BlockId * phiResult: VRegId * invalidPred: BlockId
    | PhiIncomingNotDefined of block: BlockId * phiResult: VRegId * pred: BlockId * value: VRegId
    | PhiIncomingNotDominated of block: BlockId * phiResult: VRegId * pred: BlockId * value: VRegId * defBlock: BlockId
    | UndefinedOperand of block: BlockId * instrIndex: int * operand: VRegId
    | UseNotDominated of block: BlockId * instrIndex: int * operand: VRegId * defBlock: BlockId
    | WrongArity of block: BlockId * instrIndex: int * expectedMin: int * expectedMax: int * actual: int
    | MissingDst of block: BlockId * instrIndex: int
    | UnexpectedDst of block: BlockId * instrIndex: int * dst: VRegId
    | InvalidRegClass of block: BlockId * context: string * regClass: int
    | RegClassMismatch of block: BlockId * context: string * expected: int * actual: int

type VerifyConfig =
    { /// When true, additionally enforces strict same-RegClass on integer ALU, Copy, and Phi operands
      /// (disable for SIMT GPU IR where SGPR/VGPR operands mix on ALU/Copy/Phi).
      StrictRegClasses: bool }

module SsaGraph =
    let private emptyBlocks : BlockId[] = [||]
    let private emptyVRegs : VRegId[] = [||]

    let defaultVerifyConfig : VerifyConfig = { StrictRegClasses = false }
    let strictRegClassVerifyConfig : VerifyConfig = { StrictRegClasses = true }

    /// Exact IEEE-754 binary64 bit pattern (freestanding #if RBT safe:
    /// System.BitConverter.DoubleToInt64Bits is lowered natively by rbtc).
    let inline floatBits (x: float) : uint64 =
        uint64 (System.BitConverter.DoubleToInt64Bits x)

    let inline isFloatNan (x: float) : bool = x <> x
    let inline isFloatNegZero (x: float) : bool = floatBits x = 0x8000000000000000UL

    /// IEEE-754 signed-zero-exact minimum (non-NaN inputs): FMin(+0.0, -0.0) = -0.0.
    let inline ieeeFMin (a: float) (b: float) : float =
        if a = 0.0 && b = 0.0 then
            if isFloatNegZero a then a else b
        elif a < b then a else b

    /// IEEE-754 signed-zero-exact maximum (non-NaN inputs): FMax(-0.0, +0.0) = +0.0.
    let inline ieeeFMax (a: float) (b: float) : float =
        if a = 0.0 && b = 0.0 then
            if isFloatNegZero a then b else a
        elif a > b then a else b

    /// Exact constant equality (IEEE-754 safe: NaN <> NaN, +0.0 <> -0.0).
    let constEquals (a: ConstVal) (b: ConstVal) : bool =
        match a, b with
        | ConstVal.CInt x, ConstVal.CInt y -> x = y
        | ConstVal.CBool x, ConstVal.CBool y -> x = y
        | ConstVal.CFloat x, ConstVal.CFloat y ->
            if isFloatNan x || isFloatNan y then false
            else floatBits x = floatBits y
        | _ -> false

    let defaultEffectOf (traits: OpTraits<'CustomOp>) (op: CoreOp<'CustomOp>) : EffectKind =
        match op with
        | Load -> ReadMemory
        | Store -> WriteMemory
        | SDiv | SRem | UDiv | URem -> MayTrap
        | IntBin(_, (IntBinOp.SDiv | IntBinOp.SRem | IntBinOp.UDiv | IntBinOp.URem)) -> MayTrap
        | Call _ | Fence -> Barrier
        | Custom c -> traits.EffectOf c
        | _ -> Pure

    let isCommutative (traits: OpTraits<'CustomOp>) (op: CoreOp<'CustomOp>) : bool =
        match op with
        | Add | Mul | FAdd | FMul | And | Or | Xor | CmpEq | CmpNe | FCmpEq | FCmpNe
        | Min | Max | FMin | FMax -> true
        | IntBin(_, (IntBinOp.Add | IntBinOp.Mul | IntBinOp.And | IntBinOp.Or | IntBinOp.Xor | IntBinOp.CmpEq | IntBinOp.CmpNe | IntBinOp.Min | IntBinOp.Max)) -> true
        | Custom c -> traits.IsCommutative c
        | _ -> false

    let isSideEffecting (eff: EffectKind) : bool =
        match eff with
        | WriteMemory | Barrier -> true
        | Pure | ReadMemory | MayTrap -> false

    let isDceRootEffect (eff: EffectKind) : bool =
        match eff with
        | WriteMemory | MayTrap | Barrier -> true
        | Pure | ReadMemory -> false

    /// Helper constructor for an SSA instruction using the op's default effect.
    let mkInstr
        (traits: OpTraits<'CustomOp>)
        (id: InstrId)
        (op: CoreOp<'CustomOp>)
        (dst: VRegId)
        (args: VRegId[])
        (regClass: int) : SsaInstr<'CustomOp> =
        { Id = id
          Op = op
          Dst = dst
          Args = args
          Effect = defaultEffectOf traits op
          RegClass = regClass }

    let termSuccs (term: SsaTerm) : BlockId[] =
        match term with
        | Jump t -> [| t |]
        | Branch(_, t, f) ->
            if BlockId.index t = BlockId.index f then [| t |]
            else [| t; f |]
        | Return _ | Unreachable -> emptyBlocks

    /// Extract a standard Rbt.Compiler.Core.CfgView directly from an SsaFunc.
    let toCfgView (fn: SsaFunc<'CustomOp>) : CfgView =
        let succs = DenseMap.createForBlocks fn.BlockCount
        let mutable b = 0
        while b < fn.BlockCount do
            let bid = BlockId.ofIndex b
            match DenseMap.tryGet fn.Blocks bid with
            | ValueSome blk -> DenseMap.set succs bid (termSuccs blk.Term)
            | ValueNone -> ()
            b <- b + 1
        { Entry = fn.Entry
          BlockCount = fn.BlockCount
          Succs = succs }

    /// Extract per-block InstrDefUse[] (phis + instructions + terminator use) for Liveness/RegAlloc.
    let toBlockInstrDefUse (fn: SsaFunc<'CustomOp>) : DenseMap<BlockId, InstrDefUse[]> =
        let out = DenseMap.createForBlocks fn.BlockCount
        let mutable b = 0
        while b < fn.BlockCount do
            let bid = BlockId.ofIndex b
            match DenseMap.tryGet fn.Blocks bid with
            | ValueSome blk ->
                let termUseCount =
                    match blk.Term with
                    | Branch(c, _, _) when VRegId.isValid c -> 1
                    | Return(ValueSome v) when VRegId.isValid v -> 1
                    | _ -> 0
                let total = blk.Phis.Length + blk.Instrs.Length + termUseCount
                let arr = Array.zeroCreate<InstrDefUse> total
                let mutable pos = 0
                let mutable pi = 0
                while pi < blk.Phis.Length do
                    let phi = blk.Phis.[pi]
                    let defs = if VRegId.isValid phi.Result then [| phi.Result |] else emptyVRegs
                    arr.[pos] <- { Id = InstrId.ofIndex (b * 100000 + pos); Defs = defs; Uses = emptyVRegs }
                    pos <- pos + 1
                    pi <- pi + 1
                let mutable ii = 0
                while ii < blk.Instrs.Length do
                    let ins = blk.Instrs.[ii]
                    let defs = if VRegId.isValid ins.Dst then [| ins.Dst |] else emptyVRegs
                    arr.[pos] <- { Id = ins.Id; Defs = defs; Uses = ins.Args }
                    pos <- pos + 1
                    ii <- ii + 1
                if termUseCount > 0 then
                    let u =
                        match blk.Term with
                        | Branch(c, _, _) -> [| c |]
                        | Return(ValueSome v) -> [| v |]
                        | _ -> emptyVRegs
                    arr.[pos] <- { Id = InstrId.ofIndex (b * 100000 + pos); Defs = emptyVRegs; Uses = u }
                DenseMap.set out bid arr
            | ValueNone -> ()
            b <- b + 1
        out

    /// Collect VRegId -> RegClass map across params, phis, and instructions.
    let collectRegClasses (fn: SsaFunc<'CustomOp>) : DenseMap<VRegId, int> =
        let out = DenseMap.createForVRegs fn.VRegCount
        let mutable pi = 0
        while pi < fn.Params.Length do
            let p = fn.Params.[pi]
            DenseMap.set out p (DenseMap.getOr fn.ParamRegClasses p 0)
            pi <- pi + 1
        let mutable b = 0
        while b < fn.BlockCount do
            match DenseMap.tryGet fn.Blocks (BlockId.ofIndex b) with
            | ValueSome blk ->
                let mutable i = 0
                while i < blk.Instrs.Length do
                    let ins = blk.Instrs.[i]
                    if VRegId.isValid ins.Dst then
                        DenseMap.set out ins.Dst ins.RegClass
                    i <- i + 1
            | ValueNone -> ()
            b <- b + 1
        // Propagate reg class to phi results from their incoming values when not already set
        let mutable changed = true
        let mutable iters = 0
        let maxIters = if fn.BlockCount > 16 then fn.BlockCount else 16
        while changed && iters < maxIters do
            changed <- false
            b <- 0
            while b < fn.BlockCount do
                match DenseMap.tryGet fn.Blocks (BlockId.ofIndex b) with
                | ValueSome blk ->
                    let mutable i = 0
                    while i < blk.Phis.Length do
                        let phi = blk.Phis.[i]
                        if VRegId.isValid phi.Result && not (DenseMap.contains out phi.Result) then
                            let mutable k = 0
                            let mutable found = false
                            while not found && k < phi.Incoming.Length do
                                match DenseMap.tryGet out phi.Incoming.[k].Value with
                                | ValueSome rc ->
                                    DenseMap.set out phi.Result rc
                                    found <- true
                                    changed <- true
                                | ValueNone -> ()
                                k <- k + 1
                        i <- i + 1
                | ValueNone -> ()
                b <- b + 1
            iters <- iters + 1
        out

    /// Compute SSA-aware block LiveOut sets (includes normal uses, terminator uses,
    /// AND successor phi incoming operands along edges exiting each block).
    let computeSsaLiveOut (fn: SsaFunc<'CustomOp>) : DenseMap<BlockId, DenseBitset<VRegId>> =
        let cfg = toCfgView fn
        let n = fn.BlockCount
        let vCount = fn.VRegCount
        let liveIn = DenseMap.createForBlocks n
        let liveOut = DenseMap.createForBlocks n
        let useMap = DenseMap.createForBlocks n
        let defMap = DenseMap.createForBlocks n
        let phiDefMap = DenseMap.createForBlocks n
        let emptyV = DenseBitset.createForVRegs vCount

        let mutable b = 0
        while b < n do
            let bid = BlockId.ofIndex b
            DenseMap.set liveIn bid (DenseBitset.createForVRegs vCount)
            DenseMap.set liveOut bid (DenseBitset.createForVRegs vCount)
            let uSet = DenseBitset.createForVRegs vCount
            let dSet = DenseBitset.createForVRegs vCount
            let pSet = DenseBitset.createForVRegs vCount
            match DenseMap.tryGet fn.Blocks bid with
            | ValueSome blk ->
                let mutable pi = 0
                while pi < blk.Phis.Length do
                    if VRegId.isValid blk.Phis.[pi].Result then
                        DenseBitset.add pSet blk.Phis.[pi].Result
                    pi <- pi + 1
                let mutable i = 0
                while i < blk.Instrs.Length do
                    let ins = blk.Instrs.[i]
                    let mutable j = 0
                    while j < ins.Args.Length do
                        let v = ins.Args.[j]
                        if VRegId.isValid v && not (DenseBitset.contains dSet v) && not (DenseBitset.contains pSet v) then
                            DenseBitset.add uSet v
                        j <- j + 1
                    if VRegId.isValid ins.Dst then
                        DenseBitset.add dSet ins.Dst
                    i <- i + 1
                match blk.Term with
                | Branch(c, _, _) when VRegId.isValid c ->
                    if not (DenseBitset.contains dSet c) && not (DenseBitset.contains pSet c) then
                        DenseBitset.add uSet c
                | Return(ValueSome v) when VRegId.isValid v ->
                    if not (DenseBitset.contains dSet v) && not (DenseBitset.contains pSet v) then
                        DenseBitset.add uSet v
                | _ -> ()
            | ValueNone -> ()
            DenseMap.set useMap bid uSet
            DenseMap.set defMap bid dSet
            DenseMap.set phiDefMap bid pSet
            b <- b + 1

        let order = Cfg.rpo cfg
        let mutable changed = true
        while changed do
            changed <- false
            let mutable oi = order.Length - 1
            while oi >= 0 do
                let bid = order.[oi]
                let bi = BlockId.index bid
                let outSet = DenseMap.getOr liveOut bid emptyV
                let inSet = DenseMap.getOr liveIn bid emptyV
                let succs = DenseMap.getOr cfg.Succs bid emptyBlocks
                let mutable si = 0
                while si < succs.Length do
                    let sb = succs.[si]
                    let sIn = DenseMap.getOr liveIn sb emptyV
                    if DenseBitset.unionWith outSet sIn then changed <- true
                    // Add successor phi incoming values from `bid`
                    match DenseMap.tryGet fn.Blocks sb with
                    | ValueSome sBlk ->
                        let mutable pk = 0
                        while pk < sBlk.Phis.Length do
                            let inc = sBlk.Phis.[pk].Incoming
                            let mutable m = 0
                            while m < inc.Length do
                                if BlockId.index inc.[m].Pred = bi && VRegId.isValid inc.[m].Value then
                                    if not (DenseBitset.contains outSet inc.[m].Value) then
                                        DenseBitset.add outSet inc.[m].Value
                                        changed <- true
                                m <- m + 1
                            pk <- pk + 1
                    | ValueNone -> ()
                    si <- si + 1
                let uSet = DenseMap.getOr useMap bid emptyV
                let dSet = DenseMap.getOr defMap bid emptyV
                let pSet = DenseMap.getOr phiDefMap bid emptyV
                let combinedDef = DenseBitset.clone dSet
                ignore (DenseBitset.unionWith combinedDef pSet)
                if DenseBitset.unionWith inSet uSet then changed <- true
                if DenseBitset.unionDiffWith inSet outSet combinedDef then changed <- true
                oi <- oi - 1
        liveOut

    /// Compute natural loop nesting depth for every block in `cfg`.
    let computeLoopDepths (cfg: CfgView) (dom: DomInfo) : DenseMap<BlockId, int> =
        let n = cfg.BlockCount
        let depths = Array.zeroCreate<int> n
        let loops = Cfg.naturalLoops cfg dom
        let mutable li = 0
        while li < loops.Length do
            let body = loops.[li].Body
            let mutable b = 0
            while b < n do
                if DenseBitset.contains body (BlockId.ofIndex b) then
                    depths.[b] <- depths.[b] + 1
                b <- b + 1
            li <- li + 1
        let out = DenseMap.createForBlocks n
        let mutable b = 0
        while b < n do
            DenseMap.set out (BlockId.ofIndex b) depths.[b]
            b <- b + 1
        out

    /// Resolve a transitive replacement mapping with cycle guard.
    let resolveAlias (repl: DenseMap<VRegId, VRegId>) (v0: VRegId) : VRegId =
        let mutable cur = v0
        let mutable steps = 0
        let mutable running = true
        while running && steps < 64 do
            match DenseMap.tryGet repl cur with
            | ValueSome next when VRegId.index next <> VRegId.index cur ->
                cur <- next
                steps <- steps + 1
            | _ -> running <- false
        cur

    /// Apply a VRegId replacement map across all phis, instructions, and terminators.
    let substituteVRegs (repl: DenseMap<VRegId, VRegId>) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        if DenseMap.count repl = 0 then fn
        else
            let newBlocks = DenseMap.createForBlocks fn.BlockCount
            let mutable b = 0
            while b < fn.BlockCount do
                let bid = BlockId.ofIndex b
                match DenseMap.tryGet fn.Blocks bid with
                | ValueSome blk ->
                    let newPhis = Array.zeroCreate<SsaPhi> blk.Phis.Length
                    let mutable pi = 0
                    while pi < blk.Phis.Length do
                        let phi = blk.Phis.[pi]
                        let newInc = Array.zeroCreate<PhiIncoming> phi.Incoming.Length
                        let mutable k = 0
                        while k < phi.Incoming.Length do
                            let inc = phi.Incoming.[k]
                            newInc.[k] <- { Pred = inc.Pred; Value = resolveAlias repl inc.Value }
                            k <- k + 1
                        newPhis.[pi] <- { phi with Incoming = newInc }
                        pi <- pi + 1

                    let newInstrs = Array.zeroCreate<SsaInstr<'CustomOp>> blk.Instrs.Length
                    let mutable ii = 0
                    while ii < blk.Instrs.Length do
                        let ins = blk.Instrs.[ii]
                        let newArgs = Array.zeroCreate<VRegId> ins.Args.Length
                        let mutable j = 0
                        while j < ins.Args.Length do
                            newArgs.[j] <- resolveAlias repl ins.Args.[j]
                            j <- j + 1
                        newInstrs.[ii] <- { ins with Args = newArgs }
                        ii <- ii + 1

                    let newTerm =
                        match blk.Term with
                        | Jump t -> Jump t
                        | Branch(c, t, f) -> Branch(resolveAlias repl c, t, f)
                        | Return(ValueSome v) -> Return(ValueSome (resolveAlias repl v))
                        | Return ValueNone -> Return ValueNone
                        | Unreachable -> Unreachable

                    DenseMap.set newBlocks bid { Id = blk.Id; Phis = newPhis; Instrs = newInstrs; Term = newTerm }
                | ValueNone -> ()
                b <- b + 1
            { fn with Blocks = newBlocks }

    /// Pure freestanding constant evaluator for CoreOp + custom OpTraits.EvalConst.
    /// Never throws (guards div/rem by zero and INT64_MIN / -1, and NaN edge cases).
    let evalConstOp (traits: OpTraits<'CustomOp>) (op: CoreOp<'CustomOp>) (args: ConstVal[]) : ConstVal voption =
        let int64Min = -9223372036854775807L - 1L
        match op with
        | Const c -> ValueSome c
        | Copy when args.Length = 1 -> ValueSome args.[0]
        | Neg when args.Length = 1 ->
            match args.[0] with
            | ConstVal.CInt a -> ValueSome (ConstVal.CInt (-a))
            | _ -> ValueNone
        | BitNot when args.Length = 1 ->
            match args.[0] with
            | ConstVal.CInt a -> ValueSome (ConstVal.CInt (~~~a))
            | ConstVal.CBool b -> ValueSome (ConstVal.CBool (not b))
            | _ -> ValueNone
        | FNeg when args.Length = 1 ->
            match args.[0] with
            | ConstVal.CFloat a -> if isFloatNan a then ValueNone else ValueSome (ConstVal.CFloat (-a))
            | _ -> ValueNone
        | Add when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CInt (a + b))
            | _ -> ValueNone
        | Sub when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CInt (a - b))
            | _ -> ValueNone
        | Mul when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CInt (a * b))
            | _ -> ValueNone
        | SDiv when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b when b <> 0L && not (a = int64Min && b = -1L) -> ValueSome (ConstVal.CInt (a / b))
            | _ -> ValueNone
        | SRem when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b when b <> 0L && not (a = int64Min && b = -1L) -> ValueSome (ConstVal.CInt (a % b))
            | _ -> ValueNone
        | UDiv when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b when b <> 0L -> ValueSome (ConstVal.CInt (int64 (uint64 a / uint64 b)))
            | _ -> ValueNone
        | URem when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b when b <> 0L -> ValueSome (ConstVal.CInt (int64 (uint64 a % uint64 b)))
            | _ -> ValueNone
        | And when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CInt (a &&& b))
            | ConstVal.CBool a, ConstVal.CBool b -> ValueSome (ConstVal.CBool (a && b))
            | _ -> ValueNone
        | Or when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CInt (a ||| b))
            | ConstVal.CBool a, ConstVal.CBool b -> ValueSome (ConstVal.CBool (a || b))
            | _ -> ValueNone
        | Xor when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CInt (a ^^^ b))
            | ConstVal.CBool a, ConstVal.CBool b -> ValueSome (ConstVal.CBool (a <> b))
            | _ -> ValueNone
        | Shl when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b when b >= 0L && b < 64L -> ValueSome (ConstVal.CInt (a <<< int b))
            | _ -> ValueNone
        | LShr when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b when b >= 0L && b < 64L -> ValueSome (ConstVal.CInt (int64 (uint64 a >>> int b)))
            | _ -> ValueNone
        | AShr when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b when b >= 0L && b < 64L -> ValueSome (ConstVal.CInt (a >>> int b))
            | _ -> ValueNone
        | CmpEq when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CBool (a = b))
            | ConstVal.CBool a, ConstVal.CBool b -> ValueSome (ConstVal.CBool (a = b))
            | _ -> ValueNone
        | CmpNe when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CBool (a <> b))
            | ConstVal.CBool a, ConstVal.CBool b -> ValueSome (ConstVal.CBool (a <> b))
            | _ -> ValueNone
        | CmpLt when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CBool (a < b))
            | _ -> ValueNone
        | CmpLe when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CBool (a <= b))
            | _ -> ValueNone
        | CmpGt when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CBool (a > b))
            | _ -> ValueNone
        | CmpGe when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CBool (a >= b))
            | _ -> ValueNone
        | UCmpLt when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CBool (uint64 a < uint64 b))
            | _ -> ValueNone
        | UCmpLe when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CBool (uint64 a <= uint64 b))
            | _ -> ValueNone
        | UCmpGt when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CBool (uint64 a > uint64 b))
            | _ -> ValueNone
        | UCmpGe when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CBool (uint64 a >= uint64 b))
            | _ -> ValueNone
        | FAdd when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CFloat a, ConstVal.CFloat b when not (isFloatNan a) && not (isFloatNan b) ->
                let r = a + b
                if isFloatNan r then ValueNone else ValueSome (ConstVal.CFloat r)
            | _ -> ValueNone
        | FSub when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CFloat a, ConstVal.CFloat b when not (isFloatNan a) && not (isFloatNan b) ->
                let r = a - b
                if isFloatNan r then ValueNone else ValueSome (ConstVal.CFloat r)
            | _ -> ValueNone
        | FMul when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CFloat a, ConstVal.CFloat b when not (isFloatNan a) && not (isFloatNan b) ->
                let r = a * b
                if isFloatNan r then ValueNone else ValueSome (ConstVal.CFloat r)
            | _ -> ValueNone
        | FDiv when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CFloat a, ConstVal.CFloat b when not (isFloatNan a) && not (isFloatNan b) && b <> 0.0 ->
                let r = a / b
                if isFloatNan r then ValueNone else ValueSome (ConstVal.CFloat r)
            | _ -> ValueNone
        | Fma when args.Length = 3 ->
#if !RBT
            match args.[0], args.[1], args.[2] with
            | ConstVal.CFloat a, ConstVal.CFloat b, ConstVal.CFloat c when not (isFloatNan a) && not (isFloatNan b) && not (isFloatNan c) ->
                let r = System.Math.FusedMultiplyAdd(a, b, c)
                if isFloatNan r then ValueNone else ValueSome (ConstVal.CFloat r)
            | _ -> ValueNone
#else
            // Never double-round FMA under freestanding #if RBT where hardware FMA intrinsic is unavailable.
            ValueNone
#endif
        | FCmpEq when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CFloat a, ConstVal.CFloat b -> ValueSome (ConstVal.CBool (a = b))
            | _ -> ValueNone
        | FCmpNe when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CFloat a, ConstVal.CFloat b -> ValueSome (ConstVal.CBool (a <> b))
            | _ -> ValueNone
        | FCmpLt when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CFloat a, ConstVal.CFloat b -> ValueSome (ConstVal.CBool (a < b))
            | _ -> ValueNone
        | FCmpLe when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CFloat a, ConstVal.CFloat b -> ValueSome (ConstVal.CBool (a <= b))
            | _ -> ValueNone
        | FCmpGt when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CFloat a, ConstVal.CFloat b -> ValueSome (ConstVal.CBool (a > b))
            | _ -> ValueNone
        | FCmpGe when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CFloat a, ConstVal.CFloat b -> ValueSome (ConstVal.CBool (a >= b))
            | _ -> ValueNone
        | Select when args.Length = 3 ->
            match args.[0] with
            | ConstVal.CBool true -> ValueSome args.[1]
            | ConstVal.CBool false -> ValueSome args.[2]
            | ConstVal.CInt c -> ValueSome (if c <> 0L then args.[1] else args.[2])
            | _ -> ValueNone
        | Min when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CInt (if a < b then a else b))
            | _ -> ValueNone
        | Max when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CInt a, ConstVal.CInt b -> ValueSome (ConstVal.CInt (if a > b then a else b))
            | _ -> ValueNone
        | FMin when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CFloat a, ConstVal.CFloat b when not (isFloatNan a) && not (isFloatNan b) ->
                ValueSome (ConstVal.CFloat (ieeeFMin a b))
            | _ -> ValueNone
        | FMax when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CFloat a, ConstVal.CFloat b when not (isFloatNan a) && not (isFloatNan b) ->
                ValueSome (ConstVal.CFloat (ieeeFMax a b))
            | _ -> ValueNone
        | FClamp when args.Length = 3 ->
            match args.[0], args.[1], args.[2] with
            | ConstVal.CFloat x, ConstVal.CFloat lo, ConstVal.CFloat hi when not (isFloatNan x) && not (isFloatNan lo) && not (isFloatNan hi) ->
                ValueSome (ConstVal.CFloat (ieeeFMin (ieeeFMax x lo) hi))
            | _ -> ValueNone
        | Trunc bits when args.Length = 1 ->
            match args.[0] with
            | ConstVal.CInt v -> ValueSome (ConstVal.CInt (IntWidth.zeroExtendBits bits v))
            | _ -> ValueNone
        | SExt fromBits when args.Length = 1 ->
            match args.[0] with
            | ConstVal.CInt v -> ValueSome (ConstVal.CInt (IntWidth.signExtendBits fromBits v))
            | _ -> ValueNone
        | ZExt fromBits when args.Length = 1 ->
            match args.[0] with
            | ConstVal.CInt v -> ValueSome (ConstVal.CInt (IntWidth.zeroExtendBits fromBits v))
            | _ -> ValueNone
        | IntBin(w, bop) when args.Length = 2 ->
            IntWidth.evalBinOp w bop args.[0] args.[1]
        | IntUn(w, uop) when args.Length = 1 ->
            IntWidth.evalUnOp w uop args.[0]
        | Custom c -> traits.EvalConst c args
        | _ -> ValueNone

    /// Stable structural 64-bit FNV-1a fingerprint of an SsaFunc (for fixpoint termination).
    let fingerprint (traits: OpTraits<'CustomOp>) (fn: SsaFunc<'CustomOp>) : uint64 =
        let mutable h = 14695981039346656037UL
        let inline mix (v: uint64) =
            h <- (h ^^^ v) * 1099511628211UL
        let opTag (op: CoreOp<'CustomOp>) : int =
            match op with
            | Const _ -> 1 | Copy -> 2 | Add -> 3 | Sub -> 4 | Mul -> 5
            | SDiv -> 6 | SRem -> 7 | UDiv -> 8 | URem -> 9
            | FAdd -> 10 | FSub -> 11 | FMul -> 12 | FDiv -> 13 | FNeg -> 14 | Fma -> 15
            | Neg -> 16 | BitNot -> 17 | And -> 18 | Or -> 19 | Xor -> 20
            | Shl -> 21 | LShr -> 22 | AShr -> 23
            | CmpEq -> 24 | CmpNe -> 25 | CmpLt -> 26 | CmpLe -> 27 | CmpGt -> 28 | CmpGe -> 29
            | FCmpEq -> 30 | FCmpNe -> 31 | FCmpLt -> 32 | FCmpLe -> 33 | FCmpGt -> 34 | FCmpGe -> 35
            | Select -> 36 | Load -> 37 | Store -> 38 | Call tag -> 1000 + tag
            | Fence -> 39 | Min -> 40 | Max -> 41 | FMin -> 42 | FMax -> 43 | FClamp -> 44
            | UCmpLt -> 45 | UCmpLe -> 46 | UCmpGt -> 47 | UCmpGe -> 48
            | Trunc bits -> 2000 + bits
            | SExt bits -> 2500 + bits
            | ZExt bits -> 2750 + bits
            | Cast tag -> 3000 + tag
            | BitCast tag -> 4000 + tag
            | IntBin(w, bop) -> 5000 + IntWidth.tag w * 64 + IntWidth.binOpTag bop
            | IntUn(w, uop) -> 6000 + IntWidth.tag w * 16 + IntWidth.unOpTag uop
            | Custom c -> 100000 + traits.OpTag c

        mix (uint64 (BlockId.index fn.Entry))
        let cfg = toCfgView fn
        let order = Cfg.rpo cfg
        mix (uint64 order.Length)
        let mutable oi = 0
        while oi < order.Length do
            let bid = order.[oi]
            mix (uint64 (BlockId.index bid))
            match DenseMap.tryGet fn.Blocks bid with
            | ValueSome blk ->
                mix (uint64 blk.Phis.Length)
                let mutable pi = 0
                while pi < blk.Phis.Length do
                    let phi = blk.Phis.[pi]
                    mix (uint64 (VRegId.index phi.Result))
                    mix (uint64 phi.Incoming.Length)
                    let mutable k = 0
                    while k < phi.Incoming.Length do
                        mix (uint64 (BlockId.index phi.Incoming.[k].Pred))
                        mix (uint64 (VRegId.index phi.Incoming.[k].Value))
                        k <- k + 1
                    pi <- pi + 1
                mix (uint64 blk.Instrs.Length)
                let mutable ii = 0
                while ii < blk.Instrs.Length do
                    let ins = blk.Instrs.[ii]
                    mix (uint64 (opTag ins.Op))
                    match ins.Op with
                    | Const (ConstVal.CInt v) -> mix (uint64 v)
                    | Const (ConstVal.CBool b) -> mix (if b then 0xBEEFUL else 0xCAFEUL)
                    | Const (ConstVal.CFloat f) -> mix (floatBits f)
                    | _ -> ()
                    mix (uint64 (VRegId.index ins.Dst))
                    let mutable j = 0
                    while j < ins.Args.Length do
                        mix (uint64 (VRegId.index ins.Args.[j]))
                        j <- j + 1
                    ii <- ii + 1
                match blk.Term with
                | Jump t ->
                    mix 11UL
                    mix (uint64 (BlockId.index t))
                | Branch(c, t, f) ->
                    mix 22UL
                    mix (uint64 (VRegId.index c))
                    mix (uint64 (BlockId.index t))
                    mix (uint64 (BlockId.index f))
                | Return (ValueSome v) ->
                    mix 33UL
                    mix (uint64 (VRegId.index v))
                | Return ValueNone -> mix 44UL
                | Unreachable -> mix 55UL
            | ValueNone -> ()
            oi <- oi + 1
        h

    let private intToStr (n: int) : string =
        if n = 0 then "0"
        else
            let neg = n < 0
            let mutable v = if neg then -(int64 n) else int64 n
            let buf = Array.zeroCreate<char> 24
            let mutable pos = 23
            while v > 0L do
                buf.[pos] <- char (int '0' + int (v % 10L))
                v <- v / 10L
                pos <- pos - 1
            if neg then
                buf.[pos] <- '-'
                pos <- pos - 1
            let len = 24 - (pos + 1)
            let res = Array.zeroCreate<char> len
            let mutable i = 0
            while i < len do
                res.[i] <- buf.[pos + 1 + i]
                i <- i + 1
            System.String(res)

    /// Format a single `VerifyError` into a human-readable diagnostic string (#if RBT clean).
    let formatVerifyError (err: VerifyError) : string =
        match err with
        | InvalidEntryBlock(entry, bc) ->
            "InvalidEntryBlock(entry=B" + intToStr (BlockId.index entry) + ", blockCount=" + intToStr bc + ")"
        | MissingBlock blk ->
            "MissingBlock(B" + intToStr (BlockId.index blk) + ")"
        | BlockIdMismatch(exp, act) ->
            "BlockIdMismatch(expected=B" + intToStr (BlockId.index exp) + ", actual=B" + intToStr (BlockId.index act) + ")"
        | InvalidSuccessor(fb, tgt, bc) ->
            "InvalidSuccessor(from=B" + intToStr (BlockId.index fb) + ", target=B" + intToStr (BlockId.index tgt) + ", blockCount=" + intToStr bc + ")"
        | CfgEdgeAsymmetry(fb, tb) ->
            "CfgEdgeAsymmetry(B" + intToStr (BlockId.index fb) + " -> B" + intToStr (BlockId.index tb) + ")"
        | EntryBlockHasPhis(entry, cnt) ->
            "EntryBlockHasPhis(entry=B" + intToStr (BlockId.index entry) + ", phiCount=" + intToStr cnt + ")"
        | InvalidVRegId(blk, ctx, vr, vc) ->
            "InvalidVRegId(B" + intToStr (BlockId.index blk) + " " + ctx + ", v=" + intToStr (VRegId.index vr) + ", vregCount=" + intToStr vc + ")"
        | DuplicateDefinition(vr, b1, b2) ->
            "DuplicateDefinition(v" + intToStr (VRegId.index vr) + ", first=B" + intToStr (BlockId.index b1) + ", second=B" + intToStr (BlockId.index b2) + ")"
        | PhiMissingPredecessor(blk, res, mp) ->
            "PhiMissingPredecessor(B" + intToStr (BlockId.index blk) + ", phi=v" + intToStr (VRegId.index res) + ", missingPred=B" + intToStr (BlockId.index mp) + ")"
        | PhiDuplicatePredecessor(blk, res, dp) ->
            "PhiDuplicatePredecessor(B" + intToStr (BlockId.index blk) + ", phi=v" + intToStr (VRegId.index res) + ", dupPred=B" + intToStr (BlockId.index dp) + ")"
        | PhiInvalidPredecessor(blk, res, ip) ->
            "PhiInvalidPredecessor(B" + intToStr (BlockId.index blk) + ", phi=v" + intToStr (VRegId.index res) + ", invalidPred=B" + intToStr (BlockId.index ip) + ")"
        | PhiIncomingNotDefined(blk, res, pred, v) ->
            "PhiIncomingNotDefined(B" + intToStr (BlockId.index blk) + ", phi=v" + intToStr (VRegId.index res) + ", pred=B" + intToStr (BlockId.index pred) + ", val=v" + intToStr (VRegId.index v) + ")"
        | PhiIncomingNotDominated(blk, res, pred, v, db) ->
            "PhiIncomingNotDominated(B" + intToStr (BlockId.index blk) + ", phi=v" + intToStr (VRegId.index res) + ", pred=B" + intToStr (BlockId.index pred) + ", val=v" + intToStr (VRegId.index v) + ", defBlk=B" + intToStr (BlockId.index db) + ")"
        | UndefinedOperand(blk, idx, op) ->
            "UndefinedOperand(B" + intToStr (BlockId.index blk) + "#" + intToStr idx + ", op=v" + intToStr (VRegId.index op) + ")"
        | UseNotDominated(blk, idx, op, db) ->
            "UseNotDominated(B" + intToStr (BlockId.index blk) + "#" + intToStr idx + ", op=v" + intToStr (VRegId.index op) + ", defBlk=B" + intToStr (BlockId.index db) + ")"
        | WrongArity(blk, idx, eMin, eMax, act) ->
            "WrongArity(B" + intToStr (BlockId.index blk) + "#" + intToStr idx + ", expected=" + intToStr eMin + ".." + intToStr eMax + ", actual=" + intToStr act + ")"
        | MissingDst(blk, idx) ->
            "MissingDst(B" + intToStr (BlockId.index blk) + "#" + intToStr idx + ")"
        | UnexpectedDst(blk, idx, dst) ->
            "UnexpectedDst(B" + intToStr (BlockId.index blk) + "#" + intToStr idx + ", dst=v" + intToStr (VRegId.index dst) + ")"
        | InvalidRegClass(blk, ctx, rc) ->
            "InvalidRegClass(B" + intToStr (BlockId.index blk) + " " + ctx + ", rc=" + intToStr rc + ")"
        | RegClassMismatch(blk, ctx, exp, act) ->
            "RegClassMismatch(B" + intToStr (BlockId.index blk) + " " + ctx + ", expected=" + intToStr exp + ", actual=" + intToStr act + ")"

    /// Format a full pass verification failure message (#if RBT clean).
    let formatVerifyFailure (passName: string) (errors: VerifyError list) : string =
        let mutable msg = "SSA IR verification failed [" + passName + "] (" + intToStr errors.Length + " error(s)):"
        let mutable rem = errors
        let mutable shown = 0
        while not (List.isEmpty rem) && shown < 16 do
            msg <- msg + "\n  - " + formatVerifyError (List.head rem)
            rem <- List.tail rem
            shown <- shown + 1
        if not (List.isEmpty rem) then
            msg <- msg + "\n  ... (more errors omitted)"
        msg

    /// Expected (minArgs, maxArgs, dstRequirement) where dstReq: 0 = must be invalid, 1 = must be valid, 2 = optional.
    let private opArityAndDst (op: CoreOp<'CustomOp>) : struct (int * int * int) =
        match op with
        | Const _ -> struct (0, 0, 1)
        | Copy | Neg | BitNot | FNeg | Trunc _ | SExt _ | ZExt _ | Cast _ | BitCast _ | IntUn _ ->
            struct (1, 1, 1)
        | Add | Sub | Mul | SDiv | SRem | UDiv | URem
        | FAdd | FSub | FMul | FDiv
        | And | Or | Xor | Shl | LShr | AShr
        | CmpEq | CmpNe | CmpLt | CmpLe | CmpGt | CmpGe
        | UCmpLt | UCmpLe | UCmpGt | UCmpGe
        | FCmpEq | FCmpNe | FCmpLt | FCmpLe | FCmpGt | FCmpGe
        | Min | Max | FMin | FMax | IntBin _ ->
            struct (2, 2, 1)
        | Select | Fma | FClamp ->
            struct (3, 3, 1)
        | Load ->
            struct (1, 2, 1)
        | Store ->
            struct (2, 3, 0)
        | Fence ->
            struct (0, 0, 0)
        | Call _ | Custom _ ->
            struct (0, 1000000, 2)

    /// Hard SSA IR verifier returning every detected invariant violation in `fn`.
    /// Checks:
    /// 1. Entry block exists, valid block IDs, block.Id matches map key, entry has no phis.
    /// 2. All terminator targets are valid existing blocks and CFG Preds <-> Succs are symmetric.
    /// 3. Unique definition per VRegId (params, phis, instrs) and valid VRegId bounds.
    /// 4. Phi completeness: exact 1:1 bijection with reachable predecessors (no missing, no duplicates, no invalid preds),
    ///    and every incoming value is defined and dominates its corresponding predecessor block.
    /// 5. Every instruction & terminator operand is defined and strictly dominated by its definition.
    /// 6. Operand arity, Dst validity, and RegClass consistency.
    let verifyDetailedWith (config: VerifyConfig) (fn: SsaFunc<'CustomOp>) : VerifyError list =
        let mutable errs : VerifyError list = []
        let addErr (e: VerifyError) = errs <- e :: errs

        let entryIdx = BlockId.index fn.Entry
        if fn.BlockCount <= 0 || entryIdx < 0 || entryIdx >= fn.BlockCount then
            addErr (InvalidEntryBlock(fn.Entry, fn.BlockCount))
            List.rev errs
        elif not (DenseMap.contains fn.Blocks fn.Entry) then
            addErr (MissingBlock fn.Entry)
            List.rev errs
        else
            let cfg = toCfgView fn
            // Validate reachable blocks and successor targets before running Dominators
            let visited = DenseBitset.createForBlocks fn.BlockCount
            let bfsQueue = Array.zeroCreate<int> (fn.BlockCount + 2)
            let mutable qHead = 0
            let mutable qTail = 0
            DenseBitset.add visited fn.Entry
            bfsQueue.[qTail] <- entryIdx
            qTail <- qTail + 1

            let mutable cfgFatal = false
            while qHead < qTail do
                let bi = bfsQueue.[qHead]
                qHead <- qHead + 1
                let bid = BlockId.ofIndex bi
                match DenseMap.tryGet fn.Blocks bid with
                | ValueNone ->
                    addErr (MissingBlock bid)
                    cfgFatal <- true
                | ValueSome blk ->
                    if BlockId.index blk.Id <> bi then
                        addErr (BlockIdMismatch(bid, blk.Id))
                    if bi = entryIdx && blk.Phis.Length > 0 then
                        addErr (EntryBlockHasPhis(bid, blk.Phis.Length))
                    let succs = termSuccs blk.Term
                    let mutable si = 0
                    while si < succs.Length do
                        let sb = succs.[si]
                        let sbi = BlockId.index sb
                        if sbi < 0 || sbi >= fn.BlockCount then
                            addErr (InvalidSuccessor(bid, sb, fn.BlockCount))
                            cfgFatal <- true
                        elif not (DenseMap.contains fn.Blocks sb) then
                            addErr (MissingBlock sb)
                            cfgFatal <- true
                        elif not (DenseBitset.contains visited sb) then
                            DenseBitset.add visited sb
                            bfsQueue.[qTail] <- sbi
                            qTail <- qTail + 1
                        si <- si + 1

            if cfgFatal then
                List.rev errs
            else
                let dom = Dominators.compute cfg
                let preds = Cfg.computePreds cfg

                // Check CFG edge symmetry (Succs <-> Preds) over all reachable blocks
                let reachable = DenseBitset.createForBlocks fn.BlockCount
                let mutable oi = 0
                while oi < dom.RpoOrder.Length do
                    DenseBitset.add reachable dom.RpoOrder.[oi]
                    oi <- oi + 1

                oi <- 0
                while oi < dom.RpoOrder.Length do
                    let u = dom.RpoOrder.[oi]
                    let ui = BlockId.index u
                    let uSuccs = DenseMap.getOr cfg.Succs u emptyBlocks
                    let mutable si = 0
                    while si < uSuccs.Length do
                        let v = uSuccs.[si]
                        let vPreds = DenseMap.getOr preds v emptyBlocks
                        let mutable foundBack = false
                        let mutable k = 0
                        while not foundBack && k < vPreds.Length do
                            if BlockId.index vPreds.[k] = ui then foundBack <- true
                            k <- k + 1
                        if not foundBack then addErr (CfgEdgeAsymmetry(u, v))
                        si <- si + 1
                    let uPreds = DenseMap.getOr preds u emptyBlocks
                    let mutable pi = 0
                    while pi < uPreds.Length do
                        let p = uPreds.[pi]
                        if DenseBitset.contains reachable p then
                            let pSuccs = DenseMap.getOr cfg.Succs p emptyBlocks
                            let mutable foundFwd = false
                            let mutable k = 0
                            while not foundFwd && k < pSuccs.Length do
                                if BlockId.index pSuccs.[k] = ui then foundFwd <- true
                                k <- k + 1
                            if not foundFwd then addErr (CfgEdgeAsymmetry(p, u))
                        pi <- pi + 1
                    oi <- oi + 1

                // Collect unique definitions + RegClass map
                let vCount = if fn.VRegCount < 0 then 0 else fn.VRegCount
                let defBlock = Array.create vCount -1
                let defOrder = Array.create vCount -1 // -2 = param, -1 = phi, >=0 = instr index
                let vregClass = Array.create vCount -1

                let mutable p = 0
                while p < fn.Params.Length do
                    let pv = fn.Params.[p]
                    let vi = VRegId.index pv
                    if vi < 0 || vi >= vCount then
                        addErr (InvalidVRegId(fn.Entry, "param", pv, vCount))
                    elif defBlock.[vi] >= 0 then
                        addErr (DuplicateDefinition(pv, BlockId.ofIndex defBlock.[vi], fn.Entry))
                    else
                        defBlock.[vi] <- entryIdx
                        defOrder.[vi] <- -2
                        let rc = DenseMap.getOr fn.ParamRegClasses pv 0
                        if rc < 0 then
                            addErr (InvalidRegClass(fn.Entry, "param", rc))
                        else
                            vregClass.[vi] <- rc
                    p <- p + 1

                oi <- 0
                while oi < dom.RpoOrder.Length do
                    let bid = dom.RpoOrder.[oi]
                    let bi = BlockId.index bid
                    match DenseMap.tryGet fn.Blocks bid with
                    | ValueNone -> addErr (MissingBlock bid)
                    | ValueSome blk ->
                        let mutable pi = 0
                        while pi < blk.Phis.Length do
                            let res = blk.Phis.[pi].Result
                            let vi = VRegId.index res
                            if vi < 0 || vi >= vCount then
                                addErr (InvalidVRegId(bid, "phi_result", res, vCount))
                            elif defBlock.[vi] >= 0 then
                                addErr (DuplicateDefinition(res, BlockId.ofIndex defBlock.[vi], bid))
                            else
                                defBlock.[vi] <- bi
                                defOrder.[vi] <- -1
                            pi <- pi + 1

                        let mutable ii = 0
                        while ii < blk.Instrs.Length do
                            let ins = blk.Instrs.[ii]
                            let struct (minArgs, maxArgs, dstReq) = opArityAndDst ins.Op
                            if ins.Args.Length < minArgs || ins.Args.Length > maxArgs then
                                addErr (WrongArity(bid, ii, minArgs, maxArgs, ins.Args.Length))
                            if dstReq = 1 && not (VRegId.isValid ins.Dst) then
                                addErr (MissingDst(bid, ii))
                            elif dstReq = 0 && VRegId.isValid ins.Dst then
                                addErr (UnexpectedDst(bid, ii, ins.Dst))
                            if VRegId.isValid ins.Dst then
                                let vi = VRegId.index ins.Dst
                                if vi < 0 || vi >= vCount then
                                    addErr (InvalidVRegId(bid, "instr_dst", ins.Dst, vCount))
                                elif defBlock.[vi] >= 0 then
                                    addErr (DuplicateDefinition(ins.Dst, BlockId.ofIndex defBlock.[vi], bid))
                                else
                                    defBlock.[vi] <- bi
                                    defOrder.[vi] <- ii
                                    if ins.RegClass < 0 then
                                        addErr (InvalidRegClass(bid, "instr#" + intToStr ii, ins.RegClass))
                                    else
                                        vregClass.[vi] <- ins.RegClass
                            ii <- ii + 1
                    oi <- oi + 1

                // Propagate phi RegClasses from incoming values (fixed point)
                let mutable rcChanged = true
                let mutable rcIters = 0
                let rcLimit = if fn.BlockCount > 16 then fn.BlockCount else 16
                while rcChanged && rcIters < rcLimit do
                    rcChanged <- false
                    oi <- 0
                    while oi < dom.RpoOrder.Length do
                        match DenseMap.tryGet fn.Blocks dom.RpoOrder.[oi] with
                        | ValueSome blk ->
                            let mutable pi = 0
                            while pi < blk.Phis.Length do
                                let phi = blk.Phis.[pi]
                                let ri = VRegId.index phi.Result
                                if ri >= 0 && ri < vCount && vregClass.[ri] < 0 then
                                    let mutable k = 0
                                    let mutable found = false
                                    while not found && k < phi.Incoming.Length do
                                        let vi = VRegId.index phi.Incoming.[k].Value
                                        if vi >= 0 && vi < vCount && vregClass.[vi] >= 0 then
                                            vregClass.[ri] <- vregClass.[vi]
                                            found <- true
                                            rcChanged <- true
                                        k <- k + 1
                                pi <- pi + 1
                        | ValueNone -> ()
                        oi <- oi + 1
                    rcIters <- rcIters + 1

                let checkUseDominated (bid: BlockId) (usePos: int) (v: VRegId) =
                    let vi = VRegId.index v
                    if vi < 0 || vi >= vCount then
                        addErr (InvalidVRegId(bid, "use#" + intToStr usePos, v, vCount))
                    else
                        let db = defBlock.[vi]
                        if db < 0 then
                            addErr (UndefinedOperand(bid, usePos, v))
                        elif db = BlockId.index bid then
                            if not (defOrder.[vi] < usePos) then
                                addErr (UseNotDominated(bid, usePos, v, BlockId.ofIndex db))
                        else
                            if not (Dominators.dominates dom (BlockId.ofIndex db) bid) then
                                addErr (UseNotDominated(bid, usePos, v, BlockId.ofIndex db))

                let regClassOf (v: VRegId) : int =
                    let vi = VRegId.index v
                    if vi >= 0 && vi < vCount then vregClass.[vi] else -1

                let checkRegClassMatch (bid: BlockId) (ctx: string) (expected: int) (actual: int) =
                    if expected >= 0 && actual >= 0 && expected <> actual then
                        addErr (RegClassMismatch(bid, ctx, expected, actual))

                // Validate phis (exact 1:1 with reachable preds + dominance), instruction uses, terminators, and RegClasses
                let predSeen = Array.zeroCreate<int> fn.BlockCount
                let mutable seenEpoch = 0

                oi <- 0
                while oi < dom.RpoOrder.Length do
                    let bid = dom.RpoOrder.[oi]
                    let allPreds = DenseMap.getOr preds bid emptyBlocks
                    // Collect distinct reachable predecessors of `bid`
                    let reachPreds = Array.zeroCreate<int> allPreds.Length
                    let mutable reachPredCount = 0
                    let mutable m = 0
                    while m < allPreds.Length do
                        let pb = allPreds.[m]
                        let pbi = BlockId.index pb
                        if pbi >= 0 && pbi < fn.BlockCount && DenseBitset.contains reachable pb then
                            let mutable dup = false
                            let mutable q = 0
                            while not dup && q < reachPredCount do
                                if reachPreds.[q] = pbi then dup <- true
                                q <- q + 1
                            if not dup then
                                reachPreds.[reachPredCount] <- pbi
                                reachPredCount <- reachPredCount + 1
                        m <- m + 1

                    match DenseMap.tryGet fn.Blocks bid with
                    | ValueNone -> ()
                    | ValueSome blk ->
                        // 1. Phis
                        let mutable pi = 0
                        while pi < blk.Phis.Length do
                            let phi = blk.Phis.[pi]
                            seenEpoch <- seenEpoch + 1
                            let mutable phiFirstRc = -1
                            let mutable k = 0
                            while k < phi.Incoming.Length do
                                let inc = phi.Incoming.[k]
                                let pIdx = BlockId.index inc.Pred
                                let mutable isReachPred = false
                                let mutable q = 0
                                while not isReachPred && q < reachPredCount do
                                    if reachPreds.[q] = pIdx then isReachPred <- true
                                    q <- q + 1
                                if not isReachPred then
                                    addErr (PhiInvalidPredecessor(bid, phi.Result, inc.Pred))
                                else
                                    if predSeen.[pIdx] = seenEpoch then
                                        addErr (PhiDuplicatePredecessor(bid, phi.Result, inc.Pred))
                                    else
                                        predSeen.[pIdx] <- seenEpoch
                                    let vi = VRegId.index inc.Value
                                    if vi < 0 || vi >= vCount || defBlock.[vi] < 0 then
                                        addErr (PhiIncomingNotDefined(bid, phi.Result, inc.Pred, inc.Value))
                                    else
                                        let db = BlockId.ofIndex defBlock.[vi]
                                        if not (Dominators.dominates dom db inc.Pred) then
                                            addErr (PhiIncomingNotDominated(bid, phi.Result, inc.Pred, inc.Value, db))
                                        if config.StrictRegClasses then
                                            let irc = vregClass.[vi]
                                            if irc >= 0 then
                                                if phiFirstRc < 0 then phiFirstRc <- irc
                                                elif phiFirstRc <> irc then
                                                    addErr (RegClassMismatch(bid, "phi#" + intToStr pi, phiFirstRc, irc))
                                k <- k + 1
                            // Check completeness: every reachable predecessor must be present!
                            let mutable q = 0
                            while q < reachPredCount do
                                let rp = reachPreds.[q]
                                if predSeen.[rp] <> seenEpoch then
                                    addErr (PhiMissingPredecessor(bid, phi.Result, BlockId.ofIndex rp))
                                q <- q + 1
                            pi <- pi + 1

                        // 2. Instructions
                        let mutable ii = 0
                        while ii < blk.Instrs.Length do
                            let ins = blk.Instrs.[ii]
                            let mutable j = 0
                            while j < ins.Args.Length do
                                checkUseDominated bid ii ins.Args.[j]
                                j <- j + 1

                            // RegClass consistency checks
                            match ins.Op with
                            | FAdd | FSub | FMul | FDiv | FMin | FMax when ins.Args.Length = 2 ->
                                checkRegClassMatch bid ("fp_bin#" + intToStr ii + ".arg0") ins.RegClass (regClassOf ins.Args.[0])
                                checkRegClassMatch bid ("fp_bin#" + intToStr ii + ".arg1") ins.RegClass (regClassOf ins.Args.[1])
                            | FNeg when ins.Args.Length = 1 ->
                                checkRegClassMatch bid ("fneg#" + intToStr ii + ".arg0") ins.RegClass (regClassOf ins.Args.[0])
                            | Fma | FClamp when ins.Args.Length = 3 ->
                                checkRegClassMatch bid ("fp_tern#" + intToStr ii + ".arg0") ins.RegClass (regClassOf ins.Args.[0])
                                checkRegClassMatch bid ("fp_tern#" + intToStr ii + ".arg1") ins.RegClass (regClassOf ins.Args.[1])
                                checkRegClassMatch bid ("fp_tern#" + intToStr ii + ".arg2") ins.RegClass (regClassOf ins.Args.[2])
                            | Select when ins.Args.Length = 3 ->
                                checkRegClassMatch bid ("select#" + intToStr ii + ".true") ins.RegClass (regClassOf ins.Args.[1])
                                checkRegClassMatch bid ("select#" + intToStr ii + ".false") ins.RegClass (regClassOf ins.Args.[2])
                            | FCmpEq | FCmpNe | FCmpLt | FCmpLe | FCmpGt | FCmpGe
                            | CmpEq | CmpNe | CmpLt | CmpLe | CmpGt | CmpGe
                            | UCmpLt | UCmpLe | UCmpGt | UCmpGe when ins.Args.Length = 2 ->
                                checkRegClassMatch bid ("cmp#" + intToStr ii) (regClassOf ins.Args.[0]) (regClassOf ins.Args.[1])
                            | Copy when config.StrictRegClasses && ins.Args.Length = 1 ->
                                checkRegClassMatch bid ("copy#" + intToStr ii) ins.RegClass (regClassOf ins.Args.[0])
                            | Add | Sub | Mul | SDiv | SRem | UDiv | URem | And | Or | Xor | Min | Max when config.StrictRegClasses && ins.Args.Length = 2 ->
                                checkRegClassMatch bid ("int_bin#" + intToStr ii + ".arg0") ins.RegClass (regClassOf ins.Args.[0])
                                checkRegClassMatch bid ("int_bin#" + intToStr ii + ".arg1") ins.RegClass (regClassOf ins.Args.[1])
                            | Neg | BitNot when config.StrictRegClasses && ins.Args.Length = 1 ->
                                checkRegClassMatch bid ("int_un#" + intToStr ii + ".arg0") ins.RegClass (regClassOf ins.Args.[0])
                            | _ -> ()
                            ii <- ii + 1

                        // 3. Terminator
                        let termPos = blk.Instrs.Length + 1
                        match blk.Term with
                        | Branch(c, _, _) -> checkUseDominated bid termPos c
                        | Return (ValueSome v) -> checkUseDominated bid termPos v
                        | Jump _ | Return ValueNone | Unreachable -> ()
                    oi <- oi + 1

                List.rev errs

    /// Verify SSA IR invariants with default configuration, returning all errors found.
    let verifyDetailed (fn: SsaFunc<'CustomOp>) : VerifyError list =
        verifyDetailedWith defaultVerifyConfig fn

    /// Backwards-compatible boolean SSA IR verifier (`verifyDetailed >> List.isEmpty`).
    let verify (fn: SsaFunc<'CustomOp>) : bool =
        verifyDetailed fn |> List.isEmpty
