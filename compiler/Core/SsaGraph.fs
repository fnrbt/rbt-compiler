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
    | Cast of typeTag: int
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

module SsaGraph =
    let private emptyBlocks : BlockId[] = [||]
    let private emptyVRegs : VRegId[] = [||]

    let inline isFloatNan (x: float) : bool = x <> x
    let inline isFloatNegZero (x: float) : bool = x = 0.0 && (1.0 / x) < 0.0

    /// Exact constant equality (IEEE-754 safe: NaN <> NaN, +0.0 <> -0.0).
    let constEquals (a: ConstVal) (b: ConstVal) : bool =
        match a, b with
        | ConstVal.CInt x, ConstVal.CInt y -> x = y
        | ConstVal.CBool x, ConstVal.CBool y -> x = y
        | ConstVal.CFloat x, ConstVal.CFloat y ->
            if isFloatNan x || isFloatNan y then false
            elif x = 0.0 && y = 0.0 then isFloatNegZero x = isFloatNegZero y
            else x = y
        | _ -> false

    let defaultEffectOf (traits: OpTraits<'CustomOp>) (op: CoreOp<'CustomOp>) : EffectKind =
        match op with
        | Load -> ReadMemory
        | Store -> WriteMemory
        | SDiv | SRem | UDiv | URem -> MayTrap
        | Call _ | Fence -> Barrier
        | Custom c -> traits.EffectOf c
        | _ -> Pure

    let isCommutative (traits: OpTraits<'CustomOp>) (op: CoreOp<'CustomOp>) : bool =
        match op with
        | Add | Mul | FAdd | FMul | And | Or | Xor | CmpEq | CmpNe | FCmpEq | FCmpNe
        | Min | Max | FMin | FMax -> true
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
        while changed && iters < 4 do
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
            match args.[0], args.[1], args.[2] with
            | ConstVal.CFloat a, ConstVal.CFloat b, ConstVal.CFloat c when not (isFloatNan a) && not (isFloatNan b) && not (isFloatNan c) ->
                let r = a * b + c
                if isFloatNan r then ValueNone else ValueSome (ConstVal.CFloat r)
            | _ -> ValueNone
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
                ValueSome (ConstVal.CFloat (if a < b then a else b))
            | _ -> ValueNone
        | FMax when args.Length = 2 ->
            match args.[0], args.[1] with
            | ConstVal.CFloat a, ConstVal.CFloat b when not (isFloatNan a) && not (isFloatNan b) ->
                ValueSome (ConstVal.CFloat (if a > b then a else b))
            | _ -> ValueNone
        | FClamp when args.Length = 3 ->
            match args.[0], args.[1], args.[2] with
            | ConstVal.CFloat x, ConstVal.CFloat lo, ConstVal.CFloat hi when not (isFloatNan x) && not (isFloatNan lo) && not (isFloatNan hi) ->
                let t = if x < lo then lo else x
                ValueSome (ConstVal.CFloat (if t > hi then hi else t))
            | _ -> ValueNone
        | Trunc bits when args.Length = 1 ->
            match args.[0] with
            | ConstVal.CInt v ->
                let r =
                    if bits <= 0 then 0L
                    elif bits >= 64 then v
                    else v &&& ((1L <<< bits) - 1L)
                ValueSome (ConstVal.CInt r)
            | _ -> ValueNone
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
            | Trunc bits -> 2000 + bits | Cast tag -> 3000 + tag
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
                    | Const (ConstVal.CFloat f) -> mix (uint64 (int64 (f * 1048576.0)))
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

    /// Verify SSA invariants on all reachable blocks:
    /// 1. Unique definition per VRegId (params, phis, instrs).
    /// 2. Every instruction & terminator operand is defined in a dominating block (or earlier in same block).
    /// 3. Every phi incoming Pred is a reachable predecessor of the block and incoming Value is defined in a block dominating Pred.
    let verify (fn: SsaFunc<'CustomOp>) : bool =
        let cfg = toCfgView fn
        let dom = Dominators.compute cfg
        let preds = Cfg.computePreds cfg
        let defBlock = Array.create fn.VRegCount -1
        let defOrder = Array.create fn.VRegCount -1 // -2 = param, -1 = phi, >=0 = instr index
        let mutable ok = true

        let entryIdx = BlockId.index fn.Entry
        let mutable p = 0
        while ok && p < fn.Params.Length do
            let vi = VRegId.index fn.Params.[p]
            if vi < 0 || vi >= fn.VRegCount || defBlock.[vi] >= 0 then ok <- false
            else
                defBlock.[vi] <- entryIdx
                defOrder.[vi] <- -2
            p <- p + 1

        let reachable = DenseBitset.createForBlocks fn.BlockCount
        let mutable oi = 0
        while ok && oi < dom.RpoOrder.Length do
            let bid = dom.RpoOrder.[oi]
            let bi = BlockId.index bid
            DenseBitset.add reachable bid
            match DenseMap.tryGet fn.Blocks bid with
            | ValueNone -> ok <- false
            | ValueSome blk ->
                let mutable pi = 0
                while ok && pi < blk.Phis.Length do
                    let vi = VRegId.index blk.Phis.[pi].Result
                    if vi < 0 || vi >= fn.VRegCount || defBlock.[vi] >= 0 then ok <- false
                    else
                        defBlock.[vi] <- bi
                        defOrder.[vi] <- -1
                    pi <- pi + 1
                let mutable ii = 0
                while ok && ii < blk.Instrs.Length do
                    let dst = blk.Instrs.[ii].Dst
                    if VRegId.isValid dst then
                        let vi = VRegId.index dst
                        if vi < 0 || vi >= fn.VRegCount || defBlock.[vi] >= 0 then ok <- false
                        else
                            defBlock.[vi] <- bi
                            defOrder.[vi] <- ii
                    ii <- ii + 1
            oi <- oi + 1

        let dominatesUse (v: VRegId) (useBlk: BlockId) (usePos: int) : bool =
            let vi = VRegId.index v
            if vi < 0 || vi >= fn.VRegCount then false
            else
                let db = defBlock.[vi]
                if db < 0 then false
                elif db = BlockId.index useBlk then defOrder.[vi] < usePos
                else Dominators.dominates dom (BlockId.ofIndex db) useBlk

        oi <- 0
        while ok && oi < dom.RpoOrder.Length do
            let bid = dom.RpoOrder.[oi]
            let blkPreds = DenseMap.getOr preds bid emptyBlocks
            match DenseMap.tryGet fn.Blocks bid with
            | ValueSome blk ->
                let mutable pi = 0
                while ok && pi < blk.Phis.Length do
                    let phi = blk.Phis.[pi]
                    let mutable k = 0
                    while ok && k < phi.Incoming.Length do
                        let inc = phi.Incoming.[k]
                        let predIdx = BlockId.index inc.Pred
                        let mutable predFound = false
                        let mutable m = 0
                        while not predFound && m < blkPreds.Length do
                            if BlockId.index blkPreds.[m] = predIdx && DenseBitset.contains reachable inc.Pred then
                                predFound <- true
                            m <- m + 1
                        if not predFound then ok <- false
                        else
                            let vi = VRegId.index inc.Value
                            if vi < 0 || vi >= fn.VRegCount || defBlock.[vi] < 0 then ok <- false
                            else
                                let db = BlockId.ofIndex defBlock.[vi]
                                if not (Dominators.dominates dom db inc.Pred) then ok <- false
                        k <- k + 1
                    pi <- pi + 1

                let mutable ii = 0
                while ok && ii < blk.Instrs.Length do
                    let ins = blk.Instrs.[ii]
                    let mutable j = 0
                    while ok && j < ins.Args.Length do
                        if not (dominatesUse ins.Args.[j] bid ii) then ok <- false
                        j <- j + 1
                    ii <- ii + 1

                let termPos = blk.Instrs.Length + 1
                match blk.Term with
                | Branch(c, _, _) ->
                    if not (dominatesUse c bid termPos) then ok <- false
                | Return (ValueSome v) ->
                    if not (dominatesUse v bid termPos) then ok <- false
                | _ -> ()
            | ValueNone -> ok <- false
            oi <- oi + 1
        ok
