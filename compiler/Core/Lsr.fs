namespace Rbt.Compiler.Core

// =============================================================================
// Rbt.Compiler.Core.Lsr — Natural-Loop Strength Reduction (LSR)
// =============================================================================
// 100% freestanding (#if RBT -warnaserror clean, zero BCL collections).
// Recognizes loop induction variables `iv = phi(pre -> init, latch -> iv + step)`
// and rewrites inner-loop affine multiplies/shifts:
//   - `baseInv + (iv * stride)` or `baseInv + (iv << shift)`
//   - standalone `iv * stride` or `iv << shift` (for non-trivial stride > 1)
// into incremental pointer/offset induction variables:
//   preheader: `srInit = baseInv + init * stride` (or just `baseInv` when `init = 0`!)
//   header:    `srPhi  = phi(pre -> srInit, latch -> srNext)`
//   latch:     `srNext = srPhi + (step * stride)`
// eliminating inner-loop multiplies/shifts while respecting a strict per-loop
// register-pressure cap (`MaxNewPhisPerLoop`) and 100% SSA dominance invariants!
// =============================================================================

type LsrConfig =
    { /// Maximum number of new strength-reduced induction phis introduced per loop
      /// (prevents increasing register pressure / spills).
      MaxNewPhisPerLoop: int
      /// Also reduce standalone `iv * stride` (not added to a loop-invariant base).
      ReduceStandaloneMul: bool
      /// Also reduce `base + (iv << shift)` / `iv << shift` into incremental additions.
      ReduceShifts: bool
      /// Maximum outer fixpoint iterations.
      MaxPasses: int }

module Lsr =
    let defaultConfig : LsrConfig =
        { MaxNewPhisPerLoop = 4
          ReduceStandaloneMul = true
          ReduceShifts = true
          MaxPasses = 2 }

    let private emptyBlocks : BlockId[] = [||]

    let private tryConstInt (defOf: DenseMap<VRegId, SsaInstr<'CustomOp>>) (v: VRegId) : int64 voption =
        match DenseMap.tryGet defOf v with
        | ValueSome ins ->
            match ins.Op with
            | Const (ConstVal.CInt k) -> ValueSome k
            | _ -> ValueNone
        | ValueNone -> ValueNone

    /// Match `stepV = iv + constStep` (64-bit Add only; preserves exact 64-bit wrapping arithmetic).
    let private tryMatchIvStep64
        (defOf: DenseMap<VRegId, SsaInstr<'CustomOp>>)
        (iv: VRegId)
        (stepV: VRegId) : int64 voption =
        let ivIdx = VRegId.index iv
        match DenseMap.tryGet defOf stepV with
        | ValueSome ins when ins.Args.Length = 2 ->
            match ins.Op with
            | Add | IntBin (IntWidth.W64, IntBinOp.Add) ->
                if VRegId.index ins.Args.[0] = ivIdx then tryConstInt defOf ins.Args.[1]
                elif VRegId.index ins.Args.[1] = ivIdx then tryConstInt defOf ins.Args.[0]
                else ValueNone
            | Sub | IntBin (IntWidth.W64, IntBinOp.Sub) ->
                if VRegId.index ins.Args.[0] = ivIdx then
                    match tryConstInt defOf ins.Args.[1] with
                    | ValueSome k when k <> (-9223372036854775807L - 1L) -> ValueSome (-k)
                    | _ -> ValueNone
                else ValueNone
            | _ -> ValueNone
        | _ -> ValueNone

    /// Match `ins` as `iv * stride` or `iv << shift` (64-bit). Returns `ValueSome (ivIdx, stride)`.
    let private tryMatchScaledIv
        (config: LsrConfig)
        (defOf: DenseMap<VRegId, SsaInstr<'CustomOp>>)
        (ivLookup: int[])
        (ins: SsaInstr<'CustomOp>) : (int * int64) voption =
        if ins.Args.Length <> 2 then ValueNone
        else
            let a0Idx = VRegId.index ins.Args.[0]
            let a1Idx = VRegId.index ins.Args.[1]
            match ins.Op with
            | Mul | IntBin (IntWidth.W64, IntBinOp.Mul) ->
                if a0Idx >= 0 && a0Idx < ivLookup.Length && ivLookup.[a0Idx] >= 0 then
                    match tryConstInt defOf ins.Args.[1] with
                    | ValueSome s when s <> 0L && s <> 1L -> ValueSome (ivLookup.[a0Idx], s)
                    | _ -> ValueNone
                elif a1Idx >= 0 && a1Idx < ivLookup.Length && ivLookup.[a1Idx] >= 0 then
                    match tryConstInt defOf ins.Args.[0] with
                    | ValueSome s when s <> 0L && s <> 1L -> ValueSome (ivLookup.[a1Idx], s)
                    | _ -> ValueNone
                else ValueNone
            | Shl | IntBin (IntWidth.W64, IntBinOp.Shl) when config.ReduceShifts ->
                if a0Idx >= 0 && a0Idx < ivLookup.Length && ivLookup.[a0Idx] >= 0 then
                    match tryConstInt defOf ins.Args.[1] with
                    | ValueSome sh when sh >= 1L && sh <= 62L -> ValueSome (ivLookup.[a0Idx], 1L <<< int sh)
                    | _ -> ValueNone
                else ValueNone
            | _ -> ValueNone

    [<Struct>]
    type private IvInfo =
        { Iv: VRegId
          InitVal: VRegId
          Step: int64
          LatchBlock: BlockId
          RegClass: int }

    [<Struct>]
    type private LsrCandidate =
        { TargetVReg: VRegId
          IvSlot: int
          BaseInv: VRegId // VRegId.invalid for standalone `iv * stride`
          Stride: int64
          RegClass: int }

    let private runOneLoop
        (config: LsrConfig)
        (fn: SsaFunc<'CustomOp>)
        (dom: DomInfo)
        (preds: DenseMap<BlockId, BlockId[]>)
        (loop: NaturalLoop) : SsaFunc<'CustomOp> * bool =
        let header = loop.Header
        let headerIdx = BlockId.index header
        let vCount = fn.VRegCount

        // Require a single dedicated outside preheader block that jumps unconditionally to `header`
        // (LICM / standard loop form already provides this; keeps LSR CFG-preserving and rock-solid).
        let hPreds = DenseMap.getOr preds header emptyBlocks
        let mutable prePred = BlockId.invalid
        let mutable outCount = 0
        let mutable latchPred = BlockId.invalid
        let mutable latchCount = 0
        let mutable pi = 0
        while pi < hPreds.Length do
            let p = hPreds.[pi]
            if DenseMap.contains dom.RpoRank p then
                if DenseBitset.contains loop.Body p then
                    latchPred <- p
                    latchCount <- latchCount + 1
                else
                    prePred <- p
                    outCount <- outCount + 1
            pi <- pi + 1

        let preOk =
            outCount = 1
            && latchCount = 1
            && BlockId.index fn.Entry <> headerIdx
            && match DenseMap.tryGet fn.Blocks prePred with
               | ValueSome pBlk ->
                   match pBlk.Term with
                   | Jump t -> BlockId.index t = headerIdx
                   | _ -> false
               | ValueNone -> false

        if not preOk then fn, false
        else
            // Build def map & collect VRegs defined inside loop
            let defOf = DenseMap.createForVRegs vCount
            let defInLoop = DenseBitset.createForVRegs vCount
            let bodyBlocks = Array.zeroCreate<BlockId> dom.RpoOrder.Length
            let mutable bodyLen = 0
            let mutable oi = 0
            while oi < dom.RpoOrder.Length do
                let bid = dom.RpoOrder.[oi]
                match DenseMap.tryGet fn.Blocks bid with
                | ValueSome blk ->
                    let inLoop = DenseBitset.contains loop.Body bid
                    if inLoop then
                        bodyBlocks.[bodyLen] <- bid
                        bodyLen <- bodyLen + 1
                    let mutable pk = 0
                    while pk < blk.Phis.Length do
                        if inLoop && VRegId.isValid blk.Phis.[pk].Result then
                            DenseBitset.add defInLoop blk.Phis.[pk].Result
                        pk <- pk + 1
                    let mutable ii = 0
                    while ii < blk.Instrs.Length do
                        let ins = blk.Instrs.[ii]
                        if VRegId.isValid ins.Dst then
                            DenseMap.set defOf ins.Dst ins
                            if inLoop then DenseBitset.add defInLoop ins.Dst
                        ii <- ii + 1
                | ValueNone -> ()
                oi <- oi + 1

            let regClasses = SsaGraph.collectRegClasses fn

            match DenseMap.tryGet fn.Blocks header with
            | ValueNone -> fn, false
            | ValueSome hBlk ->
                // 1. Discover canonical 64-bit induction variables in `header`
                let ivs = Array.zeroCreate<IvInfo> hBlk.Phis.Length
                let mutable ivCount = 0
                let ivLookup = Array.create vCount -1
                let mutable pk = 0
                while pk < hBlk.Phis.Length do
                    let phi = hBlk.Phis.[pk]
                    let iv = phi.Result
                    let mutable initV = VRegId.invalid
                    let mutable latchV = VRegId.invalid
                    let mutable k = 0
                    while k < phi.Incoming.Length do
                        let inc = phi.Incoming.[k]
                        if BlockId.index inc.Pred = BlockId.index prePred then initV <- inc.Value
                        elif BlockId.index inc.Pred = BlockId.index latchPred then latchV <- inc.Value
                        k <- k + 1
                    if VRegId.isValid initV && VRegId.isValid latchV then
                        match tryMatchIvStep64 defOf iv latchV with
                        | ValueSome step when step <> 0L ->
                            let slot = ivCount
                            ivs.[slot] <-
                                { Iv = iv
                                  InitVal = initV
                                  Step = step
                                  LatchBlock = latchPred
                                  RegClass = DenseMap.getOr regClasses iv 0 }
                            ivLookup.[VRegId.index iv] <- slot
                            ivCount <- ivCount + 1
                        | _ -> ()
                    pk <- pk + 1

                if ivCount = 0 then fn, false
                else
                    // 2. Scan loop body for `mul = iv * stride` (or `iv << sh`) and `baseInv + mul`!
                    // Record scaled VRegs: vregIdx -> (ivSlot, stride)
                    let scaledIvSlot = Array.create vCount -1
                    let scaledStride = Array.zeroCreate<int64> vCount
                    let scaledUseCount = Array.zeroCreate<int> vCount

                    let mutable bi = 0
                    while bi < bodyLen do
                        match DenseMap.tryGet fn.Blocks bodyBlocks.[bi] with
                        | ValueSome blk ->
                            let mutable ii = 0
                            while ii < blk.Instrs.Length do
                                let ins = blk.Instrs.[ii]
                                if VRegId.isValid ins.Dst && ins.Effect = Pure then
                                    match tryMatchScaledIv config defOf ivLookup ins with
                                    | ValueSome (slot, stride) ->
                                        let di = VRegId.index ins.Dst
                                        scaledIvSlot.[di] <- slot
                                        scaledStride.[di] <- stride
                                    | ValueNone -> ()
                                ii <- ii + 1
                        | ValueNone -> ()
                        bi <- bi + 1

                    // Count uses of each scaled VReg across the ENTIRE function
                    oi <- 0
                    while oi < dom.RpoOrder.Length do
                        match DenseMap.tryGet fn.Blocks dom.RpoOrder.[oi] with
                        | ValueSome blk ->
                            let mutable pki = 0
                            while pki < blk.Phis.Length do
                                let inc = blk.Phis.[pki].Incoming
                                let mutable k = 0
                                while k < inc.Length do
                                    let vi = VRegId.index inc.[k].Value
                                    if vi >= 0 && vi < vCount then scaledUseCount.[vi] <- scaledUseCount.[vi] + 1
                                    k <- k + 1
                                pki <- pki + 1
                            let mutable ii = 0
                            while ii < blk.Instrs.Length do
                                let args = blk.Instrs.[ii].Args
                                let mutable j = 0
                                while j < args.Length do
                                    let vi = VRegId.index args.[j]
                                    if vi >= 0 && vi < vCount then scaledUseCount.[vi] <- scaledUseCount.[vi] + 1
                                    j <- j + 1
                                ii <- ii + 1
                            match blk.Term with
                            | Branch (c, _, _) when VRegId.isValid c ->
                                let vi = VRegId.index c
                                if vi >= 0 && vi < vCount then scaledUseCount.[vi] <- scaledUseCount.[vi] + 1
                            | Return (ValueSome r) when VRegId.isValid r ->
                                let vi = VRegId.index r
                                if vi >= 0 && vi < vCount then scaledUseCount.[vi] <- scaledUseCount.[vi] + 1
                            | _ -> ()
                        | ValueNone -> ()
                        oi <- oi + 1

                    let maxCands = if config.MaxNewPhisPerLoop < 1 then 1 else config.MaxNewPhisPerLoop
                    let cands = Array.zeroCreate<LsrCandidate> maxCands
                    let mutable candCount = 0
                    let consumedScaled = DenseBitset.createForVRegs vCount

                    let isLoopInv (v: VRegId) = VRegId.isValid v && not (DenseBitset.contains defInLoop v)

                    // First pass: prefer `Add(baseInv, iv * stride)` -> fused pointer IV!
                    bi <- 0
                    while bi < bodyLen && candCount < maxCands do
                        match DenseMap.tryGet fn.Blocks bodyBlocks.[bi] with
                        | ValueSome blk ->
                            let mutable ii = 0
                            while ii < blk.Instrs.Length && candCount < maxCands do
                                let ins = blk.Instrs.[ii]
                                if VRegId.isValid ins.Dst && ins.Effect = Pure && ins.Args.Length = 2 then
                                    match ins.Op with
                                    | Add | IntBin (IntWidth.W64, IntBinOp.Add) ->
                                        let a0 = ins.Args.[0]
                                        let a1 = ins.Args.[1]
                                        let a0i = VRegId.index a0
                                        let a1i = VRegId.index a1
                                        let matched =
                                            if a1i >= 0 && a1i < vCount && scaledIvSlot.[a1i] >= 0 && isLoopInv a0 then
                                                ValueSome (a0, a1, scaledIvSlot.[a1i], scaledStride.[a1i])
                                            elif a0i >= 0 && a0i < vCount && scaledIvSlot.[a0i] >= 0 && isLoopInv a1 then
                                                ValueSome (a1, a0, scaledIvSlot.[a0i], scaledStride.[a0i])
                                            else ValueNone
                                        match matched with
                                        | ValueSome (baseInv, scaledV, slot, stride) ->
                                            // Match RegClass of `ins.Dst` and `baseInv` so pointer/int kinds stay consistent
                                            let dstRc = ins.RegClass
                                            let baseRc = DenseMap.getOr regClasses baseInv dstRc
                                            let ivRc = ivs.[slot].RegClass
                                            let initIsConst = (tryConstInt defOf ivs.[slot].InitVal).IsSome
                                            if dstRc = baseRc && (initIsConst || ivRc = dstRc) then
                                                cands.[candCount] <-
                                                    { TargetVReg = ins.Dst
                                                      IvSlot = slot
                                                      BaseInv = baseInv
                                                      Stride = stride
                                                      RegClass = dstRc }
                                                candCount <- candCount + 1
                                                if scaledUseCount.[VRegId.index scaledV] = 1 then
                                                    DenseBitset.add consumedScaled scaledV
                                        | ValueNone -> ()
                                    | _ -> ()
                                ii <- ii + 1
                        | ValueNone -> ()
                        bi <- bi + 1

                    // Second pass: standalone `iv * stride` (or `iv << sh`) not already consumed by a fused base+mul
                    if config.ReduceStandaloneMul && candCount < maxCands then
                        bi <- 0
                        while bi < bodyLen && candCount < maxCands do
                            match DenseMap.tryGet fn.Blocks bodyBlocks.[bi] with
                            | ValueSome blk ->
                                let mutable ii = 0
                                while ii < blk.Instrs.Length && candCount < maxCands do
                                    let ins = blk.Instrs.[ii]
                                    if VRegId.isValid ins.Dst then
                                        let di = VRegId.index ins.Dst
                                        if scaledIvSlot.[di] >= 0 && not (DenseBitset.contains consumedScaled ins.Dst) then
                                            cands.[candCount] <-
                                                { TargetVReg = ins.Dst
                                                  IvSlot = scaledIvSlot.[di]
                                                  BaseInv = VRegId.invalid
                                                  Stride = scaledStride.[di]
                                                  RegClass = ins.RegClass }
                                            candCount <- candCount + 1
                                    ii <- ii + 1
                            | ValueNone -> ()
                            bi <- bi + 1

                    if candCount = 0 then fn, false
                    else
                        // 3. Emit preheader setup, header phis, and latch increments; replace target VRegs!
                        let mutable nextVReg = fn.VRegCount
                        let mutable nextInstrId = fn.NextInstrId
                        let allocVReg () =
                            let v = VRegId.ofIndex nextVReg
                            nextVReg <- nextVReg + 1
                            v
                        let allocInstr () =
                            let id = InstrId.ofIndex nextInstrId
                            nextInstrId <- nextInstrId + 1
                            id

                        let preAddBuf = Array.zeroCreate<SsaInstr<'CustomOp>> (candCount * 4)
                        let mutable preAddLen = 0
                        let headerPhiAdd = Array.zeroCreate<SsaPhi> candCount
                        let latchAddBuf = Array.zeroCreate<SsaInstr<'CustomOp>> candCount
                        let repl = DenseMap.createForVRegs (vCount + candCount * 4)

                        let mutable ci = 0
                        while ci < candCount do
                            let c = cands.[ci]
                            let ivInfo = ivs.[c.IvSlot]
                            let stepDelta = ivInfo.Step * c.Stride

                            // Materialize `srInit` in preheader
                            let srInit =
                                match tryConstInt defOf ivInfo.InitVal with
                                | ValueSome 0L when VRegId.isValid c.BaseInv ->
                                    // Zero preheader cost when init = 0!
                                    c.BaseInv
                                | ValueSome initK ->
                                    let scaledInit = initK * c.Stride
                                    let constV = allocVReg ()
                                    preAddBuf.[preAddLen] <-
                                        { Id = allocInstr ()
                                          Op = Const (ConstVal.CInt scaledInit)
                                          Dst = constV
                                          Args = [||]
                                          Effect = Pure
                                          RegClass = c.RegClass }
                                    preAddLen <- preAddLen + 1
                                    if VRegId.isValid c.BaseInv then
                                        if scaledInit = 0L then c.BaseInv
                                        else
                                            let sumV = allocVReg ()
                                            preAddBuf.[preAddLen] <-
                                                { Id = allocInstr ()
                                                  Op = Add
                                                  Dst = sumV
                                                  Args = [| c.BaseInv; constV |]
                                                  Effect = Pure
                                                  RegClass = c.RegClass }
                                            preAddLen <- preAddLen + 1
                                            sumV
                                    else constV
                                | ValueNone ->
                                    let strideC = allocVReg ()
                                    preAddBuf.[preAddLen] <-
                                        { Id = allocInstr ()
                                          Op = Const (ConstVal.CInt c.Stride)
                                          Dst = strideC
                                          Args = [||]
                                          Effect = Pure
                                          RegClass = c.RegClass }
                                    preAddLen <- preAddLen + 1
                                    let prodV = allocVReg ()
                                    preAddBuf.[preAddLen] <-
                                        { Id = allocInstr ()
                                          Op = Mul
                                          Dst = prodV
                                          Args = [| ivInfo.InitVal; strideC |]
                                          Effect = Pure
                                          RegClass = c.RegClass }
                                    preAddLen <- preAddLen + 1
                                    if VRegId.isValid c.BaseInv then
                                        let sumV = allocVReg ()
                                        preAddBuf.[preAddLen] <-
                                            { Id = allocInstr ()
                                              Op = Add
                                              Dst = sumV
                                              Args = [| c.BaseInv; prodV |]
                                              Effect = Pure
                                              RegClass = c.RegClass }
                                        preAddLen <- preAddLen + 1
                                        sumV
                                    else prodV

                            // Materialize constant `stepDelta` in preheader
                            let deltaV = allocVReg ()
                            preAddBuf.[preAddLen] <-
                                { Id = allocInstr ()
                                  Op = Const (ConstVal.CInt stepDelta)
                                  Dst = deltaV
                                  Args = [||]
                                  Effect = Pure
                                  RegClass = c.RegClass }
                            preAddLen <- preAddLen + 1

                            let srPhi = allocVReg ()
                            let srNext = allocVReg ()

                            headerPhiAdd.[ci] <-
                                { OrigVar = srPhi
                                  Result = srPhi
                                  Incoming =
                                    [| { Pred = prePred; Value = srInit }
                                       { Pred = latchPred; Value = srNext } |] }

                            latchAddBuf.[ci] <-
                                { Id = allocInstr ()
                                  Op = Add
                                  Dst = srNext
                                  Args = [| srPhi; deltaV |]
                                  Effect = Pure
                                  RegClass = c.RegClass }

                            DenseMap.set repl c.TargetVReg srPhi
                            ci <- ci + 1

                        // Rebuild Blocks map with updated preheader, header, and latch
                        let outBlocks = DenseMap.createForBlocks fn.BlockCount
                        let mutable b = 0
                        while b < fn.BlockCount do
                            let bid = BlockId.ofIndex b
                            match DenseMap.tryGet fn.Blocks bid with
                            | ValueSome blk ->
                                let mutable newPhis = blk.Phis
                                let mutable newInstrs = blk.Instrs
                                if b = BlockId.index prePred && preAddLen > 0 then
                                    let combined = Array.zeroCreate<SsaInstr<'CustomOp>> (newInstrs.Length + preAddLen)
                                    let mutable k = 0
                                    while k < newInstrs.Length do
                                        combined.[k] <- newInstrs.[k]
                                        k <- k + 1
                                    let mutable m = 0
                                    while m < preAddLen do
                                        combined.[newInstrs.Length + m] <- preAddBuf.[m]
                                        m <- m + 1
                                    newInstrs <- combined
                                if b = headerIdx then
                                    let combinedPhis = Array.zeroCreate<SsaPhi> (newPhis.Length + candCount)
                                    let mutable k = 0
                                    while k < newPhis.Length do
                                        combinedPhis.[k] <- newPhis.[k]
                                        k <- k + 1
                                    let mutable m = 0
                                    while m < candCount do
                                        combinedPhis.[newPhis.Length + m] <- headerPhiAdd.[m]
                                        m <- m + 1
                                    newPhis <- combinedPhis
                                if b = BlockId.index latchPred then
                                    let combined = Array.zeroCreate<SsaInstr<'CustomOp>> (newInstrs.Length + candCount)
                                    let mutable k = 0
                                    while k < newInstrs.Length do
                                        combined.[k] <- newInstrs.[k]
                                        k <- k + 1
                                    let mutable m = 0
                                    while m < candCount do
                                        combined.[newInstrs.Length + m] <- latchAddBuf.[m]
                                        m <- m + 1
                                    newInstrs <- combined
                                DenseMap.set outBlocks bid
                                    { Id = blk.Id
                                      Phis = newPhis
                                      Instrs = newInstrs
                                      Term = blk.Term }
                            | ValueNone -> ()
                            b <- b + 1

                        let updated =
                            { fn with
                                VRegCount = nextVReg
                                NextInstrId = nextInstrId
                                Blocks = outBlocks }
                        SsaGraph.substituteVRegs repl updated, true

    /// Run Loop Strength Reduction over all natural loops.
    let runWithConfig (config: LsrConfig) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        let limit = if config.MaxPasses < 1 then 1 else config.MaxPasses
        let mutable cur = fn
        let mutable iter = 0
        let mutable running = true
        while running && iter < limit do
            let cfg = SsaGraph.toCfgView cur
            let dom = Dominators.compute cfg
            let loops = Cfg.naturalLoops cfg dom
            let mutable anyChanged = false
            let mutable li = 0
            while li < loops.Length do
                let curCfg = SsaGraph.toCfgView cur
                let curDom = Dominators.compute curCfg
                let curPreds = Cfg.computePreds curCfg
                let curLoops = Cfg.naturalLoops curCfg curDom
                let targetHdr = BlockId.index loops.[li].Header
                let mutable matched = -1
                let mutable k = 0
                while matched < 0 && k < curLoops.Length do
                    if BlockId.index curLoops.[k].Header = targetHdr then matched <- k
                    k <- k + 1
                if matched >= 0 then
                    let nextFn, ch = runOneLoop config cur curDom curPreds curLoops.[matched]
                    if ch then
                        cur <- nextFn
                        anyChanged <- true
                li <- li + 1
            if not anyChanged then running <- false
            iter <- iter + 1
        cur

    /// Run Loop Strength Reduction with default config.
    let run (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        runWithConfig defaultConfig fn
