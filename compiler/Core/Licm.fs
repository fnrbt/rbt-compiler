namespace Rbt.Compiler.Core

// =============================================================================
// Rbt.Compiler.Core.Licm — Natural-Loop-Invariant Code Motion
// =============================================================================
// Detects natural loops via Rbt.Compiler.Core.Dominators + Cfg.naturalLoops,
// processes loops innermost-first, reuses or synthesizes dedicated SSA-valid
// loop preheaders, and safely hoists loop-invariant pure instructions (and
// optionally invariant loads when the loop contains no memory writes/barriers)
// while respecting exception/side-effect/memory barriers and an optional
// register-pressure hoist cap!
// =============================================================================

type LicmConfig =
    { /// Optional cap on live-across-loop register pressure. When ValueSome limit,
      /// instructions that would push loop live-in register count above `limit` are
      /// NOT hoisted (preventing CPU spills or GPU occupancy loss).
      MaxHoistPressure: int voption
      /// Allow hoisting invariant ReadMemory ops when no store/barrier in the loop
      /// may alias the load and the block dominates all loop exits.
      HoistInvariantLoads: bool
      /// Maximum number of loop-hoist iterations across nested loops.
      MaxLoopPasses: int }

module Licm =
    let defaultConfig : LicmConfig =
        { MaxHoistPressure = ValueNone
          HoistInvariantLoads = false
          MaxLoopPasses = 8 }

    let private emptyBlocks : BlockId[] = [||]

    /// Rewrite any successor edge equal to `oldTarget` into `newTarget`.
    let private rewriteTermTarget (oldTarget: BlockId) (newTarget: BlockId) (term: SsaTerm) : SsaTerm =
        let oldIdx = BlockId.index oldTarget
        match term with
        | Jump t ->
            if BlockId.index t = oldIdx then Jump newTarget else Jump t
        | Branch(c, t, f) ->
            let t' = if BlockId.index t = oldIdx then newTarget else t
            let f' = if BlockId.index f = oldIdx then newTarget else f
            Branch(c, t', f')
        | Return _ | Unreachable -> term

    /// Sort loop indices by body size ascending (innermost loops first).
    let private sortLoopsBySize (loops: NaturalLoop[]) : int[] =
        let m = loops.Length
        let order = Array.init m id
        let sizes = Array.init m (fun i -> DenseBitset.count loops.[i].Body)
        let mutable i = 1
        while i < m do
            let cur = order.[i]
            let sCur = sizes.[cur]
            let mutable j = i - 1
            let mutable moving = true
            while moving && j >= 0 do
                if sizes.[order.[j]] > sCur then
                    order.[j + 1] <- order.[j]
                    j <- j - 1
                else
                    moving <- false
            order.[j + 1] <- cur
            i <- i + 1
        order

    /// Attempt to hoist loop-invariant instructions from one natural loop.
    /// When `aliasCtxOpt` is provided (BasicAA + TBAA), invariant `ReadMemory` loads
    /// can be hoisted EVEN across `WriteMemory` instructions in the loop as long as
    /// the loop contains NO `Barrier` and NO `WriteMemory` instruction may clobber
    /// the load (e.g., `arr.Length` with ReadOnly TBAA or loads from disjoint allocs!).
    /// Returns (updatedFunc, hoistedCount).
    let private hoistOneLoop
        (config: LicmConfig)
        (aliasCtxOpt: AliasContext<'CustomOp> voption)
        (fn: SsaFunc<'CustomOp>)
        (cfg: CfgView)
        (dom: DomInfo)
        (preds: DenseMap<BlockId, BlockId[]>)
        (loop: NaturalLoop) : SsaFunc<'CustomOp> * int =
        let n = fn.BlockCount
        let vCount = fn.VRegCount
        let header = loop.Header
        let headerIdx = BlockId.index header

        // 1. Collect outside predecessors of header
        let hPreds = DenseMap.getOr preds header emptyBlocks
        let outPredBuf = Array.zeroCreate<BlockId> hPreds.Length
        let mutable outPredCount = 0
        let mutable pi = 0
        while pi < hPreds.Length do
            let p = hPreds.[pi]
            if not (DenseBitset.contains loop.Body p) && DenseMap.contains dom.RpoRank p then
                outPredBuf.[outPredCount] <- p
                outPredCount <- outPredCount + 1
            pi <- pi + 1

        let headerIsEntry = BlockId.index fn.Entry = headerIdx
        if outPredCount = 0 && not headerIsEntry then
            fn, 0
        else
            // 2. Collect blocks in loop body in RPO order, check memory writes/barriers,
            //    identify loop exit blocks, and mark all VRegs defined inside the loop.
            let bodyBlocksBuf = Array.zeroCreate<BlockId> dom.RpoOrder.Length
            let mutable bodyLen = 0
            let defInLoop = DenseBitset.createForVRegs vCount
            let mutable loopHasWrite = false
            let mutable loopHasBarrier = false
            let mutable loopWriteCap = 16
            let mutable loopWrites = Array.zeroCreate<SsaInstr<'CustomOp>> loopWriteCap
            let mutable loopWriteCount = 0
            let exitBlocksBuf = Array.zeroCreate<BlockId> dom.RpoOrder.Length
            let mutable exitLen = 0

            let pushLoopWrite (ins: SsaInstr<'CustomOp>) =
                if loopWriteCount >= loopWriteCap then
                    let nc = loopWriteCap * 2
                    let na = Array.zeroCreate<SsaInstr<'CustomOp>> nc
                    let mutable k = 0
                    while k < loopWriteCount do
                        na.[k] <- loopWrites.[k]
                        k <- k + 1
                    loopWrites <- na
                    loopWriteCap <- nc
                loopWrites.[loopWriteCount] <- ins
                loopWriteCount <- loopWriteCount + 1

            let mutable oi = 0
            while oi < dom.RpoOrder.Length do
                let bid = dom.RpoOrder.[oi]
                if DenseBitset.contains loop.Body bid then
                    bodyBlocksBuf.[bodyLen] <- bid
                    bodyLen <- bodyLen + 1
                    match DenseMap.tryGet fn.Blocks bid with
                    | ValueSome blk ->
                        let mutable pk = 0
                        while pk < blk.Phis.Length do
                            if VRegId.isValid blk.Phis.[pk].Result then
                                DenseBitset.add defInLoop blk.Phis.[pk].Result
                            pk <- pk + 1
                        let mutable ii = 0
                        while ii < blk.Instrs.Length do
                            let ins = blk.Instrs.[ii]
                            if VRegId.isValid ins.Dst then
                                DenseBitset.add defInLoop ins.Dst
                            match ins.Effect with
                            | WriteMemory ->
                                loopHasWrite <- true
                                pushLoopWrite ins
                            | Barrier ->
                                loopHasBarrier <- true
                            | _ -> ()
                            ii <- ii + 1
                        let succs = DenseMap.getOr cfg.Succs bid emptyBlocks
                        let mutable isExit = false
                        let mutable si = 0
                        while not isExit && si < succs.Length do
                            if not (DenseBitset.contains loop.Body succs.[si]) then
                                isExit <- true
                            si <- si + 1
                        if isExit then
                            exitBlocksBuf.[exitLen] <- bid
                            exitLen <- exitLen + 1
                    | ValueNone -> ()
                oi <- oi + 1

            let dominatesAllExits (bid: BlockId) : bool =
                if exitLen = 0 then BlockId.index bid = headerIdx
                else
                    let mutable ok = true
                    let mutable ei = 0
                    while ok && ei < exitLen do
                        if not (Dominators.dominates dom bid exitBlocksBuf.[ei]) then ok <- false
                        ei <- ei + 1
                    ok

            // 3. Fixed-point invariance discovery inside loop body
            let invariantVRegs = DenseBitset.createForVRegs vCount
            let mutable v = 0
            while v < vCount do
                let vr = VRegId.ofIndex v
                if not (DenseBitset.contains defInLoop vr) then
                    DenseBitset.add invariantVRegs vr
                v <- v + 1

            let loadSafeAcrossLoop (loadIns: SsaInstr<'CustomOp>) : bool =
                if loopHasBarrier then
                    // ReadOnly TBAA loads (e.g., immutable array length headers) cannot be modified
                    // even across calls/GC safepoints!
                    match aliasCtxOpt with
                    | ValueSome aa -> (AliasAnalysis.classifyTbaa aa loadIns).IsReadOnly
                    | ValueNone -> false
                elif not loopHasWrite then true
                else
                    match aliasCtxOpt with
                    | ValueNone -> false
                    | ValueSome aa ->
                        let mutable clobbered = false
                        let mutable wi = 0
                        while not clobbered && wi < loopWriteCount do
                            if AliasAnalysis.mayClobberLoad aa loadIns loopWrites.[wi] then
                                clobbered <- true
                            wi <- wi + 1
                        not clobbered

            let canHoistInstr (bid: BlockId) (ins: SsaInstr<'CustomOp>) : bool =
                if not (VRegId.isValid ins.Dst) then false
                else
                    let effectOk =
                        match ins.Effect with
                        | Pure -> true
                        | ReadMemory ->
                            config.HoistInvariantLoads
                            && loadSafeAcrossLoop ins
                            && dominatesAllExits bid
                        | WriteMemory | MayTrap | Barrier -> false
                    if not effectOk then false
                    else
                        let mutable allInv = true
                        let mutable j = 0
                        while allInv && j < ins.Args.Length do
                            if not (DenseBitset.contains invariantVRegs ins.Args.[j]) then
                                allInv <- false
                            j <- j + 1
                        allInv

            let mutable changed = true
            while changed do
                changed <- false
                let mutable bi = 0
                while bi < bodyLen do
                    let bid = bodyBlocksBuf.[bi]
                    match DenseMap.tryGet fn.Blocks bid with
                    | ValueSome blk ->
                        let mutable ii = 0
                        while ii < blk.Instrs.Length do
                            let ins = blk.Instrs.[ii]
                            if VRegId.isValid ins.Dst
                               && not (DenseBitset.contains invariantVRegs ins.Dst)
                               && canHoistInstr bid ins then
                                DenseBitset.add invariantVRegs ins.Dst
                                changed <- true
                            ii <- ii + 1
                    | ValueNone -> ()
                    bi <- bi + 1

            // 4. Collect candidate hoistable instructions in RPO/instruction order,
            //    applying optional register-pressure hoist cap!
            let mutable totalBodyInstrs = 0
            let mutable bi = 0
            while bi < bodyLen do
                match DenseMap.tryGet fn.Blocks bodyBlocksBuf.[bi] with
                | ValueSome blk -> totalBodyInstrs <- totalBodyInstrs + blk.Instrs.Length
                | ValueNone -> ()
                bi <- bi + 1

            // Count in-loop uses of every VReg (for pressure-cap delta calculation)
            let inLoopUses = Array.zeroCreate<int> vCount
            let outsideLiveIn = DenseBitset.createForVRegs vCount
            bi <- 0
            while bi < bodyLen do
                let bid = bodyBlocksBuf.[bi]
                match DenseMap.tryGet fn.Blocks bid with
                | ValueSome blk ->
                    let mutable pk = 0
                    while pk < blk.Phis.Length do
                        let inc = blk.Phis.[pk].Incoming
                        let mutable k = 0
                        while k < inc.Length do
                            if DenseBitset.contains loop.Body inc.[k].Pred then
                                let vi = VRegId.index inc.[k].Value
                                if vi >= 0 && vi < vCount then
                                    inLoopUses.[vi] <- inLoopUses.[vi] + 1
                                    if not (DenseBitset.contains defInLoop inc.[k].Value) then
                                        DenseBitset.add outsideLiveIn inc.[k].Value
                            k <- k + 1
                        pk <- pk + 1
                    let mutable ii = 0
                    while ii < blk.Instrs.Length do
                        let ins = blk.Instrs.[ii]
                        let mutable j = 0
                        while j < ins.Args.Length do
                            let vi = VRegId.index ins.Args.[j]
                            if vi >= 0 && vi < vCount then
                                inLoopUses.[vi] <- inLoopUses.[vi] + 1
                                if not (DenseBitset.contains defInLoop ins.Args.[j]) then
                                    DenseBitset.add outsideLiveIn ins.Args.[j]
                            j <- j + 1
                        ii <- ii + 1
                    match blk.Term with
                    | Branch(c, _, _) when VRegId.isValid c ->
                        let vi = VRegId.index c
                        if vi >= 0 && vi < vCount then
                            inLoopUses.[vi] <- inLoopUses.[vi] + 1
                            if not (DenseBitset.contains defInLoop c) then
                                DenseBitset.add outsideLiveIn c
                    | Return (ValueSome rv) when VRegId.isValid rv ->
                        let vi = VRegId.index rv
                        if vi >= 0 && vi < vCount then
                            inLoopUses.[vi] <- inLoopUses.[vi] + 1
                            if not (DenseBitset.contains defInLoop rv) then
                                DenseBitset.add outsideLiveIn rv
                    | _ -> ()
                | ValueNone -> ()
                bi <- bi + 1

            let mutable curLoopLiveIn = DenseBitset.count outsideLiveIn
            let hoistedVRegs = DenseBitset.createForVRegs vCount
            // Also seed hoistedVRegs with outside-defined VRegs so dependency check is O(1)
            v <- 0
            while v < vCount do
                let vr = VRegId.ofIndex v
                if not (DenseBitset.contains defInLoop vr) then
                    DenseBitset.add hoistedVRegs vr
                v <- v + 1

            let hoistedList = Array.zeroCreate<SsaInstr<'CustomOp>> (totalBodyInstrs + 1)
            let mutable hoistedCount = 0
            let hoistedFlagByBlock = Array.zeroCreate<byte[]> bodyLen

            // Multi-pass over bodyBlocks in RPO so transitive chains hoist in def-before-use order
            bi <- 0
            while bi < bodyLen do
                let bid = bodyBlocksBuf.[bi]
                match DenseMap.tryGet fn.Blocks bid with
                | ValueSome blk ->
                    let flags = Array.zeroCreate<byte> blk.Instrs.Length
                    hoistedFlagByBlock.[bi] <- flags
                    let mutable ii = 0
                    while ii < blk.Instrs.Length do
                        let ins = blk.Instrs.[ii]
                        if VRegId.isValid ins.Dst && DenseBitset.contains invariantVRegs ins.Dst then
                            // Check all args are available in preheader (either outside or already hoisted)
                            let mutable argsReady = true
                            let mutable j = 0
                            while argsReady && j < ins.Args.Length do
                                if not (DenseBitset.contains hoistedVRegs ins.Args.[j]) then
                                    argsReady <- false
                                j <- j + 1
                            if argsReady then
                                // Check optional register-pressure hoist cap
                                let allowByPressure, netDelta =
                                    match config.MaxHoistPressure with
                                    | ValueNone -> true, 0
                                    | ValueSome limit ->
                                        let dstIdx = VRegId.index ins.Dst
                                        let addCost = if dstIdx >= 0 && dstIdx < vCount && inLoopUses.[dstIdx] > 0 then 1 else 0
                                        // Count distinct outside/already-hoisted args whose last in-loop use is this instruction
                                        let mutable freed = 0
                                        let mutable k = 0
                                        while k < ins.Args.Length do
                                            let ai = VRegId.index ins.Args.[k]
                                            if ai >= 0 && ai < vCount then
                                                // Avoid double counting duplicate arg within same instr
                                                let mutable dup = false
                                                let mutable prev = 0
                                                while not dup && prev < k do
                                                    if VRegId.index ins.Args.[prev] = ai then dup <- true
                                                    prev <- prev + 1
                                                if not dup then
                                                    let mutable usesInThis = 0
                                                    let mutable q = 0
                                                    while q < ins.Args.Length do
                                                        if VRegId.index ins.Args.[q] = ai then usesInThis <- usesInThis + 1
                                                        q <- q + 1
                                                    if inLoopUses.[ai] = usesInThis && inLoopUses.[ai] > 0 then
                                                        freed <- freed + 1
                                            k <- k + 1
                                        let delta = addCost - freed
                                        let ok = delta <= 0 || (curLoopLiveIn + delta <= limit)
                                        ok, delta

                                if allowByPressure then
                                    flags.[ii] <- 1uy
                                    hoistedList.[hoistedCount] <- ins
                                    hoistedCount <- hoistedCount + 1
                                    DenseBitset.add hoistedVRegs ins.Dst
                                    curLoopLiveIn <- curLoopLiveIn + netDelta
                                    // Decrement inLoopUses for consumed args
                                    let mutable k = 0
                                    while k < ins.Args.Length do
                                        let ai = VRegId.index ins.Args.[k]
                                        if ai >= 0 && ai < vCount && inLoopUses.[ai] > 0 then
                                            inLoopUses.[ai] <- inLoopUses.[ai] - 1
                                        k <- k + 1
                        ii <- ii + 1
                | ValueNone -> hoistedFlagByBlock.[bi] <- [||]
                bi <- bi + 1

            if hoistedCount = 0 then
                fn, 0
            else
                // 5. Reuse existing dedicated preheader OR synthesize a fresh SSA-valid preheader
                let existingPreheader =
                    if outPredCount = 1 && not headerIsEntry then
                        let p = outPredBuf.[0]
                        match DenseMap.tryGet fn.Blocks p with
                        | ValueSome pBlk ->
                            match pBlk.Term with
                            | Jump t when BlockId.index t = headerIdx -> ValueSome p
                            | _ -> ValueNone
                        | ValueNone -> ValueNone
                    else ValueNone

                let needNewBlock = match existingPreheader with ValueNone -> true | ValueSome _ -> false
                let newBlockCount = if needNewBlock then n + 1 else n
                let newBlocks = DenseMap.createForBlocks newBlockCount
                let mutable b = 0
                while b < n do
                    let bid = BlockId.ofIndex b
                    match DenseMap.tryGet fn.Blocks bid with
                    | ValueSome blk -> DenseMap.set newBlocks bid blk
                    | ValueNone -> ()
                    b <- b + 1

                // Strip hoisted instructions from loop body blocks
                bi <- 0
                while bi < bodyLen do
                    let bid = bodyBlocksBuf.[bi]
                    let flags = hoistedFlagByBlock.[bi]
                    match DenseMap.tryGet newBlocks bid with
                    | ValueSome blk ->
                        let mutable keepCount = 0
                        let mutable ii = 0
                        while ii < blk.Instrs.Length do
                            if flags.[ii] = 0uy then keepCount <- keepCount + 1
                            ii <- ii + 1
                        if keepCount <> blk.Instrs.Length then
                            let trimmed = Array.zeroCreate<SsaInstr<'CustomOp>> keepCount
                            let mutable pos = 0
                            ii <- 0
                            while ii < blk.Instrs.Length do
                                if flags.[ii] = 0uy then
                                    trimmed.[pos] <- blk.Instrs.[ii]
                                    pos <- pos + 1
                                ii <- ii + 1
                            DenseMap.set newBlocks bid { blk with Instrs = trimmed }
                    | ValueNone -> ()
                    bi <- bi + 1

                let hoistedSlice = Array.zeroCreate<SsaInstr<'CustomOp>> hoistedCount
                let mutable hi = 0
                while hi < hoistedCount do
                    hoistedSlice.[hi] <- hoistedList.[hi]
                    hi <- hi + 1

                let mutable nextVReg = fn.VRegCount
                let mutable newEntry = fn.Entry

                match existingPreheader with
                | ValueSome phId ->
                    match DenseMap.tryGet newBlocks phId with
                    | ValueSome phBlk ->
                        let combined = Array.zeroCreate<SsaInstr<'CustomOp>> (phBlk.Instrs.Length + hoistedCount)
                        let mutable i = 0
                        while i < phBlk.Instrs.Length do
                            combined.[i] <- phBlk.Instrs.[i]
                            i <- i + 1
                        let mutable k = 0
                        while k < hoistedCount do
                            combined.[phBlk.Instrs.Length + k] <- hoistedSlice.[k]
                            k <- k + 1
                        DenseMap.set newBlocks phId { phBlk with Instrs = combined }
                    | ValueNone -> ()
                | ValueNone ->
                    // Synthesize new preheader block at index `n`
                    let phId = BlockId.ofIndex n
                    if headerIsEntry && outPredCount = 0 then
                        newEntry <- phId
                        DenseMap.set newBlocks phId
                            { Id = phId
                              Phis = [||]
                              Instrs = hoistedSlice
                              Term = Jump header }
                    else
                        // Redirect all outside predecessors from `header` -> `phId`
                        let mutable opi = 0
                        while opi < outPredCount do
                            let p = outPredBuf.[opi]
                            match DenseMap.tryGet newBlocks p with
                            | ValueSome pBlk ->
                                DenseMap.set newBlocks p { pBlk with Term = rewriteTermTarget header phId pBlk.Term }
                            | ValueNone -> ()
                            opi <- opi + 1

                        if headerIsEntry then
                            newEntry <- phId

                        // Update header phis: split outside incoming entries into preheader phis if >= 2 outside preds
                        match DenseMap.tryGet newBlocks header with
                        | ValueSome hBlk ->
                            let phPhisBuf = Array.zeroCreate<SsaPhi> hBlk.Phis.Length
                            let mutable phPhiCount = 0
                            let updatedHPhis = Array.zeroCreate<SsaPhi> hBlk.Phis.Length
                            let mutable pk = 0
                            while pk < hBlk.Phis.Length do
                                let phi = hBlk.Phis.[pk]
                                let inInc = Array.zeroCreate<PhiIncoming> phi.Incoming.Length
                                let outInc = Array.zeroCreate<PhiIncoming> phi.Incoming.Length
                                let mutable inCnt = 0
                                let mutable outCnt = 0
                                let mutable k = 0
                                while k < phi.Incoming.Length do
                                    let inc = phi.Incoming.[k]
                                    if DenseBitset.contains loop.Body inc.Pred then
                                        inInc.[inCnt] <- inc
                                        inCnt <- inCnt + 1
                                    else
                                        outInc.[outCnt] <- inc
                                        outCnt <- outCnt + 1
                                    k <- k + 1

                                if outCnt = 0 then
                                    updatedHPhis.[pk] <- phi
                                elif outCnt = 1 then
                                    let merged = Array.zeroCreate<PhiIncoming> (inCnt + 1)
                                    let mutable m = 0
                                    while m < inCnt do
                                        merged.[m] <- inInc.[m]
                                        m <- m + 1
                                    merged.[inCnt] <- { Pred = phId; Value = outInc.[0].Value }
                                    updatedHPhis.[pk] <- { phi with Incoming = merged }
                                else
                                    // Create preheader phi combining the multiple outside incoming edges
                                    let phRes = VRegId.ofIndex nextVReg
                                    nextVReg <- nextVReg + 1
                                    let phIncoming = Array.zeroCreate<PhiIncoming> outCnt
                                    let mutable m = 0
                                    while m < outCnt do
                                        phIncoming.[m] <- outInc.[m]
                                        m <- m + 1
                                    phPhisBuf.[phPhiCount] <-
                                        { OrigVar = phi.OrigVar
                                          Result = phRes
                                          Incoming = phIncoming }
                                    phPhiCount <- phPhiCount + 1

                                    let merged = Array.zeroCreate<PhiIncoming> (inCnt + 1)
                                    m <- 0
                                    while m < inCnt do
                                        merged.[m] <- inInc.[m]
                                        m <- m + 1
                                    merged.[inCnt] <- { Pred = phId; Value = phRes }
                                    updatedHPhis.[pk] <- { phi with Incoming = merged }
                                pk <- pk + 1

                            let phPhis = Array.zeroCreate<SsaPhi> phPhiCount
                            let mutable m = 0
                            while m < phPhiCount do
                                phPhis.[m] <- phPhisBuf.[m]
                                m <- m + 1

                            DenseMap.set newBlocks header { hBlk with Phis = updatedHPhis }
                            DenseMap.set newBlocks phId
                                { Id = phId
                                  Phis = phPhis
                                  Instrs = hoistedSlice
                                  Term = Jump header }
                        | ValueNone ->
                            DenseMap.set newBlocks phId
                                { Id = phId
                                  Phis = [||]
                                  Instrs = hoistedSlice
                                  Term = Jump header }

                { fn with
                    Entry = newEntry
                    BlockCount = newBlockCount
                    VRegCount = nextVReg
                    Blocks = newBlocks }, hoistedCount

    /// Run Loop-Invariant Code Motion with optional BasicAA + TBAA alias analysis
    /// (enabling hoisting of loop-invariant loads across non-aliasing stores, e.g., `arr.Length`!).
    let runWithAlias
        (_traits: OpTraits<'CustomOp>)
        (config: LicmConfig)
        (aliasConfigOpt: AliasConfig<'CustomOp> voption)
        (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        let mutable cur = fn
        let mutable pass = 0
        let mutable anyHoisted = true
        while anyHoisted && pass < config.MaxLoopPasses do
            anyHoisted <- false
            let cfg = SsaGraph.toCfgView cur
            let dom = Dominators.compute cfg
            let loops = Cfg.naturalLoops cfg dom
            if loops.Length > 0 then
                let order = sortLoopsBySize loops
                let mutable li = 0
                let mutable structuralChange = false
                while li < order.Length && not structuralChange do
                    let prevBlocks = cur.BlockCount
                    let preds = Cfg.computePreds (SsaGraph.toCfgView cur)
                    let curCfg = SsaGraph.toCfgView cur
                    let curDom = Dominators.compute curCfg
                    let curLoops = Cfg.naturalLoops curCfg curDom
                    // Find matching loop header in curLoops
                    let targetHeader = BlockId.index loops.[order.[li]].Header
                    let mutable matched = -1
                    let mutable k = 0
                    while matched < 0 && k < curLoops.Length do
                        if BlockId.index curLoops.[k].Header = targetHeader then matched <- k
                        k <- k + 1
                    if matched >= 0 then
                        let aliasCtxOpt =
                            match aliasConfigOpt with
                            | ValueSome aaCfg when config.HoistInvariantLoads -> ValueSome (AliasAnalysis.analyze aaCfg cur)
                            | _ -> ValueNone
                        let nextFn, cnt = hoistOneLoop config aliasCtxOpt cur curCfg curDom preds curLoops.[matched]
                        if cnt > 0 then
                            cur <- nextFn
                            anyHoisted <- true
                            if cur.BlockCount <> prevBlocks then
                                structuralChange <- true
                    li <- li + 1
            pass <- pass + 1
        cur

    /// Run Loop-Invariant Code Motion over all natural loops (innermost-first).
    let runWithConfig (traits: OpTraits<'CustomOp>) (config: LicmConfig) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        runWithAlias traits config ValueNone fn

    /// Run LICM with default configuration.
    let run (traits: OpTraits<'CustomOp>) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        runWithConfig traits defaultConfig fn
