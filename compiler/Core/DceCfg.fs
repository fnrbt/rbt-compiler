namespace Rbt.Compiler.Core

// =============================================================================
// Rbt.Compiler.Core.DceCfg — Aggressive SSA DCE + CFG Cleanup + Copy Coalescing
// =============================================================================
// 1. Worklist mark-sweep ADCE: eliminates unused pure/read instructions AND
//    dead cyclic phi webs (e.g. unused loop induction variables).
// 2. CFG cleanup: unreachable block pruning, same-target branch folding,
//    trivial-phi elimination (phi(x, x) -> x), empty-block jump-threading,
//    and single-predecessor straight-line block merging.
// 3. SSA Copy/Move coalescing: collapses Copy(x) chains and trivial phis.
// =============================================================================

type DceCfgConfig =
    { EnableCopyCoalescing: bool
      CoalesceCrossClass: bool
      EnableJumpThreading: bool
      EnableBlockMerging: bool
      MaxIters: int }

module DceCfg =
    let defaultConfig : DceCfgConfig =
        { EnableCopyCoalescing = true
          CoalesceCrossClass = true
          EnableJumpThreading = true
          EnableBlockMerging = true
          MaxIters = 4 }

    let private emptyBlocks : BlockId[] = [||]

    /// SSA Copy/Move coalescing + trivial phi collapsing (phi(x, x) -> x, phi(r, x) -> x).
    let coalesceCopies (coalesceCrossClass: bool) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        let n = fn.BlockCount
        let vCount = fn.VRegCount
        let regClasses = if coalesceCrossClass then DenseMap.createForVRegs 0 else SsaGraph.collectRegClasses fn
        let repl = DenseMap.createForVRegs vCount

        let sameClassAllowed (dst: VRegId) (src: VRegId) (dstClass: int) : bool =
            if coalesceCrossClass then true
            else
                let srcClass = DenseMap.getOr regClasses src 0
                dstClass = srcClass

        let cfg = SsaGraph.toCfgView fn
        let order = Cfg.rpo cfg
        let newBlocks = DenseMap.createForBlocks n

        let mutable oi = 0
        while oi < order.Length do
            let bid = order.[oi]
            match DenseMap.tryGet fn.Blocks bid with
            | ValueSome blk ->
                // Trivial phis
                let keptPhis = Array.zeroCreate<SsaPhi> blk.Phis.Length
                let mutable kp = 0
                let mutable pi = 0
                while pi < blk.Phis.Length do
                    let phi = blk.Phis.[pi]
                    let mutable sole = VRegId.invalid
                    let mutable trivial = true
                    let mutable k = 0
                    while trivial && k < phi.Incoming.Length do
                        let rv = SsaGraph.resolveAlias repl phi.Incoming.[k].Value
                        if VRegId.index rv <> VRegId.index phi.Result then
                            if not (VRegId.isValid sole) then sole <- rv
                            elif VRegId.index sole <> VRegId.index rv then trivial <- false
                        k <- k + 1
                    if trivial && VRegId.isValid sole && VRegId.isValid phi.Result
                       && sameClassAllowed phi.Result sole (DenseMap.getOr regClasses phi.Result 0) then
                        DenseMap.set repl phi.Result sole
                    else
                        keptPhis.[kp] <- phi
                        kp <- kp + 1
                    pi <- pi + 1

                let finalPhis = Array.zeroCreate<SsaPhi> kp
                let mutable m = 0
                while m < kp do
                    finalPhis.[m] <- keptPhis.[m]
                    m <- m + 1

                // Copy instructions
                let keptInstrs = Array.zeroCreate<SsaInstr<'CustomOp>> blk.Instrs.Length
                let mutable ki = 0
                let mutable ii = 0
                while ii < blk.Instrs.Length do
                    let ins = blk.Instrs.[ii]
                    match ins.Op with
                    | Copy when ins.Effect = Pure && ins.Args.Length = 1 && VRegId.isValid ins.Dst ->
                        let src = SsaGraph.resolveAlias repl ins.Args.[0]
                        if VRegId.index src <> VRegId.index ins.Dst && sameClassAllowed ins.Dst src ins.RegClass then
                            DenseMap.set repl ins.Dst src
                        else
                            keptInstrs.[ki] <- ins
                            ki <- ki + 1
                    | _ ->
                        keptInstrs.[ki] <- ins
                        ki <- ki + 1
                    ii <- ii + 1

                let finalInstrs = Array.zeroCreate<SsaInstr<'CustomOp>> ki
                m <- 0
                while m < ki do
                    finalInstrs.[m] <- keptInstrs.[m]
                    m <- m + 1

                DenseMap.set newBlocks bid
                    { Id = blk.Id
                      Phis = finalPhis
                      Instrs = finalInstrs
                      Term = blk.Term }
            | ValueNone -> ()
            oi <- oi + 1

        SsaGraph.substituteVRegs repl { fn with Blocks = newBlocks }

    /// Worklist mark-sweep Aggressive Dead Code Elimination (ADCE).
    /// Eliminates unused pure/read instructions AND dead cyclic phi webs!
    let eliminateDeadCode (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        let n = fn.BlockCount
        let vCount = fn.VRegCount
        let cfg = SsaGraph.toCfgView fn
        let order = Cfg.rpo cfg

        // Map every VRegId to its defining location: defKind (0=none/param, 1=phi, 2=instr), defBlk, defIdx
        let defKind = Array.zeroCreate<byte> vCount
        let defBlk = Array.create vCount -1
        let defIdx = Array.create vCount -1

        let mutable oi = 0
        while oi < order.Length do
            let bid = order.[oi]
            let bi = BlockId.index bid
            match DenseMap.tryGet fn.Blocks bid with
            | ValueSome blk ->
                let mutable pi = 0
                while pi < blk.Phis.Length do
                    let v = VRegId.index blk.Phis.[pi].Result
                    if v >= 0 && v < vCount then
                        defKind.[v] <- 1uy
                        defBlk.[v] <- bi
                        defIdx.[v] <- pi
                    pi <- pi + 1
                let mutable ii = 0
                while ii < blk.Instrs.Length do
                    let dst = blk.Instrs.[ii].Dst
                    if VRegId.isValid dst then
                        let v = VRegId.index dst
                        if v >= 0 && v < vCount then
                            defKind.[v] <- 2uy
                            defBlk.[v] <- bi
                            defIdx.[v] <- ii
                    ii <- ii + 1
            | ValueNone -> ()
            oi <- oi + 1

        let liveVReg = Array.zeroCreate<byte> vCount
        let livePhiByBlk = Array.zeroCreate<byte[]> n
        let liveInstrByBlk = Array.zeroCreate<byte[]> n
        let wl = Array.zeroCreate<int> (vCount + 4)
        let mutable wlHead = 0
        let mutable wlTail = 0

        let markVReg (vr: VRegId) =
            let v = VRegId.index vr
            if v >= 0 && v < vCount && liveVReg.[v] = 0uy then
                liveVReg.[v] <- 1uy
                wl.[wlTail] <- v
                wlTail <- wlTail + 1

        // Initialize per-block liveness arrays and seed side-effecting / terminator roots
        oi <- 0
        while oi < order.Length do
            let bid = order.[oi]
            let bi = BlockId.index bid
            match DenseMap.tryGet fn.Blocks bid with
            | ValueSome blk ->
                let pArr = Array.zeroCreate<byte> blk.Phis.Length
                let iArr = Array.zeroCreate<byte> blk.Instrs.Length
                livePhiByBlk.[bi] <- pArr
                liveInstrByBlk.[bi] <- iArr

                let mutable ii = 0
                while ii < blk.Instrs.Length do
                    let ins = blk.Instrs.[ii]
                    if SsaGraph.isDceRootEffect ins.Effect then
                        iArr.[ii] <- 1uy
                        let mutable j = 0
                        while j < ins.Args.Length do
                            markVReg ins.Args.[j]
                            j <- j + 1
                        if VRegId.isValid ins.Dst then
                            let v = VRegId.index ins.Dst
                            if v >= 0 && v < vCount then liveVReg.[v] <- 1uy
                    ii <- ii + 1

                match blk.Term with
                | Branch(c, _, _) -> markVReg c
                | Return (ValueSome v) -> markVReg v
                | _ -> ()
            | ValueNone -> ()
            oi <- oi + 1

        // Backward mark propagation across SSA defs & phis
        while wlHead < wlTail do
            let v = wl.[wlHead]
            wlHead <- wlHead + 1
            let dk = defKind.[v]
            let bi = defBlk.[v]
            let idx = defIdx.[v]
            if bi >= 0 && bi < n then
                match DenseMap.tryGet fn.Blocks (BlockId.ofIndex bi) with
                | ValueSome blk ->
                    if dk = 1uy then
                        if livePhiByBlk.[bi].[idx] = 0uy then
                            livePhiByBlk.[bi].[idx] <- 1uy
                            let inc = blk.Phis.[idx].Incoming
                            let mutable k = 0
                            while k < inc.Length do
                                markVReg inc.[k].Value
                                k <- k + 1
                    elif dk = 2uy then
                        if liveInstrByBlk.[bi].[idx] = 0uy then
                            liveInstrByBlk.[bi].[idx] <- 1uy
                            let args = blk.Instrs.[idx].Args
                            let mutable j = 0
                            while j < args.Length do
                                markVReg args.[j]
                                j <- j + 1
                | ValueNone -> ()

        // Sweep: emit only live phis and live instructions
        let newBlocks = DenseMap.createForBlocks n
        oi <- 0
        while oi < order.Length do
            let bid = order.[oi]
            let bi = BlockId.index bid
            match DenseMap.tryGet fn.Blocks bid with
            | ValueSome blk ->
                let pArr = livePhiByBlk.[bi]
                let iArr = liveInstrByBlk.[bi]
                let mutable lp = 0
                let mutable pi = 0
                while pi < blk.Phis.Length do
                    if pArr.[pi] <> 0uy then lp <- lp + 1
                    pi <- pi + 1
                let finalPhis = Array.zeroCreate<SsaPhi> lp
                let mutable pos = 0
                pi <- 0
                while pi < blk.Phis.Length do
                    if pArr.[pi] <> 0uy then
                        finalPhis.[pos] <- blk.Phis.[pi]
                        pos <- pos + 1
                    pi <- pi + 1

                let mutable li = 0
                let mutable ii = 0
                while ii < blk.Instrs.Length do
                    if iArr.[ii] <> 0uy then li <- li + 1
                    ii <- ii + 1
                let finalInstrs = Array.zeroCreate<SsaInstr<'CustomOp>> li
                pos <- 0
                ii <- 0
                while ii < blk.Instrs.Length do
                    if iArr.[ii] <> 0uy then
                        finalInstrs.[pos] <- blk.Instrs.[ii]
                        pos <- pos + 1
                    ii <- ii + 1

                DenseMap.set newBlocks bid
                    { Id = blk.Id
                      Phis = finalPhis
                      Instrs = finalInstrs
                      Term = blk.Term }
            | ValueNone -> ()
            oi <- oi + 1

        { fn with Blocks = newBlocks }

    let private replaceTermEdge (oldTarget: BlockId) (newTarget: BlockId) (term: SsaTerm) : SsaTerm =
        let oldIdx = BlockId.index oldTarget
        match term with
        | Jump t -> if BlockId.index t = oldIdx then Jump newTarget else Jump t
        | Branch(c, t, f) ->
            let t' = if BlockId.index t = oldIdx then newTarget else t
            let f' = if BlockId.index f = oldIdx then newTarget else f
            if BlockId.index t' = BlockId.index f' then Jump t' else Branch(c, t', f')
        | Return _ | Unreachable -> term

    /// CFG Cleanup: unreachable pruning, same-target branch folding, jump-threading
    /// through empty forwarding blocks, and straight-line block merging.
    let cleanupCfg (config: DceCfgConfig) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        let n = fn.BlockCount
        let cfg0 = SsaGraph.toCfgView fn
        let order0 = Cfg.rpo cfg0
        let reachable = DenseBitset.createForBlocks n
        let mutable oi = 0
        while oi < order0.Length do
            DenseBitset.add reachable order0.[oi]
            oi <- oi + 1

        // 1. Copy only reachable blocks, fold Branch(c, t, t) -> Jump t, prune unreachable phi incoming edges
        let blocks = DenseMap.createForBlocks n
        let repl = DenseMap.createForVRegs fn.VRegCount
        oi <- 0
        while oi < order0.Length do
            let bid = order0.[oi]
            match DenseMap.tryGet fn.Blocks bid with
            | ValueSome blk ->
                let term =
                    match blk.Term with
                    | Branch(_, t, f) when BlockId.index t = BlockId.index f -> Jump t
                    | t -> t
                // Keep only incoming phi edges from reachable blocks that actually edge to `bid`
                let keptPhis = Array.zeroCreate<SsaPhi> blk.Phis.Length
                let mutable kp = 0
                let mutable pi = 0
                while pi < blk.Phis.Length do
                    let phi = blk.Phis.[pi]
                    let liveInc = Array.zeroCreate<PhiIncoming> phi.Incoming.Length
                    let mutable lc = 0
                    let mutable k = 0
                    while k < phi.Incoming.Length do
                        let inc = phi.Incoming.[k]
                        if DenseBitset.contains reachable inc.Pred then
                            liveInc.[lc] <- inc
                            lc <- lc + 1
                        k <- k + 1
                    // Check if trivial after pruning
                    let mutable sole = VRegId.invalid
                    let mutable trivial = lc > 0
                    k <- 0
                    while trivial && k < lc do
                        let v = SsaGraph.resolveAlias repl liveInc.[k].Value
                        if VRegId.index v <> VRegId.index phi.Result then
                            if not (VRegId.isValid sole) then sole <- v
                            elif VRegId.index sole <> VRegId.index v then trivial <- false
                        k <- k + 1
                    if trivial && VRegId.isValid sole && VRegId.isValid phi.Result then
                        DenseMap.set repl phi.Result sole
                    elif lc > 0 then
                        let trimmed = Array.zeroCreate<PhiIncoming> lc
                        let mutable m = 0
                        while m < lc do
                            trimmed.[m] <- liveInc.[m]
                            m <- m + 1
                        keptPhis.[kp] <- { phi with Incoming = trimmed }
                        kp <- kp + 1
                    pi <- pi + 1

                let finalPhis = Array.zeroCreate<SsaPhi> kp
                let mutable m = 0
                while m < kp do
                    finalPhis.[m] <- keptPhis.[m]
                    m <- m + 1

                DenseMap.set blocks bid { Id = blk.Id; Phis = finalPhis; Instrs = blk.Instrs; Term = term }
            | ValueNone -> ()
            oi <- oi + 1

        let mutable cur = SsaGraph.substituteVRegs repl { fn with Blocks = blocks }

        // 2. Jump-threading: bypass empty forwarding blocks B (no phis, no instrs, Jump T, B <> Entry, B <> T)
        if config.EnableJumpThreading then
            let mutable threadedAny = true
            while threadedAny do
                threadedAny <- false
                let mutable touchedPhi = false
                let curCfg = SsaGraph.toCfgView cur
                let preds = Cfg.computePreds curCfg
                let order = Cfg.rpo curCfg
                let entryIdx = BlockId.index cur.Entry
                let removed = Array.zeroCreate<byte> n
                let dirtyPreds = Array.zeroCreate<byte> n
                let mutable idx = 0
                while idx < order.Length do
                    let bId = order.[idx]
                    let bi = BlockId.index bId
                    if bi <> entryIdx && removed.[bi] = 0uy && dirtyPreds.[bi] = 0uy then
                        match DenseMap.tryGet cur.Blocks bId with
                        | ValueSome bBlk when bBlk.Phis.Length = 0 && bBlk.Instrs.Length = 0 ->
                            match bBlk.Term with
                            | Jump tId when BlockId.index tId <> bi && removed.[BlockId.index tId] = 0uy ->
                                let ti = BlockId.index tId
                                match DenseMap.tryGet cur.Blocks tId with
                                | ValueSome tBlk when not (tBlk.Phis.Length > 0 && dirtyPreds.[ti] <> 0uy) ->
                                    let bPreds = DenseMap.getOr preds bId emptyBlocks
                                    let tPreds = DenseMap.getOr preds tId emptyBlocks
                                    // Verify every pred P of B can be safely redirected to T
                                    let mutable canBypassAll = bPreds.Length > 0
                                    let mutable pi = 0
                                    while canBypassAll && pi < bPreds.Length do
                                        let p = bPreds.[pi]
                                        let pIdx = BlockId.index p
                                        if pIdx = bi || removed.[pIdx] <> 0uy then canBypassAll <- false
                                        else
                                            // Check if P is already a predecessor of T
                                            let mutable pAlreadyPredOfT = false
                                            let mutable k = 0
                                            while not pAlreadyPredOfT && k < tPreds.Length do
                                                if BlockId.index tPreds.[k] = pIdx then pAlreadyPredOfT <- true
                                                k <- k + 1
                                            if pAlreadyPredOfT && tBlk.Phis.Length > 0 then
                                                // Only safe if for every phi in T, incoming[P] == incoming[B]
                                                let mutable pk = 0
                                                while canBypassAll && pk < tBlk.Phis.Length do
                                                    let phi = tBlk.Phis.[pk]
                                                    let mutable vP = VRegId.invalid
                                                    let mutable vB = VRegId.invalid
                                                    let mutable m = 0
                                                    while m < phi.Incoming.Length do
                                                        let inc = phi.Incoming.[m]
                                                        if BlockId.index inc.Pred = pIdx then vP <- inc.Value
                                                        if BlockId.index inc.Pred = bi then vB <- inc.Value
                                                        m <- m + 1
                                                    if VRegId.index vP <> VRegId.index vB then
                                                        canBypassAll <- false
                                                    pk <- pk + 1
                                        pi <- pi + 1

                                    if canBypassAll then
                                        // Redirect all predecessors P -> T
                                        pi <- 0
                                        while pi < bPreds.Length do
                                            let p = bPreds.[pi]
                                            match DenseMap.tryGet cur.Blocks p with
                                            | ValueSome pBlk ->
                                                DenseMap.set cur.Blocks p { pBlk with Term = replaceTermEdge bId tId pBlk.Term }
                                            | ValueNone -> ()
                                            pi <- pi + 1

                                        // Update T's phis: replace incoming edge from B with incoming edges from each P (deduplicating if P already pred)
                                        if tBlk.Phis.Length > 0 then
                                            let newTPhis = Array.zeroCreate<SsaPhi> tBlk.Phis.Length
                                            let mutable pk = 0
                                            while pk < tBlk.Phis.Length do
                                                let phi = tBlk.Phis.[pk]
                                                let mutable bVal = VRegId.invalid
                                                let mutable m = 0
                                                while m < phi.Incoming.Length do
                                                    if BlockId.index phi.Incoming.[m].Pred = bi then
                                                        bVal <- phi.Incoming.[m].Value
                                                    m <- m + 1
                                                let incBuf = Array.zeroCreate<PhiIncoming> (phi.Incoming.Length + bPreds.Length)
                                                let mutable ic = 0
                                                // Keep all existing entries except B
                                                m <- 0
                                                while m < phi.Incoming.Length do
                                                    if BlockId.index phi.Incoming.[m].Pred <> bi then
                                                        incBuf.[ic] <- phi.Incoming.[m]
                                                        ic <- ic + 1
                                                    m <- m + 1
                                                // Add each P if not already present in incBuf
                                                let mutable pj = 0
                                                while pj < bPreds.Length do
                                                    let pIdx = BlockId.index bPreds.[pj]
                                                    let mutable exists = false
                                                    let mutable q = 0
                                                    while not exists && q < ic do
                                                        if BlockId.index incBuf.[q].Pred = pIdx then exists <- true
                                                        q <- q + 1
                                                    if not exists then
                                                        incBuf.[ic] <- { Pred = bPreds.[pj]; Value = bVal }
                                                        ic <- ic + 1
                                                    pj <- pj + 1
                                                let finalInc = Array.zeroCreate<PhiIncoming> ic
                                                m <- 0
                                                while m < ic do
                                                    finalInc.[m] <- incBuf.[m]
                                                    m <- m + 1
                                                newTPhis.[pk] <- { phi with Incoming = finalInc }
                                                pk <- pk + 1
                                            // Re-fetch `tId` because redirecting `bPreds` above may have updated
                                            // `tId`'s own terminator when `tId` was a predecessor of `bId` (loop T -> B -> T)!
                                            let updatedTBlk =
                                                match DenseMap.tryGet cur.Blocks tId with
                                                | ValueSome blk -> blk
                                                | ValueNone -> tBlk
                                            DenseMap.set cur.Blocks tId { updatedTBlk with Phis = newTPhis }
                                            touchedPhi <- true

                                        DenseMap.remove cur.Blocks bId
                                        removed.[bi] <- 1uy
                                        dirtyPreds.[ti] <- 1uy
                                        threadedAny <- true
                                | _ -> ()
                            | _ -> ()
                        | _ -> ()
                    idx <- idx + 1
                if touchedPhi then
                    cur <- coalesceCopies config.CoalesceCrossClass cur

        // 3. Straight-line block merging: A -> Jump B1 -> ... -> Jump Bk where each Bj <> Entry, Bj <> A, and preds(Bj) = [prev]
        if config.EnableBlockMerging then
            let mutable mergedAny = true
            while mergedAny do
                mergedAny <- false
                let curCfg = SsaGraph.toCfgView cur
                let preds = Cfg.computePreds curCfg
                let order = Cfg.rpo curCfg
                let entryIdx = BlockId.index cur.Entry
                let removed = Array.zeroCreate<byte> n
                let mergeRepl = DenseMap.createForVRegs cur.VRegCount
                let chain = ResizeArray<SsaBlock<'CustomOp>>()
                let mutable idx = 0
                while idx < order.Length do
                    let aId = order.[idx]
                    let aIdx = BlockId.index aId
                    if removed.[aIdx] = 0uy then
                        match DenseMap.tryGet cur.Blocks aId with
                        | ValueSome aBlk ->
                            chain.Clear()
                            let mutable curEndId = aId
                            let mutable curEndBlk = aBlk
                            let mutable extending = true
                            while extending do
                                extending <- false
                                let curEndIdx = BlockId.index curEndId
                                match curEndBlk.Term with
                                | Jump nextId ->
                                    let nextIdx = BlockId.index nextId
                                    if nextIdx <> aIdx && nextIdx <> curEndIdx && nextIdx <> entryIdx && removed.[nextIdx] = 0uy then
                                        let nextPreds = DenseMap.getOr preds nextId emptyBlocks
                                        if nextPreds.Length = 1 && BlockId.index nextPreds.[0] = curEndIdx then
                                            match DenseMap.tryGet cur.Blocks nextId with
                                            | ValueSome nextBlk ->
                                                removed.[nextIdx] <- 1uy
                                                chain.Add nextBlk
                                                curEndId <- nextId
                                                curEndBlk <- nextBlk
                                                extending <- true
                                            | ValueNone -> ()
                                | _ -> ()

                            if chain.Count > 0 then
                                // Resolve single-pred phis across all merged blocks and compute combined instr length
                                let mutable totalInstrs = aBlk.Instrs.Length
                                let mutable ci = 0
                                while ci < chain.Count do
                                    let bBlk = chain.[ci]
                                    totalInstrs <- totalInstrs + bBlk.Instrs.Length
                                    let mutable pk = 0
                                    while pk < bBlk.Phis.Length do
                                        let phi = bBlk.Phis.[pk]
                                        if phi.Incoming.Length >= 1 && VRegId.isValid phi.Result then
                                            DenseMap.set mergeRepl phi.Result phi.Incoming.[0].Value
                                        pk <- pk + 1
                                    ci <- ci + 1

                                let combined = Array.zeroCreate<SsaInstr<'CustomOp>> totalInstrs
                                let mutable pos = 0
                                let mutable i = 0
                                while i < aBlk.Instrs.Length do
                                    combined.[pos] <- aBlk.Instrs.[i]
                                    pos <- pos + 1
                                    i <- i + 1
                                ci <- 0
                                while ci < chain.Count do
                                    let bInstrs = chain.[ci].Instrs
                                    i <- 0
                                    while i < bInstrs.Length do
                                        combined.[pos] <- bInstrs.[i]
                                        pos <- pos + 1
                                        i <- i + 1
                                    ci <- ci + 1

                                // Update successor phis referencing Pred = lastId to Pred = aId
                                let lastBlk = chain.[chain.Count - 1]
                                let lastId = lastBlk.Id
                                let lastIdx = BlockId.index lastId
                                let bSuccs = SsaGraph.termSuccs lastBlk.Term
                                let mutable si = 0
                                while si < bSuccs.Length do
                                    let sId = bSuccs.[si]
                                    match DenseMap.tryGet cur.Blocks sId with
                                    | ValueSome sBlk when sBlk.Phis.Length > 0 ->
                                        let newSPhis = Array.zeroCreate<SsaPhi> sBlk.Phis.Length
                                        let mutable spk = 0
                                        while spk < sBlk.Phis.Length do
                                            let sphi = sBlk.Phis.[spk]
                                            let newInc = Array.zeroCreate<PhiIncoming> sphi.Incoming.Length
                                            let mutable k = 0
                                            while k < sphi.Incoming.Length do
                                                let inc = sphi.Incoming.[k]
                                                if BlockId.index inc.Pred = lastIdx then
                                                    newInc.[k] <- { Pred = aId; Value = inc.Value }
                                                else
                                                    newInc.[k] <- inc
                                                k <- k + 1
                                            newSPhis.[spk] <- { sphi with Incoming = newInc }
                                            spk <- spk + 1
                                        DenseMap.set cur.Blocks sId { sBlk with Phis = newSPhis }
                                    | _ -> ()
                                    si <- si + 1

                                // Re-fetch `aId` because the successor phi loop above may have
                                // updated `aId`'s own phis when `lastBlk` jumped/branched back to `aId`
                                // (a 2-block loop A -> B -> A merging into self-loop A -> A)!
                                let updatedABlk =
                                    match DenseMap.tryGet cur.Blocks aId with
                                    | ValueSome blk -> blk
                                    | ValueNone -> aBlk
                                DenseMap.set cur.Blocks aId { updatedABlk with Instrs = combined; Term = lastBlk.Term }
                                ci <- 0
                                while ci < chain.Count do
                                    DenseMap.remove cur.Blocks chain.[ci].Id
                                    ci <- ci + 1
                                mergedAny <- true
                        | ValueNone -> ()
                    idx <- idx + 1
                if mergedAny then
                    cur <- SsaGraph.substituteVRegs mergeRepl cur
        cur

    /// Run combined Copy Coalescing + Aggressive Mark-Sweep DCE + CFG Cleanup to a local fixpoint.
    let runWithConfig (traits: OpTraits<'CustomOp>) (config: DceCfgConfig) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        let mutable cur = fn
        let mutable iter = 0
        let mutable prevFp = SsaGraph.fingerprint traits cur
        let mutable cont = true
        while cont && iter < config.MaxIters do
            if config.EnableCopyCoalescing then
                cur <- coalesceCopies config.CoalesceCrossClass cur
            cur <- eliminateDeadCode cur
            cur <- cleanupCfg config cur
            cur <- eliminateDeadCode cur
            let nextFp = SsaGraph.fingerprint traits cur
            if nextFp = prevFp then cont <- false
            else prevFp <- nextFp
            iter <- iter + 1
        cur

    /// Run DCE + CFG Cleanup + Copy Coalescing with default configuration.
    let run (traits: OpTraits<'CustomOp>) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        runWithConfig traits defaultConfig fn
