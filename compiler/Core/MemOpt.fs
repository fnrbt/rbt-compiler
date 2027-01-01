namespace Rbt.Compiler.Core

// =============================================================================
// Rbt.Compiler.Core.MemOpt — General Dominator-Based Load/Store Forwarding,
//                            Redundant Load Elimination & Dead Store Elimination
// =============================================================================
// 100% general-purpose, freestanding (#if RBT clean, zero BCL collections),
// strictly à la carte memory optimization pass:
//   1. Store-to-load forwarding (intra-block & along dominator paths with
//      exact CFG path-clobber soundness across diamonds and loops).
//   2. Redundant load elimination (dominating load of same non-clobbered slot).
//   3. Dead store elimination (intra-block & cross-block backward must-kill
//      dataflow eliminating stores overwritten before any aliasing read,
//      trap, barrier, or function exit).
// Respects explicit `MayAlias`, `IsBarrier`, and `ClassifyAccess` callbacks
// so strict CPU memory models and parallel synchronization barriers stay
// 100% sound.
// =============================================================================

type MemOptConfig<'CustomOp> =
    { /// Optional custom instruction memory classifier.
      /// When ValueNone, built-in classifier handles CoreOp.Load/Store (peeling Base +/- Const offsets)
      /// and treats other ReadMemory/WriteMemory ops conservatively as unknown reads/writes.
      ClassifyAccess: (SsaInstr<'CustomOp> -> (VRegId -> SsaInstr<'CustomOp> voption) -> MemAccess) voption
      /// Sound alias predicate: must return true whenever `a` and `b` may overlap in memory.
      MayAlias: MemLoc -> MemLoc -> bool
      /// Optional BasicAA + TBAA configuration. When `ValueSome`, MemOpt automatically builds an
      /// `AliasContext` per iteration and uses BasicAA + TBAA (provenance, disjoint allocs, type
      /// tags, read-only metadata) to prove non-aliasing across stores and loads!
      AliasConfig: AliasConfig<'CustomOp> voption
      /// Sound barrier predicate: returns true for fences, calls, atomics, or synchronization barriers.
      IsBarrier: SsaInstr<'CustomOp> -> bool
      /// Default access width in address units for built-in CoreOp.Load/Store classification.
      DefaultAccessSize: int
      EnableStoreToLoadForwarding: bool
      EnableRedundantLoadElim: bool
      EnableDeadStoreElim: bool
      MaxIters: int }

module MemOpt =
    let private emptyBlocks : BlockId[] = [||]
    let private emptyLocs : MemLoc[] = [||]

    /// Exact location equality (same space, same base VReg, same offset, same access width).
    let mustAlias (a: MemLoc) (b: MemLoc) : bool =
        a.Space = b.Space
        && VRegId.index a.Base = VRegId.index b.Base
        && a.Offset = b.Offset
        && a.Size = b.Size

    /// Exact typed location equality: requires identical MemLoc (space, base, offset, size)
    /// AND identical known value RegClass (blocks unsound cross-class forwarding e.g. i64 -> f64).
    let mustAliasTyped (a: TypedMemLoc) (b: TypedMemLoc) : bool =
        a.RegClass >= 0
        && a.RegClass = b.RegClass
        && mustAlias a.Loc b.Loc

    /// Conservative general-purpose alias predicate:
    /// - Distinct address spaces never alias.
    /// - Same SSA base VReg (or both absolute constant addresses): checks [Offset, Offset+Size) overlap.
    /// - Distinct base VRegs: conservatively returns true (pointers may alias).
    let defaultMayAlias (a: MemLoc) (b: MemLoc) : bool =
        if a.Space <> b.Space then false
        elif VRegId.index a.Base = VRegId.index b.Base then
            let aSz = if a.Size < 1 then 1 else a.Size
            let bSz = if b.Size < 1 then 1 else b.Size
            let aEnd = a.Offset + int64 aSz
            let bEnd = b.Offset + int64 bSz
            a.Offset < bEnd && b.Offset < aEnd
        else true

    let defaultIsBarrier (ins: SsaInstr<'CustomOp>) : bool =
        ins.Effect = Barrier

    let defaultConfig<'CustomOp> : MemOptConfig<'CustomOp> =
        { ClassifyAccess = ValueNone
          MayAlias = defaultMayAlias
          AliasConfig = ValueNone
          IsBarrier = defaultIsBarrier
          DefaultAccessSize = 1
          EnableStoreToLoadForwarding = true
          EnableRedundantLoadElim = true
          EnableDeadStoreElim = true
          MaxIters = 4 }

    /// Helper: attach BasicAA + TBAA analysis to a `MemOptConfig`.
    let withAliasAnalysis (aaCfg: AliasConfig<'CustomOp>) (cfg: MemOptConfig<'CustomOp>) : MemOptConfig<'CustomOp> =
        { cfg with
            AliasConfig = ValueSome aaCfg
            ClassifyAccess =
                match cfg.ClassifyAccess with
                | ValueSome _ as c -> c
                | ValueNone -> aaCfg.ClassifyAccess
            DefaultAccessSize =
                if cfg.DefaultAccessSize = 1 && aaCfg.DefaultAccessSize > 1 then aaCfg.DefaultAccessSize
                else cfg.DefaultAccessSize }

    let private tryConstInt (lookupDef: VRegId -> SsaInstr<'CustomOp> voption) (v: VRegId) : int64 voption =
        match lookupDef v with
        | ValueSome d ->
            match d.Op with
            | Const (ConstVal.CInt k) -> ValueSome k
            | _ -> ValueNone
        | ValueNone -> ValueNone

    /// Canonicalize an address VReg into `(Base, Offset)` by peeling Copy / Add(base, const) / Sub(base, const).
    let canonicalizeAddr (lookupDef: VRegId -> SsaInstr<'CustomOp> voption) (addr: VRegId) : VRegId * int64 =
        let mutable cur = addr
        let mutable off = 0L
        let mutable steps = 0
        let mutable running = true
        while running && steps < 16 do
            match lookupDef cur with
            | ValueSome d ->
                match d.Op with
                | Copy when d.Args.Length = 1 ->
                    cur <- d.Args.[0]
                    steps <- steps + 1
                | Const (ConstVal.CInt k) ->
                    off <- off + k
                    cur <- VRegId.invalid
                    running <- false
                | Add when d.Args.Length = 2 ->
                    match tryConstInt lookupDef d.Args.[1] with
                    | ValueSome k ->
                        off <- off + k
                        cur <- d.Args.[0]
                        steps <- steps + 1
                    | ValueNone ->
                        match tryConstInt lookupDef d.Args.[0] with
                        | ValueSome k ->
                            off <- off + k
                            cur <- d.Args.[1]
                            steps <- steps + 1
                        | ValueNone -> running <- false
                | Sub when d.Args.Length = 2 ->
                    match tryConstInt lookupDef d.Args.[1] with
                    | ValueSome k ->
                        off <- off - k
                        cur <- d.Args.[0]
                        steps <- steps + 1
                    | ValueNone -> running <- false
                | _ -> running <- false
            | ValueNone -> running <- false
        cur, off

    let private classifyInstr
        (config: MemOptConfig<'CustomOp>)
        (lookupDef: VRegId -> SsaInstr<'CustomOp> voption)
        (ins: SsaInstr<'CustomOp>) : MemAccess =
        match config.ClassifyAccess with
        | ValueSome fn -> fn ins lookupDef
        | ValueNone ->
            let sz = if config.DefaultAccessSize < 1 then 1 else config.DefaultAccessSize
            match ins.Op with
            | Load ->
                if ins.Args.Length = 1 then
                    let b, off = canonicalizeAddr lookupDef ins.Args.[0]
                    MemLoad { Base = b; Offset = off; Space = 0; Size = sz }
                elif ins.Args.Length = 2 then
                    match tryConstInt lookupDef ins.Args.[1] with
                    | ValueSome k ->
                        let b, off = canonicalizeAddr lookupDef ins.Args.[0]
                        MemLoad { Base = b; Offset = off + k; Space = 0; Size = sz }
                    | ValueNone -> MemUnknownRead
                else MemUnknownRead
            | Store ->
                if ins.Args.Length = 2 then
                    let b, off = canonicalizeAddr lookupDef ins.Args.[0]
                    MemStore ({ Base = b; Offset = off; Space = 0; Size = sz }, ins.Args.[1])
                elif ins.Args.Length = 3 then
                    match tryConstInt lookupDef ins.Args.[1] with
                    | ValueSome k ->
                        let b, off = canonicalizeAddr lookupDef ins.Args.[0]
                        MemStore ({ Base = b; Offset = off + k; Space = 0; Size = sz }, ins.Args.[2])
                    | ValueNone -> MemUnknownWrite
                else MemUnknownWrite
            | _ ->
                match ins.Effect with
                | ReadMemory -> MemUnknownRead
                | WriteMemory -> MemUnknownWrite
                | Pure | MayTrap | Barrier -> MemNone

    let private buildDefMap (fn: SsaFunc<'CustomOp>) (order: BlockId[]) : DenseMap<VRegId, SsaInstr<'CustomOp>> =
        let defOf = DenseMap.createForVRegs fn.VRegCount
        let mutable oi = 0
        while oi < order.Length do
            match DenseMap.tryGet fn.Blocks order.[oi] with
            | ValueSome blk ->
                let mutable ii = 0
                while ii < blk.Instrs.Length do
                    let ins = blk.Instrs.[ii]
                    if VRegId.isValid ins.Dst then
                        DenseMap.set defOf ins.Dst ins
                    ii <- ii + 1
            | ValueNone -> ()
            oi <- oi + 1
        defOf

    [<Struct>]
    type private AvailEntry =
        { Loc: TypedMemLoc
          Tbaa: TbaaTag
          Val: VRegId
          FromStore: bool }

    [<Struct>]
    type private BlockStoreEntry =
        { Loc: MemLoc
          Tbaa: TbaaTag
          RegClass: int }

    let private emptyStoreEntries : BlockStoreEntry[] = [||]

    /// Part A: Dominator-based Store-to-Load Forwarding & Redundant Load Elimination.
    /// Uses an exact CFG backward reachability check from `targetBlk` to `idom(targetBlk)`
    /// so facts from a dominator are ONLY inherited when EVERY CFG path from `idom` to
    /// `targetBlk` (including loop back-edges!) is free of barriers and aliasing stores.
    let private runForwardingAndRle
        (config: MemOptConfig<'CustomOp>)
        (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> * bool =
        if not config.EnableStoreToLoadForwarding && not config.EnableRedundantLoadElim then
            fn, false
        else
            let cfg = SsaGraph.toCfgView fn
            let dom = Dominators.compute cfg
            if dom.DomPreorder.Length = 0 then fn, false
            else
                let n = fn.BlockCount
                let preds = Cfg.computePreds cfg
                let reachable = DenseBitset.createForBlocks n
                let mutable oi = 0
                while oi < dom.RpoOrder.Length do
                    DenseBitset.add reachable dom.RpoOrder.[oi]
                    oi <- oi + 1

                let defOf = buildDefMap fn dom.RpoOrder
                let lookupDef (v: VRegId) = DenseMap.tryGet defOf v
                let vregClasses = SsaGraph.collectRegClasses fn
                let regClassOf (v: VRegId) : int =
                    if not (VRegId.isValid v) then -1
                    else DenseMap.getOr vregClasses v -1

                let aliasCtxOpt =
                    match config.AliasConfig with
                    | ValueSome aaCfg -> ValueSome (AliasAnalysis.analyze aaCfg fn)
                    | ValueNone -> ValueNone

                let tbaaOf (ins: SsaInstr<'CustomOp>) : TbaaTag =
                    match aliasCtxOpt with
                    | ValueSome aa -> AliasAnalysis.classifyTbaa aa ins
                    | ValueNone -> TbaaTag.universal

                let mayAliasTyped (aLoc: MemLoc) (aRc: int) (aTag: TbaaTag) (bLoc: MemLoc) (bRc: int) (bTag: TbaaTag) : bool =
                    if aTag.IsReadOnly then false
                    else
                        match aliasCtxOpt with
                        | ValueSome aa ->
                            let ai : MemAccessInfo = { Loc = aLoc; RegClass = aRc; Tbaa = aTag }
                            let bi : MemAccessInfo = { Loc = bLoc; RegClass = bRc; Tbaa = bTag }
                            AliasAnalysis.aliasInfo aa ai bi <> AliasResult.NoAlias
                        | ValueNone ->
                            if not (TbaaTag.mayAliasTags aTag bTag) then false
                            else config.MayAlias aLoc bLoc

                // Precompute per-block clobber summaries (barriers, unknown writes, store locations)
                let blkHasBarrier = Array.zeroCreate<byte> n
                let blkHasUnknownWrite = Array.zeroCreate<byte> n
                let blkStoreLocs = Array.create n emptyStoreEntries

                oi <- 0
                while oi < dom.RpoOrder.Length do
                    let bid = dom.RpoOrder.[oi]
                    let bi = BlockId.index bid
                    match DenseMap.tryGet fn.Blocks bid with
                    | ValueSome blk ->
                        let tmpLocs = Array.zeroCreate<BlockStoreEntry> blk.Instrs.Length
                        let mutable lc = 0
                        let mutable ii = 0
                        while ii < blk.Instrs.Length do
                            let ins = blk.Instrs.[ii]
                            if config.IsBarrier ins || ins.Effect = Barrier then
                                blkHasBarrier.[bi] <- 1uy
                            else
                                match classifyInstr config lookupDef ins with
                                | MemStore (loc, storeVal) ->
                                    tmpLocs.[lc] <- { Loc = loc; Tbaa = tbaaOf ins; RegClass = regClassOf storeVal }
                                    lc <- lc + 1
                                | MemUnknownWrite ->
                                    blkHasUnknownWrite.[bi] <- 1uy
                                | _ -> ()
                            ii <- ii + 1
                        if lc > 0 then
                            let arr = Array.zeroCreate<BlockStoreEntry> lc
                            let mutable k = 0
                            while k < lc do
                                arr.[k] <- tmpLocs.[k]
                                k <- k + 1
                            blkStoreLocs.[bi] <- arr
                    | ValueNone -> ()
                    oi <- oi + 1

                // Scratch buffers for backward CFG intervening-block collection
                let visitEpoch = Array.zeroCreate<int> n
                let mutable curEpoch = 0
                let workStack = Array.zeroCreate<int> (n + 2)
                let interveningBlks = Array.zeroCreate<int> (n + 2)

                let collectIntervening (idomIdx: int) (targetBid: BlockId) : int * bool =
                    let ps = DenseMap.getOr preds targetBid emptyBlocks
                    // Count reachable preds and check fast single-pred-is-idom path
                    let mutable reachCount = 0
                    let mutable singleIsIdom = true
                    let mutable pi = 0
                    while pi < ps.Length do
                        let p = ps.[pi]
                        if DenseBitset.contains reachable p then
                            reachCount <- reachCount + 1
                            if BlockId.index p <> idomIdx then singleIsIdom <- false
                        pi <- pi + 1

                    if reachCount <= 1 && singleIsIdom then
                        0, false
                    else
                        curEpoch <- curEpoch + 1
                        let mutable sp = 0
                        let mutable intCnt = 0
                        let mutable hasFullClobber = false
                        pi <- 0
                        while pi < ps.Length do
                            let p = ps.[pi]
                            let pIdx = BlockId.index p
                            if DenseBitset.contains reachable p && pIdx <> idomIdx && visitEpoch.[pIdx] <> curEpoch then
                                visitEpoch.[pIdx] <- curEpoch
                                workStack.[sp] <- pIdx
                                sp <- sp + 1
                            pi <- pi + 1

                        while sp > 0 do
                            sp <- sp - 1
                            let cur = workStack.[sp]
                            interveningBlks.[intCnt] <- cur
                            intCnt <- intCnt + 1
                            if blkHasBarrier.[cur] <> 0uy || blkHasUnknownWrite.[cur] <> 0uy then
                                hasFullClobber <- true
                            let cps = DenseMap.getOr preds (BlockId.ofIndex cur) emptyBlocks
                            let mutable k = 0
                            while k < cps.Length do
                                let cp = cps.[k]
                                let cpIdx = BlockId.index cp
                                if DenseBitset.contains reachable cp && cpIdx <> idomIdx && visitEpoch.[cpIdx] <> curEpoch then
                                    visitEpoch.[cpIdx] <- curEpoch
                                    workStack.[sp] <- cpIdx
                                    sp <- sp + 1
                                k <- k + 1
                        intCnt, hasFullClobber

                let emptyAvail : AvailEntry[] = [||]
                let exitAvail = Array.create n emptyAvail
                let repl = DenseMap.createForVRegs fn.VRegCount
                let outBlocks = DenseMap.createForBlocks n
                let mutable changed = false

                let lookupDefResolved (v: VRegId) : SsaInstr<'CustomOp> voption =
                    DenseMap.tryGet defOf (SsaGraph.resolveAlias repl v)

                // Walk dominator tree in preorder: idom(B) is always processed before B
                oi <- 0
                while oi < dom.DomPreorder.Length do
                    let bid = dom.DomPreorder.[oi]
                    let bi = BlockId.index bid
                    match DenseMap.tryGet fn.Blocks bid with
                    | ValueNone -> ()
                    | ValueSome blk ->
                        // Build initial available-memory table for entry of `bid`
                        let mutable availCap = 16
                        let mutable avail = Array.zeroCreate<AvailEntry> availCap
                        let mutable availLen = 0

                        let pushAvail (e: AvailEntry) =
                            if availLen >= availCap then
                                let nc = availCap * 2
                                let na = Array.zeroCreate<AvailEntry> nc
                                let mutable k = 0
                                while k < availLen do
                                    na.[k] <- avail.[k]
                                    k <- k + 1
                                avail <- na
                                availCap <- nc
                            avail.[availLen] <- e
                            availLen <- availLen + 1

                        match DenseMap.tryGet dom.Idom bid with
                        | ValueSome idomBlk when BlockId.index idomBlk <> bi ->
                            let idomIdx = BlockId.index idomBlk
                            let parentEntries = exitAvail.[idomIdx]
                            if parentEntries.Length > 0 then
                                let intCnt, hasFullClobber = collectIntervening idomIdx bid
                                if not hasFullClobber then
                                    let mutable pe = 0
                                    while pe < parentEntries.Length do
                                        let entry = parentEntries.[pe]
                                        let mutable clobbered = false
                                        let mutable ib = 0
                                        while not clobbered && ib < intCnt do
                                            let stores = blkStoreLocs.[interveningBlks.[ib]]
                                            let mutable si = 0
                                            while not clobbered && si < stores.Length do
                                                let st = stores.[si]
                                                if mayAliasTyped entry.Loc.Loc entry.Loc.RegClass entry.Tbaa st.Loc st.RegClass st.Tbaa then
                                                    clobbered <- true
                                                si <- si + 1
                                            ib <- ib + 1
                                        if not clobbered then
                                            pushAvail entry
                                        pe <- pe + 1
                        | _ -> ()

                        let keptInstrs = Array.zeroCreate<SsaInstr<'CustomOp>> blk.Instrs.Length
                        let mutable keptLen = 0
                        let mutable ii = 0
                        while ii < blk.Instrs.Length do
                            let rawIns = blk.Instrs.[ii]
                            let newArgs = Array.zeroCreate<VRegId> rawIns.Args.Length
                            let mutable j = 0
                            while j < rawIns.Args.Length do
                                newArgs.[j] <- SsaGraph.resolveAlias repl rawIns.Args.[j]
                                j <- j + 1
                            let ins = { rawIns with Args = newArgs }

                            if config.IsBarrier ins || ins.Effect = Barrier then
                                // Full fence: invalidate all tracked memory facts
                                availLen <- 0
                                keptInstrs.[keptLen] <- ins
                                keptLen <- keptLen + 1
                            else
                                match classifyInstr config lookupDefResolved ins with
                                | MemLoad loadLoc ->
                                    let loadTag = tbaaOf ins
                                    let loadTypedLoc : TypedMemLoc =
                                        { Loc = loadLoc; RegClass = ins.RegClass }
                                    let mutable foundIdx = -1
                                    let mutable k = 0
                                    while foundIdx < 0 && k < availLen do
                                        if mustAliasTyped avail.[k].Loc loadTypedLoc then
                                            foundIdx <- k
                                        k <- k + 1
                                    let canForward =
                                        if foundIdx >= 0 && VRegId.isValid ins.Dst then
                                            if avail.[foundIdx].FromStore then config.EnableStoreToLoadForwarding
                                            else config.EnableRedundantLoadElim
                                        else false
                                    if canForward then
                                        let fwdVal = SsaGraph.resolveAlias repl avail.[foundIdx].Val
                                        DenseMap.set repl ins.Dst fwdVal
                                        changed <- true
                                    else
                                        keptInstrs.[keptLen] <- ins
                                        keptLen <- keptLen + 1
                                        if VRegId.isValid ins.Dst then
                                            if foundIdx >= 0 then
                                                avail.[foundIdx] <- { Loc = loadTypedLoc; Tbaa = loadTag; Val = ins.Dst; FromStore = false }
                                            else
                                                pushAvail { Loc = loadTypedLoc; Tbaa = loadTag; Val = ins.Dst; FromStore = false }
                                | MemStore (storeLoc, storeVal) ->
                                    let storeTag = tbaaOf ins
                                    let resolvedVal = SsaGraph.resolveAlias repl storeVal
                                    let storeRc = regClassOf resolvedVal
                                    // Invalidate all aliasing entries across ALL register classes
                                    let mutable writePos = 0
                                    let mutable k = 0
                                    while k < availLen do
                                        let ae = avail.[k]
                                        if not (mayAliasTyped ae.Loc.Loc ae.Loc.RegClass ae.Tbaa storeLoc storeRc storeTag) then
                                            avail.[writePos] <- ae
                                            writePos <- writePos + 1
                                        k <- k + 1
                                    availLen <- writePos
                                    let storeTypedLoc : TypedMemLoc =
                                        { Loc = storeLoc; RegClass = storeRc }
                                    pushAvail { Loc = storeTypedLoc; Tbaa = storeTag; Val = resolvedVal; FromStore = true }
                                    keptInstrs.[keptLen] <- ins
                                    keptLen <- keptLen + 1
                                | MemUnknownWrite ->
                                    // Preserve ReadOnly TBAA entries across unknown writes (only Barriers invalidate them)
                                    let mutable writePos = 0
                                    let mutable k = 0
                                    while k < availLen do
                                        if avail.[k].Tbaa.IsReadOnly then
                                            avail.[writePos] <- avail.[k]
                                            writePos <- writePos + 1
                                        k <- k + 1
                                    availLen <- writePos
                                    keptInstrs.[keptLen] <- ins
                                    keptLen <- keptLen + 1
                                | MemUnknownRead | MemNone ->
                                    keptInstrs.[keptLen] <- ins
                                    keptLen <- keptLen + 1
                            ii <- ii + 1

                        // Snapshot exit state for dom-tree children
                        if availLen > 0 then
                            let snap = Array.zeroCreate<AvailEntry> availLen
                            let mutable k = 0
                            while k < availLen do
                                snap.[k] <- avail.[k]
                                k <- k + 1
                            exitAvail.[bi] <- snap

                        let finalInstrs = Array.zeroCreate<SsaInstr<'CustomOp>> keptLen
                        let mutable im = 0
                        while im < keptLen do
                            finalInstrs.[im] <- keptInstrs.[im]
                            im <- im + 1

                        DenseMap.set outBlocks bid
                            { Id = blk.Id
                              Phis = blk.Phis
                              Instrs = finalInstrs
                              Term = blk.Term }
                    oi <- oi + 1

                let updated = { fn with Blocks = outBlocks }
                let substituted = SsaGraph.substituteVRegs repl updated
                substituted, changed

    /// Part B: Sound Intra-Block & Cross-Block Dead Store Elimination via backward
    /// must-kill dataflow (least fixpoint starting from empty sets so infinite loops
    /// and function returns are 100% conservative and sound).
    let private runDeadStoreElim
        (config: MemOptConfig<'CustomOp>)
        (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> * bool =
        if not config.EnableDeadStoreElim then fn, false
        else
            let cfg = SsaGraph.toCfgView fn
            let order = Cfg.rpo cfg
            if order.Length = 0 then fn, false
            else
                let n = fn.BlockCount
                let defOf = buildDefMap fn order
                let lookupDef (v: VRegId) = DenseMap.tryGet defOf v
                let aliasCtxOpt =
                    match config.AliasConfig with
                    | ValueSome aaCfg -> ValueSome (AliasAnalysis.analyze aaCfg fn)
                    | ValueNone -> ValueNone
                let mayAliasDse (a: MemLoc) (b: MemLoc) : bool =
                    match aliasCtxOpt with
                    | ValueSome aa -> AliasAnalysis.aliasLoc aa a b <> AliasResult.NoAlias
                    | ValueNone -> config.MayAlias a b

                // 1. Collect unique MemStore locations across reachable blocks
                let mutable locCap = 16
                let mutable locs = Array.zeroCreate<MemLoc> locCap
                let mutable locCount = 0

                let internStoreLoc (loc: MemLoc) : int =
                    let mutable found = -1
                    let mutable k = 0
                    while found < 0 && k < locCount do
                        if mustAlias locs.[k] loc then found <- k
                        k <- k + 1
                    if found >= 0 then found
                    else
                        if locCount >= locCap then
                            let nc = locCap * 2
                            let nl = Array.zeroCreate<MemLoc> nc
                            let mutable m = 0
                            while m < locCount do
                                nl.[m] <- locs.[m]
                                m <- m + 1
                            locs <- nl
                            locCap <- nc
                        let id = locCount
                        locs.[id] <- loc
                        locCount <- locCount + 1
                        id

                let findStoreLoc (loc: MemLoc) : int =
                    let mutable found = -1
                    let mutable k = 0
                    while found < 0 && k < locCount do
                        if mustAlias locs.[k] loc then found <- k
                        k <- k + 1
                    found

                let mutable oi = 0
                while oi < order.Length do
                    match DenseMap.tryGet fn.Blocks order.[oi] with
                    | ValueSome blk ->
                        let mutable ii = 0
                        while ii < blk.Instrs.Length do
                            let ins = blk.Instrs.[ii]
                            if not (config.IsBarrier ins || ins.Effect = Barrier) then
                                match classifyInstr config lookupDef ins with
                                | MemStore (loc, _) -> ignore (internStoreLoc loc)
                                | _ -> ()
                            ii <- ii + 1
                    | ValueNone -> ()
                    oi <- oi + 1

                if locCount = 0 then fn, false
                else
                    // 2. Backward must-kill dataflow (bit `s` in `mustKillIn[b]` means slot `s`
                    //    is guaranteed overwritten on EVERY path starting at entry of `b` before
                    //    any aliasing load, trap, barrier, or function Return).
                    let mustKillIn = Array.init n (fun _ -> DenseBitset.create locCount id)
                    let mustKillOut = Array.init n (fun _ -> DenseBitset.create locCount id)

                    let computeOut (blk: SsaBlock<'CustomOp>) (dst: DenseBitset<int>) : unit =
                        DenseBitset.clear dst
                        match blk.Term with
                        | Return _ | Unreachable -> ()
                        | Jump t ->
                            let ti = BlockId.index t
                            if ti >= 0 && ti < n then
                                ignore (DenseBitset.unionWith dst mustKillIn.[ti])
                        | Branch(_, t, f) ->
                            let ti = BlockId.index t
                            let fi = BlockId.index f
                            if ti >= 0 && ti < n && fi >= 0 && fi < n then
                                ignore (DenseBitset.unionWith dst mustKillIn.[ti])
                                DenseBitset.intersectWith dst mustKillIn.[fi]

                    let runBlockTransfer (blk: SsaBlock<'CustomOp>) (outSet: DenseBitset<int>) (deadFlags: byte[] voption) : DenseBitset<int> =
                        let cur = DenseBitset.clone outSet
                        let mutable ii = blk.Instrs.Length - 1
                        while ii >= 0 do
                            let ins = blk.Instrs.[ii]
                            if config.IsBarrier ins || ins.Effect = Barrier || ins.Effect = MayTrap then
                                DenseBitset.clear cur
                            else
                                match classifyInstr config lookupDef ins with
                                | MemStore (loc, _) ->
                                    let slot = findStoreLoc loc
                                    if slot >= 0 then
                                        if DenseBitset.contains cur slot then
                                            match deadFlags with
                                            | ValueSome flags -> flags.[ii] <- 1uy
                                            | ValueNone -> ()
                                        else
                                            DenseBitset.add cur slot
                                | MemLoad loadLoc ->
                                    let mutable s = 0
                                    while s < locCount do
                                        if DenseBitset.contains cur s && mayAliasDse locs.[s] loadLoc then
                                            DenseBitset.remove cur s
                                        s <- s + 1
                                | MemUnknownRead | MemUnknownWrite ->
                                    DenseBitset.clear cur
                                | MemNone -> ()
                            ii <- ii - 1
                        cur

                    let mutable dfChanged = true
                    let mutable iters = 0
                    while dfChanged && iters < 16 do
                        dfChanged <- false
                        iters <- iters + 1
                        let mutable ri = order.Length - 1
                        while ri >= 0 do
                            let bid = order.[ri]
                            let bi = BlockId.index bid
                            match DenseMap.tryGet fn.Blocks bid with
                            | ValueSome blk ->
                                computeOut blk mustKillOut.[bi]
                                let nextIn = runBlockTransfer blk mustKillOut.[bi] ValueNone
                                if not (DenseBitset.equals mustKillIn.[bi] nextIn) then
                                    mustKillIn.[bi] <- nextIn
                                    dfChanged <- true
                            | ValueNone -> ()
                            ri <- ri - 1

                    // 3. Final pass: eliminate all marked dead stores
                    let outBlocks = DenseMap.createForBlocks n
                    let mutable eliminatedAny = false
                    oi <- 0
                    while oi < order.Length do
                        let bid = order.[oi]
                        let bi = BlockId.index bid
                        match DenseMap.tryGet fn.Blocks bid with
                        | ValueSome blk ->
                            computeOut blk mustKillOut.[bi]
                            let deadFlags = Array.zeroCreate<byte> blk.Instrs.Length
                            ignore (runBlockTransfer blk mustKillOut.[bi] (ValueSome deadFlags))
                            let mutable keptCount = 0
                            let mutable ii = 0
                            while ii < blk.Instrs.Length do
                                if deadFlags.[ii] = 0uy then keptCount <- keptCount + 1
                                else eliminatedAny <- true
                                ii <- ii + 1
                            if keptCount = blk.Instrs.Length then
                                DenseMap.set outBlocks bid blk
                            else
                                let kept = Array.zeroCreate<SsaInstr<'CustomOp>> keptCount
                                let mutable wp = 0
                                ii <- 0
                                while ii < blk.Instrs.Length do
                                    if deadFlags.[ii] = 0uy then
                                        kept.[wp] <- blk.Instrs.[ii]
                                        wp <- wp + 1
                                    ii <- ii + 1
                                DenseMap.set outBlocks bid { blk with Instrs = kept }
                        | ValueNone -> ()
                        oi <- oi + 1

                    if eliminatedAny then { fn with Blocks = outBlocks }, true
                    else fn, false

    /// Run MemOpt (Forwarding + RLE + DSE) with explicit configuration up to `config.MaxIters`.
    let runWithConfig (config: MemOptConfig<'CustomOp>) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        let limit = if config.MaxIters < 1 then 1 else config.MaxIters
        let mutable cur = fn
        let mutable iter = 0
        let mutable running = true
        while running && iter < limit do
            let afterFwd, ch1 = runForwardingAndRle config cur
            let afterDse, ch2 = runDeadStoreElim config afterFwd
            cur <- afterDse
            if not ch1 && not ch2 then running <- false
            iter <- iter + 1
        cur

    /// Run MemOpt with default conservative alias/barrier configuration.
    let run (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        runWithConfig defaultConfig fn
