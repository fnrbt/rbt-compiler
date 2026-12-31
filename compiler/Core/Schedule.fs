namespace Rbt.Compiler.Core

// =============================================================================
// Rbt.Compiler.Core.Schedule — Latency-Aware & Pressure-Aware List Scheduler
// =============================================================================
// Builds a per-basic-block dependence DAG (RAW, WAR, WAW + memory/trap/barrier
// ordering edges) parameterized by a target OpCostModel, computes critical-path
// heights, and runs a priority list scheduler balancing:
//   1. Critical-path latency hiding (hoisting 300-500 cycle loads / texture
//      fetches early so independent ALU fills stall shadows), against
//   2. Live-register pressure (automatically throttling hoists and prioritizing
//      register-draining consumers as live count approaches TargetRegBudget —
//      essential for both CPU spill avoidance and GPU wavefront occupancy!).
// =============================================================================

type OpCostModel<'CustomOp> =
    { Latency: CoreOp<'CustomOp> -> int
      IssueCost: CoreOp<'CustomOp> -> int
      IsHighLatencyLoad: CoreOp<'CustomOp> -> bool
      RegPressureDelta: SsaInstr<'CustomOp> -> int
      TargetRegBudget: int
      PressureThrottleThreshold: int
      PressurePenaltyWeight: int }

type SchedDag =
    { NodeCount: int
      SuccOff: int[]
      SuccNodes: int[]
      SuccLats: int[]
      PredCount: int[]
      CritHeight: int[] }

[<Struct>]
type BlockScheduleStats =
    { PeakLiveRegs: int
      TotalCycles: int
      StallCycles: int }

type FunctionScheduleStats =
    { PeakLiveRegs: int
      TotalCycles: int
      TotalStallCycles: int
      BlockPeakPressure: DenseMap<BlockId, int> }

module Schedule =
    /// Default CPU cost model (x64 / ARM64-like: ALU=1, Mul=3, Fma=4, Div=18, Load=24, budget=14 GPRs).
    let defaultCpuCostModel : OpCostModel<'CustomOp> =
        { Latency = fun op ->
            match op with
            | Const _ | Copy | Add | Sub | Neg | BitNot | And | Or | Xor | Shl | LShr | AShr
            | CmpEq | CmpNe | CmpLt | CmpLe | CmpGt | CmpGe | Select -> 1
            | Mul -> 3
            | FAdd | FSub | FMul | FNeg | FCmpEq | FCmpNe | FCmpLt | FCmpLe | FCmpGt | FCmpGe -> 3
            | Fma -> 4
            | SDiv | SRem | UDiv | URem | FDiv -> 18
            | Load -> 24
            | Store | Fence -> 1
            | Call _ -> 10
            | Custom _ -> 4
          IssueCost = fun _ -> 1
          IsHighLatencyLoad = fun op ->
            match op with
            | Load -> true
            | _ -> false
          RegPressureDelta = fun ins ->
            if VRegId.isValid ins.Dst then 1 else 0
          TargetRegBudget = 14
          PressureThrottleThreshold = 11
          PressurePenaltyWeight = 64 }

    /// Default GPU cost model (high-latency memory/texture fetches ~320 cycles,
    /// wavefront occupancy VGPR budget=32, throttling starting at 24 live regs).
    let defaultGpuCostModel : OpCostModel<'CustomOp> =
        { Latency = fun op ->
            match op with
            | Const _ | Copy -> 1
            | Add | Sub | Neg | BitNot | And | Or | Xor | Shl | LShr | AShr
            | CmpEq | CmpNe | CmpLt | CmpLe | CmpGt | CmpGe | Select -> 4
            | Mul | FAdd | FSub | FMul | FNeg | Fma
            | FCmpEq | FCmpNe | FCmpLt | FCmpLe | FCmpGt | FCmpGe -> 4
            | SDiv | SRem | UDiv | URem | FDiv -> 24
            | Load -> 320
            | Store | Fence -> 4
            | Call _ -> 32
            | Custom _ -> 4
          IssueCost = fun _ -> 1
          IsHighLatencyLoad = fun op ->
            match op with
            | Load -> true
            | _ -> false
          RegPressureDelta = fun ins ->
            if VRegId.isValid ins.Dst then 1 else 0
          TargetRegBudget = 32
          PressureThrottleThreshold = 24
          PressurePenaltyWeight = 128 }

    /// Build a per-basic-block dependence DAG (RAW, WAW, WAR + memory/trap/barrier edges)
    /// and compute bottom-up critical-path heights.
    let buildBlockDag
        (costModel: OpCostModel<'CustomOp>)
        (vregCount: int)
        (instrs: SsaInstr<'CustomOp>[]) : SchedDag =
        let n = instrs.Length
        if n = 0 then
            { NodeCount = 0
              SuccOff = [| 0 |]
              SuccNodes = [||]
              SuccLats = [||]
              PredCount = [||]
              CritHeight = [||] }
        else
            // Dynamic growable flat edge arrays (freestanding, zero BCL collections)
            let mutable edgeCap = n * 4 + 16
            let mutable edgeU = Array.zeroCreate<int> edgeCap
            let mutable edgeV = Array.zeroCreate<int> edgeCap
            let mutable edgeLat = Array.zeroCreate<int> edgeCap
            let mutable edgeCnt = 0

            let addEdge (u: int) (v: int) (lat: int) =
                if u >= 0 && u < v && v < n then
                    if edgeCnt >= edgeCap then
                        let newCap = edgeCap * 2
                        let nu = Array.zeroCreate<int> newCap
                        let nv = Array.zeroCreate<int> newCap
                        let nl = Array.zeroCreate<int> newCap
                        let mutable i = 0
                        while i < edgeCnt do
                            nu.[i] <- edgeU.[i]
                            nv.[i] <- edgeV.[i]
                            nl.[i] <- edgeLat.[i]
                            i <- i + 1
                        edgeU <- nu
                        edgeV <- nv
                        edgeLat <- nl
                        edgeCap <- newCap
                    edgeU.[edgeCnt] <- u
                    edgeV.[edgeCnt] <- v
                    edgeLat.[edgeCnt] <- if lat < 0 then 0 else lat
                    edgeCnt <- edgeCnt + 1

            let safeVRegCap = if vregCount < 1 then 1 else vregCount
            let lastDef = Array.create safeVRegCap -1
            // Linked list of readers per VReg since lastDef (for WAR edges if non-SSA)
            let readerHead = Array.create safeVRegCap -1
            let mutable rCap = n * 3 + 16
            let mutable readerNode = Array.zeroCreate<int> rCap
            let mutable readerNext = Array.create rCap -1
            let mutable rTop = 0

            let addReader (vIdx: int) (nodeIdx: int) =
                if vIdx >= 0 && vIdx < safeVRegCap then
                    if rTop >= rCap then
                        let nc = rCap * 2
                        let nn = Array.zeroCreate<int> nc
                        let nx = Array.create nc -1
                        let mutable k = 0
                        while k < rTop do
                            nn.[k] <- readerNode.[k]
                            nx.[k] <- readerNext.[k]
                            k <- k + 1
                        readerNode <- nn
                        readerNext <- nx
                        rCap <- nc
                    readerNode.[rTop] <- nodeIdx
                    readerNext.[rTop] <- readerHead.[vIdx]
                    readerHead.[vIdx] <- rTop
                    rTop <- rTop + 1

            let mutable lastWriteOrBarrier = -1
            let mutable lastBarrier = -1
            let readsSinceWrite = Array.zeroCreate<int> n
            let mutable readCnt = 0
            let trapsSinceWrite = Array.zeroCreate<int> n
            let mutable trapCnt = 0

            let mutable i = 0
            while i < n do
                let ins = instrs.[i]

                // Strict fence from previous Barrier
                if lastBarrier >= 0 then
                    addEdge lastBarrier i 1

                // 1. RAW edges from lastDef[arg] -> i
                let mutable j = 0
                while j < ins.Args.Length do
                    let a = VRegId.index ins.Args.[j]
                    if a >= 0 && a < safeVRegCap then
                        let d = lastDef.[a]
                        if d >= 0 then
                            let l = costModel.Latency instrs.[d].Op
                            addEdge d i (if l < 1 then 1 else l)
                        addReader a i
                    j <- j + 1

                // 2. WAW & WAR edges for ins.Dst
                if VRegId.isValid ins.Dst then
                    let dIdx = VRegId.index ins.Dst
                    if dIdx >= 0 && dIdx < safeVRegCap then
                        if lastDef.[dIdx] >= 0 then
                            addEdge lastDef.[dIdx] i 1
                        let mutable r = readerHead.[dIdx]
                        while r >= 0 do
                            let rn = readerNode.[r]
                            if rn < i then addEdge rn i 0
                            r <- readerNext.[r]
                        lastDef.[dIdx] <- i
                        readerHead.[dIdx] <- -1

                // 3. Memory, trap, and barrier ordering edges
                match ins.Effect with
                | Pure -> ()
                | ReadMemory ->
                    if lastWriteOrBarrier >= 0 then
                        addEdge lastWriteOrBarrier i 1
                    readsSinceWrite.[readCnt] <- i
                    readCnt <- readCnt + 1
                | MayTrap ->
                    if lastWriteOrBarrier >= 0 then
                        addEdge lastWriteOrBarrier i 1
                    trapsSinceWrite.[trapCnt] <- i
                    trapCnt <- trapCnt + 1
                | WriteMemory ->
                    if lastWriteOrBarrier >= 0 then
                        addEdge lastWriteOrBarrier i 1
                    let mutable k = 0
                    while k < readCnt do
                        addEdge readsSinceWrite.[k] i 1
                        k <- k + 1
                    k <- 0
                    while k < trapCnt do
                        addEdge trapsSinceWrite.[k] i 1
                        k <- k + 1
                    readCnt <- 0
                    trapCnt <- 0
                    lastWriteOrBarrier <- i
                | Barrier ->
                    // Full scheduling fence against all preceding instructions since previous barrier
                    let startFence = if lastBarrier >= 0 then lastBarrier else 0
                    let mutable k = startFence
                    while k < i do
                        addEdge k i 1
                        k <- k + 1
                    readCnt <- 0
                    trapCnt <- 0
                    lastWriteOrBarrier <- i
                    lastBarrier <- i

                i <- i + 1

            // Build deduplicated CSR adjacency list (keeping max latency per (u, v))
            let rawDeg = Array.zeroCreate<int> n
            let mutable e = 0
            while e < edgeCnt do
                rawDeg.[edgeU.[e]] <- rawDeg.[edgeU.[e]] + 1
                e <- e + 1

            let rawOff = Array.zeroCreate<int> (n + 1)
            let mutable acc = 0
            i <- 0
            while i < n do
                rawOff.[i] <- acc
                acc <- acc + rawDeg.[i]
                i <- i + 1
            rawOff.[n] <- acc

            let rawV = Array.zeroCreate<int> acc
            let rawL = Array.zeroCreate<int> acc
            let cur = Array.copy rawOff
            e <- 0
            while e < edgeCnt do
                let u = edgeU.[e]
                let p = cur.[u]
                cur.[u] <- p + 1
                rawV.[p] <- edgeV.[e]
                rawL.[p] <- edgeLat.[e]
                e <- e + 1

            // Deduplicate outgoing edges per node using epoch array
            let seenEpoch = Array.create n -1
            let seenPos = Array.zeroCreate<int> n
            let succOff = Array.zeroCreate<int> (n + 1)
            let succNodesBuf = Array.zeroCreate<int> acc
            let succLatsBuf = Array.zeroCreate<int> acc
            let predCount = Array.zeroCreate<int> n
            let mutable outTop = 0

            i <- 0
            while i < n do
                succOff.[i] <- outTop
                let s0 = rawOff.[i]
                let s1 = rawOff.[i + 1]
                let mutable k = s0
                while k < s1 do
                    let v = rawV.[k]
                    let l = rawL.[k]
                    if seenEpoch.[v] <> i then
                        seenEpoch.[v] <- i
                        seenPos.[v] <- outTop
                        succNodesBuf.[outTop] <- v
                        succLatsBuf.[outTop] <- l
                        predCount.[v] <- predCount.[v] + 1
                        outTop <- outTop + 1
                    else
                        let pos = seenPos.[v]
                        if l > succLatsBuf.[pos] then succLatsBuf.[pos] <- l
                    k <- k + 1
                i <- i + 1
            succOff.[n] <- outTop

            let succNodes = Array.zeroCreate<int> outTop
            let succLats = Array.zeroCreate<int> outTop
            let mutable m = 0
            while m < outTop do
                succNodes.[m] <- succNodesBuf.[m]
                succLats.[m] <- succLatsBuf.[m]
                m <- m + 1

            // Bottom-up critical-path heights (valid topological order since all edges satisfy u < v)
            let critHeight = Array.zeroCreate<int> n
            i <- n - 1
            while i >= 0 do
                let selfLat =
                    let l = costModel.Latency instrs.[i].Op
                    if l < 1 then 1 else l
                let mutable best = selfLat
                let mutable k = succOff.[i]
                let kEnd = succOff.[i + 1]
                while k < kEnd do
                    let cand = succLats.[k] + critHeight.[succNodes.[k]]
                    if cand > best then best <- cand
                    k <- k + 1
                critHeight.[i] <- best
                i <- i - 1

            { NodeCount = n
              SuccOff = succOff
              SuccNodes = succNodes
              SuccLats = succLats
              PredCount = predCount
              CritHeight = critHeight }

    /// Schedule a single basic block using critical-path latency hiding + live-register pressure throttling.
    let scheduleBlock
        (costModel: OpCostModel<'CustomOp>)
        (vregCount: int)
        (liveOut: DenseBitset<VRegId>)
        (instrs: SsaInstr<'CustomOp>[]) : SsaInstr<'CustomOp>[] * BlockScheduleStats =
        let n = instrs.Length
        if n <= 1 then
            let lat = if n = 1 then max 1 (costModel.Latency instrs.[0].Op) else 0
            let initLive = DenseBitset.count liveOut
            let peak =
                if n = 1 && VRegId.isValid instrs.[0].Dst then
                    max initLive (initLive + max 0 (costModel.RegPressureDelta instrs.[0]))
                else initLive
            instrs, { PeakLiveRegs = peak; TotalCycles = lat; StallCycles = 0 }
        else
            let dag = buildBlockDag costModel vregCount instrs
            let safeVRegCap = if vregCount < 1 then 1 else vregCount

            // Track remaining uses & register-pressure weight of every VReg
            let remUses = Array.zeroCreate<int> safeVRegCap
            let defInBlock = Array.zeroCreate<byte> safeVRegCap
            let vregWeight = Array.create safeVRegCap 1

            let mutable i = 0
            while i < n do
                let ins = instrs.[i]
                if VRegId.isValid ins.Dst then
                    let d = VRegId.index ins.Dst
                    if d >= 0 && d < safeVRegCap then
                        defInBlock.[d] <- 1uy
                        let w = costModel.RegPressureDelta ins
                        vregWeight.[d] <- if w < 1 then 1 else w
                let mutable j = 0
                while j < ins.Args.Length do
                    let a = VRegId.index ins.Args.[j]
                    if a >= 0 && a < safeVRegCap then
                        remUses.[a] <- remUses.[a] + 1
                    j <- j + 1
                i <- i + 1

            // Add +1 synthetic use for every live-out VReg so it is never freed during the block
            let mutable v = 0
            while v < safeVRegCap do
                if DenseBitset.contains liveOut (VRegId.ofIndex v) then
                    remUses.[v] <- remUses.[v] + 1
                v <- v + 1

            // Compute initial live register units at block entry (live-in to instrs)
            let mutable liveRegs = 0
            v <- 0
            while v < safeVRegCap do
                if defInBlock.[v] = 0uy && remUses.[v] > 0 then
                    liveRegs <- liveRegs + vregWeight.[v]
                v <- v + 1

            let mutable peakLive = liveRegs
            let remPreds = Array.copy dag.PredCount
            let earliest = Array.zeroCreate<int> n
            let ready = Array.zeroCreate<int> n
            let mutable readyLen = 0
            i <- 0
            while i < n do
                if remPreds.[i] = 0 then
                    ready.[readyLen] <- i
                    readyLen <- readyLen + 1
                i <- i + 1

            let out = Array.zeroCreate<SsaInstr<'CustomOp>> n
            let mutable outPos = 0
            let mutable curCycle = 0
            let mutable stallCycles = 0
            let mutable maxFinishCycle = 0

            // Compute (netDelta, addP) if instruction `node` were scheduled right now
            let computePressureDelta (node: int) : int * int =
                let ins = instrs.[node]
                let addP =
                    if VRegId.isValid ins.Dst then
                        let d = VRegId.index ins.Dst
                        if d >= 0 && d < safeVRegCap && remUses.[d] > 0 then vregWeight.[d] else 0
                    else 0
                let mutable subP = 0
                let mutable j = 0
                while j < ins.Args.Length do
                    let a = VRegId.index ins.Args.[j]
                    if a >= 0 && a < safeVRegCap then
                        // Check distinct arg within ins.Args
                        let mutable seenPrev = false
                        let mutable p = 0
                        while not seenPrev && p < j do
                            if VRegId.index ins.Args.[p] = a then seenPrev <- true
                            p <- p + 1
                        if not seenPrev then
                            let mutable countInArgs = 0
                            let mutable q = j
                            while q < ins.Args.Length do
                                if VRegId.index ins.Args.[q] = a then countInArgs <- countInArgs + 1
                                q <- q + 1
                            if remUses.[a] = countInArgs then
                                subP <- subP + vregWeight.[a]
                    j <- j + 1
                (addP - subP), addP

            while readyLen > 0 do
                let throttling = liveRegs >= costModel.PressureThrottleThreshold
                let mutable bestReadySlot = 0
                let mutable bestNode = ready.[0]
                let mutable bestScore = -9223372036854775807L

                let mutable r = 0
                while r < readyLen do
                    let node = ready.[r]
                    let ins = instrs.[node]
                    let stall = if earliest.[node] > curCycle then earliest.[node] - curCycle else 0
                    let netDelta, addP = computePressureDelta node
                    let projLive = liveRegs + netDelta
                    let projPeak = liveRegs + addP
                    let isHighLoad = costModel.IsHighLatencyLoad ins.Op

                    let score =
                        if throttling then
                            // High-pressure regime: aggressively prioritize register-draining consumers
                            // and throttle high-pressure hoists (especially long-latency loads).
                            let pWeight = int64 (max 1 costModel.PressurePenaltyWeight)
                            let drainScore =
                                if netDelta < 0 then int64 (-netDelta) * pWeight * 8L
                                elif netDelta = 0 then pWeight * 3L
                                else -(int64 netDelta) * pWeight * 10L
                            let overBudgetPen =
                                if projLive > costModel.TargetRegBudget then
                                    -(int64 (projLive - costModel.TargetRegBudget)) * pWeight * 16L
                                elif projPeak > costModel.TargetRegBudget then
                                    -(int64 (projPeak - costModel.TargetRegBudget)) * pWeight * 4L
                                else 0L
                            let loadThrottle = if isHighLoad && netDelta > 0 then -(pWeight * 6L) else 0L
                            drainScore + overBudgetPen + loadThrottle + int64 dag.CritHeight.[node] - int64 stall * 2L
                        else
                            // Normal latency-hiding regime: hoist critical-path & high-latency loads early,
                            // while guarding against blowing past TargetRegBudget.
                            let pWeight = int64 (max 1 costModel.PressurePenaltyWeight)
                            let overBudgetPen =
                                if projLive > costModel.TargetRegBudget && netDelta > 0 then
                                    -(int64 (projLive - costModel.TargetRegBudget)) * pWeight * 12L
                                else 0L
                            let loadBonus = if isHighLoad then 400L else 0L
                            let mildPressure =
                                if netDelta > 0 then -(int64 netDelta) * 4L
                                else int64 (-netDelta) * 2L
                            int64 dag.CritHeight.[node] * 8L + loadBonus - int64 stall * 16L + mildPressure + overBudgetPen

                    if r = 0 || score > bestScore || (score = bestScore && node < bestNode) then
                        bestScore <- score
                        bestNode <- node
                        bestReadySlot <- r
                    r <- r + 1

                // Remove bestReadySlot from ready list (swap-with-last)
                readyLen <- readyLen - 1
                ready.[bestReadySlot] <- ready.[readyLen]

                // Emit chosen instruction and advance cycle / pressure accounting
                let ins = instrs.[bestNode]
                out.[outPos] <- ins
                outPos <- outPos + 1

                if earliest.[bestNode] > curCycle then
                    stallCycles <- stallCycles + (earliest.[bestNode] - curCycle)
                    curCycle <- earliest.[bestNode]

                let schedCycle = curCycle
                let finishCycle = schedCycle + max 1 (costModel.Latency ins.Op)
                if finishCycle > maxFinishCycle then maxFinishCycle <- finishCycle
                curCycle <- curCycle + max 1 (costModel.IssueCost ins.Op)

                // Update live register count: produce Dst, then kill last-used args
                let mutable dstAdded = 0
                if VRegId.isValid ins.Dst then
                    let d = VRegId.index ins.Dst
                    if d >= 0 && d < safeVRegCap && remUses.[d] > 0 then
                        dstAdded <- vregWeight.[d]
                liveRegs <- liveRegs + dstAdded
                if liveRegs > peakLive then peakLive <- liveRegs

                let mutable j = 0
                while j < ins.Args.Length do
                    let a = VRegId.index ins.Args.[j]
                    if a >= 0 && a < safeVRegCap && remUses.[a] > 0 then
                        remUses.[a] <- remUses.[a] - 1
                        if remUses.[a] = 0 then
                            liveRegs <- liveRegs - vregWeight.[a]
                            if liveRegs < 0 then liveRegs <- 0
                    j <- j + 1

                // Release DAG successors
                let mutable k = dag.SuccOff.[bestNode]
                let kEnd = dag.SuccOff.[bestNode + 1]
                while k < kEnd do
                    let succ = dag.SuccNodes.[k]
                    let avail = schedCycle + dag.SuccLats.[k]
                    if avail > earliest.[succ] then earliest.[succ] <- avail
                    remPreds.[succ] <- remPreds.[succ] - 1
                    if remPreds.[succ] = 0 then
                        ready.[readyLen] <- succ
                        readyLen <- readyLen + 1
                    k <- k + 1

            out, { PeakLiveRegs = peakLive; TotalCycles = maxFinishCycle; StallCycles = stallCycles }

    /// Schedule every reachable basic block in an SsaFunc, returning the rescheduled function
    /// along with exact peak live-register pressure and cycle/stall statistics.
    let runWithStats (costModel: OpCostModel<'CustomOp>) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> * FunctionScheduleStats =
        let cfg = SsaGraph.toCfgView fn
        let order = Cfg.rpo cfg
        let liveOutMap = SsaGraph.computeSsaLiveOut fn
        let emptyV = DenseBitset.createForVRegs fn.VRegCount
        let newBlocks = DenseMap.createForBlocks fn.BlockCount
        let blockPeaks = DenseMap.createForBlocks fn.BlockCount
        let mutable maxPeak = 0
        let mutable totalCycles = 0
        let mutable totalStalls = 0

        let mutable oi = 0
        while oi < order.Length do
            let bid = order.[oi]
            match DenseMap.tryGet fn.Blocks bid with
            | ValueSome blk ->
                let bLiveOut = DenseBitset.clone (DenseMap.getOr liveOutMap bid emptyV)
                match blk.Term with
                | Branch(c, _, _) when VRegId.isValid c -> DenseBitset.add bLiveOut c
                | Return (ValueSome v) when VRegId.isValid v -> DenseBitset.add bLiveOut v
                | _ -> ()
                let schedInstrs, bStats = scheduleBlock costModel fn.VRegCount bLiveOut blk.Instrs
                DenseMap.set newBlocks bid { blk with Instrs = schedInstrs }
                DenseMap.set blockPeaks bid bStats.PeakLiveRegs
                if bStats.PeakLiveRegs > maxPeak then maxPeak <- bStats.PeakLiveRegs
                totalCycles <- totalCycles + bStats.TotalCycles
                totalStalls <- totalStalls + bStats.StallCycles
            | ValueNone -> ()
            oi <- oi + 1

        let stats =
            { PeakLiveRegs = maxPeak
              TotalCycles = totalCycles
              TotalStallCycles = totalStalls
              BlockPeakPressure = blockPeaks }
        { fn with Blocks = newBlocks }, stats

    /// Schedule every reachable basic block in an SsaFunc (Pass<SsaFunc<'Op>> compatible).
    let run (costModel: OpCostModel<'CustomOp>) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        fst (runWithStats costModel fn)
