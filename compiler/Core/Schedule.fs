namespace Rbt.Compiler.Core

// =============================================================================
// Rbt.Compiler.Core.Schedule — Parameterized Latency-Hiding &
//                              Register-Pressure-Aware List Scheduler
// =============================================================================
// Builds a per-basic-block dependence DAG (RAW, WAR, WAW + memory/trap/barrier
// ordering edges) parameterized by a target `CostModel<'Op>` (or `OpCostModel`),
// computes exact critical-path height, ASAP/ALAP, latency-slack, and
// before-vs-after estimated stall cycles, and runs a priority list scheduler
// balancing:
//   1. Critical-path & latency-slack hiding (hoisting high-latency loads early
//      so independent ALU fills stall shadows), against
//   2. Live-value register pressure (throttling hoists and prioritizing
//      register-draining consumers as live pressure approaches `PressureLimit`
//      so latency hiding never blows out register budgets or occupancy).
// 100% general-purpose, freestanding (#if RBT clean, zero BCL collections).
// =============================================================================

/// Clean, general-purpose parameterized cost model for latency-hiding and
/// register-pressure-aware list scheduling.
type CostModel<'Op> =
    { /// Execution latency in cycles (e.g. 1 cycle ALU, 4 cycle mul, 200 cycle load).
      Latency: 'Op -> int
      /// True for high-latency loads that should be hoisted early to hide stall cycles.
      IsHighLatencyLoad: 'Op -> bool
      /// True for instructions that act as scheduling barriers (never reordered across).
      IsBarrier: 'Op -> bool
      /// Register-pressure weight contributed by defining a value of this op.
      PressureWeight: 'Op -> int
      /// Target live-value pressure limit above which hoisting is throttled.
      PressureLimit: int }

/// Extended cost model with explicit per-instruction issue cost and tuning knobs.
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
      CritHeight: int[]
      Asap: int[]
      Alap: int[]
      Slack: int[]
      CriticalPathLength: int }

[<Struct>]
type BlockScheduleStats =
    { PeakLiveRegs: int
      PeakLiveRegsBefore: int
      TotalCycles: int
      TotalCyclesBefore: int
      StallCycles: int
      StallCyclesBefore: int
      CriticalPathLength: int }

type FunctionScheduleStats =
    { PeakLiveRegs: int
      PeakLiveRegsBefore: int
      TotalCycles: int
      TotalCyclesBefore: int
      TotalStallCycles: int
      TotalStallCyclesBefore: int
      BlockPeakPressure: DenseMap<BlockId, int> }

module Schedule =
    [<Struct>]
    type private InternalModel<'CustomOp> =
        { Latency: CoreOp<'CustomOp> -> int
          IssueCost: CoreOp<'CustomOp> -> int
          IsHighLatencyLoad: CoreOp<'CustomOp> -> bool
          IsBarrier: CoreOp<'CustomOp> -> bool
          PressureWeight: SsaInstr<'CustomOp> -> int
          TargetRegBudget: int
          PressureThrottleThreshold: int
          PressurePenaltyWeight: int }

    let private fromOpCostModel (cm: OpCostModel<'CustomOp>) : InternalModel<'CustomOp> =
        { Latency = cm.Latency
          IssueCost = cm.IssueCost
          IsHighLatencyLoad = cm.IsHighLatencyLoad
          IsBarrier = fun op -> match op with Fence | Call _ -> true | _ -> false
          PressureWeight = cm.RegPressureDelta
          TargetRegBudget = cm.TargetRegBudget
          PressureThrottleThreshold = cm.PressureThrottleThreshold
          PressurePenaltyWeight = cm.PressurePenaltyWeight }

    let private fromCostModel (cm: CostModel<CoreOp<'CustomOp>>) : InternalModel<'CustomOp> =
        let limit = if cm.PressureLimit < 1 then 1000000 else cm.PressureLimit
        let headroom = max 1 (limit / 5)
        let throttle = max 1 (limit - headroom)
        { Latency = cm.Latency
          IssueCost = fun _ -> 1
          IsHighLatencyLoad = cm.IsHighLatencyLoad
          IsBarrier = cm.IsBarrier
          PressureWeight = fun ins ->
            if VRegId.isValid ins.Dst then max 1 (cm.PressureWeight ins.Op) else 0
          TargetRegBudget = limit
          PressureThrottleThreshold = throttle
          PressurePenaltyWeight = 128 }

    /// Clean general-purpose CostModel<CoreOp<'CustomOp>> factory (configurable load latency & pressure limit).
    let makeCostModel (loadLatency: int) (pressureLimit: int) : CostModel<CoreOp<'CustomOp>> =
        { Latency = fun op ->
            match op with
            | Const _ | Copy | Add | Sub | Neg | BitNot | And | Or | Xor | Shl | LShr | AShr
            | CmpEq | CmpNe | CmpLt | CmpLe | CmpGt | CmpGe | UCmpLt | UCmpLe | UCmpGt | UCmpGe
            | Select | Min | Max | Trunc _ | SExt _ | ZExt _ | Cast _ | BitCast _ | IntUn _ -> 1
            | IntBin(_, (IntBinOp.SDiv | IntBinOp.SRem | IntBinOp.UDiv | IntBinOp.URem)) -> 18
            | IntBin(_, IntBinOp.Mul) -> 4
            | IntBin _ -> 1
            | Mul | FAdd | FSub | FMul | FNeg | Fma | FMin | FMax | FClamp
            | FCmpEq | FCmpNe | FCmpLt | FCmpLe | FCmpGt | FCmpGe -> 4
            | SDiv | SRem | UDiv | URem | FDiv -> 18
            | Load -> max 1 loadLatency
            | Store | Fence -> 1
            | Call _ -> 12
            | Custom _ -> 4
          IsHighLatencyLoad = fun op ->
            match op with
            | Load -> true
            | _ -> false
          IsBarrier = fun op ->
            match op with
            | Fence | Call _ -> true
            | _ -> false
          PressureWeight = fun _ -> 1
          PressureLimit = pressureLimit }

    /// General-purpose default CostModel (ALU=1, Mul/FP=4, Load=24, PressureLimit=14).
    let defaultCostModel<'CustomOp> : CostModel<CoreOp<'CustomOp>> =
        makeCostModel 24 14

    /// Default CPU OpCostModel (ALU=1, Mul=3, Fma=4, Div=18, Load=24, budget=14).
    let defaultCpuCostModel : OpCostModel<'CustomOp> =
        { Latency = fun op ->
            match op with
            | Const _ | Copy | Add | Sub | Neg | BitNot | And | Or | Xor | Shl | LShr | AShr
            | CmpEq | CmpNe | CmpLt | CmpLe | CmpGt | CmpGe | UCmpLt | UCmpLe | UCmpGt | UCmpGe
            | Select | Min | Max | Trunc _ | SExt _ | ZExt _ | Cast _ | BitCast _ | IntUn _ -> 1
            | IntBin(_, (IntBinOp.SDiv | IntBinOp.SRem | IntBinOp.UDiv | IntBinOp.URem)) -> 18
            | IntBin(_, IntBinOp.Mul) -> 3
            | IntBin _ -> 1
            | Mul -> 3
            | FAdd | FSub | FMul | FNeg | FMin | FMax | FClamp
            | FCmpEq | FCmpNe | FCmpLt | FCmpLe | FCmpGt | FCmpGe -> 3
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

    /// High-latency throughput OpCostModel (high-latency loads ~320 cycles, budget=32, throttle=24).
    let defaultGpuCostModel : OpCostModel<'CustomOp> =
        { Latency = fun op ->
            match op with
            | Const _ | Copy | Trunc _ | SExt _ | ZExt _ | Cast _ | BitCast _ -> 1
            | Add | Sub | Neg | BitNot | And | Or | Xor | Shl | LShr | AShr
            | CmpEq | CmpNe | CmpLt | CmpLe | CmpGt | CmpGe | UCmpLt | UCmpLe | UCmpGt | UCmpGe
            | Select | Min | Max | IntUn _ -> 4
            | IntBin(_, (IntBinOp.SDiv | IntBinOp.SRem | IntBinOp.UDiv | IntBinOp.URem)) -> 24
            | IntBin _ -> 4
            | Mul | FAdd | FSub | FMul | FNeg | Fma | FMin | FMax | FClamp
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

    let private buildBlockDagInternal
        (costModel: InternalModel<'CustomOp>)
        (vregCount: int)
        (instrs: SsaInstr<'CustomOp>[]) : SchedDag =
        let n = instrs.Length
        if n = 0 then
            { NodeCount = 0
              SuccOff = [| 0 |]
              SuccNodes = [||]
              SuccLats = [||]
              PredCount = [||]
              CritHeight = [||]
              Asap = [||]
              Alap = [||]
              Slack = [||]
              CriticalPathLength = 0 }
        else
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

                // 3. Memory, trap, and barrier ordering edges (respecting both EffectKind and CostModel.IsBarrier!)
                let isBar = ins.Effect = Barrier || costModel.IsBarrier ins.Op
                if isBar then
                    let startFence = if lastBarrier >= 0 then lastBarrier else 0
                    let mutable k = startFence
                    while k < i do
                        addEdge k i 1
                        k <- k + 1
                    readCnt <- 0
                    trapCnt <- 0
                    lastWriteOrBarrier <- i
                    lastBarrier <- i
                else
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
                    | Barrier -> ()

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
            let mutable critPathLen = 0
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
                if best > critPathLen then critPathLen <- best
                i <- i - 1

            // Top-down ASAP start times (valid topological order since all edges satisfy u < v)
            let asap = Array.zeroCreate<int> n
            i <- 0
            while i < n do
                let mutable k = succOff.[i]
                let kEnd = succOff.[i + 1]
                while k < kEnd do
                    let succ = succNodes.[k]
                    let cand = asap.[i] + succLats.[k]
                    if cand > asap.[succ] then asap.[succ] <- cand
                    k <- k + 1
                i <- i + 1

            // ALAP start times & exact latency-slack per node
            let alap = Array.zeroCreate<int> n
            let slack = Array.zeroCreate<int> n
            i <- 0
            while i < n do
                let al = critPathLen - critHeight.[i]
                alap.[i] <- al
                let sl = al - asap.[i]
                slack.[i] <- if sl < 0 then 0 else sl
                i <- i + 1

            { NodeCount = n
              SuccOff = succOff
              SuccNodes = succNodes
              SuccLats = succLats
              PredCount = predCount
              CritHeight = critHeight
              Asap = asap
              Alap = alap
              Slack = slack
              CriticalPathLength = critPathLen }

    /// Simulate sequential execution of `instrs` under `dag` and `costModel`,
    /// returning `(peakLiveRegs, totalCycles, stallCycles)`.
    let private simulateOrderInternal
        (costModel: InternalModel<'CustomOp>)
        (dag: SchedDag)
        (vregCount: int)
        (liveOut: DenseBitset<VRegId>)
        (instrs: SsaInstr<'CustomOp>[]) : int * int * int =
        let n = instrs.Length
        if n = 0 then
            DenseBitset.count liveOut, 0, 0
        else
            let safeVRegCap = if vregCount < 1 then 1 else vregCount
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
                        let w = costModel.PressureWeight ins
                        vregWeight.[d] <- if w < 1 then 1 else w
                let mutable j = 0
                while j < ins.Args.Length do
                    let a = VRegId.index ins.Args.[j]
                    if a >= 0 && a < safeVRegCap then
                        remUses.[a] <- remUses.[a] + 1
                    j <- j + 1
                i <- i + 1

            let mutable v = 0
            while v < safeVRegCap do
                if DenseBitset.contains liveOut (VRegId.ofIndex v) then
                    remUses.[v] <- remUses.[v] + 1
                v <- v + 1

            let mutable liveRegs = 0
            v <- 0
            while v < safeVRegCap do
                if defInBlock.[v] = 0uy && remUses.[v] > 0 then
                    liveRegs <- liveRegs + vregWeight.[v]
                v <- v + 1

            let mutable peakLive = liveRegs
            let earliest = Array.zeroCreate<int> n
            let mutable curCycle = 0
            let mutable stallCycles = 0
            let mutable maxFinish = 0

            i <- 0
            while i < n do
                let ins = instrs.[i]
                if earliest.[i] > curCycle then
                    stallCycles <- stallCycles + (earliest.[i] - curCycle)
                    curCycle <- earliest.[i]
                let schedCycle = curCycle
                let finishCycle = schedCycle + max 1 (costModel.Latency ins.Op)
                if finishCycle > maxFinish then maxFinish <- finishCycle
                curCycle <- curCycle + max 1 (costModel.IssueCost ins.Op)

                if VRegId.isValid ins.Dst then
                    let d = VRegId.index ins.Dst
                    if d >= 0 && d < safeVRegCap && remUses.[d] > 0 then
                        liveRegs <- liveRegs + vregWeight.[d]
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

                let mutable k = dag.SuccOff.[i]
                let kEnd = dag.SuccOff.[i + 1]
                while k < kEnd do
                    let succ = dag.SuccNodes.[k]
                    let avail = schedCycle + dag.SuccLats.[k]
                    if avail > earliest.[succ] then earliest.[succ] <- avail
                    k <- k + 1
                i <- i + 1

            peakLive, maxFinish, stallCycles

    let private scheduleBlockInternal
        (costModel: InternalModel<'CustomOp>)
        (vregCount: int)
        (liveOut: DenseBitset<VRegId>)
        (instrs: SsaInstr<'CustomOp>[]) : SsaInstr<'CustomOp>[] * BlockScheduleStats =
        let n = instrs.Length
        if n <= 1 then
            let lat = if n = 1 then max 1 (costModel.Latency instrs.[0].Op) else 0
            let initLive = DenseBitset.count liveOut
            let peak =
                if n = 1 && VRegId.isValid instrs.[0].Dst then
                    max initLive (initLive + max 0 (costModel.PressureWeight instrs.[0]))
                else initLive
            instrs,
            { PeakLiveRegs = peak
              PeakLiveRegsBefore = peak
              TotalCycles = lat
              TotalCyclesBefore = lat
              StallCycles = 0
              StallCyclesBefore = 0
              CriticalPathLength = lat }
        else
            let dag = buildBlockDagInternal costModel vregCount instrs
            let peakBefore, cyclesBefore, stallsBefore =
                simulateOrderInternal costModel dag vregCount liveOut instrs

            let safeVRegCap = if vregCount < 1 then 1 else vregCount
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
                        let w = costModel.PressureWeight ins
                        vregWeight.[d] <- if w < 1 then 1 else w
                let mutable j = 0
                while j < ins.Args.Length do
                    let a = VRegId.index ins.Args.[j]
                    if a >= 0 && a < safeVRegCap then
                        remUses.[a] <- remUses.[a] + 1
                    j <- j + 1
                i <- i + 1

            let mutable v = 0
            while v < safeVRegCap do
                if DenseBitset.contains liveOut (VRegId.ofIndex v) then
                    remUses.[v] <- remUses.[v] + 1
                v <- v + 1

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
                    let pWeight = int64 (max 1 costModel.PressurePenaltyWeight)
                    // Slack urgency: critical-path nodes (Slack = 0) get highest urgency
                    let slackUrgency = int64 (max 0 (dag.CriticalPathLength - dag.Slack.[node]))

                    let score =
                        if throttling then
                            // High-pressure regime: strongly prefer register-draining consumers and
                            // throttle pressure-increasing hoists to stay within TargetRegBudget.
                            let drainScore =
                                if netDelta < 0 then int64 (-netDelta) * pWeight * 16L
                                elif netDelta = 0 then pWeight * 6L
                                else -(int64 netDelta) * pWeight * 24L
                            let overBudgetPen =
                                if projLive > costModel.TargetRegBudget then
                                    -(int64 (projLive - costModel.TargetRegBudget)) * pWeight * 64L
                                elif projPeak > costModel.TargetRegBudget then
                                    -(int64 (projPeak - costModel.TargetRegBudget)) * pWeight * 32L
                                else 0L
                            let loadThrottle = if isHighLoad && netDelta > 0 then -(pWeight * 12L) else 0L
                            drainScore + overBudgetPen + loadThrottle + int64 dag.CritHeight.[node] - int64 stall * 2L
                        else
                            // Latency-hiding regime: hoist critical-path & high-latency loads early,
                            // fill stall shadows with zero-stall independent ALU, while strictly guarding
                            // against exceeding TargetRegBudget.
                            let overBudgetPen =
                                let mutable pen = 0L
                                if projLive > costModel.TargetRegBudget && netDelta > 0 then
                                    pen <- pen - int64 (projLive - costModel.TargetRegBudget) * pWeight * 64L
                                if projPeak > costModel.TargetRegBudget && addP > 0 then
                                    pen <- pen - int64 (projPeak - costModel.TargetRegBudget) * pWeight * 32L
                                pen
                            let loadBonus =
                                if isHighLoad && projPeak <= costModel.TargetRegBudget then 400L else 0L
                            let mildPressure =
                                if netDelta > 0 then -(int64 netDelta) * 4L
                                else int64 (-netDelta) * 2L
                            int64 dag.CritHeight.[node] * 8L + slackUrgency + loadBonus - int64 stall * 16L + mildPressure + overBudgetPen

                    if r = 0 || score > bestScore || (score = bestScore && node < bestNode) then
                        bestScore <- score
                        bestNode <- node
                        bestReadySlot <- r
                    r <- r + 1

                readyLen <- readyLen - 1
                ready.[bestReadySlot] <- ready.[readyLen]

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

            out,
            { PeakLiveRegs = peakLive
              PeakLiveRegsBefore = peakBefore
              TotalCycles = maxFinishCycle
              TotalCyclesBefore = cyclesBefore
              StallCycles = stallCycles
              StallCyclesBefore = stallsBefore
              CriticalPathLength = dag.CriticalPathLength }

    let private runInternalWithStats
        (costModel: InternalModel<'CustomOp>)
        (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> * FunctionScheduleStats =
        let cfg = SsaGraph.toCfgView fn
        let order = Cfg.rpo cfg
        let liveOutMap = SsaGraph.computeSsaLiveOut fn
        let emptyV = DenseBitset.createForVRegs fn.VRegCount
        let newBlocks = DenseMap.createForBlocks fn.BlockCount
        let blockPeaks = DenseMap.createForBlocks fn.BlockCount
        let mutable maxPeak = 0
        let mutable maxPeakBefore = 0
        let mutable totalCycles = 0
        let mutable totalCyclesBefore = 0
        let mutable totalStalls = 0
        let mutable totalStallsBefore = 0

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
                let schedInstrs, bStats = scheduleBlockInternal costModel fn.VRegCount bLiveOut blk.Instrs
                DenseMap.set newBlocks bid { blk with Instrs = schedInstrs }
                DenseMap.set blockPeaks bid bStats.PeakLiveRegs
                if bStats.PeakLiveRegs > maxPeak then maxPeak <- bStats.PeakLiveRegs
                if bStats.PeakLiveRegsBefore > maxPeakBefore then maxPeakBefore <- bStats.PeakLiveRegsBefore
                totalCycles <- totalCycles + bStats.TotalCycles
                totalCyclesBefore <- totalCyclesBefore + bStats.TotalCyclesBefore
                totalStalls <- totalStalls + bStats.StallCycles
                totalStallsBefore <- totalStallsBefore + bStats.StallCyclesBefore
            | ValueNone -> ()
            oi <- oi + 1

        let stats =
            { PeakLiveRegs = maxPeak
              PeakLiveRegsBefore = maxPeakBefore
              TotalCycles = totalCycles
              TotalCyclesBefore = totalCyclesBefore
              TotalStallCycles = totalStalls
              TotalStallCyclesBefore = totalStallsBefore
              BlockPeakPressure = blockPeaks }
        { fn with Blocks = newBlocks }, stats

    // =========================================================================
    // Public API — Generic CostModel<CoreOp<'CustomOp>> Entry Points
    // =========================================================================

    /// Build dependence DAG with exact critical-path height, ASAP, ALAP, and latency-slack.
    let buildBlockDagWith
        (costModel: CostModel<CoreOp<'CustomOp>>)
        (vregCount: int)
        (instrs: SsaInstr<'CustomOp>[]) : SchedDag =
        buildBlockDagInternal (fromCostModel costModel) vregCount instrs

    /// Estimate `(peakLiveRegs, totalCycles, stallCycles)` for a given instruction sequence without reordering.
    let estimateBlockStats
        (costModel: CostModel<CoreOp<'CustomOp>>)
        (vregCount: int)
        (liveOut: DenseBitset<VRegId>)
        (instrs: SsaInstr<'CustomOp>[]) : int * int * int =
        let im = fromCostModel costModel
        let dag = buildBlockDagInternal im vregCount instrs
        simulateOrderInternal im dag vregCount liveOut instrs

    /// Schedule a single basic block using `CostModel<CoreOp<'CustomOp>>`, returning exact before/after metrics.
    let scheduleBlockWith
        (costModel: CostModel<CoreOp<'CustomOp>>)
        (vregCount: int)
        (liveOut: DenseBitset<VRegId>)
        (instrs: SsaInstr<'CustomOp>[]) : SsaInstr<'CustomOp>[] * BlockScheduleStats =
        scheduleBlockInternal (fromCostModel costModel) vregCount liveOut instrs

    /// Schedule every reachable basic block using `CostModel<CoreOp<'CustomOp>>` and return exact before/after stats.
    let runWithCostModelStats
        (costModel: CostModel<CoreOp<'CustomOp>>)
        (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> * FunctionScheduleStats =
        runInternalWithStats (fromCostModel costModel) fn

    /// Schedule every reachable basic block using `CostModel<CoreOp<'CustomOp>>` (`Pass<SsaFunc<'CustomOp>>`).
    let runWithCostModel
        (costModel: CostModel<CoreOp<'CustomOp>>)
        (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        fst (runWithCostModelStats costModel fn)

    // =========================================================================
    // Public API — OpCostModel<'CustomOp> Entry Points (Backwards Compatible)
    // =========================================================================

    /// Build a per-basic-block dependence DAG (RAW, WAW, WAR + memory/trap/barrier edges)
    /// and compute bottom-up critical-path heights, ASAP, ALAP, and latency-slack.
    let buildBlockDag
        (costModel: OpCostModel<'CustomOp>)
        (vregCount: int)
        (instrs: SsaInstr<'CustomOp>[]) : SchedDag =
        buildBlockDagInternal (fromOpCostModel costModel) vregCount instrs

    /// Schedule a single basic block using OpCostModel, returning before/after cycle & pressure stats.
    let scheduleBlock
        (costModel: OpCostModel<'CustomOp>)
        (vregCount: int)
        (liveOut: DenseBitset<VRegId>)
        (instrs: SsaInstr<'CustomOp>[]) : SsaInstr<'CustomOp>[] * BlockScheduleStats =
        scheduleBlockInternal (fromOpCostModel costModel) vregCount liveOut instrs

    /// Schedule every reachable basic block in an SsaFunc, returning before/after stats.
    let runWithStats
        (costModel: OpCostModel<'CustomOp>)
        (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> * FunctionScheduleStats =
        runInternalWithStats (fromOpCostModel costModel) fn

    /// Schedule every reachable basic block in an SsaFunc (`Pass<SsaFunc<'CustomOp>>`).
    let run (costModel: OpCostModel<'CustomOp>) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        fst (runWithStats costModel fn)
