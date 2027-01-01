namespace Rbt.Compiler.Core

// =============================================================================
// Rbt.Compiler.Core.Pipeline — Composable À La Carte Pass Combinators
// =============================================================================
// Lets any backend freely compose general-purpose Core SSA optimization passes
// (SCCP, InstCombine, GVN, LICM, MemOpt, DCE+CFG, Schedule) and interleave
// target-specific lowering/analysis passes at any point in the pipeline!
// =============================================================================

type Pass<'IR> = 'IR -> 'IR

type NamedPass<'IR> =
    { Name: string
      Run: Pass<'IR> }

type OptPipelineConfig<'CustomOp> =
    { Traits: OpTraits<'CustomOp>
      SccpConfig: SccpConfig
      InstCombineConfig: InstCombineConfig<'CustomOp>
      GvnConfig: GvnConfig
      LicmConfig: LicmConfig
      MemOptConfig: MemOptConfig<'CustomOp>
      DceCfgConfig: DceCfgConfig
      EnableInstCombine: bool
      EnableMemOpt: bool
      VerifyAfterEveryPass: bool
      CostModel: CostModel<CoreOp<'CustomOp>> voption
      ScheduleCostModel: OpCostModel<'CustomOp> voption
      MaxFixpointIters: int }

module Pipeline =
    let defaultOptConfig (traits: OpTraits<'CustomOp>) : OptPipelineConfig<'CustomOp> =
        { Traits = traits
          SccpConfig = Sccp.defaultConfig
          InstCombineConfig = InstCombine.defaultConfig<'CustomOp>
          GvnConfig = Gvn.defaultConfig
          LicmConfig = Licm.defaultConfig
          MemOptConfig = MemOpt.defaultConfig<'CustomOp>
          DceCfgConfig = DceCfg.defaultConfig
          EnableInstCombine = true
          EnableMemOpt = true
          VerifyAfterEveryPass = false
          CostModel = ValueNone
          ScheduleCostModel = ValueNone
          MaxFixpointIters = 4 }

    /// Run `SsaGraph.verifyDetailed` and throw a detailed failure if any invariant is violated.
    let verifyOrFail (stageName: string) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        let errs = SsaGraph.verifyDetailed fn
        if not (List.isEmpty errs) then
            failwith (SsaGraph.formatVerifyFailure stageName errs)
        fn

    /// Wrap an SSA pass so IR is verified both before (`before:<name>`) and after (`after:<name>`).
    let withVerify (passName: string) (p: Pass<SsaFunc<'CustomOp>>) : Pass<SsaFunc<'CustomOp>> =
        fun fn ->
            ignore (verifyOrFail ("before:" + passName) fn)
            let next = p fn
            verifyOrFail ("after:" + passName) next

    /// Compose an array of named SSA passes with optional per-pass hard IR verification.
    let composeNamedVerified (verify: bool) (passes: NamedPass<SsaFunc<'CustomOp>>[]) : Pass<SsaFunc<'CustomOp>> =
        fun fn ->
            let mutable cur = if verify then verifyOrFail "input" fn else fn
            let mutable i = 0
            while i < passes.Length do
                cur <- passes.[i].Run cur
                if verify then
                    cur <- verifyOrFail ("after:" + passes.[i].Name) cur
                i <- i + 1
            cur

    // =========================================================================
    // Composable À La Carte Pass Constructors
    // =========================================================================

    /// Sparse Conditional Constant Propagation (default config).
    let sccp (traits: OpTraits<'CustomOp>) : Pass<SsaFunc<'CustomOp>> =
        Sccp.run traits

    /// Sparse Conditional Constant Propagation (explicit config).
    let sccpWith (traits: OpTraits<'CustomOp>) (cfg: SccpConfig) : Pass<SsaFunc<'CustomOp>> =
        Sccp.runWithConfig traits cfg

    /// General Algebraic Simplification, Reassociation & FMA Fusion (strict IEEE-754 default).
    let instCombine (traits: OpTraits<'CustomOp>) : Pass<SsaFunc<'CustomOp>> =
        InstCombine.run traits

    /// General Algebraic Simplification, Reassociation & FMA Fusion (explicit config, e.g. Contract/Fast).
    let instCombineWith
        (traits: OpTraits<'CustomOp>)
        (cfg: InstCombineConfig<'CustomOp>) : Pass<SsaFunc<'CustomOp>> =
        InstCombine.runWithConfig traits cfg

    /// Dominator-Tree Global Value Numbering / CSE (default config).
    let gvn (traits: OpTraits<'CustomOp>) : Pass<SsaFunc<'CustomOp>> =
        Gvn.run traits

    /// Dominator-Tree Global Value Numbering / CSE (explicit config).
    let gvnWith (traits: OpTraits<'CustomOp>) (cfg: GvnConfig) : Pass<SsaFunc<'CustomOp>> =
        Gvn.runWithConfig traits cfg

    /// Loop-Invariant Code Motion (default config).
    let licm (traits: OpTraits<'CustomOp>) : Pass<SsaFunc<'CustomOp>> =
        Licm.run traits

    /// Loop-Invariant Code Motion (explicit config).
    let licmWith (traits: OpTraits<'CustomOp>) (cfg: LicmConfig) : Pass<SsaFunc<'CustomOp>> =
        Licm.runWithConfig traits cfg

    /// Dominator-Based Load/Store Forwarding, Redundant Load Elim & Dead Store Elim (default config).
    let memOpt<'CustomOp> : Pass<SsaFunc<'CustomOp>> =
        MemOpt.run

    /// Dominator-Based Load/Store Forwarding, Redundant Load Elim & Dead Store Elim (explicit config).
    let memOptWith (cfg: MemOptConfig<'CustomOp>) : Pass<SsaFunc<'CustomOp>> =
        MemOpt.runWithConfig cfg

    /// Aggressive SSA DCE + CFG Cleanup + Copy Coalescing (default config).
    let dceCfg (traits: OpTraits<'CustomOp>) : Pass<SsaFunc<'CustomOp>> =
        DceCfg.run traits

    /// Aggressive SSA DCE + CFG Cleanup + Copy Coalescing (explicit config).
    let dceCfgWith (traits: OpTraits<'CustomOp>) (cfg: DceCfgConfig) : Pass<SsaFunc<'CustomOp>> =
        DceCfg.runWithConfig traits cfg

    /// Parameterized Latency-Hiding & Register-Pressure-Aware List Scheduler (`CostModel`).
    let scheduleWith (costModel: CostModel<CoreOp<'CustomOp>>) : Pass<SsaFunc<'CustomOp>> =
        Schedule.runWithCostModel costModel

    /// List Scheduler using extended `OpCostModel`.
    let scheduleOpCost (costModel: OpCostModel<'CustomOp>) : Pass<SsaFunc<'CustomOp>> =
        Schedule.run costModel

    // =========================================================================
    // Pipeline Combinators
    // =========================================================================

    /// Identity pass (no-op).
    let identity : Pass<'IR> = fun ir -> ir

    /// Wrap a pass with a human-readable name.
    let named (name: string) (p: Pass<'IR>) : NamedPass<'IR> =
        { Name = name; Run = p }

    /// Compose two passes sequentially: run `p1`, then `p2`.
    let compose (p1: Pass<'IR>) (p2: Pass<'IR>) : Pass<'IR> =
        fun ir -> p2 (p1 ir)

    /// Compose an array of passes left-to-right (iterative, zero stack depth risk).
    let composeAll (passes: Pass<'IR>[]) : Pass<'IR> =
        fun ir ->
            let mutable cur = ir
            let mutable i = 0
            while i < passes.Length do
                cur <- passes.[i] cur
                i <- i + 1
            cur

    /// Compose an array of named passes left-to-right.
    let composeNamed (passes: NamedPass<'IR>[]) : Pass<'IR> =
        fun ir ->
            let mutable cur = ir
            let mutable i = 0
            while i < passes.Length do
                cur <- passes.[i].Run cur
                i <- i + 1
            cur

    /// Conditionally execute a pass.
    let whenEnabled (enabled: bool) (p: Pass<'IR>) : Pass<'IR> =
        if enabled then p else identity

    /// Iterate a pass until `equals prev next` returns true or `maxIters` is reached.
    let fixpoint (maxIters: int) (equals: 'IR -> 'IR -> bool) (p: Pass<'IR>) : Pass<'IR> =
        fun ir ->
            let limit = if maxIters < 1 then 1 else maxIters
            let mutable cur = ir
            let mutable iter = 0
            let mutable changed = true
            while changed && iter < limit do
                let next = p cur
                if equals cur next then
                    changed <- false
                else
                    cur <- next
                iter <- iter + 1
            cur

    /// Iterate a pass until a 64-bit structural fingerprint stabilizes or `maxIters` is reached.
    let fixpointByFingerprint (maxIters: int) (fingerprint: 'IR -> uint64) (p: Pass<'IR>) : Pass<'IR> =
        fun ir ->
            let limit = if maxIters < 1 then 1 else maxIters
            let mutable cur = ir
            let mutable curFp = fingerprint cur
            let mutable iter = 0
            let mutable changed = true
            while changed && iter < limit do
                let next = p cur
                let nextFp = fingerprint next
                if nextFp = curFp then
                    changed <- false
                else
                    cur <- next
                    curFp <- nextFp
                iter <- iter + 1
            cur

    /// Interleave a target pass between two arrays of core passes.
    let interleave (beforePasses: Pass<'IR>[]) (targetPass: Pass<'IR>) (afterPasses: Pass<'IR>[]) : Pass<'IR> =
        compose (compose (composeAll beforePasses) targetPass) (composeAll afterPasses)

    /// Standard à la carte Core SSA optimization pass list:
    /// SCCP -> [InstCombine] -> DCE+CFG -> GVN -> LICM -> [MemOpt] -> DCE+CFG (+ optional Schedule).
    /// Consumers can slice, reorder, or interleave target passes between any elements!
    let standardOptPasses (cfg: OptPipelineConfig<'CustomOp>) : NamedPass<SsaFunc<'CustomOp>>[] =
        let buf = Array.zeroCreate<NamedPass<SsaFunc<'CustomOp>>> 9
        let mutable len = 0
        let push (np: NamedPass<SsaFunc<'CustomOp>>) =
            buf.[len] <- np
            len <- len + 1

        push (named "SCCP" (sccpWith cfg.Traits cfg.SccpConfig))
        if cfg.EnableInstCombine then
            push (named "InstCombine" (instCombineWith cfg.Traits cfg.InstCombineConfig))
        push (named "DCE+CFG" (dceCfgWith cfg.Traits cfg.DceCfgConfig))
        push (named "GVN" (gvnWith cfg.Traits cfg.GvnConfig))
        push (named "LICM" (licmWith cfg.Traits cfg.LicmConfig))
        if cfg.EnableMemOpt then
            push (named "MemOpt" (memOptWith cfg.MemOptConfig))
        push (named "DCE+CFG (post-opt)" (dceCfgWith cfg.Traits cfg.DceCfgConfig))

        match cfg.CostModel with
        | ValueSome cm -> push (named "Schedule" (scheduleWith cm))
        | ValueNone ->
            match cfg.ScheduleCostModel with
            | ValueSome cm -> push (named "Schedule" (scheduleOpCost cm))
            | ValueNone -> ()

        let out = Array.zeroCreate<NamedPass<SsaFunc<'CustomOp>>> len
        let mutable i = 0
        while i < len do
            out.[i] <- buf.[i]
            i <- i + 1
        out

    /// Standard end-to-end Core SSA optimization pipeline:
    /// Runs `fixpoint MaxFixpointIters` over (SCCP -> InstCombine -> DCE+CFG -> GVN -> LICM -> MemOpt -> DCE+CFG),
    /// followed by instruction scheduling if `CostModel` or `ScheduleCostModel` is configured.
    /// When `cfg.VerifyAfterEveryPass = true`, runs `SsaGraph.verifyDetailed` before & after EVERY pass
    /// and fails loudly with the exact pass name and `VerifyError` list.
    let standardOptPipeline (cfg: OptPipelineConfig<'CustomOp>) : Pass<SsaFunc<'CustomOp>> =
        let verify = cfg.VerifyAfterEveryPass
        let wrap (name: string) (p: Pass<SsaFunc<'CustomOp>>) : Pass<SsaFunc<'CustomOp>> =
            if verify then withVerify name p else p
        let coreRound =
            composeAll
                [| wrap "SCCP" (sccpWith cfg.Traits cfg.SccpConfig)
                   whenEnabled cfg.EnableInstCombine (wrap "InstCombine" (instCombineWith cfg.Traits cfg.InstCombineConfig))
                   wrap "DCE+CFG" (dceCfgWith cfg.Traits cfg.DceCfgConfig)
                   wrap "GVN" (gvnWith cfg.Traits cfg.GvnConfig)
                   wrap "LICM" (licmWith cfg.Traits cfg.LicmConfig)
                   whenEnabled cfg.EnableMemOpt (wrap "MemOpt" (memOptWith cfg.MemOptConfig))
                   wrap "DCE+CFG (post-opt)" (dceCfgWith cfg.Traits cfg.DceCfgConfig) |]
        let optFixpoint = fixpointByFingerprint cfg.MaxFixpointIters (SsaGraph.fingerprint cfg.Traits) coreRound
        let full =
            match cfg.CostModel with
            | ValueSome cm -> compose optFixpoint (wrap "Schedule" (scheduleWith cm))
            | ValueNone ->
                match cfg.ScheduleCostModel with
                | ValueSome cm -> compose optFixpoint (wrap "Schedule" (scheduleOpCost cm))
                | ValueNone -> optFixpoint
        if verify then
            fun fn -> full (verifyOrFail "input" fn)
        else
            full
