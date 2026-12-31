namespace Rbt.Compiler.Core

// =============================================================================
// Rbt.Compiler.Core.Pipeline — Composable À La Carte Pass Combinators
// =============================================================================
// Lets rbtc (x64/ARM64/Thumb-2), lib/dbt/, and rbt-gpu freely compose Core
// SSA optimization passes and interleave target/SIMT passes at any point!
// =============================================================================

type Pass<'IR> = 'IR -> 'IR

type NamedPass<'IR> =
    { Name: string
      Run: Pass<'IR> }

type OptPipelineConfig<'CustomOp> =
    { Traits: OpTraits<'CustomOp>
      SccpConfig: SccpConfig
      GvnConfig: GvnConfig
      LicmConfig: LicmConfig
      DceCfgConfig: DceCfgConfig
      ScheduleCostModel: OpCostModel<'CustomOp> voption
      MaxFixpointIters: int }

module Pipeline =
    let defaultOptConfig (traits: OpTraits<'CustomOp>) : OptPipelineConfig<'CustomOp> =
        { Traits = traits
          SccpConfig = Sccp.defaultConfig
          GvnConfig = Gvn.defaultConfig
          LicmConfig = Licm.defaultConfig
          DceCfgConfig = DceCfg.defaultConfig
          ScheduleCostModel = ValueNone
          MaxFixpointIters = 4 }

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

    /// Interleave a target/SIMT pass between two arrays of core passes.
    let interleave (beforePasses: Pass<'IR>[]) (targetPass: Pass<'IR>) (afterPasses: Pass<'IR>[]) : Pass<'IR> =
        compose (compose (composeAll beforePasses) targetPass) (composeAll afterPasses)

    /// Standard à la carte Core SSA optimization pass list:
    /// SCCP -> DCE+CFG -> GVN -> LICM -> DCE+CFG (+ optional Schedule).
    /// Consumers can slice, reorder, or interleave target/SIMT passes between any elements!
    let standardOptPasses (cfg: OptPipelineConfig<'CustomOp>) : NamedPass<SsaFunc<'CustomOp>>[] =
        let basePasses =
            [| named "SCCP" (Sccp.runWithConfig cfg.Traits cfg.SccpConfig)
               named "DCE+CFG" (DceCfg.runWithConfig cfg.Traits cfg.DceCfgConfig)
               named "GVN" (Gvn.runWithConfig cfg.Traits cfg.GvnConfig)
               named "LICM" (Licm.runWithConfig cfg.Traits cfg.LicmConfig)
               named "DCE+CFG (post-LICM)" (DceCfg.runWithConfig cfg.Traits cfg.DceCfgConfig) |]
        match cfg.ScheduleCostModel with
        | ValueNone -> basePasses
        | ValueSome cm ->
            let out = Array.zeroCreate<NamedPass<SsaFunc<'CustomOp>>> (basePasses.Length + 1)
            let mutable i = 0
            while i < basePasses.Length do
                out.[i] <- basePasses.[i]
                i <- i + 1
            out.[basePasses.Length] <- named "Schedule" (Schedule.run cm)
            out

    /// Standard end-to-end Core SSA optimization pipeline:
    /// Runs `fixpoint MaxFixpointIters` over (SCCP -> DCE+CFG -> GVN -> LICM -> DCE+CFG),
    /// followed by instruction scheduling if `ScheduleCostModel` is configured.
    let standardOptPipeline (cfg: OptPipelineConfig<'CustomOp>) : Pass<SsaFunc<'CustomOp>> =
        let coreRound =
            composeAll
                [| Sccp.runWithConfig cfg.Traits cfg.SccpConfig
                   DceCfg.runWithConfig cfg.Traits cfg.DceCfgConfig
                   Gvn.runWithConfig cfg.Traits cfg.GvnConfig
                   Licm.runWithConfig cfg.Traits cfg.LicmConfig
                   DceCfg.runWithConfig cfg.Traits cfg.DceCfgConfig |]
        let optFixpoint = fixpointByFingerprint cfg.MaxFixpointIters (SsaGraph.fingerprint cfg.Traits) coreRound
        match cfg.ScheduleCostModel with
        | ValueNone -> optFixpoint
        | ValueSome cm -> compose optFixpoint (Schedule.run cm)
