/// New compilation pipeline: HighLang → Core → CFG → Dominators → Boxing → SSA → CPS readoff
/// Replaces ANF.fs + CpsConvert.fs path. Output is CpsConvert.CpsProgram, feeding into
/// existing Linearity → LowerToLowIR → LowCodeGen.
module Js.IR.NewPipeline

open Js.IR.Core
open Js.IR.CpsConvert

module HL = Js.IR.HighLang

/// When true, use the new CFG-based pipeline instead of ANF → CPS
let mutable useNewPipeline = false

// ============================================================================
// Per-function compilation
// ============================================================================

/// Compile a single function's Core blocks through CFG → SSA → CPS
let private compileFunctionBlocks (name: string) (params: Var list) (entry: BlockId)
                                  (blocks: CoreBlock list) : CpsFunDef =
    // Build CFG
    let cfg = CFG.buildCFG name params entry blocks
              |> CFG.pruneUnreachable
              |> CFG.computePreds

    // Dominator analysis
    let dom = Dominators.computeDominators cfg
              |> Dominators.computeDomFrontiers cfg

    // Boxing decision + rewrite
    let cfg = BoxingDecision.analyzeAndRewrite cfg

    // Recompute preds after boxing rewrite
    let cfg = CFG.computePreds cfg

    // SSA construction
    let ssa = SSA.constructSSA cfg dom

    // CPS readoff
    CpsReadoff.readoffFunction ssa dom

/// Compile main blocks (not wrapped in a function)
let private compileMainBlocks (entry: BlockId) (blocks: CoreBlock list) : CpsExpr =
    let cfg = CFG.buildCFG "__main" [] entry blocks
              |> CFG.pruneUnreachable
              |> CFG.computePreds
    let dom = Dominators.computeDominators cfg
              |> Dominators.computeDomFrontiers cfg
    let cfg = BoxingDecision.analyzeAndRewrite cfg
    let cfg = CFG.computePreds cfg
    let ssa = SSA.constructSSA cfg dom
    CpsReadoff.readoffMain ssa dom

// ============================================================================
// Full pipeline
// ============================================================================

/// Compile a HighLang module through the new pipeline to CpsProgram
let compileNew (m: HL.Module) : CpsProgram =
    // Lower HighLang to Core
    let core = HighLangToCore.convert m

    // Compile each function
    let functions = core.Functions |> List.map (fun f ->
        compileFunctionBlocks f.Name f.Params f.Entry f.Blocks)

    // Compile main
    let main = compileMainBlocks core.MainEntry core.MainBlocks

    { Functions = functions; Main = main }

// ============================================================================
// Debug / dump helpers
// ============================================================================

/// Dump all intermediate representations for a module
let dumpNewPipeline (m: HL.Module) : unit =
    printfn "=== Source (HighLang) ==="
    printfn "%s" (HL.prettyPrint m.Main)
    printfn ""

    let core = HighLangToCore.convert m
    printfn "=== Core IR ==="
    printfn "%s" (Core.prettyModule core)
    printfn ""

    // Dump per-function CFG + SSA
    for f in core.Functions do
        let cfg = CFG.buildCFG f.Name f.Params f.Entry f.Blocks
                  |> CFG.pruneUnreachable
                  |> CFG.computePreds
        printfn "=== CFG: %s ===" f.Name
        printfn "%s" (CFG.prettyCFG cfg)
        printfn ""

        let dom = Dominators.computeDominators cfg
                  |> Dominators.computeDomFrontiers cfg
        let cfg = BoxingDecision.analyzeAndRewrite cfg
        let cfg = CFG.computePreds cfg
        let ssa = SSA.constructSSA cfg dom
        printfn "=== SSA: %s ===" f.Name
        printfn "%s" (SSA.prettySSACFG ssa)
        printfn ""

    // Dump main
    let mainCfg = CFG.buildCFG "__main" [] core.MainEntry core.MainBlocks
                  |> CFG.pruneUnreachable
                  |> CFG.computePreds
    printfn "=== CFG: main ==="
    printfn "%s" (CFG.prettyCFG mainCfg)
    printfn ""

    let mainDom = Dominators.computeDominators mainCfg
                  |> Dominators.computeDomFrontiers mainCfg
    let mainCfg = BoxingDecision.analyzeAndRewrite mainCfg
    let mainCfg = CFG.computePreds mainCfg
    let mainSsa = SSA.constructSSA mainCfg mainDom
    printfn "=== SSA: main ==="
    printfn "%s" (SSA.prettySSACFG mainSsa)
    printfn ""

    let cps = compileNew m
    printfn "=== CPS (new pipeline) ==="
    printfn "%s" (CpsConvert.prettyProgram cps)
    printfn ""
