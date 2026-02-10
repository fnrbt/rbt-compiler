/// New compilation pipeline: HighLang → Core (tree) → CFG → Dominators → Boxing → SSA → CPS readoff
/// Replaces ANF.fs + CpsConvert.fs path. Output is CpsConvert.CpsProgram, feeding into
/// existing Linearity → LowerToLowIR → LowCodeGen.
module Js.IR.NewPipeline

open Js.IR.CfgIR
open Js.IR.CpsConvert

module HL = Js.IR.HighLang

/// When true, use the new CFG-based pipeline instead of ANF → CPS
let mutable useNewPipeline = true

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

    // Boxing decision + rewrite
    let cfg = BoxingDecision.analyzeAndRewrite cfg
              |> CFG.computePreds

    // Dominator analysis (after boxing, which may rewrite statements)
    let dom = Dominators.computeDominators cfg
              |> Dominators.computeDomFrontiers cfg

    // SSA construction
    let ssa = SSA.constructSSA cfg dom

    // CPS readoff
    CpsReadoff.readoffFunction ssa dom

/// Compile main blocks (not wrapped in a function)
let private compileMainBlocks (entry: BlockId) (blocks: CoreBlock list) : CpsExpr =
    let cfg = CFG.buildCFG "__main" [] entry blocks
              |> CFG.pruneUnreachable
              |> CFG.computePreds
    let cfg = BoxingDecision.analyzeAndRewrite cfg
              |> CFG.computePreds
    let dom = Dominators.computeDominators cfg
              |> Dominators.computeDomFrontiers cfg
    let ssa = SSA.constructSSA cfg dom
    CpsReadoff.readoffMain ssa dom

// ============================================================================
// Full pipeline
// ============================================================================

/// Flatten top-level CpsLetRec back to CpsProgram for downstream passes
let private flattenToProgram (expr: CpsExpr) : CpsProgram =
    let rec extract (e: CpsExpr) =
        match e with
        | CpsLetRec(funs, body) ->
            let moreFuns, innerBody = extract body
            funs @ moreFuns, innerBody
        | _ -> [], e
    let funs, main = extract expr
    { Functions = funs; Main = main }

/// Compile a HighLang module through the new pipeline to CpsProgram
let compileNew (m: HL.Module) : CpsProgram =
    // Lower HighLang → Core (tree) → CFG (flat)
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let core = HLToCore.convert m
    let t1 = sw.ElapsedMilliseconds
    let cfg = CoreToCFG.convert core
    let t2 = sw.ElapsedMilliseconds
    if t2 > 100L then
        eprintfn "    [pipeline] HLToCore=%dms CoreToCFG=%dms" t1 (t2-t1)

    // Compile each function (may be empty when functions come through Main via LetRec)
    let functions = cfg.Functions |> List.map (fun f ->
        compileFunctionBlocks f.Name f.Params f.Entry f.Blocks)

    // Compile main (includes LetRec-bound functions as TLetRec dispatch blocks)
    let main = compileMainBlocks cfg.MainEntry cfg.MainBlocks

    // Wrap any Module.Functions as CpsLetRec (for backward compat with non-LetRec paths),
    // then run contification and flatten
    let expr =
        if functions.IsEmpty then main
        else CpsLetRec(functions, main)
    let contified = Contification.contify expr
    flattenToProgram contified

// ============================================================================
// Debug / dump helpers
// ============================================================================

/// Dump all intermediate representations for a module
let dumpNewPipeline (m: HL.Module) : unit =
    printfn "=== Source (HighLang) ==="
    printfn "%s" (HL.prettyPrint m.Main)
    printfn ""

    let core = HLToCore.convert m
    printfn "=== Core IR (tree) ==="
    printfn "%s" (Js.IR.Core.prettyModule core)
    printfn ""

    let cfg = CoreToCFG.convert core
    printfn "=== CfgIR ==="
    printfn "%s" (CfgIR.prettyModule cfg)
    printfn ""

    // Dump per-function CFG + SSA
    for f in cfg.Functions do
        let cfgF = CFG.buildCFG f.Name f.Params f.Entry f.Blocks
                  |> CFG.pruneUnreachable
                  |> CFG.computePreds
        let cfgF = BoxingDecision.analyzeAndRewrite cfgF
                  |> CFG.computePreds
        printfn "=== CFG: %s ===" f.Name
        printfn "%s" (CFG.prettyCFG cfgF)
        printfn ""

        let dom = Dominators.computeDominators cfgF
                  |> Dominators.computeDomFrontiers cfgF
        let ssa = SSA.constructSSA cfgF dom
        printfn "=== SSA: %s ===" f.Name
        printfn "%s" (SSA.prettySSACFG ssa)
        printfn ""

    // Dump main
    let mainCfg = CFG.buildCFG "__main" [] cfg.MainEntry cfg.MainBlocks
                  |> CFG.pruneUnreachable
                  |> CFG.computePreds
    let mainCfg = BoxingDecision.analyzeAndRewrite mainCfg
                  |> CFG.computePreds
    printfn "=== CFG: main ==="
    printfn "%s" (CFG.prettyCFG mainCfg)
    printfn ""

    let mainDom = Dominators.computeDominators mainCfg
                  |> Dominators.computeDomFrontiers mainCfg
    let mainSsa = SSA.constructSSA mainCfg mainDom
    printfn "=== SSA: main ==="
    printfn "%s" (SSA.prettySSACFG mainSsa)
    printfn ""

    let cps = compileNew m
    printfn "=== CPS (new pipeline) ==="
    printfn "%s" (CpsConvert.prettyProgram cps)
    printfn ""
