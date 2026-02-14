/// Compilation pipeline: HighLang → Core (tree) → CFG → Dominators → Boxing → SSA → CPS emit
/// Output is CpsConvert.CpsProgram, feeding into Linearity → LowerToLowIR → LowCodeGen.
module Js.IR.Pipeline

open Js.IR.CfgIR
open Js.IR.CpsConvert

module HL = Js.IR.HighLang

// ============================================================================
// Exception edge helpers
// ============================================================================

/// Add exception edges for blocks containing SPushCatch.
/// This ensures handler blocks are reachable and survive pruning.
let private addCatchExnEdges (cfg: CFG.FunCFG) : CFG.FunCFG =
    let blocks' =
        cfg.Blocks |> Map.map (fun _ block ->
            block.Stmts |> List.tryPick (fun s ->
                match s with
                | SPushCatch(handlerBlock) -> Some handlerBlock
                | _ -> None)
            |> function
            | Some handler -> { block with CFG.Block.ExnSucc = Some handler }
            | None -> block)
    { cfg with CFG.FunCFG.Blocks = blocks' }

// ============================================================================
// Per-function compilation
// ============================================================================

/// Compile a single function's Core blocks through CFG → SSA → CPS
let private compileFunctionBlocks (name: string) (params: Var list) (entry: BlockId)
                                  (blocks: CoreBlock list) : CpsFunDef =
    // Build CFG
    let cfg = CFG.buildCFG name params entry blocks
              |> addCatchExnEdges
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
    CpsEmit.emitFunction ssa dom

/// Compile main blocks (not wrapped in a function)
let private compileMainBlocks (entry: BlockId) (blocks: CoreBlock list) : CpsExpr =
    let cfg = CFG.buildCFG "__main" [] entry blocks
              |> addCatchExnEdges
              |> CFG.pruneUnreachable
              |> CFG.computePreds
    let cfg = BoxingDecision.analyzeAndRewrite cfg
              |> CFG.computePreds
    let dom = Dominators.computeDominators cfg
              |> Dominators.computeDomFrontiers cfg
    let ssa = SSA.constructSSA cfg dom
    CpsEmit.emitMain ssa dom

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
let compile (m: HL.Module) : CpsProgram =
    // Lower HighLang → Core (tree) → CFG (flat)
    let core = HLToCore.convert m
    let cfg = CoreToCFG.convert core

    // Compile each function (may be empty when functions come through Main via LetRec)
    let functions = cfg.Functions |> List.map (fun f ->
        compileFunctionBlocks f.Name f.Params f.Entry f.Blocks)

    // Compile main (includes LetRec-bound functions as TLetRec dispatch blocks)
    let main = compileMainBlocks cfg.MainEntry cfg.MainBlocks

    // Wrap extracted functions as CpsLetRec, then run contification and flatten
    let expr =
        if functions.IsEmpty then main
        else CpsLetRec(functions, main)
    let contified = Contification.contify expr
    flattenToProgram contified

// ============================================================================
// Debug / dump helpers
// ============================================================================

/// Dump all intermediate representations for a module
let dumpPipeline (m: HL.Module) : unit =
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
                  |> addCatchExnEdges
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
                  |> addCatchExnEdges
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

    let cps = compile m
    printfn "=== CPS (new pipeline) ==="
    printfn "%s" (CpsConvert.prettyProgram cps)
    printfn ""
