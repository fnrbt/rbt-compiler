/// Compilation pipeline: HighLang → Core (tree) → CFG → Dominators → Boxing → SSA → CPS emit
/// Output is CpsConvert.CpsProgram, feeding into Linearity → LowerToLowIR → LowCodeGen.
module Js.IR.Pipeline

open Js.IR.CfgIR
open Js.IR.CpsConvert
open Js.IR.Ident

module HL = Js.IR.HighLang

let private traceEnabled () =
    System.Environment.GetEnvironmentVariable("JS_CPS_TRACE") = "1"

let private optimizeEnabled () =
    System.Environment.GetEnvironmentVariable("JS_CPS_OPTIMIZE") <> "0"

let private optimizeTraceEnabled () =
    traceEnabled() || System.Environment.GetEnvironmentVariable("JS_CPS_OPT_TRACE") = "1"

let private contificationEnabled () =
    match System.Environment.GetEnvironmentVariable("JS_CPS_CONTIFY") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let private contificationTraceEnabled () =
    traceEnabled() || System.Environment.GetEnvironmentVariable("JS_CPS_CONTIFY_TRACE") = "1"

let private cpsPhaseTraceEnabled () =
    traceEnabled() || System.Environment.GetEnvironmentVariable("JS_CPS_PHASE_TRACE") = "1"

let private cpsPhaseTraceThresholdMs () =
    match System.Int64.TryParse(System.Environment.GetEnvironmentVariable("JS_CPS_PHASE_TRACE_MS")) with
    | true, value when value >= 0L -> value
    | _ -> 100L

// ============================================================================
// Exception edge helpers
// ============================================================================

/// Add exception edges for blocks containing SPushCatch.
/// This ensures handler blocks are reachable and survive pruning.
/// A block may contain multiple SPushCatch (from nested try-catch);
/// all handler blocks must be added to successors.
let private addCatchExnEdges (cfg: CFG.FunCFG) : CFG.FunCFG =
    let blocks' =
        cfg.Blocks |> Map.map (fun _ block ->
            let handlers =
                block.Stmts |> List.choose (fun s ->
                    match s with
                    | SPushCatch(handlerBlock) -> Some handlerBlock
                    | _ -> None)
            match handlers with
            | [] -> block
            | _ ->
                let succs =
                    handlers |> List.fold (fun acc h ->
                        if List.contains h acc then acc else h :: acc) block.Succs
                { block with CFG.Block.ExnSucc = Some (List.last handlers); Succs = succs })
    { cfg with CFG.FunCFG.Blocks = blocks' }

// ============================================================================
// Per-function compilation
// ============================================================================

/// Compile a single function's Core blocks through CFG → SSA → CPS
let private compileFunctionBlocks (name: Ident) (params: Var list) (entry: BlockId)
                                  (blocks: CoreBlock list) : CpsFunDef =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let mark () = sw.ElapsedMilliseconds

    // Build CFG
    let cfg = CFG.buildCFG name params entry blocks
              |> addCatchExnEdges
              |> CFG.pruneUnreachable
              |> CFG.computePreds
    let tCfg = mark ()

    let cfg = cfg
              |> CFG.computePreds
    let tBox = mark ()

    // Dominator analysis (after boxing, which may rewrite statements)
    let dom = Dominators.computeDominators cfg
    let tDom = mark ()
    let dom = Dominators.computeDomFrontiers cfg dom
    let tDf = mark ()

    // SSA construction
    let ssa = SSA.constructSSA cfg dom
    let tSsa = mark ()

    // CPS readoff
    let result = CpsEmit.emitFunction ssa dom
    let tEmit = mark ()
    let threshold = cpsPhaseTraceThresholdMs ()
    if cpsPhaseTraceEnabled () && tEmit >= threshold then
        eprintfn
            "[cps-phase] '%s' blocks=%d cfg=%dms box=%dms dom=%dms df=%dms ssa=%dms emit=%dms total=%dms"
            (Ident.toLabel name)
            (List.length blocks)
            tCfg
            (tBox - tCfg)
            (tDom - tBox)
            (tDf - tDom)
            (tSsa - tDf)
            (tEmit - tSsa)
            tEmit
    result

/// Compile main blocks (not wrapped in a function)
let private compileMainBlocks (entry: BlockId) (blocks: CoreBlock list) : CpsExpr =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let mark () = sw.ElapsedMilliseconds
    let cfg = CFG.buildCFG (Ident.gen "main") [] entry blocks
              |> addCatchExnEdges
              |> CFG.pruneUnreachable
              |> CFG.computePreds
    let tCfg = mark ()
    let cfg = cfg
              |> CFG.computePreds
    let tBox = mark ()
    let dom = Dominators.computeDominators cfg
    let tDom = mark ()
    let dom = Dominators.computeDomFrontiers cfg dom
    let tDf = mark ()
    let ssa = SSA.constructSSA cfg dom
    let tSsa = mark ()
    let result = CpsEmit.emitMain ssa dom
    let tEmit = mark ()
    let threshold = cpsPhaseTraceThresholdMs ()
    if cpsPhaseTraceEnabled () && tEmit >= threshold then
        eprintfn
            "[cps-phase] '<main>' blocks=%d cfg=%dms box=%dms dom=%dms df=%dms ssa=%dms emit=%dms total=%dms"
            (List.length blocks)
            tCfg
            (tBox - tCfg)
            (tDom - tBox)
            (tDf - tDom)
            (tSsa - tDf)
            (tEmit - tSsa)
            tEmit
    result

// ============================================================================
// Full pipeline
// ============================================================================

let private requireCoreBoundarySemantics context (m: HL.Module) : HL.Module =
    { m with Main = HL.requireCoreBoundarySemantics context m.Main }

/// Compile a HighLang module through the new pipeline to CpsProgram
let compileToCfg (m: HL.Module) : CfgIR.CoreModule =
    // Lower HighLang → Core (tree) → CFG (flat)
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let trace = traceEnabled()
    if trace then eprintfn "[cps] hlUniquify start..."
    // HLUniquify still overflows on very large real-world modules (e.g. YouTube's
    // player bundles). Keep CoreUniquify as the active safety net in the runtime
    // pipeline until HLUniquify is rewritten to be fully iterative.
    let hl = requireCoreBoundarySemantics "cps-core-boundary" m
    let t0 = sw.ElapsedMilliseconds
    if trace then eprintfn "[cps] hlToCore start..."
    let core = HLToCore.convert hl
    let t1 = sw.ElapsedMilliseconds
    // Temporary safety net: remove this once HL lowering/uniquify guarantees
    // all source binders are uniquely identified before Core.
    let core = CoreUniquify.convert core
    let t1b = sw.ElapsedMilliseconds
    if trace then eprintfn "[cps] hlUniquify done in %dms, hlToCore done in %dms, coreUniquify done in %dms, closureConvert start..." t0 (t1-t0) (t1b-t1)
    let core = ClosureConvert.convert core
    let t2 = sw.ElapsedMilliseconds
    if trace then eprintfn "[cps] closureConvert done in %dms, coreToCfg start..." (t2-t1b)
    let cfg = CoreToCFG.convert core
    let t3 = sw.ElapsedMilliseconds
    if t3 > 500L || System.Environment.GetEnvironmentVariable("JS_CPS_PRECFG_TIMING") = "1" then
        eprintfn
            "[cps-precfg] hlToCore=%dms coreUniquify=%dms closureConvert=%dms coreToCfg=%dms total=%dms functions=%d mainBlocks=%d"
            (t1 - t0)
            (t1b - t1)
            (t2 - t1b)
            (t3 - t2)
            t3
            cfg.Functions.Length
            cfg.MainBlocks.Length
    if trace then eprintfn "[cps] coreToCfg done in %dms, %d functions to compile..." (t3-t2) cfg.Functions.Length
    cfg

let compileCfg (cfg: CfgIR.CoreModule) : CpsProgram =
    let sw = System.Diagnostics.Stopwatch.StartNew()

    // Compile each function (may be empty when functions come through Main via LetRec)
    let functions = cfg.Functions |> List.mapi (fun i f ->
        let sfn = System.Diagnostics.Stopwatch.StartNew()
        let result = compileFunctionBlocks f.Name f.Params f.Entry f.Blocks
        let tfn = sfn.ElapsedMilliseconds
        if tfn > 100L then
            eprintfn "[cps-func] '%s' compiled in %dms (blocks=%d)" (Ident.toLabel f.Name) tfn (List.length f.Blocks)
        if System.Environment.GetEnvironmentVariable("JS_CPS_DIAG_GEN_BODY") = "1" && (Ident.toLabel f.Name).StartsWith("gen_body_") then
            eprintfn "[cps-diag] fun=%s\n%s" (Ident.toLabel f.Name) (CpsConvert.prettyProgram { Functions = [result]; Main = CpsConvert.CpsHalt (CpsConvert.CpsConst 0L) })
        result)
    let t4 = sw.ElapsedMilliseconds

    // Compile main (includes LetRec-bound functions as TLetRec dispatch blocks)
    let main = compileMainBlocks cfg.MainEntry cfg.MainBlocks
    let t5 = sw.ElapsedMilliseconds

    if t5 > 500L then
        eprintfn "[cps-pipeline] cfg-functions=%dms main=%dms total=%dms" t4 (t5-t4) t5

    let program =
        { Functions = functions
          Main = main }

    let program =
        if contificationEnabled() then
            let before = CpsOptimize.measureProgram program
            let contified =
                { Functions = program.Functions |> List.map (fun f -> { f with Body = Contification.contify f.Body })
                  Main = Contification.contify program.Main }
            if contificationTraceEnabled() then
                let after = CpsOptimize.measureProgram contified
                eprintfn
                    "[cps-contify] nodes=%d->%d conts=%d->%d"
                    before.Nodes
                    after.Nodes
                    before.Continuations
                    after.Continuations
            contified
        else
            program

    if optimizeEnabled() then
        let optimized, stats = CpsOptimize.optimizeProgramWithStats program
        if optimizeTraceEnabled() then
            eprintfn
                "[cps-opt] iter=%d admin=%d fwd=%d retarget=%d inline=%d beta=%d multiInline=%d multiBeta=%d pruneParams=%d pruneArgs=%d deadCont=%d let=%d prim=%d branch=%d nodes=%d->%d conts=%d->%d"
                stats.FixedPointIterations
                stats.AdminContinuationsRemoved
                stats.ContinuationsForwarded
                stats.ContinuationAppsRetargeted
                stats.ContinuationsInlined
                stats.ContinuationBetaSubstitutions
                stats.ContinuationsMultiInlined
                stats.ContinuationMultiBetaSubstitutions
                stats.ContinuationParamsRemoved
                stats.ContinuationArgsRemoved
                stats.ContinuationsRemoved
                stats.LetBindingsRemoved
                stats.PrimitiveBindingsRemoved
                stats.BranchesFolded
                stats.Before.Nodes
                stats.After.Nodes
                stats.Before.Continuations
                stats.After.Continuations
        optimized
    else
        program

/// Compile a HighLang module through the new pipeline to CpsProgram
let compile (m: HL.Module) : CpsProgram =
    m |> compileToCfg |> compileCfg

// ============================================================================
// Debug / dump helpers
// ============================================================================

/// Dump all intermediate representations for a module
let dumpPipeline (m: HL.Module) : unit =
    printfn "=== Source (HighLang) ==="
    let hl = m
    printfn "%s" (HL.prettyPrint hl.Main)
    printfn ""

    let core =
        HLToCore.convert (requireCoreBoundarySemantics "dump-core-boundary" hl)
        // Temporary safety net: remove this once HL lowering/uniquify guarantees
        // all source binders are uniquely identified before Core.
        |> CoreUniquify.convert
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
        let cfgF = cfgF
                  |> CFG.computePreds
        printfn "=== CFG: %s ===" (Ident.toLabel f.Name)
        printfn "%s" (CFG.prettyCFG cfgF)
        printfn ""

        let dom = Dominators.computeDominators cfgF
                  |> Dominators.computeDomFrontiers cfgF
        let ssa = SSA.constructSSA cfgF dom
        printfn "=== SSA: %s ===" (Ident.toLabel f.Name)
        printfn "%s" (SSA.prettySSACFG ssa)
        printfn ""

    // Dump main
    let mainCfg = CFG.buildCFG (Ident.gen "main") [] cfg.MainEntry cfg.MainBlocks
                  |> addCatchExnEdges
                  |> CFG.pruneUnreachable
                  |> CFG.computePreds
    let mainCfg = mainCfg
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
