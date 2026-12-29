/// Compilation pipeline: HighLang → Core (tree) → CFG → Dominators → Boxing → SSA → CPS emit
/// Output is CpsConvert.CpsProgram, feeding into Linearity → LowerToLowIR → LowCodeGen.
module Js.IR.Pipeline

open Js.IR.CfgIR
open Js.IR.CpsConvert
open Js.IR.Ident

module HL = Js.IR.HighLang

// Diagnostic switches, read once per process: they are consulted per function and
// an environment read costs microseconds. Nothing sets them in-process.
let private traceSetting = lazy (System.Environment.GetEnvironmentVariable("JS_CPS_TRACE") = "1")
let private traceEnabled () = traceSetting.Value

let private optimizeEnabled () =
    System.Environment.GetEnvironmentVariable("JS_CPS_OPTIMIZE") <> "0"

let private optimizeTraceSetting =
    lazy (traceEnabled() || System.Environment.GetEnvironmentVariable("JS_CPS_OPT_TRACE") = "1")
let private optimizeTraceEnabled () = optimizeTraceSetting.Value

let private cpsPhaseTraceSetting =
    lazy (traceEnabled() || System.Environment.GetEnvironmentVariable("JS_CPS_PHASE_TRACE") = "1")
let private cpsPhaseTraceEnabled () = cpsPhaseTraceSetting.Value

let private cpsPhaseTraceThresholdSetting =
    lazy (
        match System.Int64.TryParse(System.Environment.GetEnvironmentVariable("JS_CPS_PHASE_TRACE_MS")) with
        | true, value when value >= 0L -> value
        | _ -> 100L)
let private cpsPhaseTraceThresholdMs () = cpsPhaseTraceThresholdSetting.Value

let private precfgTimingSetting =
    lazy (System.Environment.GetEnvironmentVariable("JS_CPS_PRECFG_TIMING") = "1")

// ============================================================================
// Exception edge helpers
// ============================================================================

/// Add exception edges for blocks containing SPushCatch.
/// This ensures handler blocks are reachable and survive pruning.
/// A block may contain multiple SPushCatch (from nested try-catch);
/// all handler blocks must be added to successors.
let private addCatchExnEdges (cfg: CFG.FunCFG) : CFG.FunCFG =
    let hasCatch =
        cfg.Blocks |> Map.exists (fun _ block ->
            block.Stmts |> List.exists (function SPushCatch _ -> true | _ -> false))
    // Without a SPushCatch every block maps to itself: keep the map.
    if not hasCatch then cfg
    else
        let blocks' =
            cfg.Blocks |> Map.map (fun _ block ->
                let handlers =
                    [ for s in block.Stmts do
                        match s with
                        | SPushCatch handlerBlock -> yield handlerBlock
                        | _ -> () ]
                if List.isEmpty handlers then block
                else
                    // Avoid building Set of all successors when none repeat; preserve unique add order.
                    let seen = System.Collections.Generic.HashSet<BlockId>(block.Succs)
                    let mutable succs = block.Succs
                    for h in handlers do
                        if seen.Add(h) then succs <- h :: succs
                    { block with
                        Succs = succs
                        ExnSucc = Some (List.last handlers) })
        { cfg with CFG.FunCFG.Blocks = blocks' }

/// Give shared or explicitly-jumped catch handlers an empty parameterless exception trampoline
/// split right after `SPushCatch` so SSA phi parameters on `handlerBlock` get initialized along
/// explicit edges and never leak uninitialized slots into PushCatch stack-map bitmaps.
let private splitSharedCatchHandlerEdges (cfg: CFG.FunCFG) : CFG.FunCFG =
    let hasCatch =
        cfg.Blocks |> Map.exists (fun _ block ->
            block.Stmts |> List.exists (function SPushCatch _ -> true | _ -> false))
    if not hasCatch then cfg
    else
        let explicitTargets = System.Collections.Generic.HashSet<BlockId>()
        let catchCounts = System.Collections.Generic.Dictionary<BlockId, int>()
        let mutable maxId = -1
        for KeyValue(bid, block) in cfg.Blocks do
            if bid > maxId then maxId <- bid
            match block.Term with
            | TGoto target -> explicitTargets.Add target |> ignore
            | TIfTaggedBool(_, t, e)
            | TIfRawBool(_, t, e) ->
                explicitTargets.Add t |> ignore
                explicitTargets.Add e |> ignore
            | TReturn _ | THalt _ | TThrow _ -> ()
            for s in block.Stmts do
                match s with
                | SPushCatch handlerBlock ->
                    let prev =
                        match catchCounts.TryGetValue handlerBlock with
                        | true, c -> c
                        | _ -> 0
                    catchCounts.[handlerBlock] <- prev + 1
                | _ -> ()
        let needsTrampoline handlerBlock =
            explicitTargets.Contains handlerBlock
            || (match catchCounts.TryGetValue handlerBlock with true, c -> c > 1 | _ -> false)
        let mutable anyNeedsTrampoline = false
        for KeyValue(h, _) in catchCounts do
            if needsTrampoline h then anyNeedsTrampoline <- true
        if not anyNeedsTrampoline then cfg
        else
            let mutable nextId = maxId + 1
            let freshBlockId () =
                let id = nextId
                nextId <- nextId + 1
                id
            let appendUniqueSuccs (baseSuccs: BlockId list) (handlers: BlockId seq) =
                let seen = System.Collections.Generic.HashSet<BlockId>(baseSuccs)
                let mutable succs = baseSuccs
                for h in handlers do
                    if seen.Add(h) then succs <- h :: succs
                succs
            let mutable blocks' = cfg.Blocks
            for KeyValue(bid, block) in cfg.Blocks do
                let hasTargetCatch =
                    block.Stmts |> List.exists (function SPushCatch h -> needsTrampoline h | _ -> false)
                if hasTargetCatch then
                    let stmts = List.toArray block.Stmts
                    let mutable curId = bid
                    let segStmts = ResizeArray<Stmt>()
                    let segHandlers = ResizeArray<BlockId>()
                    for i = 0 to stmts.Length - 1 do
                        match stmts.[i] with
                        | SPushCatch handlerBlock when needsTrampoline handlerBlock ->
                            let trampId = freshBlockId ()
                            let trampBlock : CFG.Block =
                                { Id = trampId
                                  Stmts = []
                                  Term = TGoto handlerBlock
                                  Succs = [handlerBlock]
                                  ExnSucc = None
                                  Preds = [] }
                            blocks' <- Map.add trampId trampBlock blocks'
                            segStmts.Add(SPushCatch trampId)
                            segHandlers.Add trampId
                            if i + 1 < stmts.Length then
                                let contId = freshBlockId ()
                                let handlersList = Seq.toList segHandlers
                                let splitBlock : CFG.Block =
                                    { Id = curId
                                      Stmts = Seq.toList segStmts
                                      Term = TGoto contId
                                      Succs = appendUniqueSuccs [contId] handlersList
                                      ExnSucc = Some trampId
                                      Preds = [] }
                                blocks' <- Map.add curId splitBlock blocks'
                                curId <- contId
                                segStmts.Clear()
                                segHandlers.Clear()
                        | SPushCatch handlerBlock as s ->
                            segStmts.Add s
                            segHandlers.Add handlerBlock
                        | s ->
                            segStmts.Add s
                    let handlersList = Seq.toList segHandlers
                    let lastBlock : CFG.Block =
                        { Id = curId
                          Stmts = Seq.toList segStmts
                          Term = block.Term
                          Succs = appendUniqueSuccs block.Succs handlersList
                          ExnSucc =
                            if List.isEmpty handlersList then None
                            else Some (List.last handlersList)
                          Preds = [] }
                    blocks' <- Map.add curId lastBlock blocks'
            { cfg with CFG.FunCFG.Blocks = blocks' } |> CFG.computePreds

/// Prepare a CFG for dominance and SSA, including catch edges and reachability.
let prepareCFG name parameters conv entry blocks =
    CFG.buildCFG name parameters conv entry blocks
    |> addCatchExnEdges
    |> CFG.pruneUnreachable
    |> CFG.computePreds

// ============================================================================
// Per-function compilation
// ============================================================================

/// Compile a single function's Core blocks through CFG → SSA → CPS
let private compileFunctionBlocks (name: Ident) (params: Var list) (conv: FunConv) (entry: BlockId)
                                  (blocks: CoreBlock list) : CpsFunDef =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let mark () = sw.ElapsedMilliseconds

    // Build CFG
    let cfg = prepareCFG name params conv entry blocks |> splitSharedCatchHandlerEdges
    let tCfg = mark ()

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
        System.Console.Error.WriteLine(
            $"[cps-phase] '{Ident.toLabel name}' blocks={blocks.Length} cfg={tCfg}ms box={tBox - tCfg}ms dom={tDom - tBox}ms "
            + $"df={tDf - tDom}ms ssa={tSsa - tDf}ms emit={tEmit - tSsa}ms total={tEmit}ms")
    result

/// Compile main blocks (not wrapped in a function)
let private compileMainBlocks (entry: BlockId) (blocks: CoreBlock list) : CpsExpr =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let mark () = sw.ElapsedMilliseconds
    let cfg = prepareCFG (Ident.gen "main") [] FunConv.plain entry blocks |> splitSharedCatchHandlerEdges
    let tCfg = mark ()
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
        System.Console.Error.WriteLine(
            $"[cps-phase] '<main>' blocks={blocks.Length} cfg={tCfg}ms box={tBox - tCfg}ms dom={tDom - tBox}ms "
            + $"df={tDf - tDom}ms ssa={tSsa - tDf}ms emit={tEmit - tSsa}ms total={tEmit}ms")
    result

// ============================================================================
// Full pipeline
// ============================================================================

/// Compile a HighLang module through the new pipeline to CpsProgram
let compileToCfg (m: HL.Module) : CfgIR.CoreModule =
    // Lower HighLang → Core (tree) → CFG (flat)
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let trace = traceEnabled()
    // HLUniquify still overflows on very large real-world modules (e.g. YouTube's
    // player bundles). Keep CoreUniquify as the active safety net in the runtime
    // pipeline until HLUniquify is rewritten to be fully iterative.
    // HLToCore validates this exact tree at its entry.
    if trace then eprintfn "[cps] hlToCore start..."
    let core = HLToCore.convert m
    let t1 = sw.ElapsedMilliseconds
    // Temporary safety net: remove this once HL lowering/uniquify guarantees
    // all source binders are uniquely identified before Core.
    let core = CoreUniquify.convert core
    let t1b = sw.ElapsedMilliseconds
    if trace then System.Console.Error.WriteLine("[cps] hlToCore done in " + string t1 + "ms, coreUniquify done in "
        + string (t1b-t1) + "ms, closureConvert start...")
    let core = ClosureConvert.convert core
    let t2 = sw.ElapsedMilliseconds
    if trace then System.Console.Error.WriteLine("[cps] closureConvert done in "
        + string (t2-t1b) + "ms, coreToCfg start...")
    let cfg = CoreToCFG.convert core
    let t3 = sw.ElapsedMilliseconds
    if t3 > 500L || precfgTimingSetting.Value then
        System.Console.Error.WriteLine("[cps-precfg] hlToCore=" + string t1 + "ms coreUniquify="
            + string (t1b - t1) + "ms closureConvert=" + string (t2 - t1b) + "ms coreToCfg="
            + string (t3 - t2) + "ms total=" + string t3 + "ms functions="
            + string cfg.Functions.Length + " mainBlocks=" + string cfg.MainBlocks.Length)
    if trace then System.Console.Error.WriteLine("[cps] coreToCfg done in " + string (t3-t2) + "ms, "
        + string cfg.Functions.Length + " functions to compile...")
    cfg

let compileCfg (cfg: CfgIR.CoreModule) : CpsProgram =
    let sw = System.Diagnostics.Stopwatch.StartNew()

    // Compile each function (may be empty when functions come through Main via LetRec)
    let functions = cfg.Functions |> List.mapi (fun i f ->
        let sfn = System.Diagnostics.Stopwatch.StartNew()
        let result = compileFunctionBlocks f.Name f.Params f.Conv f.Entry f.Blocks
        let tfn = sfn.ElapsedMilliseconds
        if tfn > 100L then
            System.Console.Error.WriteLine("[cps-func] '" + (Ident.toLabel f.Name) + "' compiled in "
                + string tfn + "ms (blocks=" + string (List.length f.Blocks) + ")")
        result)
    let t4 = sw.ElapsedMilliseconds

    // Compile main (includes LetRec-bound functions as TLetRec dispatch blocks)
    let main = compileMainBlocks cfg.MainEntry cfg.MainBlocks
    let t5 = sw.ElapsedMilliseconds

    if t5 > 500L then
        System.Console.Error.WriteLine("[cps-pipeline] cfg-functions=" + string t4 + "ms main="
            + string (t5-t4) + "ms total=" + string t5 + "ms")

    let program =
        { Functions = functions
          Main = main }

    if not (optimizeEnabled()) then program
    elif not (optimizeTraceEnabled()) then CpsOptimize.optimizeProgram program
    else
        let optimized, stats = CpsOptimize.optimizeProgramWithStats program
        eprintfn "%s" (
                $"[cps-opt] iter={stats.FixedPointIterations} admin={stats.AdminContinuationsRemoved} fwd={stats.ContinuationsForwarded} "
                + $"retarget={stats.ContinuationAppsRetargeted} inline={stats.ContinuationsInlined} beta={stats.ContinuationBetaSubstitutions} "
                + $"multiInline={stats.ContinuationsMultiInlined} multiBeta={stats.ContinuationMultiBetaSubstitutions} "
                + $"pruneParams={stats.ContinuationParamsRemoved} pruneArgs={stats.ContinuationArgsRemoved} deadCont={stats.ContinuationsRemoved} "
                + $"let={stats.LetBindingsRemoved} prim={stats.PrimitiveBindingsRemoved} branch={stats.BranchesFolded} "
                + $"nodes={stats.Before.Nodes}->{stats.After.Nodes} conts={stats.Before.Continuations}->{stats.After.Continuations}")
        optimized

/// Compile a HighLang module through the new pipeline to CpsProgram
let compile (m: HL.Module) : CpsProgram =
    m |> compileToCfg |> compileCfg

// ============================================================================
// Debug / dump helpers
// ============================================================================
