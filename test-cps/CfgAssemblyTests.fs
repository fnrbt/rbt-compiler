module TestCps.CfgAssemblyTests

open Js.IR.CfgIR
open Js.IR.Ident
open Js.IR.CFG

let private block id stmts term =
    { CoreBlock.Id = id; Stmts = stmts; Term = term }

let private assemble blocks =
    Js.IR.Pipeline.prepareCFG (src "cfg_assembly") [] FunConv.plain 0 blocks

let private expect label condition =
    printfn "  %s: %s" (if condition then "PASS" else "FAIL") label
    if condition then 0 else 1

let private deep size =
    [ for i in 0 .. size - 1 ->
        block i [] (if i + 1 = size then THalt(AInt 0L) else TGoto(i + 1)) ]

let private handlerFanIn size =
    [ yield block 0 [ for i in 1 .. size -> SPushCatch i ] (TGoto 1)
      for i in 1 .. size -> block i [] (THalt(AInt 0L)) ]

let private fanIn leaves =
    let join = 2 * leaves
    [ for i in 1 .. join - 1 do
        yield block (i - 1) [] (if i < leaves then TIfRawBool(ABool true, 2*i - 1, 2*i) else TGoto (join - 1))
      yield block (join - 1) [] (THalt(AInt 0L)) ]

let private testFanInPreds () =
    let leaves = 1024
    let cfg = assemble (fanIn leaves)
    let preds = cfg.Blocks.[2 * leaves - 1].Preds
    expect "wide join retains every predecessor once"
        (cfg.Blocks.Count = 2 * leaves && preds.Length = leaves && Set.count (Set.ofList preds) = leaves)

let private testDeep () =
    let size = 100000
    let cfg = assemble (deep size)
    expect "deep linear CFG remains reachable with correct predecessors"
        (cfg.Blocks.Count = size && cfg.Blocks.[0].Preds = [] &&
         cfg.Blocks.[size - 1].Preds = [size - 2])

let private testHandlers () =
    let cfg =
        assemble [ block 0 [SPushCatch 2; SPushCatch 3; SPushCatch 2; SPushCatch 1] (TIfRawBool(ABool true, 1, 1))
                   block 1 [] (THalt(AInt 0L))
                   block 2 [] (THalt(AInt 0L))
                   block 3 [] (THalt(AInt 0L))
                   block 4 [] (TGoto 1) ]
    let entry = cfg.Blocks.[0]
    expect "handler overlap, repeated edges and unreachable blocks preserve semantics"
        (cfg.Blocks.Count = 4 && entry.Succs = [3; 2; 1; 1] && entry.ExnSucc = Some 1 &&
         cfg.Blocks.[1].Preds = [0; 0; 0] && cfg.Blocks.[2].Preds = [0] && cfg.Blocks.[3].Preds = [0])

let private testFanIn () =
    let size = 1024
    let cfg = assemble (handlerFanIn size)
    expect "distinct handlers survive pruning and keep exception predecessor multiplicity"
        (cfg.Blocks.Count = size + 1 && cfg.Blocks.[0].Succs.Length = size &&
         cfg.Blocks.[0].ExnSucc = Some size && cfg.Blocks.[size].Preds = [0; 0] &&
         cfg.Blocks.[1].Preds = [0])

let private testUnreachableLegacyBuiltin () =
    let rejected =
        try
            assemble [block 0 [] (THalt(AInt 0L))
                      block 1 [SBuiltin(src "result", "legacy", [])] (THalt(AInt 0L))]
            |> ignore
            false
        with e -> e.Message.Contains("requires explicit SSemanticBuiltin")
    expect "legacy builtins are rejected even in unreachable blocks" rejected

let runAll () =
    printfn "\n  CFG Assembly Tests"
    [testDeep; testHandlers; testFanIn; testFanInPreds; testUnreachableLegacyBuiltin] |> List.sumBy (fun test -> test ())

// Run with: dotnet run --project test-cps/Test.fsproj -- --cfg-assembly-bench
let bench () =
    for size in [1000; 2000; 4000; 8000] do
        for name, blocks in ["straight", deep size; "handlers", handlerFanIn size; "fanin", fanIn size] do
            let before = System.GC.GetAllocatedBytesForCurrentThread()
            let sw = System.Diagnostics.Stopwatch.StartNew()
            let cfg = assemble blocks
            sw.Stop()
            printfn "cfg-assembly %s n=%d blocks=%d elapsed_ms=%d allocated_bytes=%d" name size cfg.Blocks.Count sw.ElapsedMilliseconds (System.GC.GetAllocatedBytesForCurrentThread() - before)
    // A definition-heavy build exercises CFG construction independently of SSA.
    for size in [1000; 2000; 4000; 8000] do
        let blocks =
            [ for i in 0 .. size - 1 ->
                block i [SLet([src (sprintf "v%d" i)], EAtom(AInt 0L))]
                    (if i + 1 = size then THalt(AInt 0L) else TGoto(i + 1)) ]
        let buildBefore = System.GC.GetAllocatedBytesForCurrentThread()
        let buildSw = System.Diagnostics.Stopwatch.StartNew()
        let cfg = buildCFG (src "definition_bench") [] FunConv.plain 0 blocks
        buildSw.Stop()
        printfn "cfg-assembly current-build n=%d blocks=%d elapsed_ms=%d allocated_bytes=%d" size cfg.Blocks.Count buildSw.ElapsedMilliseconds (System.GC.GetAllocatedBytesForCurrentThread() - buildBefore)
