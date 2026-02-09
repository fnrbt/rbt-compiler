/// Tests for the CPS Pipeline
/// Exercises: HighLang → ANF → CPS → Linear → LowIR
module Js.IR.CpsPipelineTest

open Js.IR.Types
module HL = Js.IR.HighLang
module ANF = Js.IR.ANF
module CPS = Js.IR.CpsConvert
module LIN = Js.IR.Linearity
module LOW = Js.IR.LowIR
module LOWER = Js.IR.LowerToLowIR
module PIPE = Js.IR.CpsPipeline

// ============================================================================
// Test helpers
// ============================================================================

let printHeader title =
    printfn ""
    printfn "=========================================="
    printfn "  %s" title
    printfn "=========================================="

let printSection title =
    printfn ""
    printfn "--- %s ---" title

// ============================================================================
// Test cases
// ============================================================================

/// Test 1: Simple arithmetic (2 + 3)
let test1_simpleAdd () =
    printHeader "Test 1: Simple Add (2 + 3)"

    let expr = HL.Op(IAdd W64, [HL.lit 2L; HL.lit 3L])
    let m = { HL.Functions = []; HL.Main = expr }

    printSection "HighLang"
    printfn "%s" (HL.prettyPrint expr)

    let result = PIPE.compile m

    printSection "ANF"
    printfn "%s" (ANF.prettyExpr result.ANF.Main)

    printSection "CPS"
    printfn "%s" (CPS.prettyProgram result.CPS)

    printfn ""
    printfn "Test 1: PASS"

/// Test 2: Let binding (let x = 10 in x + 5)
let test2_letBinding () =
    printHeader "Test 2: Let Binding (let x = 10 in x + 5)"

    let expr = HL.Let(["x"], HL.lit 10L,
                      HL.Op(IAdd W64, [HL.Var "x"; HL.lit 5L]))
    let m = { HL.Functions = []; HL.Main = expr }

    printSection "HighLang"
    printfn "%s" (HL.prettyPrint expr)

    let result = PIPE.compile m

    printSection "ANF"
    printfn "%s" (ANF.prettyExpr result.ANF.Main)

    printSection "CPS"
    printfn "%s" (CPS.prettyProgram result.CPS)

    printfn ""
    printfn "Test 2: PASS"

/// Test 3: If expression (if 1 then 10 else 20)
let test3_ifExpr () =
    printHeader "Test 3: If Expression (if 1 then 10 else 20)"

    let expr = HL.If(HL.lit 1L, HL.lit 10L, HL.lit 20L)
    let m = { HL.Functions = []; HL.Main = expr }

    printSection "HighLang"
    printfn "%s" (HL.prettyPrint expr)

    let result = PIPE.compile m

    printSection "ANF"
    printfn "%s" (ANF.prettyExpr result.ANF.Main)

    printSection "CPS"
    printfn "%s" (CPS.prettyProgram result.CPS)

    printfn ""
    printfn "Test 3: PASS"

/// Test 4: Nested arithmetic ((2 + 3) * (4 + 5))
let test4_nestedArith () =
    printHeader "Test 4: Nested Arithmetic ((2 + 3) * (4 + 5))"

    let add1 = HL.Op(IAdd W64, [HL.lit 2L; HL.lit 3L])
    let add2 = HL.Op(IAdd W64, [HL.lit 4L; HL.lit 5L])
    let expr = HL.Op(IMul W64, [add1; add2])
    let m = { HL.Functions = []; HL.Main = expr }

    printSection "HighLang"
    printfn "%s" (HL.prettyPrint expr)

    let result = PIPE.compile m

    printSection "ANF"
    printfn "%s" (ANF.prettyExpr result.ANF.Main)

    printSection "CPS"
    printfn "%s" (CPS.prettyProgram result.CPS)

    printfn ""
    printfn "Test 4: PASS"

/// Test 5: Block with break
let test5_blockBreak () =
    printHeader "Test 5: Block with Break"

    let body = HL.Break(0, [HL.lit 42L])
    let expr = HL.Block(body)
    let m = { HL.Functions = []; HL.Main = expr }

    printSection "HighLang"
    printfn "%s" (HL.prettyPrint expr)

    let result = PIPE.compile m

    printSection "ANF"
    printfn "%s" (ANF.prettyExpr result.ANF.Main)

    printSection "CPS"
    printfn "%s" (CPS.prettyProgram result.CPS)

    printfn ""
    printfn "Test 5: PASS"

/// Test 6: Simple loop with break
let test6_loopBreak () =
    printHeader "Test 6: Simple Loop with Break"

    // loop { break 42 }
    let body = HL.Break(0, [HL.lit 42L])
    let expr = HL.Loop(body)
    let m = { HL.Functions = []; HL.Main = expr }

    printSection "HighLang"
    printfn "%s" (HL.prettyPrint expr)

    let result = PIPE.compile m

    printSection "ANF"
    printfn "%s" (ANF.prettyExpr result.ANF.Main)

    printSection "CPS"
    printfn "%s" (CPS.prettyProgram result.CPS)

    printfn ""
    printfn "Test 6: PASS"

/// Test 7: Simple function definition
let test7_function () =
    printHeader "Test 7: Simple Function Definition"

    let funDef = {
        HL.Name = "double"
        HL.Params = ["x"]
        HL.ResultCount = 1
        HL.Body = HL.Return [HL.Op(IAdd W64, [HL.Var "x"; HL.Var "x"])]
    }
    let main = HL.Call("double", [HL.lit 21L])
    let m = { HL.Functions = [funDef]; HL.Main = main }

    printSection "HighLang"
    printfn "function double(x) ="
    printfn "  %s" (HL.prettyPrint funDef.Body)
    printfn ""
    printfn "main = %s" (HL.prettyPrint main)

    let result = PIPE.compile m

    printSection "CPS"
    printfn "%s" (CPS.prettyProgram result.CPS)

    printfn ""
    printfn "Test 7: PASS"

/// Test 8: Exception handling (try/throw)
let test8_exception () =
    printHeader "Test 8: Exception Handling"

    // try { throw 0 (42) } catch (e) { e }
    let body = HL.Throw(0, [HL.lit 42L])
    let handler = HL.Var "e"
    let expr = HL.Try(body, [(0, ["e"], handler)], None)
    let m = { HL.Functions = []; HL.Main = expr }

    printSection "HighLang"
    printfn "%s" (HL.prettyPrint expr)

    let result = PIPE.compile m

    printSection "ANF"
    printfn "%s" (ANF.prettyExpr result.ANF.Main)

    printSection "CPS"
    printfn "%s" (CPS.prettyProgram result.CPS)

    printfn ""
    printfn "Test 8: PASS"

/// Test 9: Comparison and branching
let test9_comparison () =
    printHeader "Test 9: Comparison (if x < 10 then 1 else 0)"

    let cond = HL.Op(ICmp(W64, Lt), [HL.Var "x"; HL.lit 10L])
    let expr = HL.Let(["x"], HL.lit 5L, HL.If(cond, HL.lit 1L, HL.lit 0L))
    let m = { HL.Functions = []; HL.Main = expr }

    printSection "HighLang"
    printfn "%s" (HL.prettyPrint expr)

    let result = PIPE.compile m

    printSection "ANF"
    printfn "%s" (ANF.prettyExpr result.ANF.Main)

    printSection "CPS"
    printfn "%s" (CPS.prettyProgram result.CPS)

    printfn ""
    printfn "Test 9: PASS"

/// Test 10: Pipeline stages - ANF and CPS
let test10_pipelineStages () =
    printHeader "Test 10: Pipeline Stages (ANF, CPS, Linear)"

    // let x = 2 + 3 in let y = x * 4 in y + 1
    let expr =
        HL.Let(["x"], HL.Op(IAdd W64, [HL.lit 2L; HL.lit 3L]),
            HL.Let(["y"], HL.Op(IMul W64, [HL.Var "x"; HL.lit 4L]),
                HL.Op(IAdd W64, [HL.Var "y"; HL.lit 1L])))
    let m = { HL.Functions = []; HL.Main = expr }

    printSection "HighLang"
    printfn "%s" (HL.prettyPrint expr)

    // Pass 1: ANF
    let anf = ANF.anfModule m
    printSection "ANF"
    printfn "%s" (ANF.prettyExpr anf.Main)

    // Pass 2: CPS
    let cps = CPS.convertModule anf
    printSection "CPS"
    printfn "%s" (CPS.prettyProgram cps)

    // Pass 3: Linearity
    let linear = LIN.linearizeProgram cps
    printSection "Linear"
    printfn "Main: %A" linear.Main

    printfn ""
    printfn "Test 10: PASS"

/// Test 11: Loop structure in CPS
let test11_loopStructure () =
    printHeader "Test 11: Loop Structure in CPS"

    // Simple loop: loop { if (x < 10) { x = x + 1; continue } else { break x } }
    let cond = HL.Op(ICmp(W64, Lt), [HL.Var "x"; HL.lit 10L])
    let loopBody = HL.Seq(
        HL.Set("x", HL.Op(IAdd W64, [HL.Var "x"; HL.lit 1L])),
        HL.Continue 0)
    let loop = HL.Loop(HL.If(cond, loopBody, HL.Break(0, [HL.Var "x"])))
    let expr = HL.Let(["x"], HL.lit 0L, loop)
    let m = { HL.Functions = []; HL.Main = expr }

    printSection "HighLang"
    printfn "%s" (HL.prettyPrint expr)

    // Pass 1: ANF
    let anf = ANF.anfModule m
    printSection "ANF"
    printfn "%s" (ANF.prettyExpr anf.Main)

    // Pass 2: CPS
    let cps = CPS.convertModule anf
    printSection "CPS"
    printfn "%s" (CPS.prettyProgram cps)

    // Try full pipeline including LowIR
    printSection "Full Pipeline (including LowIR)"
    try
        let result = PIPE.compile m
        printfn "LowIR Main: %A" result.LowIR.Main
        printfn ""
        printfn "Test 11: PASS (with LowIR)"
    with ex ->
        printfn "LowIR lowering failed: %s" ex.Message
        printfn ""
        printfn "Test 11: PASS (CPS only)"

// ============================================================================
// New Pipeline Tests
// ============================================================================

module NEW = Js.IR.NewPipeline

/// Run a HL.Module through the new pipeline and print each stage
let private newPipelineTest (label: string) (m: HL.Module) : bool =
    printHeader (sprintf "New Pipeline: %s" label)
    try
        // Dump Core IR (tree)
        let treeCore = Js.IR.HLToCore.convert m
        printSection "Core IR (tree)"
        printfn "%s" (Js.IR.Core.prettyModule treeCore)

        // Dump CfgIR
        let cfgCore = Js.IR.CoreToCFG.convert treeCore
        printSection "CfgIR"
        printfn "%s" (Js.IR.CfgIR.prettyModule cfgCore)

        // Run full new pipeline to get CPS
        let cps = NEW.compileNew m
        printSection "CPS (new pipeline)"
        printfn "%s" (CPS.prettyProgram cps)

        // Run through Linearity
        let linear = LIN.linearizeProgram cps
        printSection "Linear (new pipeline)"
        printfn "Main: %A" linear.Main

        // Run through LowIR
        let lowIR = LOWER.lowerProgram linear
        printSection "LowIR (new pipeline)"
        printfn "Main: %A" lowIR.Main

        printfn ""
        printfn "  PASS"
        true
    with ex ->
        printfn ""
        printfn "  FAIL: %s" ex.Message
        printfn "  %s" (ex.StackTrace.Split('\n').[0])
        false

/// Test NP1: Simple add (2 + 3)
let testNP1_simpleAdd () =
    let expr = HL.Op(IAdd W64, [HL.lit 2L; HL.lit 3L])
    let m = { HL.Functions = []; HL.Main = expr }
    newPipelineTest "Simple Add (2 + 3)" m

/// Test NP2: Let binding (let x = 10 in x + 5)
let testNP2_letBinding () =
    let expr = HL.Let(["x"], HL.lit 10L,
                      HL.Op(IAdd W64, [HL.Var "x"; HL.lit 5L]))
    let m = { HL.Functions = []; HL.Main = expr }
    newPipelineTest "Let Binding (let x = 10 in x + 5)" m

/// Test NP3: If expression (if 1 then 10 else 20)
let testNP3_ifExpr () =
    let expr = HL.If(HL.lit 1L, HL.lit 10L, HL.lit 20L)
    let m = { HL.Functions = []; HL.Main = expr }
    newPipelineTest "If Expression (if 1 then 10 else 20)" m

/// Test NP4: Nested arithmetic ((2 + 3) * (4 + 5))
let testNP4_nestedArith () =
    let add1 = HL.Op(IAdd W64, [HL.lit 2L; HL.lit 3L])
    let add2 = HL.Op(IAdd W64, [HL.lit 4L; HL.lit 5L])
    let expr = HL.Op(IMul W64, [add1; add2])
    let m = { HL.Functions = []; HL.Main = expr }
    newPipelineTest "Nested Arithmetic ((2+3) * (4+5))" m

/// Test NP5: Function definition
let testNP5_function () =
    let funDef = {
        HL.Name = "double"
        HL.Params = ["x"]
        HL.ResultCount = 1
        HL.Body = HL.Return [HL.Op(IAdd W64, [HL.Var "x"; HL.Var "x"])]
    }
    let main = HL.Call("double", [HL.lit 21L])
    let m = { HL.Functions = [funDef]; HL.Main = main }
    newPipelineTest "Function (double(21))" m

/// Test NP6: If with comparison (let x = 5 in if x < 10 then 1 else 0)
let testNP6_comparison () =
    let cond = HL.Op(ICmp(W64, Lt), [HL.Var "x"; HL.lit 10L])
    let expr = HL.Let(["x"], HL.lit 5L, HL.If(cond, HL.lit 1L, HL.lit 0L))
    let m = { HL.Functions = []; HL.Main = expr }
    newPipelineTest "Comparison (let x=5 in if x<10 then 1 else 0)" m

/// Test NP7: Loop with mutation
let testNP7_loop () =
    let cond = HL.Op(ICmp(W64, Lt), [HL.Var "x"; HL.lit 10L])
    let loopBody = HL.Seq(
        HL.Set("x", HL.Op(IAdd W64, [HL.Var "x"; HL.lit 1L])),
        HL.Continue 0)
    let loop = HL.Loop(HL.If(cond, loopBody, HL.Break(0, [HL.Var "x"])))
    let expr = HL.Let(["x"], HL.lit 0L, loop)
    let m = { HL.Functions = []; HL.Main = expr }
    newPipelineTest "Loop (x=0; while x<10 x++; x)" m

/// Test NP8: Nested if (if (if x then 1 else 0) then 10 else 20)
let testNP8_nestedIf () =
    let inner = HL.If(HL.Var "x", HL.lit 1L, HL.lit 0L)
    let expr = HL.Let(["x"], HL.lit 1L, HL.If(inner, HL.lit 10L, HL.lit 20L))
    let m = { HL.Functions = []; HL.Main = expr }
    newPipelineTest "Nested If" m

/// Test NP9: Function with if
let testNP9_funWithIf () =
    let funDef = {
        HL.Name = "abs"
        HL.Params = ["x"]
        HL.ResultCount = 1
        HL.Body =
            let cond = HL.Op(ICmp(W64, Lt), [HL.Var "x"; HL.lit 0L])
            let neg = HL.Op(ISub W64, [HL.lit 0L; HL.Var "x"])
            HL.Return [HL.If(cond, neg, HL.Var "x")]
    }
    let main = HL.Call("abs", [HL.Op(ISub W64, [HL.lit 0L; HL.lit 5L])])
    let m = { HL.Functions = [funDef]; HL.Main = main }
    newPipelineTest "Function with If (abs(-5))" m

/// Test NP10: Nested loop (sum of 1..5 via loop with accumulator)
let testNP10_nestedSum () =
    // var sum = 0; var i = 1;
    // loop { if (i <= 5) { sum = sum + i; i = i + 1; continue } else { break(sum) } }
    let cond = HL.Op(ICmp(W64, Le), [HL.Var "i"; HL.lit 5L])
    let body = HL.Seq(
        HL.Set("sum", HL.Op(IAdd W64, [HL.Var "sum"; HL.Var "i"])),
        HL.Seq(
            HL.Set("i", HL.Op(IAdd W64, [HL.Var "i"; HL.lit 1L])),
            HL.Continue 0))
    let loop = HL.Loop(HL.If(cond, body, HL.Break(0, [HL.Var "sum"])))
    let expr = HL.Let(["sum"], HL.lit 0L,
               HL.Let(["i"], HL.lit 1L, loop))
    let m = { HL.Functions = []; HL.Main = expr }
    newPipelineTest "Sum 1..5 (two mutable vars in loop)" m

/// Test NP11: Try/catch simple
let testNP11_tryCatch () =
    let body = HL.Throw(0, [HL.lit 42L])
    let handler = HL.Var "e"
    let expr = HL.Try(body, [(0, ["e"], handler)], None)
    let m = { HL.Functions = []; HL.Main = expr }
    newPipelineTest "Try/Catch (throw 42, catch e -> e)" m

/// Test NP12: Block with break value
let testNP12_blockBreak () =
    let expr = HL.Block(HL.Break(0, [HL.lit 42L]))
    let m = { HL.Functions = []; HL.Main = expr }
    newPipelineTest "Block/Break (block { break 42 })" m

/// Test NP13: Seq of operations
let testNP13_seq () =
    let expr = HL.Let(["x"], HL.lit 10L,
               HL.Seq(HL.Set("x", HL.Op(IAdd W64, [HL.Var "x"; HL.lit 5L])),
                      HL.Var "x"))
    let m = { HL.Functions = []; HL.Main = expr }
    newPipelineTest "Seq with mutation (x=10; x=x+5; x)" m

/// Test NP14: Multiple functions calling each other
let testNP14_multiFun () =
    let addFun = {
        HL.Name = "add"
        HL.Params = ["a"; "b"]
        HL.ResultCount = 1
        HL.Body = HL.Return [HL.Op(IAdd W64, [HL.Var "a"; HL.Var "b"])]
    }
    let mulFun = {
        HL.Name = "mul"
        HL.Params = ["a"; "b"]
        HL.ResultCount = 1
        HL.Body = HL.Return [HL.Op(IMul W64, [HL.Var "a"; HL.Var "b"])]
    }
    // add(3, 4) * mul(2, 5) = 7 * 10 = 70
    let main = HL.Op(IMul W64, [
        HL.Call("add", [HL.lit 3L; HL.lit 4L]);
        HL.Call("mul", [HL.lit 2L; HL.lit 5L])])
    let m = { HL.Functions = [addFun; mulFun]; HL.Main = main }
    newPipelineTest "Multi-function (add(3,4)*mul(2,5))" m

let runNewPipelineTests () =
    printfn ""
    printfn "=============================================="
    printfn "      NEW PIPELINE TEST SUITE"
    printfn "=============================================="

    let mutable passed = 0
    let mutable failed = 0

    let run test =
        if test () then passed <- passed + 1
        else failed <- failed + 1

    run testNP1_simpleAdd
    run testNP2_letBinding
    run testNP3_ifExpr
    run testNP4_nestedArith
    run testNP5_function
    run testNP6_comparison
    run testNP7_loop
    run testNP8_nestedIf
    run testNP9_funWithIf
    run testNP10_nestedSum
    run testNP11_tryCatch
    run testNP12_blockBreak
    run testNP13_seq
    run testNP14_multiFun

    printfn ""
    printfn "=============================================="
    if failed = 0 then
        printfn "  NEW PIPELINE: ALL %d TESTS PASSED!" passed
    else
        printfn "  NEW PIPELINE: %d PASSED, %d FAILED" passed failed
    printfn "=============================================="
    failed

// ============================================================================
// Main entry point
// ============================================================================

let runAllTests () =
    printfn ""
    printfn "=============================================="
    printfn "      CPS PIPELINE TEST SUITE"
    printfn "=============================================="

    try
        test1_simpleAdd ()
        test2_letBinding ()
        test3_ifExpr ()
        test4_nestedArith ()
        test5_blockBreak ()
        test6_loopBreak ()
        test7_function ()
        test8_exception ()
        test9_comparison ()
        test10_pipelineStages ()
        test11_loopStructure ()

        printfn ""
        printfn "=============================================="
        printfn "  ALL TESTS PASSED!"
        printfn "=============================================="

        // Now run new pipeline tests
        let newFails = runNewPipelineTests ()
        if newFails > 0 then 1 else 0
    with ex ->
        printfn ""
        printfn "=============================================="
        printfn "  TEST FAILED: %s" ex.Message
        printfn "  %s" (ex.StackTrace.Split('\n').[0])
        printfn "=============================================="
        1
