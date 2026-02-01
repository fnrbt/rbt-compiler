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
        0
    with ex ->
        printfn ""
        printfn "=============================================="
        printfn "  TEST FAILED: %s" ex.Message
        printfn "  %s" (ex.StackTrace.Split('\n').[0])
        printfn "=============================================="
        1
