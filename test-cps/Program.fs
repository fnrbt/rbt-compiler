/// CPS Pipeline Test Runner
module TestCps.Program

let private runTests () =
    // These tests exercise the generic backend together with the F# language pack
    // (F# aggregates, F# LowIR passes, raw-f64 boxes), so install it up front.
    Js.Runtime.FSharpRuntimeBuiltins.install ()
    let cfgAssemblyFailures = TestCps.CfgAssemblyTests.runAll ()
    let cpsEmitFailures = TestCps.CpsEmitTests.runAll ()
    let structuredAsmFailures = TestCps.StructuredAsmTests.runAll ()
    let gcBitmapFailures = TestCps.LowCodeGenGcBitmapTests.runAll ()
    let safepointPassFailures = TestCps.LowCodeGenSafepointPassTests.runAll ()
    let stringBuiltinFailures = TestCps.LowCodeGenStringBuiltinTests.runAll ()
    let fsharpAggregateFailures = TestCps.LowCodeGenFSharpAggregateTests.runAll ()
    let arrayBuiltinFailures = TestCps.LowCodeGenArrayBuiltinTests.runAll ()
    let localRaFailures = TestCps.LowCodeGenLocalRaTests.runAll ()
    let highLangScopeFailures = TestCps.HighLangScopeTests.runAll ()
    let highLangOptimizeFailures = TestCps.HighLangOptimizeTests.runAll ()
    let lowIROptimizeFailures = TestCps.LowIROptimizeTests.runAll ()
    let cpsOptimizeFailures = TestCps.CpsOptimizeTests.runAll ()
    let linearCpsOptimizeFailures = TestCps.LinearCpsOptimizeTests.runAll ()
    let ssaFailures = TestCps.SsaDeadPhiTests.runAll ()
    let rawFloatBoxFailures = TestCps.ClosureConvertRawFloatTests.runAll ()
    let funConvFailures = TestCps.FunConvTests.runAll ()
    if cpsEmitFailures = 0 && cfgAssemblyFailures = 0 && structuredAsmFailures = 0 && gcBitmapFailures = 0 && safepointPassFailures = 0 && stringBuiltinFailures = 0 && fsharpAggregateFailures = 0 && arrayBuiltinFailures = 0 && localRaFailures = 0 && highLangScopeFailures = 0 && highLangOptimizeFailures = 0 && lowIROptimizeFailures = 0 && cpsOptimizeFailures = 0 && linearCpsOptimizeFailures = 0 && ssaFailures = 0 && rawFloatBoxFailures = 0 && funConvFailures = 0 then 0 else 1

[<EntryPoint>]
let main args =
    if args.Length = 3 && args.[0] = "--compiler-stack-case" then
        TestCps.CompilerStackTests.runCase args.[1] (int args.[2])
        0
    elif args.Length = 2 && args.[0] = "--compiler-stack-test" then
        TestCps.CompilerStackTests.runIsolated (int args.[1])
        0
    elif args = [| "--lowir-optimize-test" |] then
        Js.Runtime.FSharpRuntimeBuiltins.install ()
        TestCps.LowIROptimizeTests.runAll ()
    elif args = [| "--current-stack-module-test" |] then
        TestCps.FunConvTests.runCurrentStackModuleEntry ()
    elif args |> Array.contains "--cfg-assembly-bench" then
        TestCps.CfgAssemblyTests.bench ()
        0
    elif args |> Array.contains "--cps-emit-bench" then
        TestCps.CpsEmitTests.bench ()
        0
    else runTests ()
