/// CPS Pipeline Test Runner
module TestCps.Program

/// Run one test group; an exception counts as a failure of that group only.
let private guard (name: string) (run: unit -> int) =
    try run ()
    with ex ->
        printfn "  FAIL: %s crashed: %s" name (ex.ToString())
        1

let private runTests () =
    // These tests exercise the generic backend together with the F# language pack
    // (F# aggregates, F# LowIR passes, raw-f64 boxes), so install it up front.
    Js.Runtime.FSharpRuntimeBuiltins.install ()
    Js.IR.Backend.ensureInstalled ()
    let cfgAssemblyFailures = guard "CfgAssemblyTests" TestCps.CfgAssemblyTests.runAll
    let cpsEmitFailures = guard "CpsEmitTests" TestCps.CpsEmitTests.runAll
    let structuredAsmFailures = guard "StructuredAsmTests" TestCps.StructuredAsmTests.runAll
    let gcBitmapFailures = guard "LowCodeGenGcBitmapTests" TestCps.LowCodeGenGcBitmapTests.runAll
    let safepointPassFailures = guard "LowCodeGenSafepointPassTests" TestCps.LowCodeGenSafepointPassTests.runAll
    let stringBuiltinFailures = guard "LowCodeGenStringBuiltinTests" TestCps.LowCodeGenStringBuiltinTests.runAll
    let fsharpAggregateFailures = guard "LowCodeGenFSharpAggregateTests" TestCps.LowCodeGenFSharpAggregateTests.runAll
    let arrayBuiltinFailures = guard "LowCodeGenArrayBuiltinTests" TestCps.LowCodeGenArrayBuiltinTests.runAll
    let localRaFailures = guard "LowCodeGenLocalRaTests" TestCps.LowCodeGenLocalRaTests.runAll
    let highLangScopeFailures = guard "HighLangScopeTests" TestCps.HighLangScopeTests.runAll
    let highLangOptimizeFailures = guard "HighLangOptimizeTests" TestCps.HighLangOptimizeTests.runAll
    let lowIROptimizeFailures = guard "LowIROptimizeTests" TestCps.LowIROptimizeTests.runAll
    let cpsOptimizeFailures = guard "CpsOptimizeTests" TestCps.CpsOptimizeTests.runAll
    let cpsPassesFailures = guard "CpsPassesTests" TestCps.CpsPassesTests.runAll
    let tierTransferFailures = guard "TierTransferTests" TestCps.TierTransferTests.runAll
    let jsTierE2eFailures = guard "JsTierEndToEndTests" TestCps.JsTierEndToEndTests.runAll
    let linearCpsOptimizeFailures = guard "LinearCpsOptimizeTests" TestCps.LinearCpsOptimizeTests.runAll
    let ssaFailures = guard "SsaDeadPhiTests" TestCps.SsaDeadPhiTests.runAll
    let dominatorsFailures = guard "DominatorsTests" TestCps.DominatorsTests.runAll
    let coreOptFailures = guard "CoreOptTests" TestCps.CoreOptTests.runAll
    let rawFloatBoxFailures = guard "ClosureConvertRawFloatTests" TestCps.ClosureConvertRawFloatTests.runAll
    let funConvFailures = guard "FunConvTests" TestCps.FunConvTests.runAll
    let masmFailures = guard "MasmTests" TestCps.MasmTests.runAll
    let arm64EncodingFailures = guard "Arm64EncodingTests" TestCps.Arm64EncodingTests.runAll
    let ppcFailures = guard "PpcTests" TestCps.PpcTests.runAll
    let generalizationFailures = guard "GeneralizationTests" TestCps.GeneralizationTests.runAll
    let wave3Failures = guard "Wave3LinearCpsTests" TestCps.Wave3LinearCpsTests.runAll
    let wave4Failures = guard "Wave4RegAllocTests" TestCps.Wave4RegAllocTests.runAll
    let wave5Failures = guard "Wave5CoreIselTests" TestCps.Wave5CoreIselTests.runAll
    let wave31fFailures = guard "Wave31FWholeProgramTests" TestCps.Wave31FWholeProgramTests.runAll
    let wave31gFailures = guard "Wave31GTightLoopTests" TestCps.Wave31GTightLoopTests.runAll
    let wave31hFailures = guard "Wave31HLinearCpsTests" TestCps.Wave31HLinearCpsTests.runAll
    if cpsEmitFailures = 0 && cfgAssemblyFailures = 0 && structuredAsmFailures = 0 && gcBitmapFailures = 0 && safepointPassFailures = 0 && stringBuiltinFailures = 0 && fsharpAggregateFailures = 0 && arrayBuiltinFailures = 0 && localRaFailures = 0 && highLangScopeFailures = 0 && highLangOptimizeFailures = 0 && lowIROptimizeFailures = 0 && cpsOptimizeFailures = 0 && cpsPassesFailures = 0 && tierTransferFailures = 0 && jsTierE2eFailures = 0 && linearCpsOptimizeFailures = 0 && ssaFailures = 0 && dominatorsFailures = 0 && coreOptFailures = 0 && rawFloatBoxFailures = 0 && funConvFailures = 0 && masmFailures = 0 && arm64EncodingFailures = 0 && ppcFailures = 0 && generalizationFailures = 0 && wave3Failures = 0 && wave4Failures = 0 && wave5Failures = 0 && wave31fFailures = 0 && wave31gFailures = 0 && wave31hFailures = 0 then 0 else 1

[<EntryPoint>]
let main args =
    if args.Length = 3 && args.[0] = "--compiler-stack-case" then
        TestCps.CompilerStackTests.runCase args.[1] (int args.[2])
        0
    elif args.Length = 2 && args.[0] = "--compiler-stack-test" then
        TestCps.CompilerStackTests.runIsolated (int args.[1])
        0
    elif args = [| "--core-opt-test" |] then
        TestCps.CoreOptTests.runAll ()
    elif args = [| "--masm-test" |] then
        TestCps.MasmTests.runAll ()
    elif args = [| "--ppc-test" |] then
        TestCps.PpcTests.runAll ()
    elif args = [| "--low-codegen-test" |] then
        Js.Runtime.FSharpRuntimeBuiltins.install ()
        Js.IR.Backend.ensureInstalled ()
        let safepoints = guard "LowCodeGenSafepointPassTests" TestCps.LowCodeGenSafepointPassTests.runAll
        let allocation = guard "LowCodeGenLocalRaTests" TestCps.LowCodeGenLocalRaTests.runAll
        if safepoints + allocation = 0 then 0 else 1
    elif args = [| "--lowir-optimize-test" |] then
        Js.Runtime.FSharpRuntimeBuiltins.install ()
        Js.IR.Backend.ensureInstalled ()
        TestCps.LowIROptimizeTests.runAll ()
    elif args = [| "--wave3-test" |] then
        Js.Runtime.FSharpRuntimeBuiltins.install ()
        Js.IR.Backend.ensureInstalled ()
        TestCps.Wave3LinearCpsTests.runAll ()
    elif args = [| "--wave4-test" |] then
        Js.Runtime.FSharpRuntimeBuiltins.install ()
        Js.IR.Backend.ensureInstalled ()
        TestCps.Wave4RegAllocTests.runAll ()
    elif args = [| "--wave5-test" |] then
        Js.Runtime.FSharpRuntimeBuiltins.install ()
        Js.IR.Backend.ensureInstalled ()
        TestCps.Wave5CoreIselTests.runAll ()
    elif args = [| "--wave31f-test" |] then
        Js.Runtime.FSharpRuntimeBuiltins.install ()
        Js.IR.Backend.ensureInstalled ()
        TestCps.Wave31FWholeProgramTests.runAll ()
    elif args = [| "--wave31g-test" |] then
        Js.Runtime.FSharpRuntimeBuiltins.install ()
        Js.IR.Backend.ensureInstalled ()
        TestCps.Wave31GTightLoopTests.runAll ()
    elif args = [| "--wave31h-test" |] then
        Js.Runtime.FSharpRuntimeBuiltins.install ()
        Js.IR.Backend.ensureInstalled ()
        TestCps.Wave31HLinearCpsTests.runAll ()
    elif args = [| "--tier-transfer-test" |] then
        Js.Runtime.FSharpRuntimeBuiltins.install ()
        Js.IR.Backend.ensureInstalled ()
        TestCps.TierTransferTests.runAll ()
    elif args = [| "--js-tier-e2e-test" |] then
        Js.Runtime.FSharpRuntimeBuiltins.install ()
        Js.IR.Backend.ensureInstalled ()
        TestCps.JsTierEndToEndTests.runAll ()
    elif args = [| "--js-tier-bench" |] then
        TestCps.JsTierEndToEndTests.runBenchmarks ()
    elif args = [| "--current-stack-module-test" |] then
        TestCps.FunConvTests.runCurrentStackModuleEntry ()
    elif args |> Array.contains "--cfg-assembly-bench" then
        TestCps.CfgAssemblyTests.bench ()
        0
    elif args |> Array.contains "--cps-emit-bench" then
        TestCps.CpsEmitTests.bench ()
        0
    else runTests ()
