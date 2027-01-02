/// JS-free test runner: the test-cps groups that need only the compiler core and the F# pack.
module TestNative.Program

let private guard (name: string) (run: unit -> int) =
    try run ()
    with ex ->
        printfn "  FAIL: %s crashed: %s" name (ex.ToString())
        1

[<EntryPoint>]
let main args =
    // test-cps installs the F# pack through Js.Runtime.FSharpRuntimeBuiltins.install (js/); the
    // groups linked here need only the pack itself.
    Js.IR.Backend.install Js.FSharpBackend.Pack.pack
    // The F# runtime builtins without the JS runtime (arrays, ...): NativeBuiltins packs.
    Js.FSharpBackend.NativeRuntime.register ()
    Js.IR.Backend.install Js.NativeHostBackend.Pack.pack
    if args = [| "--ppc-test" |] then
        let a = guard "PpcTests" TestCps.PpcTests.runAll
        let b = guard "PpcEmuTests" TestNative.PpcEmuTests.runAll
        if a + b = 0 then 0 else 1
    elif args = [| "--llvm-test" |] then
        guard "LlvmFrontendTests" TestNative.LlvmFrontendTests.runAll
    elif args = [| "--wave2-cfuzz" |] then
        guard "Wave2CFuzzTests" TestNative.Wave2CFuzzTests.runAll
    elif args = [| "--wave2-fsdiff" |] then
        guard "Wave2FSharpDiffTests" TestNative.Wave2FSharpDiffTests.runAll
    elif args = [| "--wave3" |] then
        let a = guard "Wave3LinearCpsTests" TestCps.Wave3LinearCpsTests.runAll
        let b = guard "Wave3E2ETests" TestNative.Wave3E2ETests.runAll
        if a + b = 0 then 0 else 1
    elif args = [| "--wave4" |] then
        let a = guard "Wave4RegAllocTests" TestCps.Wave4RegAllocTests.runAll
        let b = guard "Wave4AbiRegAllocTests" TestNative.Wave4AbiRegAllocTests.runAll
        if a + b = 0 then 0 else 1
    elif args = [| "--wave5" |] then
        let a = guard "Wave5CoreIselTests" TestCps.Wave5CoreIselTests.runAll
        let b = guard "Wave5E2ETests" TestNative.Wave5E2ETests.runAll
        if a + b = 0 then 0 else 1
    elif args = [| "--wave6" |] then
        guard "Wave6AbiDwarfAtomicsTests" TestNative.Wave6AbiDwarfAtomicsTests.runAll
    elif args = [| "--heavy-llvm" |] then
        guard "HeavyLlvmRegressionTests" TestNative.HeavyLlvmRegressionTests.runAll
    elif args = [| "--spinlock-verify" |] then
        guard "SpinLockVerifyTests" TestNative.SpinLockVerifyTests.runAll
    elif args = [| "--fsm1-test" |] then
        guard "FSharpMetaEmitTests" TestNative.FSharpMetaEmitTests.runAll
    else
        let groups =
            [ "CfgAssemblyTests", TestCps.CfgAssemblyTests.runAll
              "CpsEmitTests", TestCps.CpsEmitTests.runAll
              "StructuredAsmTests", TestCps.StructuredAsmTests.runAll
              "CpsOptimizeTests", TestCps.CpsOptimizeTests.runAll
              "LinearCpsOptimizeTests", TestCps.LinearCpsOptimizeTests.runAll
              "SsaDeadPhiTests", TestCps.SsaDeadPhiTests.runAll
              "DominatorsTests", TestCps.DominatorsTests.runAll
              "ClosureConvertRawFloatTests", TestCps.ClosureConvertRawFloatTests.runAll
              "MasmTests", TestCps.MasmTests.runAll
              "Arm64EncodingTests", TestCps.Arm64EncodingTests.runAll
              "PpcTests", TestCps.PpcTests.runAll
              "GeneralizationTests", TestCps.GeneralizationTests.runAll
              "Wave3LinearCpsTests", TestCps.Wave3LinearCpsTests.runAll
              "Wave4RegAllocTests", TestCps.Wave4RegAllocTests.runAll
              "Wave5CoreIselTests", TestCps.Wave5CoreIselTests.runAll
              "FrontendNativeTests", TestNative.FrontendNativeTests.runAll
              "IntrinsicStubTests", TestNative.IntrinsicStubTests.runAll
              "NoAllocMarkTests", TestNative.NoAllocMarkTests.runAll
              "SpinLockVerifyTests", TestNative.SpinLockVerifyTests.runAll
              "MachineIntrinsicsTests", TestNative.MachineIntrinsicsTests.runAll
              "RawOverlayTests", TestNative.RawOverlayTests.runAll
              "AotFrontDoorTests", TestNative.AotFrontDoorTests.runAll
              "FSharpMetaEmitTests", TestNative.FSharpMetaEmitTests.runAll
              "CryptoPackTests", TestNative.CryptoPackTests.runAll
              "FrontendLanguageTests", TestNative.FrontendLanguageTests.runAll
              "StaticScalarGlobalsTests", TestNative.StaticScalarGlobalsTests.runAll
              "HeapEntryRootsTests", TestNative.HeapEntryRootsTests.runAll
              "SpanMemoryTests", TestNative.SpanMemoryTests.runAll
              "NativeBuiltinsTests", TestNative.NativeBuiltinsTests.runAll
              "NativeHostTests", TestNative.NativeHostTests.runAll
              "PostRaVerifyTests", TestNative.PostRaVerifyTests.runAll
              "PpcEmuTests", TestNative.PpcEmuTests.runAll
              "OsPreludeProbeTests", TestNative.OsPreludeProbeTests.runAll
              "LlvmFrontendTests", TestNative.LlvmFrontendTests.runAll
              "Wave2CFuzzTests", TestNative.Wave2CFuzzTests.runAll
              "Wave2FSharpDiffTests", TestNative.Wave2FSharpDiffTests.runAll
              "Wave3E2ETests", TestNative.Wave3E2ETests.runAll
              "Wave4AbiRegAllocTests", TestNative.Wave4AbiRegAllocTests.runAll
              "Wave5E2ETests", TestNative.Wave5E2ETests.runAll
              "Wave6AbiDwarfAtomicsTests", TestNative.Wave6AbiDwarfAtomicsTests.runAll
              "HeavyLlvmRegressionTests", TestNative.HeavyLlvmRegressionTests.runAll ]
        let failed = groups |> List.filter (fun (name, run) -> guard name run <> 0) |> List.map fst
        if failed.IsEmpty then
            printfn "test-native: ALL %d GROUPS PASSED" groups.Length
            0
        else
            printfn "test-native: FAILED groups: %s" (String.concat ", " failed)
            1
