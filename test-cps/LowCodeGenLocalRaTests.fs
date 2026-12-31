module TestCps.LowCodeGenLocalRaTests

open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.IR.LowIR
open Js.IR.Types
open TestRegs

type private RunResult = {
    Result: int64
    CodeBytes: int
}

let private withEnv name value f =
    let old = System.Environment.GetEnvironmentVariable name
    try
        System.Environment.SetEnvironmentVariable(name, value)
        f()
    finally
        System.Environment.SetEnvironmentVariable(name, old)

let private program main : Program =
    { Functions = []
      Main = main }

let private runLowProgram name prog =
    let jit = Js.Program.ensureJitInitialized()
    let func, codeBytes = Js.Compile.Compile.compileLowProgramForTesting jit prog
    let result = Js.Compile.Compile.runWithHeapNamed ("cps-codegen-" + name) func
    { Result = result
      CodeBytes = codeBytes }

let private compileLowProgramCodeBytes prog =
    let jit = Js.Program.ensureJitInitialized()
    let _, codeBytes = Js.Compile.Compile.compileLowProgramForTesting jit prog
    codeBytes

let private compileLowProgramBytes prog =
    Js.Program.ensureJitInitialized() |> ignore
    let backend = X64Backend() :> IBackend
    Js.IR.LowCodeGen.compileProgramToBytes
        backend
        (Js.Compile.Compile.getBuiltinRegistry())
        prog
        true

let private runLow name localRa main =
    withEnv "JS_CODEGEN_LOCAL_RA" (if localRa then "1" else "0") (fun () ->
        let jit = Js.Program.ensureJitInitialized()
        let func, codeBytes = Js.Compile.Compile.compileLowProgramForTesting jit (program main)
        let result = Js.Compile.Compile.runWithHeapNamed ("cps-local-ra-" + name) func
        { Result = result
          CodeBytes = codeBytes })

let private compileLabels main =
    Js.Program.ensureJitInitialized() |> ignore
    let backend = X64Backend() :> IBackend
    let (_, _, labels) =
        Js.IR.LowCodeGen.compileProgramToBytesWithSites
            backend
            (Js.Compile.Compile.getBuiltinRegistry())
            (program main)
            true
    labels

let private labelSuffixExists suffix (labels: Map<string, int>) =
    labels
    |> Map.exists (fun name _ -> name.EndsWith(suffix, System.StringComparison.Ordinal))

let private require condition message =
    if not condition then failwith message

let private requireEq name expected actual =
    if actual <> expected then
        failwithf "%s: expected %A, got %A" name expected actual

let private containsBytes (needle: byte[]) (haystack: byte[]) =
    haystack
    |> Array.windowed needle.Length
    |> Array.exists ((=) needle)

let private dependentAddChain count =
    let rec go i acc =
        if i = count then
            Return acc
        else
            LetPrim(ri i, LowOp(IAdd W64), [acc; Lit 1L], go (i + 1) (Vreg (ri i)))
    go 0 (Lit 0L)

let private testDependentChainShrinks () =
    let name = "dependent-add-chain"
    let count = 40
    let main = dependentAddChain count
    let withoutRa = runLow (name + "-off") false main
    let withRa = runLow (name + "-on") true main
    requireEq name (int64 count) withoutRa.Result
    requireEq name (int64 count) withRa.Result
    require (withRa.CodeBytes < withoutRa.CodeBytes)
        (sprintf "%s: expected local RA to shrink code, off=%d on=%d" name withoutRa.CodeBytes withRa.CodeBytes)
    printfn
        "  [local-ra] %-34s ok off=%d on=%d saved=%d"
        name
        withoutRa.CodeBytes
        withRa.CodeBytes
        (withoutRa.CodeBytes - withRa.CodeBytes)

let private testSiblingBranchKeepsOuterValue () =
    let name = "sibling-branch-outer-live"
    let thenBranch =
        LetPrim(ri 1, LowOp(IAdd W64), [Vreg (ri 0); Lit 0L],
            LetPrim(ri 2, LowOp(IAdd W64), [Lit 10L; Lit 20L],
                Return(Vreg (ri 1))))
    let main =
        LetPrim(ri 0, LowOp(IAdd W64), [Lit 40L; Lit 2L],
            CaseTaggedBool(Lit Tag.False, thenBranch, Return(Vreg (ri 0))))
    let run = runLow name true main
    requireEq name 42L run.Result
    printfn "  [local-ra] %-34s ok result=%d code=%d" name run.Result run.CodeBytes

let private cmpBranch unsignedCmp cmp left right =
    let op = if unsignedCmp then ICmpU(W64, cmp) else ICmp(W64, cmp)
    LetPrim(ri 0, LowOp op, [Lit left; Lit right],
        CaseRawBool(Vreg (ri 0), Return(Lit 111L), Return(Lit 222L)))

let private cmpBranchWidth width unsignedCmp cmp left right =
    let op = if unsignedCmp then ICmpU(width, cmp) else ICmp(width, cmp)
    LetPrim(ri 0, LowOp op, [Lit left; Lit right],
        CaseRawBool(Vreg (ri 0), Return(Lit 111L), Return(Lit 222L)))

let private cmpBranchLeftLit unsignedCmp cmp left right =
    let op = if unsignedCmp then ICmpU(W64, cmp) else ICmp(W64, cmp)
    LetAtom(ri 1, Lit right,
        LetPrim(ri 0, LowOp op, [Lit left; Vreg (ri 1)],
            CaseRawBool(Vreg (ri 0), Return(Lit 111L), Return(Lit 222L))))

let private testDirectCompareBranchOutcomes () =
    let cases =
        [ "cmp-eq-true", false, Eq, 7L, 7L, 111L
          "cmp-eq-false", false, Eq, 7L, 8L, 222L
          "cmp-lt-true", false, Lt, -2L, 3L, 111L
          "cmp-ge-false", false, Ge, -2L, 3L, 222L
          "ucmp-le-equal", true, Le, -1L, -1L, 111L
          "ucmp-lt-false", true, Lt, -1L, 1L, 222L ]
    for (name, unsignedCmp, cmp, left, right, expected) in cases do
        let run = runLow name true (cmpBranch unsignedCmp cmp left right)
        requireEq name expected run.Result
    let leftLitCases =
        [ "cmp-left-lit-lt-true", false, Lt, 7L, 9L, 111L
          "cmp-left-lit-ge-false", false, Ge, 7L, 9L, 222L
          "ucmp-left-lit-gt-true", true, Gt, -1L, 1L, 111L ]
    for (name, unsignedCmp, cmp, left, right, expected) in leftLitCases do
        let run = runLow name true (cmpBranchLeftLit unsignedCmp cmp left right)
        requireEq name expected run.Result
    printfn
        "  [local-ra] %-34s ok cases=%d"
        "direct-cmp-branch-outcomes"
        (cases.Length + leftLitCases.Length)

let private testDirectCompareBranchW32Outcomes () =
    let cases =
        [ "ucmp32-ge-true", true, Ge, 0xFFFFFFFFL, 0x80000000L, 111L
          "ucmp32-lt-false", true, Lt, 0xFFFFFFFFL, 1L, 222L
          "cmp32-ge-false", false, Ge, 0xFFFFFFFFL, 0L, 222L
          "cmp32-lt-true", false, Lt, 0x80000000L, 0L, 111L ]
    for (name, unsignedCmp, cmp, left, right, expected) in cases do
        let run =
            withEnv "JS_CODEGEN_DIRECT_COMPARE_BRANCH" "1" (fun () ->
                withEnv "JS_CODEGEN_DIRECT_COMPARE_BRANCH_W32" "1" (fun () ->
                    runLow name true (cmpBranchWidth W32 unsignedCmp cmp left right)))
        requireEq name expected run.Result
    printfn
        "  [local-ra] %-34s ok cases=%d"
        "direct-cmp-w32-branch-outcomes"
        cases.Length

let private testCompoundCompare () =
    // Swapping the literal on the left must retain unsigned W32 semantics.
    // The second comparison uses a constant that cannot be sign-extended.
    let branch x y rhs yes no =
        LetAtom(ri 1, Lit x, LetAtom(ri 2, Lit y,
            LetPrim(ri 3, LowOp(ICmpU(W32, Lt)), [Lit 0x80000000L; Vreg (ri 1)],
                LetPrim(ri 4, LowOp(ICmp(W64, Eq)), [rhs; Lit 0x100000001L],
                    LetPrim(ri 5, LowOp(IAnd W32), [Vreg (ri 3); Vreg (ri 4)],
                        CaseRawBool(Vreg (ri 5), yes, no))))))
    for ra in [false; true] do
        for x, y, expected in [0xffffffffL, 0x100000001L, 1L; 0L, 0x100000001L, 0L; 0xffffffffL, 1L, 0L] do
            let code = branch x y (Vreg (ri 2)) (Return(Lit 1L)) (Return(Lit 0L))
            requireEq "compound comparison" expected (runLow "compound" ra code).Result
        let live = branch 0L 0x100000001L (Vreg (ri 2)) (Return(Lit 9L)) (Return(Vreg (ri 4)))
        requireEq "live right predicate" 1L (runLow "compound-live" ra live).Result
        let dependent = branch 0xffffffffL 0L (Vreg (ri 3)) (Return(Lit 9L)) (Return(Lit 3L))
        requireEq "dependent predicate" 3L (runLow "compound-dependent" ra dependent).Result

let private testFusedPredicates () =
    let branch id = CaseRawBool(Vreg (ri id), Return(Lit 1L), Return(Lit 0L))
    let check code expected = requireEq "fused predicate" expected (runLow "fused" true code).Result
    for cmp, expected in [Eq, 1L; Ne, 0L] do
        let main =
            LetJsNewArray(r 0, [Lit 1L],
                LetPrim(ra 1, LowBuiltin "heap_abs_from_ref", [Vreg (r 0)],
                    LetLoad(ri 2, W8, Vreg (ra 1),
                        LetPrim(ri 3, LowOp(ICmp(W32, cmp)), [Vreg (ri 2); Lit 4L], branch 3))))
        check main expected
        requireEq "stack header test" expected (runLow "header" false main).Result
    let liveAddress =
        LetJsNewArray(r 0, [Lit 1L],
            LetPrim(ra 1, LowBuiltin "heap_abs_from_ref", [Vreg (r 0)],
                LetLoad(ri 2, W8, Vreg (ra 1),
                    LetPrim(ri 3, LowOp(ICmp(W32, Eq)), [Vreg (ri 2); Lit 4L],
                        CaseRawBool(Vreg (ri 3), LetLoad(ri 4, W8, Vreg (ra 1), Return(Vreg (ri 4))), Return(Lit 0L))))))
    check liveAddress 4L
    let address = System.Runtime.InteropServices.Marshal.AllocHGlobal 8
    try
        System.Runtime.InteropServices.Marshal.WriteInt64(address, -1L)
        for w, n, expected in [W8, 255L, 1L; W8, -1L, 0L; W16, 65535L, 1L; W32, -1L, 0L; W64, -1L, 1L] do
            check (LetLoad(ri 1, w, Lit(int64 address),
                       LetPrim(ri 2, LowOp(ICmp(W64, Eq)), [Vreg (ri 1); Lit n], branch 2))) expected
    finally
        System.Runtime.InteropServices.Marshal.FreeHGlobal address
    for x, lo, hi, expected in [0L, 1L, 3L, 0L; 1L, 1L, 3L, 1L; 3L, 1L, 3L, 0L;
                               -2L, 1L, 0xffffffffL, 1L; 2L, 2L, 2L, 0L; 5L, 4L, 2L, 0L] do
        check (LetPrim(ri 1, LowOp(ICmpU(W32, Ge)), [Lit x; Lit lo],
                   LetPrim(ri 2, LowOp(ICmpU(W32, Lt)), [Lit x; Lit hi],
                       LetPrim(ri 3, LowOp(IAnd W32), [Vreg (ri 1); Vreg (ri 2)], branch 3)))) expected
    for w, bits, expected in [W32, 0x100000000L, 0L; W64, 0x100000000L, 1L; W64, -1L, 1L] do
        check (LetPrim(ri 1, LowOp(IAnd w), [Lit 0x100000000L; Lit bits],
                   LetPrim(ri 2, LowOp(ICmp(w, Ne)), [Vreg (ri 1); Lit 0L], branch 2))) expected

let private materializedCmp width unsignedCmp cmp left right =
    let op = if unsignedCmp then ICmpU(width, cmp) else ICmp(width, cmp)
    LetAtom(ri 1, Lit right,
        LetPrim(ri 0, LowOp op, [Lit left; Vreg (ri 1)],
            LetPrim(ri 2, LowOp(IAdd W64), [Vreg (ri 0); Lit 10L], Return(Vreg (ri 2)))))

let private testMaterializedUnsignedCompareOutcomes () =
    let cases =
        [ "ucmp32-ge-true", W32, true, Ge, 0xFFFFFFFFL, 0x80000000L, 11L
          "ucmp32-lt-false", W32, true, Lt, 0xFFFFFFFFL, 1L, 10L
          "ucmp32-le-true", W32, true, Le, 0x80000000L, 0xFFFFFFFFL, 11L
          "cmp32-ge-false", W32, false, Ge, 0xFFFFFFFFL, 0L, 10L
          "ucmp64-ge-true", W64, true, Ge, -1L, 0L, 11L
          "ucmp64-lt-false", W64, true, Lt, -1L, 1L, 10L ]
    for (name, width, unsignedCmp, cmp, left, right, expected) in cases do
        let run = runLow name true (materializedCmp width unsignedCmp cmp left right)
        requireEq name expected run.Result
    printfn
        "  [local-ra] %-34s ok cases=%d"
        "materialized-unsigned-cmp"
        cases.Length

let private testDirectCompareBranchShrinks () =
    let name = "direct-cmp-branch-shrinks"
    let direct = cmpBranch false Eq 42L 42L
    let materialized =
        LetPrim(ri 0, LowOp(ICmp(W64, Eq)), [Lit 42L; Lit 42L],
            CaseRawBool(Vreg (ri 0),
                LetPrim(ri 1, LowOp(IAdd W64), [Vreg (ri 0); Lit 110L], Return(Vreg (ri 1))),
                Return(Lit 222L)))
    let directRun =
        withEnv "JS_CODEGEN_DIRECT_COMPARE_BRANCH" "1" (fun () ->
            runLow (name + "-direct") true direct)
    let disabledRun =
        withEnv "JS_CODEGEN_DIRECT_COMPARE_BRANCH" "0" (fun () ->
            runLow (name + "-disabled") true direct)
    let materializedRun = runLow (name + "-materialized") true materialized
    requireEq (name + "-direct") 111L directRun.Result
    requireEq (name + "-disabled") 111L disabledRun.Result
    requireEq (name + "-materialized") 111L materializedRun.Result
    require (directRun.CodeBytes < disabledRun.CodeBytes)
        (sprintf "%s: expected direct branch gate to affect code size, direct=%d disabled=%d" name directRun.CodeBytes disabledRun.CodeBytes)
    require (directRun.CodeBytes < materializedRun.CodeBytes)
        (sprintf "%s: expected direct branch to shrink code, direct=%d materialized=%d" name directRun.CodeBytes materializedRun.CodeBytes)
    printfn
        "  [local-ra] %-34s ok direct=%d disabled=%d materialized=%d saved=%d"
        name
        directRun.CodeBytes
        disabledRun.CodeBytes
        materializedRun.CodeBytes
        (disabledRun.CodeBytes - directRun.CodeBytes)

let private testDirectPrimBranchShrinks () =
    let name = "direct-prim-branch-shrinks"
    let direct =
        LetPrim(r 0, LowJsOp JsStrictEq, [Lit 1L; Lit 1L],
            CaseTaggedBool(Vreg (r 0), Return(Lit 111L), Return(Lit 222L)))
    let falseCase =
        LetPrim(r 0, LowJsOp JsStrictEq, [Lit 1L; Lit 9L],
            CaseTaggedBool(Vreg (r 0), Return(Lit 111L), Return(Lit 222L)))
    let directRun =
        withEnv "JS_CODEGEN_DIRECT_PRIM_BRANCH" "1" (fun () ->
            runLow (name + "-direct") true direct)
    let disabledRun =
        withEnv "JS_CODEGEN_DIRECT_PRIM_BRANCH" "0" (fun () ->
            runLow (name + "-disabled") true direct)
    let falseRun =
        withEnv "JS_CODEGEN_DIRECT_PRIM_BRANCH" "1" (fun () ->
            runLow (name + "-false") true falseCase)
    requireEq (name + "-direct") 111L directRun.Result
    requireEq (name + "-disabled") 111L disabledRun.Result
    requireEq (name + "-false") 222L falseRun.Result
    require (directRun.CodeBytes < disabledRun.CodeBytes)
        (sprintf "%s: expected direct primitive branch gate to affect code size, direct=%d disabled=%d" name directRun.CodeBytes disabledRun.CodeBytes)
    printfn
        "  [local-ra] %-34s ok direct=%d disabled=%d saved=%d"
        name
        directRun.CodeBytes
        disabledRun.CodeBytes
        (disabledRun.CodeBytes - directRun.CodeBytes)

let private shiftImmediateProgram () =
    { Functions = []
      Main =
        LetPrim(ri 0, LowOp(IShl W64), [Lit 7L; Lit 3L],
            LetPrim(ri 1, LowOp(IShr W64), [Vreg (ri 0); Lit 1L],
                LetPrim(ri 2, LowOp(IShrU W64), [Vreg (ri 1); Lit 1L],
                    Return(Vreg (ri 2))))) }

let private aluImmediateProgram () =
    { Functions = []
      Main =
        LetPrim(ri 0, LowOp(IAdd W64), [Lit 10L; Lit 5L],
            LetPrim(ri 1, LowOp(ISub W64), [Vreg (ri 0); Lit 2L],
                LetPrim(ri 2, LowOp(IOr W64), [Vreg (ri 1); Lit 1L],
                    LetPrim(ri 3, LowOp(IAnd W64), [Vreg (ri 2); Lit 15L],
                        Return(Vreg (ri 3)))))) }

let private testLiteralShiftsUseImmediateEncoding () =
    let name = "literal-shifts-use-imm"
    let prog = shiftImmediateProgram ()
    let run = runLowProgram name prog
    let code = compileLowProgramBytes prog
    requireEq name 14L run.Result
    // Encoding checks: x64 only.
    if Js.Asm.Target.current = Js.Asm.Target.X64 then
        require
            (containsBytes [| 0x48uy; 0xC1uy; 0xE0uy; 0x03uy |] code)
            (sprintf "%s: expected SHL r64, imm8 encoding" name)
        require
            (containsBytes [| 0x48uy; 0xC1uy; 0xF8uy; 0x01uy |] code)
            (sprintf "%s: expected SAR r64, imm8 encoding" name)
        require
            (containsBytes [| 0x48uy; 0xC1uy; 0xE8uy; 0x01uy |] code)
            (sprintf "%s: expected SHR r64, imm8 encoding" name)
    printfn
        "  [local-ra] %-34s ok result=%d code=%d"
        name
        run.Result
        run.CodeBytes

let private testLiteralAluUsesImmediateEncoding () =
    let name = "literal-alu-use-imm"
    let prog = aluImmediateProgram ()
    let run = runLowProgram name prog
    let code = compileLowProgramBytes prog
    requireEq name 13L run.Result
    // Encoding checks: x64 only.
    if Js.Asm.Target.current = Js.Asm.Target.X64 then
        require
            (containsBytes [| 0x48uy; 0x83uy; 0xC0uy; 0x05uy |] code)
            (sprintf "%s: expected ADD r64, imm8 encoding" name)
        require
            (containsBytes [| 0x48uy; 0x83uy; 0xE8uy; 0x02uy |] code)
            (sprintf "%s: expected SUB r64, imm8 encoding" name)
        require
            (containsBytes [| 0x48uy; 0x83uy; 0xC8uy; 0x01uy |] code)
            (sprintf "%s: expected OR r64, imm8 encoding" name)
        require
            (containsBytes [| 0x48uy; 0x83uy; 0xE0uy; 0x0Fuy |] code)
            (sprintf "%s: expected AND r64, imm8 encoding" name)
    printfn
        "  [local-ra] %-34s ok result=%d code=%d"
        name
        run.Result
        run.CodeBytes

let private testW32LiteralArithmetic () =
    let cases =
        [ "add-wrap", IAdd W32, 0xFFFFFFFFL, 1L, false, 0L
          "add-negative-left", IAdd W32, 3L, -128L, true, 0xFFFFFF83L
          "add-high-literal", IAdd W32, 2L, 0x1000000FFL, false, 257L
          "sub-negative", ISub W32, 1L, -129L, false, 130L
          "sub-left", ISub W32, 3L, 10L, true, 7L
          "mul-wrap", IMul W32, 0x80000001L, 3L, true, 0x80000003L
          "mul-negative", IMul W32, 3L, -129L, false, 0xFFFFFE7DL
          "and-255", IAnd W32, 0x12345678L, 255L, true, 0x78L
          "or-negative", IOr W32, 0x100L, -128L, false, 0xFFFFFF80L
          "xor-128", IXor W32, 0xFFFFFFFFL, 128L, true, 0xFFFFFF7FL
          "zero-clears-upper", IOr W32, -1L, 0L, false, 0xFFFFFFFFL ]
    for name, op, input, literal, literalFirst, expected in cases do
        let args =
            if literalFirst then [Lit literal; Vreg (ri 0)]
            else [Vreg (ri 0); Lit literal]
        let main = LetAtom(ri 0, Lit input, LetPrim(ri 1, LowOp op, args, Return(Vreg (ri 1))))
        for localRa in [false; true] do
            requireEq name expected (runLow name localRa main).Result
    let codeFor op literal =
        program (LetAtom(ri 0, Lit 42L,
                    LetPrim(ri 1, LowOp op, [Vreg (ri 0); Lit literal], Return(Vreg (ri 1)))))
        |> compileLowProgramBytes
    // Encoding checks: x64 only.
    if Js.Asm.Target.current = Js.Asm.Target.X64 then
        require (containsBytes [| 0x83uy; 0xC0uy; 0x80uy |] (codeFor (IAdd W32) -128L)) "add32: expected sign-extended imm8"
        // and eax, 255: the accumulator short form (25 id) or the general 81 /4 id.
        let and255 = codeFor (IAnd W32) 255L
        require (containsBytes [| 0x25uy; 0xFFuy; 0uy; 0uy; 0uy |] and255 || containsBytes [| 0x81uy; 0xE0uy; 0xFFuy; 0uy; 0uy; 0uy |] and255)
            "and32: expected a 32-bit and with imm32 255"
        require (containsBytes [| 0x6Buy; 0xC0uy; 0xFDuy |] (codeFor (IMul W32) -3L)) "imul32: expected sign-extended imm8"
    printfn "  [local-ra] %-34s ok cases=%d" "w32-literal-arithmetic" cases.Length

let private signExtend32Atom next atom cont =
    LetPrim(ri next, LowOp(IShl W64), [atom; Lit 32L],
        LetPrim(ri (next + 1), LowOp(IShr W64), [Vreg (ri next); Lit 32L],
            cont (Vreg (ri (next + 1)))))

let private testInt32DivRemUsesSigned32BitSequence () =
    let name = "int32-div-rem-signed"
    let prog =
        program (
            LetPrim(ri 0, LowOp(IDiv W32), [Lit -7L; Lit 2L],
                LetPrim(ri 1, LowOp(IRem W32), [Lit -7L; Lit 2L],
                    signExtend32Atom 2 (Vreg (ri 0)) (fun divValue ->
                        signExtend32Atom 4 (Vreg (ri 1)) (fun remValue ->
                            LetPrim(ri 6, LowOp(IMul W64), [divValue; Lit 10L],
                                LetPrim(ri 7, LowOp(IAdd W64), [Vreg (ri 6); remValue],
                                    Return(Vreg (ri 7)))))))))
    let run = runLowProgram name prog
    requireEq name -31L run.Result
    printfn
        "  [local-ra] %-34s ok result=%d code=%d"
        name
        run.Result
        run.CodeBytes

let private testUnreferencedMultiLabelEntryInlines () =
    let name = "unreferenced-multilabel-entry-inlines"
    let main =
        LetAtom(ri 10, Lit 40L,
            LetAtom(ri 11, Lit 2L,
                MultiLabel [
                    ("__body_entry", [],
                        LetAtom(ri 0, Vreg (ri 10),
                            LetAtom(ri 1, Vreg (ri 11),
                                Goto "join_entry")))
                    ("join_entry", rs [0; 1],
                        LetPrim(ri 2, LowOp(IAdd W64), [Vreg (ri 0); Vreg (ri 1)],
                            Return(Vreg (ri 2))))
                ]))
    let inlined =
        withEnv "JS_CODEGEN_INLINE_MULTILABEL_ENTRY" "1" (fun () ->
            runLow (name + "-on") true main)
    let disabled =
        withEnv "JS_CODEGEN_INLINE_MULTILABEL_ENTRY" "0" (fun () ->
            runLow (name + "-off") true main)
    requireEq (name + "-on") 42L inlined.Result
    requireEq (name + "-off") 42L disabled.Result
    let onLabels =
        withEnv "JS_CODEGEN_INLINE_MULTILABEL_ENTRY" "1" (fun () ->
            compileLabels main)
    let offLabels =
        withEnv "JS_CODEGEN_INLINE_MULTILABEL_ENTRY" "0" (fun () ->
            compileLabels main)
    require (not (labelSuffixExists "__body_entry" onLabels))
        (sprintf "%s: expected gate-on codegen to omit unreferenced __body_entry label" name)
    require (labelSuffixExists "__body_entry" offLabels)
        (sprintf "%s: expected gate-off codegen to keep __body_entry label" name)
    printfn
        "  [local-ra] %-34s ok on=%d off=%d labels=%d/%d"
        name
        inlined.CodeBytes
        disabled.CodeBytes
        onLabels.Count
        offLabels.Count

let private testParallelJumpMoves () =
    let v i = Vreg (ri i)
    let refReg i = VReg.stated i ValueKind.Ref
    let cases =
        [ "identities", [ri 0; ri 1], [v 0; v 1], 0
          "chain-and-fanout", List.init 5 ri, [Lit 13L; v 0; v 1; v 1; v 5], 5
          "cycle-with-reader", List.init 3 ri, [v 1; v 0; v 1], 3
          "identity-and-swap", List.init 3 ri, [v 0; v 2; v 1], 3
          "disjoint-typed-cycles", [ra 0; ra 1; ra 2; refReg 3; refReg 4],
              [Vreg (ra 2); Vreg (ra 0); Vreg (ra 1); Vreg (refReg 4); Vreg (refReg 3)], 7 ]
    for name, dests, args, expectedMoves in cases do
        // Include a parameter absent from the swapped operands; scratch ids must not
        // collide with the caller's registers even when the body doesn't mention them.
        let pars = dests @ [ri dests.Length]
        let fn =
            { Name = name; Params = pars; ThisParam = false; EnvParam = false; DirectCallAbi = false
              Body = MultiLabel ["entry", [], GotoArgs("join", args); "join", dests, Return(Lit 0L)] }
        let body = (lowerProgramGotoArgsToAssignments { Functions = [fn]; Main = Return(Lit 0L) }).Functions.Head.Body
        requireEq name [] (verifyKinds name pars body)
        let initial = pars |> List.map (fun r -> r, 100L + int64 r.Id) |> Map.ofList
        let value state = function Lit n -> n | Vreg r -> Map.find r state
        let rec execute state copies = function
            | LetAtom(dst, src, rest) ->
                if not (List.contains dst dests) then
                    require (not (List.contains dst pars)) (name + ": clobbers unused function parameter")
                    match src with
                    | Vreg v -> requireEq name (v.Kind, v.Source) (dst.Kind, dst.Source)
                    | Lit _ -> failwith (name + ": unexpected literal temporary")
                execute (Map.add dst (value state src) state) (copies + 1) rest
            | Goto "join" ->
                requireEq name (List.map (value initial) args) (dests |> List.map (fun r -> Map.find r state))
                requireEq name expectedMoves copies
            | other -> failwithf "%s: unexpected transfer %A" name other
        match body with
        | MultiLabel (("entry", [], edge) :: _) -> execute initial 0 edge
        | _ -> failwithf "%s: missing entry" name

    // Exercise the actual post-allocation code as well: a swap must work in the
    // presence of an untouched parameter on the same edge.
    let fixture edge =
        let result =
            LetPrim(ri 7, LowOp(IMul W64), [v 0; Lit 100L],
                LetPrim(ri 8, LowOp(IMul W64), [v 1; Lit 10L],
                    LetPrim(ri 9, LowOp(IAdd W64), [v 7; v 8],
                        LetPrim(ri 10, LowOp(IAdd W64), [v 9; v 2], Return(v 10)))))
        LetAtom(ri 0, Lit 1L, LetAtom(ri 1, Lit 2L, LetAtom(ri 2, Lit 3L,
            MultiLabel ["entry", [], edge; "join", List.init 3 ri, result])))
    let staged =
        LetAtom(ri 11, v 0, LetAtom(ri 12, v 2, LetAtom(ri 13, v 1,
            LetAtom(ri 0, v 11, LetAtom(ri 1, v 12, LetAtom(ri 2, v 13, Goto "join"))))))
    let compact = runLow "phi-swap" true (fixture (GotoArgs("join", [v 0; v 2; v 1])))
    let control = runLow "phi-swap-staged" true (fixture staged)
    requireEq "phi-swap" 132L compact.Result
    requireEq "phi-swap-staged" 132L control.Result
    printfn "  [local-ra] phi-swap code bytes: compact=%d staged=%d" compact.CodeBytes control.CodeBytes

let private directHelperProgram () =
    { Functions =
        [{ Name = "addOne"
           Params = List.init 1 ri
           ThisParam = false
           EnvParam = false
           DirectCallAbi = true
           Body = LetPrim(ri 1, LowOp(IAdd W64), [Vreg (ri 0); Lit 1L], Return(Vreg (ri 1))) }]
      Main = Call(ri 0, "addOne", [Lit 41L], Return(Vreg (ri 0))) }

let private weightedSixParamBody () =
    let terms =
        [ 0, 1L
          1, 10L
          2, 100L
          3, 1000L
          4, 10000L
          5, 100000L ]
    let rec build next temp terms =
        match terms with
        | [] -> Return temp
        | (param, scale) :: rest ->
            LetPrim(ri next, LowOp(IMul W64), [Vreg (ri param); Lit scale],
                LetPrim(ri (next + 1), LowOp(IAdd W64), [temp; Vreg (ri next)],
                    build (next + 2) (Vreg (ri (next + 1))) rest))
    build 6 (Lit 0L) terms

let private directSixArgProgram () =
    let main =
        [ 0, 1L
          1, 2L
          2, 3L
          3, 4L
          4, 5L
          5, 6L ]
        |> List.foldBack
            (fun (vr, value) body -> LetAtom(ri vr, Lit value, body))
            <| Call(ri 20, "mixSix", [Vreg (ri 3); Vreg (ri 1); Vreg (ri 2); Vreg (ri 4); Vreg (ri 5); Vreg (ri 0)],
                Return(Vreg (ri 20)))
    { Functions =
        [{ Name = "mixSix"
           Params = List.init 6 ri
           ThisParam = false
           EnvParam = false
           DirectCallAbi = true
           Body = weightedSixParamBody () }]
      Main = main }

let private testExnChainSlotPrunedForNoCatchHelpers () =
    let name = "exn-chain-slot-pruned"
    let enabled =
        withEnv "JS_CODEGEN_PRUNE_EXN_CHAIN_SLOT" "1" (fun () ->
            runLowProgram (name + "-on") (directHelperProgram ()))
    let disabled =
        withEnv "JS_CODEGEN_PRUNE_EXN_CHAIN_SLOT" "0" (fun () ->
            runLowProgram (name + "-off") (directHelperProgram ()))
    requireEq (name + "-on") 42L enabled.Result
    requireEq (name + "-off") 42L disabled.Result
    require (enabled.CodeBytes < disabled.CodeBytes)
        (sprintf "%s: expected exn-chain slot pruning to shrink code, on=%d off=%d" name enabled.CodeBytes disabled.CodeBytes)
    printfn
        "  [local-ra] %-34s ok on=%d off=%d saved=%d"
        name
        enabled.CodeBytes
        disabled.CodeBytes
        (disabled.CodeBytes - enabled.CodeBytes)

let private testDirectCallRegisterArgsOptIn () =
    let name = "direct-call-register-args"
    let stackAbi =
        withEnv "JS_CODEGEN_DIRECT_CALL_REG_ARGS" "0" (fun () ->
            runLowProgram (name + "-stack") (directHelperProgram ()))
    let regAbi =
        withEnv "JS_CODEGEN_DIRECT_CALL_REG_ARGS" "1" (fun () ->
            runLowProgram (name + "-regs") (directHelperProgram ()))
    requireEq (name + "-stack") 42L stackAbi.Result
    requireEq (name + "-regs") 42L regAbi.Result
    require (regAbi.CodeBytes < stackAbi.CodeBytes)
        (sprintf "%s: expected register args to shrink code, regs=%d stack=%d" name regAbi.CodeBytes stackAbi.CodeBytes)
    printfn
        "  [local-ra] %-34s ok regs=%d stack=%d saved=%d"
        name
        regAbi.CodeBytes
        stackAbi.CodeBytes
        (stackAbi.CodeBytes - regAbi.CodeBytes)

let private testDirectCallRegisterArgsMultiArgMove () =
    let name = "direct-call-register-args-multi"
    let expected = 165324L
    let stackAbi =
        withEnv "JS_CODEGEN_DIRECT_CALL_REG_ARGS" "0" (fun () ->
            runLowProgram (name + "-stack") (directSixArgProgram ()))
    let regAbi =
        withEnv "JS_CODEGEN_DIRECT_CALL_REG_ARGS" "1" (fun () ->
            runLowProgram (name + "-regs") (directSixArgProgram ()))
    requireEq (name + "-stack") expected stackAbi.Result
    requireEq (name + "-regs") expected regAbi.Result
    printfn
        "  [local-ra] %-34s ok regs=%d stack=%d delta=%d"
        name
        regAbi.CodeBytes
        stackAbi.CodeBytes
        (stackAbi.CodeBytes - regAbi.CodeBytes)

let private callerSaveProgram () =
    { Functions =
        [{ Name = "addOne"
           Params = List.init 1 ri
           ThisParam = false
           EnvParam = false
           DirectCallAbi = true
           Body = LetPrim(ri 1, LowOp(IAdd W64), [Vreg (ri 0); Lit 1L], Return(Vreg (ri 1))) }]
      Main =
        LetPrim(ri 10, LowOp(IAdd W64), [Lit 100L; Lit 1L],
            LetPrim(ri 11, LowOp(IAdd W64), [Lit 200L; Lit 2L],
                LetPrim(ri 12, LowOp(IAdd W64), [Lit 300L; Lit 3L],
                    Call(ri 0, "addOne", [Lit 41L],
                        LetPrim(ri 13, LowOp(IAdd W64), [Vreg (ri 0); Vreg (ri 10)],
                            Return(Vreg (ri 13))))))) }

let private testCallResultHomes () =
    let helper = directHelperProgram ()
    // A dead return value must not make the call disappear. Keep a live
    // alias of a dying operand over two calls and consume the final result
    // as the rhs of a noncommutative operation (not an R0-forwarding case).
    let main =
        LetAtom(ri 0, Lit 50L,
            LetAtom(ri 1, Vreg (ri 0),
                LetPrim(ri 2, LowOp(ISub W64), [Vreg (ri 0); Lit 10L],
                    Call(ri 3, "addOne", [Vreg (ri 1)],
                        Call(ri 4, "addOne", [Vreg (ri 2)],
                            LetPrim(ri 5, LowOp(ISub W64), [Vreg (ri 1); Vreg (ri 4)],
                                Return(Vreg (ri 5))))))))
    let run localRa =
        withEnv "JS_CODEGEN_LOCAL_RA" localRa (fun () ->
            runLowProgram "call-result-homes" { helper with Main = main })
    let optimized, baseline = run "1", run "0"
    requireEq "call-result-homes" 9L optimized.Result
    requireEq "call-result-homes-baseline" 9L baseline.Result
    require (optimized.CodeBytes < baseline.CodeBytes) "call result forwarding did not reduce code size"

[<System.Runtime.InteropServices.UnmanagedFunctionPointer(System.Runtime.InteropServices.CallingConvention.Cdecl)>]
type private NativeSix = delegate of int64 * int64 * int64 * int64 * int64 * int64 -> int64

let private testNativeRegisterCycles () =
    // On SysV/AAPCS this transfer contains two independent register swaps.
    // On Win64 the last two arguments are stack-passed above shadow space.
    let callback = NativeSix(fun a b c d e f ->
        a + 10L * b + 100L * c + 1000L * d + 10000L * e + 100000L * f)
    let addr = int64 (System.Runtime.InteropServices.Marshal.GetFunctionPointerForDelegate callback)
    let args = [0; 1; 2; 3; 5; 4] |> List.map (ri >> Vreg)
    let call = CallDirect(ri 6, addr, args, Return(Vreg (ri 6)))
    let main =
        [0 .. 5]
        |> List.foldBack (fun i rest -> LetAtom(ri i, Lit (int64 (i + 1)), rest)) <| call
    let result = runLow "native-register-cycles" true main
    System.GC.KeepAlive callback
    requireEq "native-register-cycles" 564321L result.Result

let private testIndirectTargetAndPoll () =
    // Zero stack arguments (no reservation) and a mix of literal, register
    // and spilled arguments. A pending check cannot destroy the target.
    for count in [0; 1; 10] do
        let rec sum i acc =
            if i = count then Return acc
            else
                let next = ri (count + i)
                LetPrim(next, LowOp(IAdd W64), [acc; Vreg (ri i)], sum (i + 1) (Vreg next))
        let fn =
            { Name = "indirectSum"
              Params = List.init count ri
              ThisParam = false
              EnvParam = false
              DirectCallAbi = true
              Body = sum 0 (Lit 42L) }
        let args = List.init count (fun i -> if i = 0 then Lit 1L else Vreg (ri i))
        let call =
            LetFuncAddr(ra 20, fn.Name,
                LetPrim(ri 21, LowBuiltin "__rbt_preempt_poll", [],
                    CallIndirect(ri 22, Vreg (ra 20), args, Return(Vreg (ri 22)))))
        let main =
            [1 .. count - 1]
            |> List.foldBack (fun i rest -> LetAtom(ri i, Lit (int64 (i + 1)), rest)) <| call
        let name = sprintf "indirect-after-poll-%d" count
        let result = runLowProgram name { Functions = [fn]; Main = main }
        requireEq name (42L + int64 (count * (count + 1) / 2)) result.Result
    let livePoll = LetPrim(ri 0, LowBuiltin "__rbt_preempt_poll", [], Return(Vreg (ri 0)))
    requireEq "live-poll-result" 0L (runLow "live-poll-result" true livePoll).Result

let private testLiveCallerSavesDefaultOn () =
    let name = "live-caller-saves-default-on"
    let defaultRun =
        withEnv "JS_CODEGEN_LIVE_CALLER_SAVES" null (fun () ->
            runLowProgram (name + "-default") (callerSaveProgram ()))
    let disabled =
        withEnv "JS_CODEGEN_LIVE_CALLER_SAVES" "0" (fun () ->
            runLowProgram (name + "-off") (callerSaveProgram ()))
    requireEq (name + "-default") 143L defaultRun.Result
    requireEq (name + "-off") 143L disabled.Result
    require (defaultRun.CodeBytes < disabled.CodeBytes)
        (sprintf "%s: expected live caller-save pruning to shrink code, default=%d off=%d" name defaultRun.CodeBytes disabled.CodeBytes)
    printfn
        "  [local-ra] %-34s ok default=%d off=%d saved=%d"
        name
        defaultRun.CodeBytes
        disabled.CodeBytes
        (disabled.CodeBytes - defaultRun.CodeBytes)

let private catchProgram () =
    { Functions = []
      Main =
        PushCatch(
            "handler",
            MultiLabel [
                ("entry", [], ThrowWithUnwind(Lit 0L, Lit 42L))
                ("handler", [], LetPrim(r 0, LowBuiltin "load_exn_value", [], Return(Vreg (r 0))))
            ]) }

let private testExnChainSlotKeptForCatchCode () =
    let name = "exn-chain-slot-kept-for-catch"
    let enabled =
        withEnv "JS_CODEGEN_PRUNE_EXN_CHAIN_SLOT" "1" (fun () ->
            compileLowProgramCodeBytes (catchProgram ()))
    let disabled =
        withEnv "JS_CODEGEN_PRUNE_EXN_CHAIN_SLOT" "0" (fun () ->
            compileLowProgramCodeBytes (catchProgram ()))
    requireEq name disabled enabled
    printfn
        "  [local-ra] %-34s ok code=%d"
        name
        enabled

let private asciiPredicateBranchProgram ch =
    { Functions = []
      Main =
        LetPrim(
            ri 0,
            LowBuiltin "fsharp_char_is_digit_ascii",
            [Lit(int64 (int ch))],
            CaseRawBool(Vreg (ri 0), Return(Lit 11L), Return(Lit 22L))) }

let private testAsciiPredicateBranchShrinks () =
    let name = "ascii-predicate-branch"
    let enabledTrue =
        withEnv "JS_CODEGEN_ASCII_PRED_BRANCH" "1" (fun () ->
            runLowProgram (name + "-on-true") (asciiPredicateBranchProgram '7'))
    let enabledFalse =
        withEnv "JS_CODEGEN_ASCII_PRED_BRANCH" "1" (fun () ->
            runLowProgram (name + "-on-false") (asciiPredicateBranchProgram 'x'))
    let disabled =
        withEnv "JS_CODEGEN_ASCII_PRED_BRANCH" "0" (fun () ->
            runLowProgram (name + "-off") (asciiPredicateBranchProgram '7'))
    requireEq (name + "-true") 11L enabledTrue.Result
    requireEq (name + "-false") 22L enabledFalse.Result
    requireEq (name + "-off") 11L disabled.Result
    require (enabledTrue.CodeBytes < disabled.CodeBytes)
        (sprintf "%s: expected direct ASCII predicate branch to shrink code, on=%d off=%d" name enabledTrue.CodeBytes disabled.CodeBytes)
    printfn
        "  [local-ra] %-34s ok on=%d off=%d saved=%d"
        name
        enabledTrue.CodeBytes
        disabled.CodeBytes
        (disabled.CodeBytes - enabledTrue.CodeBytes)

let private taggedJsFalseBranchProgram () =
    { Functions = []
      Main =
        LetAtom(
            r 0,
            Lit 4L,
            CaseTaggedBool(Vreg (r 0), Return(Lit 111L), Return(Lit 222L))) }

let private testTaggedJsFalseKeepsGenericTruthiness () =
    let name = "tagged-js-false-branch"
    let enabled = runLowProgram name (taggedJsFalseBranchProgram ())
    requireEq name 222L enabled.Result
    printfn
        "  [local-ra] %-34s ok code=%d"
        name
        enabled.CodeBytes

let private stringPredicateBranchProgram () =
    Js.Program.ensureJitInitialized() |> ignore
    let valueBits = int64 (Js.Runtime.Heap.get().AllocPermanentStringValue("rgb(12)").Bits)
    let literal = "rgb("
    let literalArgs =
        Lit valueBits
        :: Lit (int64 literal.Length)
        :: (literal |> Seq.map (fun ch -> Lit (int64 (int ch))) |> Seq.toList)
    { Functions = []
      Main =
        LetPrim(
            ri 0,
            LowBuiltin "fsharp_string_starts_with_lit",
            literalArgs,
            CaseRawBool(Vreg (ri 0), Return(Lit 111L), Return(Lit 222L))) }

let private testStringPredicateRaxBoolBranchShrinks () =
    let name = "string-predicate-rax-bool"
    let enabled =
        withEnv "JS_CODEGEN_DIRECT_PRIM_BRANCH" "1" (fun () ->
            runLowProgram (name + "-on") (stringPredicateBranchProgram ()))
    let disabled =
        withEnv "JS_CODEGEN_DIRECT_PRIM_BRANCH" "0" (fun () ->
            runLowProgram (name + "-off") (stringPredicateBranchProgram ()))
    requireEq (name + "-on") 111L enabled.Result
    requireEq (name + "-off") 111L disabled.Result
    // Absolute budget in x64 bytes; every target checks on < off below.
    if Js.Asm.Target.current = Js.Asm.Target.X64 then
        require (enabled.CodeBytes <= 245)
            (sprintf "%s: expected direct string-literal predicate branch, got code=%d" name enabled.CodeBytes)
    require (enabled.CodeBytes < disabled.CodeBytes)
        (sprintf "%s: expected string predicate raw-bool RAX branch to shrink code, on=%d off=%d" name enabled.CodeBytes disabled.CodeBytes)
    printfn
        "  [local-ra] %-34s ok on=%d off=%d saved=%d"
        name
        enabled.CodeBytes
        disabled.CodeBytes
        (disabled.CodeBytes - enabled.CodeBytes)

let private testColoredJoinSpills () =
    let name = "colored-join-spills"
    let width, count = 12, 96
    let label i = sprintf "block_%d" i
    let ps i = List.init width (fun j -> ri (i * width + j))
    let last = ps (count - 1)
    let turn = ri 2000
    let fromReg = List.map Vreg
    let rotate = function (x :: xs) -> xs @ [x] | [] -> []
    let smi n = (n <<< 3) ||| 1L
    let rootInReg, rootInStack = r 2001, r 2002
    let yieldResult =
        let mutable result = Return(Vreg (ri (3012 + width)))
        for i = width - 1 downto 0 do
            result <- LetPrim(ri (3100 + i), LowOp(IMul W64), [Vreg (ri (3012 + i)); Lit 3L],
                        LetPrim(ri (3013 + i), LowOp(IAdd W64), [Vreg (ri (3100 + i)); Vreg last.[i]], result))
        // Force a moving collection; both the rooted register's home and
        // the spilled root itself must remain outside the overlaid slots.
        LetAllocPtr(ra 3000,
            LetPrim(ra 3001, LowBuiltin "CtxPtr", [],
                LetPtrAdd(ra 3002, Vreg (ra 3001), Lit Js.Runtime.Context.ContextOffsets.AllocEnd,
                    Store(W64, Vreg (ra 3002), Vreg (ra 3000),
                        LetJsNewArray(r 3003, [Lit (smi 1L)],
                            LetPrim(r 3004, LowBuiltin "arr_get_index", [Vreg rootInReg; Lit 0L],
                                LetPrim(r 3005, LowBuiltin "arr_get_index", [Vreg rootInStack; Lit 0L],
                                    LetPrim(ri 3011, LowOp(IAdd W64), [Vreg (r 3004); Vreg (r 3005)],
                                        LetPrim(ri 3012, LowOp(IAdd W64), [Vreg (ri 3011); Vreg (ri 2003)], result)))))))))
    // The two live arrays must survive both the short-lived tagged spills
    // and the collection in consume. Each temporary feeds the next allocation.
    let mutable churn = GotoArgs(label 0, List.init width (fun j -> Lit (int64 j + 1L)))
    for i = 95 downto 0 do
        let item = if i = 0 then Vreg rootInStack else Vreg (r (4000 + i - 1))
        churn <- LetJsNewArray(r (4000 + i), [item], churn)
    let blocks =
        [ yield ("start", [], LetJsNewArray(rootInStack, [Lit (smi 23L)], churn))
          // Emit the consumer before its predecessor: its safepoints and
          // loads still need the exact home the producer will assign.
          yield "consume", [], yieldResult
          for i = 0 to count - 2 do
              let args = rotate (fromReg (ps i))
              yield label i, ps i, GotoArgs(label (i + 1), if i = count - 2 then args @ [Lit 1L] else args)
          // Self edge: all sources are also destinations, so a sequential
          // assignment without independent staging slots corrupts the cycle.
          yield label (count - 1), last @ [turn],
                CaseRawBool(Vreg turn,
                    GotoArgs(label (count - 1), rotate (fromReg last) @ [Lit 0L]),
                    Call(ri 2003, "mixSix", List.init 6 (fun _ -> Lit 1L), Goto "consume")) ]
    let prog =
        { (directSixArgProgram ()) with
            Main = LetJsNewArray(rootInReg, [Lit (smi 21L)], MultiLabel blocks) }
    // Exactly 96 rotations of 12 distinct values returns them to input order.
    let expected = List.fold (fun acc j -> acc * 3L + j) (smi 21L + smi 23L + 111111L) [1L .. int64 width]
    let jit = Js.Program.ensureJitInitialized()
    let run, gcDelta =
        let func, _ = Js.Compile.Compile.compileLowProgramForTesting jit prog
        let before = Js.Runtime.Builtins.gcMinorCount()
        let result = Js.Compile.Compile.runWithHeapNamed name func
        result, Js.Runtime.Builtins.gcMinorCount() - before
    requireEq name expected run
    require (gcDelta > 0L) (sprintf "%s: expected a collection" name)
    let mutable largest = 0
    Js.IR.LowCodeGen.compileProgramToBytesWithSitesAndFrameSizes
        (X64Backend() :> IBackend) (Js.Compile.Compile.getBuiltinRegistry()) prog true
        (ValueSome (fun size -> largest <- max largest size)) |> ignore
    require (largest <= 512) (sprintf "%s: disjoint parameters reserved a %d-byte frame" name largest)
    printfn "  [local-ra] %-34s ok frame=%d gc=%d" name largest gcDelta

let private testColoredCatchSpills () =
    let name = "colored-catch-spills"
    // 72 simultaneous values exercise more than one 64-color window. Only
    // the handler reads the outer value; the throw may not reuse its home.
    let mutable body = ThrowWithUnwind(Lit 0L, Vreg (ri 999))
    for batch = 3 downto 0 do
        let first = 32 + batch * 160
        for j = 71 downto 0 do
            body <- LetPrim(ri 999, LowOp(IAdd W64), [Vreg (ri 999); Vreg (ri (first + j))], body)
        for j = 71 downto 0 do
            body <- LetPrim(ri (first + 80 + j), LowOp(IAdd W64), [Lit 0L; Lit 8L],
                        LetAtom(ri (first + j), Vreg (ri (first + 80 + j)), body))
    let handler =
        LetPrim(r 1000, LowBuiltin "load_exn_value", [],
            LetPrim(ri 1001, LowOp(IAdd W64), [Vreg (r 1000); Vreg (ri 7)], Return(Vreg (ri 1001))))
    body <- PushCatch("caught", MultiLabel [
        "entry", [], LetAtom(ri 999, Lit 1L, body)
        "caught", [], handler ])
    for i = 7 downto 0 do body <- LetAtom(ri i, Lit (int64 i), body)
    let run = runLow name true body
    requireEq name (1L + 4L * 72L * 8L + 7L) run.Result
    printfn "  [local-ra] %-34s ok result=%d" name run.Result

// A join can be entered with RAX holding the branch's unrelated computation;
// the value in its frame home must still be reloaded at the join.
let private testSpillReloadAtJoin () =
    for localRa in [false; true] do
        for (condition, expected) in [0L, 72L; 1L, 52L] do
            let main =
                MultiLabel [
                    "entry", [],
                        CaseRawBool(Lit condition, Goto "left", Goto "right")
                    "left", [],
                        LetAtom(ri 10, Lit 50L,
                            LetPrim(ri 11, LowOp(IAdd W64), [Lit 900L; Lit 1L],
                                GotoArgs("join", [Vreg (ri 10)])))
                    "right", [],
                        LetAtom(ri 12, Lit 70L,
                            LetPrim(ri 13, LowOp(IAdd W64), [Lit 800L; Lit 1L],
                                GotoArgs("join", [Vreg (ri 12)])))
                    "join", [ri 20],
                        LetPrim(ri 21, LowOp(IAdd W64), [Vreg (ri 20); Lit 2L],
                            Return(Vreg (ri 21)))
                ]
            let result = runLow "spill-reload-join" localRa main
            requireEq "spill-reload-join" expected result.Result

// The callee overwrites the result register while the caller's spilled value
// stays live across the call.
let private testSpillReloadAfterCall () =
    let main =
        LetAtom(ri 10, Lit 40L,
            Call(ri 11, "addOne", [Lit 100L],
                LetPrim(ri 12, LowOp(IAdd W64), [Vreg (ri 10); Vreg (ri 11)],
                    Return(Vreg (ri 12)))))
    for localRa in [false; true] do
        let result =
            withEnv "JS_CODEGEN_LOCAL_RA" (if localRa then "1" else "0") (fun () ->
                runLowProgram "spill-reload-call" { (directHelperProgram ()) with Main = main })
        requireEq "spill-reload-call" 141L result.Result

// Keep the allocatable bank (8 GPRs after freeing R3/RBX) occupied. Each subtraction writes R0 but
// preserves the spilled RHS in R1; switching RHS must kill that fact.
let private testSpilledOperandRuns () =
    let build inputs =
        let rec fold next acc = function
            | [] -> Return acc
            | i :: rest ->
                let op = if i < 8 then IAdd W64 else ISub W64
                LetPrim(ri next, LowOp op, [acc; Vreg (ri i)],
                    fold (next + 1) (Vreg (ri next)) rest)
        let body = fold 11 (Vreg (ri 8)) (inputs @ [0 .. 7])
        [1L .. 8L] @ [96L; 7L; 11L]
        |> List.indexed
        |> List.foldBack (fun (i, n) tail -> LetAtom(ri i, Lit n, tail)) <| body
    let grouped = build (List.replicate 5 9 @ List.replicate 5 10)
    let alternating = build (List.replicate 5 [9; 10] |> List.concat)
    for localRa in [false; true] do
        let same = runLow "spill-grouped" localRa grouped
        let switched = runLow "spill-alternating" localRa alternating
        requireEq "spill-grouped" 42L same.Result
        requireEq "spill-alternating" 42L switched.Result
        require (same.CodeBytes < switched.CodeBytes)
            (sprintf "repeated RHS reloads not eliminated: grouped=%d alternating=%d" same.CodeBytes switched.CodeBytes)

// Keep all seven allocatable registers occupied when the third input dies.
// Its result is consumed immediately, while the other inputs remain live.
let private pressureSpillProgram repeated acrossCall =
    let remaining =
        if repeated then [0; 1; 2; 3; 4; 5; 6]
        else [0; 1; 3; 4; 5; 6]
    let rec sum next acc inputs =
        match inputs with
        | [] -> Return acc
        | input :: rest ->
            LetPrim(ri next, LowOp(IAdd W64), [acc; Vreg (ri input)],
                sum (next + 1) (Vreg (ri next)) rest)
    let afterResult =
        if acrossCall then Call(ri 40, "addOne", [Lit 100L], sum 20 (Vreg (ri 7)) (40 :: remaining))
        else sum 20 (Vreg (ri 7)) remaining
    let body =
        LetPrim(ri 7, LowOp(IAdd W64), [Vreg (ri 2); Lit 30L], afterResult)
    let main =
        [0 .. 6]
        |> List.foldBack (fun i rest -> LetAtom(ri i, Lit (int64 (10 + i)), rest)) <| body
    { (directHelperProgram ()) with Main = main }

let private testLocalSpillAvoidPressure () =
    for repeated, acrossCall, expected in
        [false, false, 121L; true, false, 133L; false, true, 222L; true, true, 234L] do
        let name = sprintf "spill-pressure-repeat-%b-call-%b" repeated acrossCall
        let prog = pressureSpillProgram repeated acrossCall
        let run enabled =
            withEnv "JS_CODEGEN_LOCAL_RA" (if enabled then "1" else "0") (fun () ->
                runLowProgram name prog)
        let enabled, disabled = run true, run false
        requireEq (name + "-on") expected enabled.Result
        requireEq (name + "-off") expected disabled.Result

// Force the produced temporary to spill without the direct-consumer shortcut.
// The seven inputs stay live until after the operation under test.
let private testDirectTemporaryConsumers () =
    let rec finish next acc inputs =
        match inputs with
        | [] -> Return acc
        | input :: rest ->
            LetPrim(ri next, LowOp(IAdd W64), [acc; Vreg (ri input)],
                finish (next + 1) (Vreg (ri next)) rest)
    let finishWith atom = finish 20 atom [0 .. 6]
    let subtract left right =
        LetPrim(ri 8, LowOp(ISub W64), [left; right], finishWith (Vreg (ri 8)))
    let cases =
        [ "first", subtract (Vreg (ri 7)) (Lit 100L), 14L
          "second", subtract (Lit 100L) (Vreg (ri 7)), 168L
          "second-reg", subtract (Vreg (ri 0)) (Vreg (ri 7)), 78L
          "duplicate", subtract (Vreg (ri 7)) (Vreg (ri 7)), 91L
          "late",
            LetPrim(ri 8, LowOp(IAdd W64), [Vreg (ri 7); Lit 1L],
                LetPrim(ri 9, LowOp(IAdd W64), [Vreg (ri 8); Vreg (ri 7)],
                    finishWith (Vreg (ri 9)))), 138L
          "chain",
            LetPrim(ri 8, LowOp(ISub W64), [Lit 100L; Vreg (ri 7)],
                LetPrim(ri 9, LowOp(IMul W64), [Vreg (ri 8); Lit 2L],
                    finishWith (Vreg (ri 9)))), 245L
          "branch-true",
            CaseRawBool(Lit 1L, subtract (Lit 100L) (Vreg (ri 7)),
                                subtract (Lit 200L) (Vreg (ri 7))), 168L
          "branch-false",
            CaseRawBool(Lit 0L, subtract (Lit 100L) (Vreg (ri 7)),
                                subtract (Lit 200L) (Vreg (ri 7))), 268L ]
    for name, consumer, expected in cases do
        let body = LetPrim(ri 7, LowOp(IAdd W64), [Lit 20L; Lit 3L], consumer)
        let main =
            [0 .. 6]
            |> List.foldBack (fun i rest -> LetAtom(ri i, Lit (int64 (10 + i)), rest)) <| body
        for localRa in [false; true] do
            let result = runLow ("direct-temp-" + name) localRa main
            requireEq ("direct-temp-" + name) expected result.Result

let runAll () =
    printfn ""
    printfn "=============================================="
    printfn "      LOWIR LOCAL RA TEST SUITE"
    printfn "=============================================="
    try
        testDependentChainShrinks ()
        testSiblingBranchKeepsOuterValue ()
        testColoredJoinSpills ()
        testColoredCatchSpills ()
        testSpillReloadAtJoin ()
        testSpillReloadAfterCall ()
        testSpilledOperandRuns ()
        testLocalSpillAvoidPressure ()
        testDirectTemporaryConsumers ()
        testDirectCompareBranchOutcomes ()
        testDirectCompareBranchW32Outcomes ()
        testCompoundCompare ()
        testFusedPredicates ()
        testMaterializedUnsignedCompareOutcomes ()
        testDirectCompareBranchShrinks ()
        testDirectPrimBranchShrinks ()
        testLiteralShiftsUseImmediateEncoding ()
        testLiteralAluUsesImmediateEncoding ()
        testW32LiteralArithmetic ()
        testInt32DivRemUsesSigned32BitSequence ()
        testUnreferencedMultiLabelEntryInlines ()
        testParallelJumpMoves ()
        testExnChainSlotPrunedForNoCatchHelpers ()
        testDirectCallRegisterArgsOptIn ()
        testDirectCallRegisterArgsMultiArgMove ()
        testLiveCallerSavesDefaultOn ()
        testCallResultHomes ()
        testNativeRegisterCycles ()
        testIndirectTargetAndPoll ()
        testExnChainSlotKeptForCatchCode ()
        testAsciiPredicateBranchShrinks ()
        testTaggedJsFalseKeepsGenericTruthiness ()
        testStringPredicateRaxBoolBranchShrinks ()
        printfn "  LOWIR LOCAL RA: ALL TESTS PASSED!"
        0
    with ex ->
        printfn "  LOWIR LOCAL RA TEST FAILED: %s" ex.Message
        printfn "  %s" (ex.StackTrace.Split('\n').[0])
        1
