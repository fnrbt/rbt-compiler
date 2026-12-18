module TestCps.LowCodeGenFSharpAggregateTests

open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.IR.LowIR
open Js.IR.Types
open Js.IR.SemanticDomains
open Js.Runtime.Context
open TestRegs

module L = Js.IR.Linearity
module Lower = Js.IR.LowerToLowIR

let private lFSharpBuiltin name =
    L.LSemanticBuiltin(Js.IR.HighLang.semanticBuiltinRef FSharpSemantics name)

type private RunResult = {
    Result: int64
    GcDelta: int64
}

let private smi (n: int64) = (n <<< 3) ||| 1L

let private fsharpAgg(v, elems, body) =
    LetHeapRecord(v, heapRecord "fsharp_tuple_new", elems, body)

let private fsharpAggWithCtor(v, ctor, elems, body) =
    LetHeapRecord(v, heapRecord ctor, elems, body)

let private program main : Program =
    { Functions = []
      Main = main }

let private programWithFunctions functions main : Program =
    { Functions = functions
      Main = main }

let private withEnv name value f =
    let old = System.Environment.GetEnvironmentVariable name
    try
        System.Environment.SetEnvironmentVariable(name, value)
        f()
    finally
        System.Environment.SetEnvironmentVariable(name, old)

let private setAllocEndToCurrent body =
    LetAllocPtr(ra 9000,
        LetPrim(ra 9001, LowBuiltin "CtxPtr", [],
            LetPtrAdd(ra 9002, Vreg (ra 9001), Lit ContextOffsets.AllocEnd,
                Store(W64, Vreg (ra 9002), Vreg (ra 9000), body))))

let private requireEq name expected actual =
    if actual <> expected then
        failwithf "%s: expected 0x%X, got 0x%X" name expected actual

let private runLow name main =
    let jit = Js.Program.ensureJitInitialized()
    let func, _codeBytes = Js.Compile.Compile.compileLowProgramForTesting jit (program main)
    let beforeGc = Js.Runtime.Builtins.gcMinorCount()
    let result = Js.Compile.Compile.runWithHeapNamed ("cps-fsharp-agg-" + name) func
    let afterGc = Js.Runtime.Builtins.gcMinorCount()
    { Result = result
      GcDelta = afterGc - beforeGc }

let private runLowProgram name prog =
    let jit = Js.Program.ensureJitInitialized()
    let func, _codeBytes = Js.Compile.Compile.compileLowProgramForTesting jit prog
    let beforeGc = Js.Runtime.Builtins.gcMinorCount()
    let result = Js.Compile.Compile.runWithHeapNamed ("cps-fsharp-agg-" + name) func
    let afterGc = Js.Runtime.Builtins.gcMinorCount()
    { Result = result
      GcDelta = afterGc - beforeGc }

let private compileCodeAndLabels main =
    Js.Program.ensureJitInitialized() |> ignore
    let backend = X64Backend() :> IBackend
    let code, _, labels =
        Js.IR.LowCodeGen.compileProgramToBytesWithSites
            backend
            (Js.Compile.Compile.getBuiltinRegistry())
            (program main)
            true
    code.Length, labels

let private hasPrivateUnionTagHelperLabel (labels: Map<string, int>) =
    labels
    |> Map.exists (fun name _ -> name.Contains("fsharp_private_union_tag", System.StringComparison.Ordinal))

let private requireGc name run =
    if run.GcDelta <= 0L then
        failwithf "%s: expected at least one minor GC, delta=%d" name run.GcDelta

let private printOk name run =
    printfn
        "  [fsharp-agg] %-34s ok result=0x%X gc=%d"
        name
        run.Result
        run.GcDelta

let private testFSharpAggregateHeapTagIsNotArray () =
    let name = "physical-tag-is-fsharp"
    let main =
        fsharpAgg(r 0, [Lit (smi 11L); Lit (smi 22L)],
            LetPrim(r 1, LowBuiltin "heap_tag", [Vreg (r 0)],
                Return(Vreg (r 1))))
    let run = runLow name main
    requireEq name (smi Js.IR.Types.HeapTag.FSharpAggregate) run.Result
    if run.Result = smi Js.IR.Types.HeapTag.Array then
        failwithf "%s: F# aggregate still has JS Array heap tag" name
    printOk name run

let private testFSharpConstructorLowersToDedicatedLowIRNode () =
    let name = "constructor-lowers-to-fsharp-node"
    let x = Js.IR.Ident.gen "agg"
    let low =
        Lower.lowerProgram
            { L.Functions = []
              L.Main =
                L.LLetPrim(
                    x,
                    lFSharpBuiltin "fsharp_tuple_new",
                    [L.LConst(smi 11L); L.LConst(smi 22L)],
                    L.LHalt(L.LVar x)) }
            true
            true
    match low.Main with
    | LetHeapRecord(_, { Ctor = "fsharp_tuple_new" }, [Lit a; Lit b], Return(Vreg _))
        when a = smi 11L && b = smi 22L ->
        printfn "  [fsharp-agg] %-34s ok" name
    | LetJsNewArray _ ->
        failwithf "%s: fsharp_tuple_new lowered to LetJsNewArray" name
    | other ->
        failwithf "%s: unexpected LowIR shape: %A" name other

let private testFSharpArrayConstructorLowersToDedicatedLowIRNode () =
    let name = "array-constructor-lowers-to-fsharp-node"
    let x = Js.IR.Ident.gen "arr"
    let low =
        Lower.lowerProgram
            { L.Functions = []
              L.Main =
                L.LLetPrim(
                    x,
                    lFSharpBuiltin "fsharp_array_new:gc=0",
                    [L.LConst(smi 11L); L.LConst(smi 22L)],
                    L.LHalt(L.LVar x)) }
            true
            true
    match low.Main with
    | LetHeapRecord(_, { Ctor = "fsharp_array_new:gc=0" }, [Lit a; Lit b], Return(Vreg _))
        when a = smi 11L && b = smi 22L ->
        printfn "  [fsharp-agg] %-34s ok" name
    | LetJsNewArray _ ->
        failwithf "%s: fsharp_array_new lowered to LetJsNewArray" name
    | other ->
        failwithf "%s: unexpected LowIR shape: %A" name other

let private testFSharpConstructorCodegenFallback () =
    let name = "constructor-codegen-fallback"
    let main =
        LetPrim(r 0, LowBuiltin "fsharp_tuple_new", [Lit (smi 11L); Lit (smi 22L)],
            LetPrim(r 1, LowBuiltin "fsharp_private_immutable_field_get_smi", [Vreg (r 0); Lit 1L],
                Return(Vreg (r 1))))
    let run = runLow name main
    requireEq name (smi 22L) run.Result
    printOk name run

let private testPrivateUnionTagImmediate () =
    let name = "private-union-tag-immediate"
    let run =
        runLow name
            (LetPrim(r 0, LowBuiltin "fsharp_private_union_tag", [Lit (smi 5L)],
                Return(Vreg (r 0))))
    requireEq name (smi 5L) run.Result
    printOk name run

let private testPrivateUnionTagHeapAfterGc () =
    let name = "private-union-tag-heap-gc"
    let main =
        fsharpAgg(r 0, [Lit (smi 4L); Lit (smi 99L)],
            setAllocEndToCurrent
                (fsharpAgg(r 1, [Lit (smi 7L)],
                    LetPrim(r 2, LowBuiltin "fsharp_private_union_tag", [Vreg (r 0)],
                        Return(Vreg (r 2))))))
    let run = runLow name main
    requireEq name (smi 4L) run.Result
    requireGc name run
    printOk name run

let private testPrivateUnionTagRawCodeShape () =
    let name = "private-union-tag-raw-shape"
    let main =
        fsharpAgg(r 0, [Lit (smi 4L); Lit (smi 99L)],
            LetPrim(r 1, LowBuiltin "fsharp_private_union_tag", [Vreg (r 0)],
                Return(Vreg (r 1))))
    let defaultBytes, defaultLabels = compileCodeAndLabels main
    let fallbackBytes, fallbackLabels =
        withEnv "JS_CODEGEN_RAW_PRIVATE_UNION_TAG" "0" (fun () ->
            compileCodeAndLabels main)
    if hasPrivateUnionTagHelperLabel defaultLabels then
        failwithf "%s: default raw lowering still emitted private-union-tag helper labels" name
    if not (hasPrivateUnionTagHelperLabel fallbackLabels) then
        failwithf "%s: opt-out did not exercise structured private-union-tag fallback" name
    if defaultBytes >= fallbackBytes then
        failwithf "%s: expected raw bytes < fallback bytes, got %d >= %d" name defaultBytes fallbackBytes
    printfn
        "  [fsharp-agg] %-34s ok raw=%d fallback=%d labels=%d/%d"
        name
        defaultBytes
        fallbackBytes
        defaultLabels.Count
        fallbackLabels.Count

let private testPrivateImmutableSmiFieldAfterGc () =
    let name = "private-immutable-smi-field-gc"
    let main =
        fsharpAgg(r 0, [Lit (smi 11L); Lit (smi 22L)],
            setAllocEndToCurrent
                (fsharpAgg(r 1, [Lit (smi 7L)],
                    LetPrim(r 2, LowBuiltin "fsharp_private_immutable_field_get_smi", [Vreg (r 0); Lit 1L],
                        Return(Vreg (r 2))))))
    let run = runLow name main
    requireEq name (smi 22L) run.Result
    requireGc name run
    printOk name run

let private testPrivateSmiFieldGetSignExtends () =
    let name = "private-smi-field-sign-extends"
    let bindings =
        [
            r 1, LowBuiltin "fsharp_private_immutable_field_get_smi", [Vreg (r 0); Lit 0L]
            r 2, LowBuiltin "fsharp_private_field_get_smi_unchecked", [Vreg (r 0); Lit 0L]
            r 3, LowBuiltin "fsharp_compact_field_get_smi", [Vreg (r 0); Lit 0L]
            ri 4, LowOp (IShr W64), [Vreg (r 1); Lit 3L]
            ri 5, LowOp (IShr W64), [Vreg (r 2); Lit 3L]
            ri 6, LowOp (IShr W64), [Vreg (r 3); Lit 3L]
            ri 7, LowOp (IAdd W64), [Vreg (ri 4); Vreg (ri 5)]
            ri 8, LowOp (IAdd W64), [Vreg (ri 7); Vreg (ri 6)]
        ]
    let body =
        List.foldBack (fun (v, prim, args) next -> LetPrim(v, prim, args, next)) bindings (Return(Vreg (ri 8)))
    let main =
        fsharpAgg(r 0, [Lit (smi -500L)],
            setAllocEndToCurrent
                (fsharpAgg(r 10, [Lit (smi 7L)], body)))
    let run = runLow name main
    requireEq name -1500L run.Result
    requireGc name run
    printOk name run

let private testPrivateImmutableStringFieldAfterGc () =
    let name = "private-immutable-string-field-gc"
    Js.Program.ensureJitInitialized() |> ignore
    let left = Js.IR.LowerToLowIR.allocPermanentString "abc"
    let right = Js.IR.LowerToLowIR.allocPermanentString "def"
    if left = 3L || right = 3L then
        failwith "permanent string allocator was not initialized"
    let main =
        LetPrim(r 10, LowBuiltin "str_concat", [Lit left; Lit right],
            fsharpAgg(r 0, [Vreg (r 10)],
                setAllocEndToCurrent
                    (fsharpAgg(r 1, [Lit (smi 7L)],
                        LetPrim(r 2, LowBuiltin "fsharp_private_immutable_field_get_raw", [Vreg (r 0); Lit 0L],
                            LetPrim(ri 3, LowBuiltin "fsharp_string_length_value", [Vreg (r 2)],
                                Return(Vreg (ri 3))))))))
    let run = runLow name main
    requireEq name 6L run.Result
    requireGc name run
    printOk name run

let private testPrivateUncheckedFieldAfterGc () =
    let name = "private-unchecked-field-gc"
    Js.Program.ensureJitInitialized() |> ignore
    let left = Js.IR.LowerToLowIR.allocPermanentString "xy"
    let right = Js.IR.LowerToLowIR.allocPermanentString "z"
    if left = 3L || right = 3L then
        failwith "permanent string allocator was not initialized"
    let main =
        LetPrim(r 10, LowBuiltin "str_concat", [Lit left; Lit right],
            fsharpAgg(r 0, [Lit (smi 1L); Vreg (r 10)],
                setAllocEndToCurrent
                    (fsharpAgg(r 1, [Lit (smi 7L)],
                        LetPrim(r 2, LowBuiltin "fsharp_private_immutable_field_get_unchecked", [Vreg (r 0); Lit 1L],
                            LetPrim(ri 3, LowBuiltin "fsharp_string_length_value", [Vreg (r 2)],
                                Return(Vreg (ri 3))))))))
    let run = runLow name main
    requireEq name 3L run.Result
    requireGc name run
    printOk name run

let private testPrivateFieldGetUncheckedRawCodeShape () =
    let name = "private-field-get-unchecked-raw-shape"
    let main =
        fsharpAgg(r 0, [Lit (smi -42L); Lit (smi 99L)],
            LetPrim(r 1, LowBuiltin "fsharp_private_immutable_field_get_unchecked", [Vreg (r 0); Lit 1L],
                LetPrim(r 2, LowBuiltin "fsharp_private_field_get_smi_unchecked", [Vreg (r 0); Lit 0L],
                    LetPrim(ri 3, LowOp (IAdd W64), [Vreg (r 1); Vreg (r 2)],
                        Return(Vreg (ri 3))))))
    let defaultBytes, _ = compileCodeAndLabels main
    let fallbackBytes, _ =
        withEnv "JS_CODEGEN_RAW_PRIVATE_FIELD_GET" "0" (fun () ->
            compileCodeAndLabels main)
    if defaultBytes >= fallbackBytes then
        failwithf "%s: expected raw unchecked field get bytes < fallback bytes, got %d >= %d" name defaultBytes fallbackBytes
    printfn "  [fsharp-agg] %-34s ok raw=%d fallback=%d" name defaultBytes fallbackBytes

let private testPrivateFieldGetUncheckedSurvivesGc () =
    let name = "private-field-get-unchecked-multi-gc"
    Js.Program.ensureJitInitialized() |> ignore
    let left = Js.IR.LowerToLowIR.allocPermanentString "trap"
    let right = Js.IR.LowerToLowIR.allocPermanentString "mode"
    if left = 3L || right = 3L then
        failwith "permanent string allocator was not initialized"
    let main =
        LetPrim(r 10, LowBuiltin "str_concat", [Lit left; Lit right],
            fsharpAgg(r 0, [Vreg (r 10); Lit (smi -123L)],
                setAllocEndToCurrent
                    (fsharpAgg(r 1, [Lit (smi 1L)],
                        setAllocEndToCurrent
                            (fsharpAgg(r 2, [Lit (smi 2L)],
                                LetPrim(r 3, LowBuiltin "fsharp_private_immutable_field_get_unchecked", [Vreg (r 0); Lit 0L],
                                    LetPrim(ri 4, LowBuiltin "fsharp_string_length_value", [Vreg (r 3)],
                                        LetPrim(r 5, LowBuiltin "fsharp_private_field_get_smi_unchecked", [Vreg (r 0); Lit 1L],
                                            LetPrim(ri 6, LowOp (IShr W64), [Vreg (r 5); Lit 3L],
                                                LetPrim(ri 7, LowOp (IAdd W64), [Vreg (ri 4); Vreg (ri 6)],
                                                    Return(Vreg (ri 7)))))))))))))
    let prevPoison = Js.Runtime.Builtins.setGcPoison true
    try
        for modeLabel, envVal in [ "raw", null; "fallback", "0" ] do
            let run = withEnv "JS_CODEGEN_RAW_PRIVATE_FIELD_GET" envVal (fun () -> runLow (name + "-" + modeLabel) main)
            requireEq (name + "-" + modeLabel) (8L - 123L) run.Result
            if run.GcDelta < 2L then
                failwithf "%s-%s: expected at least 2 minor GCs, delta=%d" name modeLabel run.GcDelta
            printOk (name + "-" + modeLabel) run
    finally
        Js.Runtime.Builtins.setGcPoison prevPoison |> ignore

let private testFSharpArrayLengthAndGetAfterGc () =
    let name = "array-length-get-gc"
    let main =
        fsharpAggWithCtor(r 0, "fsharp_array_new:gc=0", [Lit (smi 11L); Lit (smi 22L)],
            setAllocEndToCurrent
                (fsharpAgg(r 1, [Lit (smi 7L)],
                    LetPrim(r 2, LowBuiltin "fsharp_array_len_smi", [Vreg (r 0)],
                        LetPrim(ri 3, LowBuiltin "fsharp_array_get_index_raw", [Vreg (r 0); Lit 1L],
                            LetPrim(ri 4, LowOp (ICmp(W64, Eq)), [Vreg (r 2); Lit (smi 2L)],
                                LetPrim(ri 5, LowOp (ICmp(W64, Eq)), [Vreg (ri 3); Lit (smi 22L)],
                                    LetPrim(ri 6, LowOp (IAnd W64), [Vreg (ri 4); Vreg (ri 5)],
                                        Return(Vreg (ri 6))))))))))
    let run = runLow name main
    requireEq name 1L run.Result
    requireGc name run
    printOk name run

let private testFSharpArrayKnownLengthRawGet () =
    let name = "array-known-length-get"
    let main =
        fsharpAggWithCtor(r 0, "fsharp_array_new:gc=0", [Lit 11L; Lit 22L],
            LetPrim(ri 1, LowBuiltin "fsharp_array_get_index_raw_known_length", [Vreg (r 0); Lit 1L; Lit 2L],
                LetPrim(ri 2, LowBuiltin "fsharp_array_get_index_raw_known_length", [Vreg (r 0); Lit -1L; Lit 2L],
                    LetPrim(ri 3, LowBuiltin "fsharp_array_get_index_raw_known_length", [Vreg (r 0); Lit 2L; Lit 2L],
                        LetPrim(ri 4, LowOp(IAdd W64), [Vreg (ri 1); Vreg (ri 2)],
                            LetPrim(ri 5, LowOp(IAdd W64), [Vreg (ri 4); Vreg (ri 3)],
                                Return(Vreg (ri 5))))))))
    let run = runLow name main
    requireEq name (22L + 3L + 3L) run.Result
    printOk name run

let private testFSharpByteArrayLengthAndGetAfterGc () =
    let name = "byte-array-length-get-gc"
    let main =
        fsharpAggWithCtor(r 0, "fsharp_byte_array_new", [Lit 18L; Lit 300L; Lit -1L],
            setAllocEndToCurrent
                (fsharpAgg(r 1, [Lit (smi 7L)],
                    LetPrim(r 2, LowBuiltin "fsharp_byte_array_len_smi", [Vreg (r 0)],
                        LetPrim(ri 3, LowBuiltin "fsharp_byte_array_get_u8_raw", [Vreg (r 0); Lit 1L],
                            LetPrim(ri 4, LowBuiltin "fsharp_byte_array_get_u8_raw", [Vreg (r 0); Lit 2L],
                                LetPrim(ri 5, LowOp (ICmp(W64, Eq)), [Vreg (r 2); Lit (smi 3L)],
                                    LetPrim(ri 6, LowOp (ICmp(W64, Eq)), [Vreg (ri 3); Lit 44L],
                                        LetPrim(ri 7, LowOp (ICmp(W64, Eq)), [Vreg (ri 4); Lit 255L],
                                            LetPrim(ri 8, LowOp (IAnd W64), [Vreg (ri 5); Vreg (ri 6)],
                                                LetPrim(ri 9, LowOp (IAnd W64), [Vreg (ri 8); Vreg (ri 7)],
                                                    Return(Vreg (ri 9)))))))))))))
    let run = runLow name main
    requireEq name 1L run.Result
    requireGc name run
    printOk name run

let private testFSharpByteArrayKnownLengthAndUncheckedGet () =
    let name = "byte-array-known-unchecked-get"
    let main =
        fsharpAggWithCtor(r 0, "fsharp_byte_array_new", [Lit 18L; Lit 52L],
            LetPrim(ri 1, LowBuiltin "fsharp_byte_array_get_u8_unchecked", [Vreg (r 0); Lit 1L],
                LetPrim(ri 2, LowBuiltin "fsharp_byte_array_get_u8_known_length", [Vreg (r 0); Lit 1L; Lit 2L],
                    LetPrim(ri 3, LowBuiltin "fsharp_byte_array_get_u8_known_length", [Vreg (r 0); Lit -1L; Lit 2L],
                        LetPrim(ri 4, LowBuiltin "fsharp_byte_array_get_u8_known_length", [Vreg (r 0); Lit 2L; Lit 2L],
                            LetPrim(ri 5, LowOp(IAdd W64), [Vreg (ri 1); Vreg (ri 2)],
                                LetPrim(ri 6, LowOp(IAdd W64), [Vreg (ri 5); Vreg (ri 3)],
                                    LetPrim(ri 7, LowOp(IAdd W64), [Vreg (ri 6); Vreg (ri 4)],
                                        Return(Vreg (ri 7))))))))))
    let run = runLow name main
    requireEq name (52L + 52L + 3L + 3L) run.Result
    printOk name run

let private testFSharpByteArrayAllocAndSet () =
    let name = "byte-array-alloc-set"
    let main =
        LetPrim(r 0, LowBuiltin "fsharp_byte_array_alloc", [Lit (smi 2L)],
            LetPrim(r 1, LowBuiltin "fsharp_byte_array_set_u8", [Vreg (r 0); Lit 1L; Lit 300L],
                LetPrim(ri 2, LowBuiltin "fsharp_byte_array_get_u8_raw", [Vreg (r 0); Lit 1L],
                    Return(Vreg (ri 2)))))
    let run = runLow name main
    requireEq name 44L run.Result
    printOk name run

let private testFSharpByteArrayBigEndianUncheckedGets () =
    let name = "byte-array-be-unchecked-get"
    let main =
        fsharpAggWithCtor(r 0, "fsharp_byte_array_new", [Lit 0x12L; Lit 0x34L; Lit 0xFEL; Lit 0xDCL; Lit 0x6EL; Lit 0x61L; Lit 0x6DL; Lit 0x65L],
            LetPrim(ri 1, LowBuiltin "fsharp_byte_array_get_u16_be_unchecked", [Vreg (r 0); Lit 0L],
                LetPrim(ri 2, LowBuiltin "fsharp_byte_array_get_u16_be_unchecked", [Vreg (r 0); Lit 2L],
                    LetPrim(ri 3, LowBuiltin "fsharp_byte_array_get_u32_be_unchecked", [Vreg (r 0); Lit 4L],
                        LetPrim(ri 4, LowOp(IAdd W64), [Vreg (ri 1); Vreg (ri 2)],
                            LetPrim(ri 5, LowOp(IAdd W64), [Vreg (ri 4); Vreg (ri 3)],
                                Return(Vreg (ri 5))))))))
    let run = runLow name main
    requireEq name (0x1234L + 0xFEDCL + 0x6E616D65L) run.Result
    printOk name run

let private testFSharpArraySetOldToYoungAfterGc () =
    let name = "array-set-old-young-gc"
    Js.Program.ensureJitInitialized() |> ignore
    let left = Js.IR.LowerToLowIR.allocPermanentString "old"
    let right = Js.IR.LowerToLowIR.allocPermanentString "young"
    if left = 3L || right = 3L then
        failwith "permanent string allocator was not initialized"
    let main =
        fsharpAggWithCtor(r 0, "fsharp_array_new", [Lit 0L],
            setAllocEndToCurrent
                (fsharpAgg(r 2, [Lit (smi 7L)],
                    LetPrim(r 10, LowBuiltin "str_concat", [Lit left; Lit right],
                        LetPrim(r 1, LowBuiltin "fsharp_array_set", [Vreg (r 0); Lit (smi 0L); Vreg (r 10)],
                            LetAtom(r 10, Lit 3L,
                                setAllocEndToCurrent
                                    (fsharpAgg(r 3, [Lit (smi 8L)],
                                        LetPrim(r 4, LowBuiltin "fsharp_array_get_index", [Vreg (r 0); Lit 0L],
                                            LetPrim(ri 5, LowBuiltin "fsharp_string_length_value", [Vreg (r 4)],
                                                Return(Vreg (ri 5))))))))))))
    let run = runLow name main
    requireEq name 8L run.Result
    if run.GcDelta < 2L then
        failwithf "%s: expected at least two minor GCs, delta=%d" name run.GcDelta
    printOk name run

let private testPrivateMutableSmiSetAfterGc () =
    let name = "private-mutable-smi-set-gc"
    let main =
        fsharpAgg(r 0, [Lit (smi 11L)],
            LetPrim(r 1, LowBuiltin "fsharp_private_field_set_smi", [Vreg (r 0); Lit 0L; Lit (smi 77L)],
                setAllocEndToCurrent
                    (fsharpAgg(r 2, [Lit (smi 7L)],
                        LetPrim(r 3, LowBuiltin "fsharp_private_field_get_smi", [Vreg (r 0); Lit 0L],
                            Return(Vreg (r 3)))))))
    let run = runLow name main
    requireEq name (smi 77L) run.Result
    requireGc name run
    printOk name run

let private testPrivateMutableRefSetAfterGc () =
    let name = "private-mutable-ref-set-gc"
    Js.Program.ensureJitInitialized() |> ignore
    let left = Js.IR.LowerToLowIR.allocPermanentString "abc"
    let right = Js.IR.LowerToLowIR.allocPermanentString "def"
    if left = 3L || right = 3L then
        failwith "permanent string allocator was not initialized"
    let main =
        fsharpAgg(r 0, [Lit 0L],
            LetPrim(r 10, LowBuiltin "str_concat", [Lit left; Lit right],
                LetPrim(r 1, LowBuiltin "fsharp_private_field_set_unchecked", [Vreg (r 0); Lit 0L; Vreg (r 10)],
                    setAllocEndToCurrent
                        (fsharpAgg(r 2, [Lit (smi 7L)],
                            LetPrim(r 3, LowBuiltin "fsharp_private_immutable_field_get_unchecked", [Vreg (r 0); Lit 0L],
                                LetPrim(ri 4, LowBuiltin "fsharp_string_length_value", [Vreg (r 3)],
                                    Return(Vreg (ri 4)))))))))
    let run = runLow name main
    requireEq name 6L run.Result
    requireGc name run
    printOk name run

let private testPrivateMutableRefSetOldToYoungAfterGc () =
    let name = "private-mutable-ref-set-old-young-gc"
    Js.Program.ensureJitInitialized() |> ignore
    let left = Js.IR.LowerToLowIR.allocPermanentString "old"
    let right = Js.IR.LowerToLowIR.allocPermanentString "young"
    if left = 3L || right = 3L then
        failwith "permanent string allocator was not initialized"
    let main =
        fsharpAgg(r 0, [Lit 0L],
            setAllocEndToCurrent
                (fsharpAgg(r 2, [Lit (smi 7L)],
                    LetPrim(r 10, LowBuiltin "str_concat", [Lit left; Lit right],
                        LetPrim(r 1, LowBuiltin "fsharp_private_field_set_unchecked", [Vreg (r 0); Lit 0L; Vreg (r 10)],
                            LetAtom(r 10, Lit 3L,
                                setAllocEndToCurrent
                                    (fsharpAgg(r 3, [Lit (smi 8L)],
                                        LetPrim(r 4, LowBuiltin "fsharp_private_immutable_field_get_unchecked", [Vreg (r 0); Lit 0L],
                                            LetPrim(ri 5, LowBuiltin "fsharp_string_length_value", [Vreg (r 4)],
                                                Return(Vreg (ri 5))))))))))))
    let run = runLow name main
    requireEq name 8L run.Result
    if run.GcDelta < 2L then
        failwithf "%s: expected at least two minor GCs, delta=%d" name run.GcDelta
    printOk name run

let private testPrivateMutableSmiUncheckedGetAfterGc () =
    let name = "private-mutable-smi-unchecked-get-gc"
    let main =
        fsharpAgg(r 0, [Lit (smi 11L); Lit (smi 44L)],
            setAllocEndToCurrent
                (fsharpAgg(r 1, [Lit (smi 7L)],
                    LetPrim(r 2, LowBuiltin "fsharp_private_field_get_smi_unchecked", [Vreg (r 0); Lit 1L],
                        Return(Vreg (r 2))))))
    let run = runLow name main
    requireEq name (smi 44L) run.Result
    requireGc name run
    printOk name run

let private testPrivateMutableSmiUncheckedSetAfterGc () =
    let name = "private-mutable-smi-unchecked-set-gc"
    let main =
        fsharpAgg(r 0, [Lit (smi 11L); Lit (smi 22L)],
            LetPrim(r 1, LowBuiltin "fsharp_private_field_set_smi_unchecked", [Vreg (r 0); Lit 1L; Lit (smi 88L)],
                setAllocEndToCurrent
                    (fsharpAgg(r 2, [Lit (smi 7L)],
                        LetPrim(r 3, LowBuiltin "fsharp_private_field_get_smi", [Vreg (r 0); Lit 1L],
                            Return(Vreg (r 3)))))))
    let run = runLow name main
    requireEq name (smi 88L) run.Result
    requireGc name run
    printOk name run

let private testScalarFieldBitmapNotForwardedAfterGc () =
    let name = "scalar-field-bitmap-not-forwarded"
    let main =
        LetJsNewArray(r 0, [Lit (smi 11L)],
            LetPrim(ri 1, LowOp (IAdd W64), [Vreg (r 0); Lit 0L],
                fsharpAggWithCtor(r 2, "fsharp_tuple_new:gc=0", [Vreg (ri 1)],
                    setAllocEndToCurrent
                        (LetJsNewArray(r 3, [Lit (smi 5L)],
                            LetPrim(ri 4, LowBuiltin "fsharp_private_immutable_field_get_raw", [Vreg (r 2); Lit 0L],
                                LetPrim(ri 5, LowOp (ICmp(W64, Eq)), [Vreg (ri 4); Vreg (ri 1)],
                                    Return(Vreg (ri 5)))))))))
    let run = runLow name main
    requireEq name 1L run.Result
    requireGc name run
    printOk name run

let private testFSharpArrayScalarElementNotForwardedAfterGc () =
    let name = "array-scalar-element-not-forwarded"
    let main =
        LetJsNewArray(r 0, [Lit (smi 11L)],
            LetPrim(ri 1, LowOp (IAdd W64), [Vreg (r 0); Lit 0L],
                fsharpAggWithCtor(r 2, "fsharp_array_new:gc=0", [Vreg (ri 1)],
                    setAllocEndToCurrent
                        (LetJsNewArray(r 3, [Lit (smi 5L)],
                            LetPrim(ri 4, LowBuiltin "fsharp_array_get_index_raw", [Vreg (r 2); Lit 0L],
                                LetPrim(ri 5, LowOp (ICmp(W64, Eq)), [Vreg (ri 4); Vreg (ri 1)],
                                    Return(Vreg (ri 5)))))))))
    let run = runLow name main
    requireEq name 1L run.Result
    requireGc name run
    printOk name run

let private testReturnedRecordSurvivesSecondCall () =
    let name = "returned-record-survives-call"
    let makeRecord =
        { Name = "make_record"
          Params = ps 1
          ThisParam = false
          EnvParam = false
          DirectCallAbi = true
          Body =
            fsharpAggWithCtor(r 1, "fsharp_array_new:gc=0", [Lit (smi 11L)],
                fsharpAggWithCtor(r 2, "fsharp_record_new:ProbeRecord:gc=5", [Vreg (r 1); Vreg (r 0); Vreg (r 1)],
                    Return(Vreg (r 2)))) }
    let main =
        Call(r 0, "make_record", [Lit (smi 0L)],
            Call(r 1, "make_record", [Lit (smi 1L)],
                LetPrim(r 2, LowBuiltin "fsharp_private_immutable_field_get_smi", [Vreg (r 0); Lit 1L],
                    Return(Vreg (r 2)))))
    let run = runLowProgram name (programWithFunctions [makeRecord] main)
    requireEq name (smi 0L) run.Result
    printOk name run

/// F# arrays are storage blocks (docs/HEAP-LAYOUTS.md step 2): a slots block, a bytes block of
/// 4-byte elements and one of bytes, as literals and from the checked allocators past the old
/// 65,534-element limit. Kept in the embedder state root, they survive a world checkpoint (the
/// heap image with its object maps), a world in between and a full collection after the restore.
let private testStorageBlocksSurviveWorldCheckpoint () =
    let name = "blocks-survive-world-checkpoint"
    let rootAt v body =
        LetPrim(v, LowBuiltin "CtxPtr", [],
            LetPtrAdd(ra (v.Id + 1), Vreg v, Lit Js.IR.RuntimeContextLayout.EmbedderStateRoot, body))
    let build =
        fsharpAggWithCtor(r 0, "fsharp_tuple_new:gc=0", [Lit (smi 5L)],
            fsharpAggWithCtor(r 1, "fsharp_array_new:gc=3", [Vreg (r 0); Vreg (r 0)],
                fsharpAggWithCtor(r 2, "fsharp_array_new:gc=0", [Lit 11L; Lit 22L],
                    fsharpAggWithCtor(r 3, "fsharp_byte_array_new", [Lit 7L; Lit 255L; Lit 9L],
                        LetPrim(r 4, LowBuiltin "fsharp_array_alloc_root", [Lit (smi 70000L)],
                            LetPrim(r 5, LowBuiltin "fsharp_array_set", [Vreg (r 4); Lit (smi 69999L); Vreg (r 0)],
                                LetPrim(r 6, LowBuiltin "fsharp_byte_array_alloc", [Lit (smi 100000L)],
                                    LetPrim(r 7, LowBuiltin "fsharp_byte_array_set_u8", [Vreg (r 6); Lit 99999L; Lit 77L],
                                        fsharpAggWithCtor(r 8, "fsharp_tuple_new", [Vreg (r 1); Vreg (r 2); Vreg (r 3); Vreg (r 4); Vreg (r 6)],
                                            rootAt (ra 9) (Store(W64, Vreg (ra 10), Vreg (r 8), Return(Lit 0L))))))))))))
    let prims body =
        List.foldBack
            (fun (v, prim, args) rest -> LetPrim(v, prim, args, rest))
            [ r 3, LowBuiltin "fsharp_compact_field_get", [Vreg (r 2); Lit 0L]
              r 4, LowBuiltin "fsharp_compact_field_get", [Vreg (r 2); Lit 1L]
              r 5, LowBuiltin "fsharp_compact_field_get", [Vreg (r 2); Lit 2L]
              r 6, LowBuiltin "fsharp_compact_field_get", [Vreg (r 2); Lit 3L]
              r 7, LowBuiltin "fsharp_compact_field_get", [Vreg (r 2); Lit 4L]
              r 8, LowBuiltin "fsharp_array_len_smi", [Vreg (r 3)]
              ri 9, LowBuiltin "fsharp_array_get_index_raw", [Vreg (r 4); Lit 1L]
              ri 10, LowBuiltin "fsharp_byte_array_get_u8_raw", [Vreg (r 5); Lit 1L]
              r 11, LowBuiltin "fsharp_array_len_smi", [Vreg (r 6)]
              ri 12, LowBuiltin "fsharp_byte_array_get_u8_raw", [Vreg (r 7); Lit 99999L]
              r 13, LowBuiltin "fsharp_array_get_index", [Vreg (r 6); Lit 69999L]
              r 14, LowBuiltin "fsharp_compact_field_get", [Vreg (r 13); Lit 0L]
              ri 15, LowOp(IAdd W64), [Vreg (r 8); Vreg (ri 9)]
              ri 16, LowOp(IAdd W64), [Vreg (ri 15); Vreg (ri 10)]
              ri 17, LowOp(IAdd W64), [Vreg (ri 16); Vreg (r 11)]
              ri 18, LowOp(IAdd W64), [Vreg (ri 17); Vreg (ri 12)]
              ri 19, LowOp(IAdd W64), [Vreg (ri 18); Vreg (r 14)] ]
            body
    let read = rootAt (ra 0) (LetLoad(r 2, W32, Vreg (ra 1), prims (Return(Vreg (ri 19)))))
    Js.Program.ensureJitInitialized() |> ignore
    Js.Program.newWorldFromRuntimeImage()
    try
        runLow (name + "-build") build |> ignore
        let checkpoint = Js.Program.captureWorldCheckpoint()
        Js.Program.newWorldFromRuntimeImage()
        Js.Program.restoreWorldCheckpoint checkpoint
        Js.Compile.Compile.forceFullCollection() |> ignore
        let run = runLow (name + "-read") read
        // smi 2 + 22 + 255 + smi 70000 + 77 + smi 5
        requireEq name ((smi 2L) + 22L + 255L + (smi 70000L) + 77L + (smi 5L)) run.Result
        printOk name run
    finally
        Js.Program.newWorldFromRuntimeImage()

let private testFloatBoxRawValuesAndTags () =
    let f64Bits (d: float) = System.BitConverter.DoubleToInt64Bits d
    let cases =
        [ ("0.0", f64Bits 0.0, true, Some (smi 0L))
          ("-0.0", System.BitConverter.DoubleToInt64Bits -0.0, false, None)
          ("42.0", f64Bits 42.0, true, Some (smi 42L))
          ("-1.0", f64Bits -1.0, true, Some (smi -1L))
          ("268435455.0", f64Bits 268435455.0, true, Some (smi 268435455L))
          ("-268435456.0", f64Bits -268435456.0, true, Some (smi -268435456L))
          ("268435456.0", f64Bits 268435456.0, false, None)
          ("-268435457.0", f64Bits -268435457.0, false, None)
          ("268435455.5", f64Bits 268435455.5, false, None)
          ("-268435456.5", f64Bits -268435456.5, false, None)
          ("0.5", f64Bits 0.5, false, None)
          ("-0.5", f64Bits -0.5, false, None)
          ("3.14159", f64Bits 3.14159, false, None)
          ("NaN", 0x7FF8000000000000L, false, None)
          ("NaN-payload", 0x7FF8000000000001L, false, None)
          ("+Infinity", 0x7FF0000000000000L, false, None)
          ("-Infinity", 0xFFF0000000000000L, false, None) ]
    for builtinName in [ "fsharp_float_box_raw"; "num_from_f64_bits" ] do
        for (label, bits, expectSmi, expectedValOpt) in cases do
            let name = sprintf "float-box-%s-%s" builtinName label
            // 1) Check exact tagged result (Smi vs HeapNumber tag) and no unexpected GC.
            let progTag =
                LetPrim(r 0, LowBuiltin builtinName, [Lit bits],
                    Return(Vreg (r 0)))
            let runTag = runLow name progTag
            if runTag.GcDelta <> 0L then
                failwithf "%s: fast path unexpectedly triggered GC (delta=%d)" name runTag.GcDelta
            match expectedValOpt with
            | Some expectedSmi ->
                requireEq (name + "-smi") expectedSmi runTag.Result
            | None ->
                if (runTag.Result &&& 7L) <> 0L || runTag.Result = 0L then
                    failwithf "%s: expected HeapNumber ref (tag=0, nonzero), got 0x%X" name runTag.Result

            // 2) Check heap_tag on HeapNumber (and exact allocPtr delta: 0 for Smi, 16 for HeapNumber).
            let progBump =
                LetAllocPtr(ra 10,
                    LetPrim(r 0, LowBuiltin builtinName, [Lit bits],
                        LetAllocPtr(ra 11,
                            LetPrim(ri 12, LowOp (ISub W64), [Vreg (ra 11); Vreg (ra 10)],
                                Return(Vreg (ri 12))))))
            let runBump = runLow (name + "-bump") progBump
            let expectedBump = if expectSmi then 0L else 16L
            requireEq (name + "-bump") expectedBump runBump.Result

            if not expectSmi then
                let progHeapTag =
                    LetPrim(r 0, LowBuiltin builtinName, [Lit bits],
                        LetPrim(r 1, LowBuiltin "heap_tag", [Vreg (r 0)],
                            Return(Vreg (r 1))))
                let runHeapTag = runLow (name + "-heap-tag") progHeapTag
                requireEq (name + "-heap-tag") (smi Js.IR.Types.HeapTag.Number) runHeapTag.Result

            // 3) Check round-trip via fsharp_float_unbox_raw (both literal and VReg-loaded input).
            //    Note: non-canonical NaN bits still unbox to NaN; for all other values bits match identically.
            let progUnbox =
                LetAtom(ri 2, Lit bits,
                    LetPrim(r 0, LowBuiltin builtinName, [Vreg (ri 2)],
                        LetPrim(ri 1, LowBuiltin "fsharp_float_unbox_raw", [Vreg (r 0)],
                            Return(Vreg (ri 1)))))
            let runUnbox = runLow (name + "-unbox") progUnbox
            if label = "NaN-payload" then
                // Verify raw HeapNumber payload at +4 preserves the exact non-canonical NaN payload too.
                let progRawPayload =
                    LetAtom(ri 2, Lit bits,
                        LetPrim(r 0, LowBuiltin builtinName, [Vreg (ri 2)],
                            LetPrim(ra 3, LowBuiltin "heap_abs_from_ref", [Vreg (r 0)],
                                LetPtrAdd(ra 4, Vreg (ra 3), Lit 4L,
                                    LetLoad(ri 5, W64, Vreg (ra 4),
                                        Return(Vreg (ri 5)))))))
                let runPayload = runLow (name + "-payload") progRawPayload
                requireEq (name + "-payload") bits runPayload.Result
            else
                requireEq (name + "-unbox") bits runUnbox.Result
    printfn "  [fsharp-agg] %-34s ok (%d cases x 2 builtins)" "float-box-values-and-tags" cases.Length

let private testFloatBoxRawCodeShapeAndCrossTarget () =
    let name = "float-box-cross-target"
    Js.Program.ensureJitInitialized() |> ignore
    let builtins = Js.Compile.Compile.getBuiltinRegistry()
    for builtinName in [ "fsharp_float_box_raw"; "num_from_f64_bits" ] do
        let main =
            LetAtom(ri 1, Lit (System.BitConverter.DoubleToInt64Bits 3.14159),
                LetPrim(r 0, LowBuiltin builtinName, [Vreg (ri 1)],
                    Return(Vreg (r 0))))
        let prog = program main
        for arch in [ Js.Asm.Target.X64; Js.Asm.Target.Arm64 ] do
            Js.IR.CompileTarget.CompileTarget.withTarget
                { Arch = arch
                  Gc = Js.IR.CompileTarget.GcPolicy.generational
                  Link = Js.IR.CompileTarget.JitAbsolute }
                (fun () ->
                    let code, _, labels =
                        Js.IR.LowCodeGen.compileProgramToBytesWithSites
                            (Js.Asm.Backend.current ())
                            builtins
                            prog
                            true
                    if code.Length = 0 then
                        failwithf "%s (%s/%A): empty code" name builtinName arch
                    let hasInlineLabel =
                        labels |> Map.exists (fun k _ -> k.Contains("fsharp_float_box_raw_bump_alloc", System.StringComparison.Ordinal))
                    if not hasInlineLabel then
                        failwithf "%s (%s/%A): expected inline float box labels, got %A" name builtinName arch labels)
    printfn "  [fsharp-agg] %-34s ok" name

let private testFloatBoxRawSlowPathAndGcPreservation () =
    let negZeroBits = System.BitConverter.DoubleToInt64Bits -0.0
    let piBits = System.BitConverter.DoubleToInt64Bits 3.14159
    let bigBits = System.BitConverter.DoubleToInt64Bits 268435456.0
    for builtinName in [ "fsharp_float_box_raw"; "num_from_f64_bits" ] do
        let name = sprintf "float-box-slowpath-%s" builtinName
        let prims body =
            List.foldBack
                (fun (v, prim, args) rest -> LetPrim(v, prim, args, rest))
                [ r 3, LowBuiltin builtinName, [Lit bigBits]
                  r 4, LowBuiltin "fsharp_private_immutable_field_get", [Vreg (r 2); Lit 0L]
                  r 5, LowBuiltin "fsharp_private_immutable_field_get", [Vreg (r 2); Lit 1L]
                  ri 6, LowBuiltin "fsharp_float_unbox_raw", [Vreg (r 0)]
                  ri 7, LowBuiltin "fsharp_float_unbox_raw", [Vreg (r 3)]
                  ri 8, LowBuiltin "fsharp_float_unbox_raw", [Vreg (r 4)]
                  ri 9, LowBuiltin "fsharp_float_unbox_raw", [Vreg (r 5)]
                  ri 10, LowOp (ICmp(W64, Eq)), [Vreg (ri 6); Lit negZeroBits]
                  ri 11, LowOp (ICmp(W64, Eq)), [Vreg (ri 7); Lit bigBits]
                  ri 12, LowOp (ICmp(W64, Eq)), [Vreg (ri 8); Lit negZeroBits]
                  ri 13, LowOp (ICmp(W64, Eq)), [Vreg (ri 9); Lit piBits]
                  ri 14, LowOp (IAdd W64), [Vreg (ri 10); Vreg (ri 11)]
                  ri 15, LowOp (IAdd W64), [Vreg (ri 12); Vreg (ri 13)]
                  ri 16, LowOp (IAdd W64), [Vreg (ri 14); Vreg (ri 15)] ]
                body
        let main =
            LetPrim(r 0, LowBuiltin builtinName, [Lit negZeroBits],
                LetPrim(r 1, LowBuiltin builtinName, [Lit piBits],
                    fsharpAgg(r 2, [Vreg (r 0); Vreg (r 1)],
                        setAllocEndToCurrent (prims (Return(Vreg (ri 16)))))))
        let run = runLow name main
        requireEq name 4L run.Result
        requireGc name run
        printOk name run

let private testFloatBoxRawNurseryOverflowLoopGc () =
    Js.Program.ensureJitInitialized() |> ignore
    let youngBytes = Js.Runtime.Heap.get().SpaceSize
    // Allocate > 1.5x nursery size of 16-byte HeapNumbers in a tight loop to force real nursery-overflow GCs.
    let iterations = int64 (youngBytes / 16) + 2048L
    let negZeroBits = System.BitConverter.DoubleToInt64Bits -0.0
    let piBits = System.BitConverter.DoubleToInt64Bits 3.14159
    let posInfBits = 0x7FF0000000000000L
    let negBigBits = System.BitConverter.DoubleToInt64Bits -268435457.0
    for builtinName in [ "fsharp_float_box_raw"; "num_from_f64_bits" ] do
        let name = sprintf "float-box-loop-gc-%s" builtinName
        let afterLoop =
            List.foldBack
                (fun (v, prim, args) rest -> LetPrim(v, prim, args, rest))
                [ ri 10, LowBuiltin "fsharp_float_unbox_raw", [Vreg (r 0)]
                  ri 11, LowBuiltin "fsharp_float_unbox_raw", [Vreg (r 1)]
                  ri 12, LowBuiltin "fsharp_float_unbox_raw", [Vreg (r 2)]
                  r 13, LowBuiltin "fsharp_private_immutable_field_get", [Vreg (r 3); Lit 0L]
                  ri 14, LowBuiltin "fsharp_float_unbox_raw", [Vreg (r 13)]
                  ri 15, LowOp (ICmp(W64, Eq)), [Vreg (ri 10); Lit negZeroBits]
                  ri 16, LowOp (ICmp(W64, Eq)), [Vreg (ri 11); Lit piBits]
                  ri 17, LowOp (ICmp(W64, Eq)), [Vreg (ri 12); Lit posInfBits]
                  ri 18, LowOp (ICmp(W64, Eq)), [Vreg (ri 14); Lit negBigBits]
                  ri 19, LowOp (IAdd W64), [Vreg (ri 15); Vreg (ri 16)]
                  ri 20, LowOp (IAdd W64), [Vreg (ri 17); Vreg (ri 18)]
                  ri 21, LowOp (IAdd W64), [Vreg (ri 19); Vreg (ri 20)] ]
                (Return(Vreg (ri 21)))
        let main =
            LetPrim(r 0, LowBuiltin builtinName, [Lit negZeroBits],
                LetPrim(r 1, LowBuiltin builtinName, [Lit piBits],
                    LetPrim(r 2, LowBuiltin builtinName, [Lit posInfBits],
                        LetPrim(r 4, LowBuiltin builtinName, [Lit negBigBits],
                            fsharpAgg(r 3, [Vreg (r 4); Vreg (r 0)],
                                MultiLabel [
                                    "entry", [], GotoArgs("loop_hdr", [Lit 0L])
                                    "loop_hdr", [ri 5],
                                        LetPrim(ri 6, LowOp (ICmp(W64, Ge)), [Vreg (ri 5); Lit iterations],
                                            CaseRawBool(Vreg (ri 6),
                                                afterLoop,
                                                LetPrim(r 7, LowBuiltin builtinName, [Lit piBits],
                                                    LetPrim(ri 8, LowBuiltin "fsharp_float_unbox_raw", [Vreg (r 7)],
                                                        LetPrim(ri 9, LowOp (IAdd W64), [Vreg (ri 5); Lit 1L],
                                                            GotoArgs("loop_hdr", [Vreg (ri 9)]))))))
                                ])))))
        let run = runLow name main
        requireEq name 4L run.Result
        requireGc name run
        printOk name run

let runAll () =
    printfn ""
    printfn "=============================================="
    printfn "  LowCodeGen F# Aggregate Fast-Path Tests"
    printfn "=============================================="
    try
        testFSharpConstructorLowersToDedicatedLowIRNode ()
        testFSharpArrayConstructorLowersToDedicatedLowIRNode ()
        testFSharpConstructorCodegenFallback ()
        testFSharpAggregateHeapTagIsNotArray ()
        testStorageBlocksSurviveWorldCheckpoint ()
        testPrivateUnionTagImmediate ()
        testPrivateUnionTagHeapAfterGc ()
        testPrivateUnionTagRawCodeShape ()
        testPrivateImmutableSmiFieldAfterGc ()
        testPrivateSmiFieldGetSignExtends ()
        testPrivateImmutableStringFieldAfterGc ()
        testPrivateUncheckedFieldAfterGc ()
        testPrivateFieldGetUncheckedRawCodeShape ()
        testPrivateFieldGetUncheckedSurvivesGc ()
        testFSharpArrayLengthAndGetAfterGc ()
        testFSharpArrayKnownLengthRawGet ()
        testFSharpByteArrayLengthAndGetAfterGc ()
        testFSharpByteArrayKnownLengthAndUncheckedGet ()
        testFSharpByteArrayAllocAndSet ()
        testFSharpByteArrayBigEndianUncheckedGets ()
        testFSharpArraySetOldToYoungAfterGc ()
        testPrivateMutableSmiSetAfterGc ()
        testPrivateMutableRefSetAfterGc ()
        testPrivateMutableRefSetOldToYoungAfterGc ()
        testPrivateMutableSmiUncheckedGetAfterGc ()
        testPrivateMutableSmiUncheckedSetAfterGc ()
        testScalarFieldBitmapNotForwardedAfterGc ()
        testFSharpArrayScalarElementNotForwardedAfterGc ()
        testReturnedRecordSurvivesSecondCall ()
        testFloatBoxRawValuesAndTags ()
        testFloatBoxRawCodeShapeAndCrossTarget ()
        testFloatBoxRawSlowPathAndGcPreservation ()
        testFloatBoxRawNurseryOverflowLoopGc ()
        printfn "  F# AGGREGATE FAST PATHS: ALL TESTS PASSED!"
        0
    with ex ->
        printfn "  F# AGGREGATE FAST PATH TEST FAILED: %s" ex.Message
        printfn "  %s" (ex.StackTrace.Split('\n').[0])
        1
