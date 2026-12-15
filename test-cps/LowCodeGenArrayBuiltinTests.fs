module TestCps.LowCodeGenArrayBuiltinTests

open Js.IR.LowIR
open Js.IR.Types
open Js.Runtime.Context
open TestRegs

type private RunResult = {
    Result: int64
    GcDelta: int64
    CodeBytes: int
}

let private smi (n: int64) = (n <<< 3) ||| 1L

let private program main : Program =
    { Functions = []
      Main = main }

let private setAllocEndToCurrent body =
    LetAllocPtr(ra 9000,
        LetPrim(ra 9001, LowBuiltin "CtxPtr", [],
            LetPtrAdd(ra 9002, Vreg (ra 9001), Lit ContextOffsets.AllocEnd,
                Store(W64, Vreg (ra 9002), Vreg (ra 9000), body))))

let private requireEq name expected actual =
    if actual <> expected then
        failwithf "%s: expected 0x%X, got 0x%X" name expected actual

let private requireGc name run =
    if run.GcDelta <= 0L then
        failwithf "%s: expected at least one minor GC, delta=%d" name run.GcDelta

let private runLow name main =
    let jit = Js.Program.ensureJitInitialized()
    let func, codeBytes = Js.Compile.Compile.compileLowProgramForTesting jit (program main)
    let beforeGc = Js.Runtime.Builtins.gcMinorCount()
    let result = Js.Compile.Compile.runWithHeapNamed ("cps-array-builtin-" + name) func
    let afterGc = Js.Runtime.Builtins.gcMinorCount()
    { Result = result
      GcDelta = afterGc - beforeGc
      CodeBytes = codeBytes }

let private sumAtoms atoms =
    let rec go nextV atoms =
        match atoms with
        | [] -> Return(Lit 0L)
        | [last] -> Return last
        | a :: b :: rest ->
            LetPrim(ri nextV, LowOp(IAdd W64), [a; b],
                go (nextV + 1) (Vreg (ri nextV) :: rest))
    go 10000 atoms

let private printOk name run =
    printfn
        "  [array-builtin] %-30s ok result=0x%X gc=%d code=%d"
        name
        run.Result
        run.GcDelta
        run.CodeBytes

let private testSmallArrayLengthGetHoleAndBounds () =
    let name = "small-len-get-hole-bounds"
    let main =
        LetJsNewArray(r 0, [Lit (smi 11L); Lit 7L; Lit (smi 22L)],
            LetPrim(r 1, LowBuiltin "arr_len_smi", [Vreg (r 0)],
                LetPrim(r 2, LowBuiltin "arr_get_index", [Vreg (r 0); Lit 0L],
                    LetPrim(r 3, LowBuiltin "arr_get_index", [Vreg (r 0); Lit 1L],
                        LetPrim(r 4, LowBuiltin "arr_get_index", [Vreg (r 0); Lit 3L],
                            LetPrim(r 5, LowBuiltin "arr_get_index", [Vreg (r 0); Lit -1L],
                                sumAtoms [Vreg (r 1); Vreg (r 2); Vreg (r 3); Vreg (r 4); Vreg (r 5)]))))))
    let run = runLow name main
    let expected = smi 3L + smi 11L + 3L + 3L + 3L
    requireEq name expected run.Result
    printOk name run

let private testArrayFastPathsPreserveLiveRegs () =
    let name = "preserve-live-regs"
    let main =
        LetAtom(ri 10, Lit 10L,
            LetAtom(ri 11, Lit 20L,
                LetAtom(ri 12, Lit 30L,
                    LetAtom(ri 13, Lit 40L,
                        LetAtom(ri 14, Lit 50L,
                            LetAtom(ri 15, Lit 60L,
                                LetAtom(ri 16, Lit 70L,
                                    LetJsNewArray(r 0, [Lit (smi 5L)],
                                        LetPrim(r 1, LowBuiltin "arr_get_index", [Vreg (r 0); Lit 0L],
                                            sumAtoms [Vreg (ri 10); Vreg (ri 11); Vreg (ri 12); Vreg (ri 13); Vreg (ri 14); Vreg (ri 15); Vreg (ri 16); Vreg (r 1)])))))))))
    let run = runLow name main
    let expected = 10L + 20L + 30L + 40L + 50L + 60L + 70L + smi 5L
    requireEq name expected run.Result
    printOk name run

let private testLargeArrayLengthAndGet () =
    let name = "large-len-get"
    let largeLen = 65535L
    let slot1Offset = Js.QuoteLang.TypedPtr.Offsets.LargeArrayData + 4L
    let main =
        LetPrim(r 0, LowBuiltin "arr_alloc", [Lit (smi largeLen)],
            HeapStore(W32, Vreg (r 0), slot1Offset, Lit (smi 42L),
                LetPrim(r 1, LowBuiltin "arr_len_smi", [Vreg (r 0)],
                    LetPrim(r 2, LowBuiltin "arr_get_index", [Vreg (r 0); Lit 1L],
                        LetPrim(r 3, LowBuiltin "arr_get_index", [Vreg (r 0); Lit 0L],
                            sumAtoms [Vreg (r 1); Vreg (r 2); Vreg (r 3)])))))
    let run = runLow name main
    let expected = smi largeLen + smi 42L + 3L
    requireEq name expected run.Result
    printOk name run

let private testLargeArrayAfterGc () =
    let name = "large-after-gc"
    let largeLen = 65535L
    let lastIndex = largeLen - 1L
    let lastSlotOffset = Js.QuoteLang.TypedPtr.Offsets.LargeArrayData + lastIndex * 4L
    let main =
        LetPrim(r 0, LowBuiltin "arr_alloc", [Lit (smi largeLen)],
            HeapStore(W32, Vreg (r 0), lastSlotOffset, Lit (smi 123L),
                setAllocEndToCurrent
                    (LetJsNewArray(r 1, [Lit (smi 1L)],
                        LetPrim(r 2, LowBuiltin "arr_len_smi", [Vreg (r 0)],
                            LetPrim(r 3, LowBuiltin "arr_get_index", [Vreg (r 0); Lit lastIndex],
                                sumAtoms [Vreg (r 2); Vreg (r 3)]))))))
    let run = runLow name main
    let expected = smi largeLen + smi 123L
    requireEq name expected run.Result
    requireGc name run
    printOk name run

let private testArrayFastPathsAfterGc () =
    let name = "after-gc"
    let main =
        LetJsNewArray(r 0, [Lit (smi 77L)],
            setAllocEndToCurrent
                (LetJsNewArray(r 1, [Lit (smi 1L)],
                    LetPrim(r 2, LowBuiltin "arr_len_smi", [Vreg (r 0)],
                        LetPrim(r 3, LowBuiltin "arr_get_index", [Vreg (r 0); Lit 0L],
                            sumAtoms [Vreg (r 2); Vreg (r 3)])))))
    let run = runLow name main
    let expected = smi 1L + smi 77L
    requireEq name expected run.Result
    requireGc name run
    printOk name run

let private testArrayPushFastPathNoGrow () =
    let name = "push-fast-nogrow"
    let main =
        LetJsNewArray(r 0, [],
            LetPrim(r 1, LowBuiltin "method_arr_push", [Vreg (r 0); Lit (smi 11L)],
                LetPrim(r 2, LowBuiltin "method_arr_push", [Vreg (r 0); Lit (smi 22L)],
                    LetPrim(r 3, LowBuiltin "arr_len_smi", [Vreg (r 0)],
                        LetPrim(r 4, LowBuiltin "arr_get_index", [Vreg (r 0); Lit 0L],
                            LetPrim(r 5, LowBuiltin "arr_get_index", [Vreg (r 0); Lit 1L],
                                sumAtoms [Vreg (r 1); Vreg (r 2); Vreg (r 3); Vreg (r 4); Vreg (r 5)]))))))
    let run = runLow name main
    let expected = smi 1L + smi 2L + smi 2L + smi 11L + smi 22L
    requireEq name expected run.Result
    printOk name run

let private testArrayPushFallbackGrowth () =
    let name = "push-fallback-growth"
    let main =
        LetJsNewArray(r 0, [],
            LetPrim(r 1, LowBuiltin "method_arr_push", [Vreg (r 0); Lit (smi 10L)],
                LetPrim(r 2, LowBuiltin "method_arr_push", [Vreg (r 0); Lit (smi 20L)],
                    LetPrim(r 3, LowBuiltin "method_arr_push", [Vreg (r 0); Lit (smi 30L)],
                        LetPrim(r 4, LowBuiltin "method_arr_push", [Vreg (r 0); Lit (smi 40L)],
                            // The empty inline array has capacity 4, so this fifth push
                            // exercises the runtime fallback and forwarding path.
                            LetPrim(r 5, LowBuiltin "method_arr_push", [Vreg (r 0); Lit (smi 50L)],
                                LetPrim(r 6, LowBuiltin "arr_len_smi", [Vreg (r 0)],
                                    LetPrim(r 7, LowBuiltin "arr_get_index", [Vreg (r 0); Lit 4L],
                                        sumAtoms [Vreg (r 5); Vreg (r 6); Vreg (r 7)]))))))))
    let run = runLow name main
    let expected = smi 5L + smi 5L + smi 50L
    requireEq name expected run.Result
    printOk name run

let private testArrayPushOldToYoungAfterGc () =
    let name = "push-old-young-gc"
    Js.Program.ensureJitInitialized() |> ignore
    let left = Js.IR.LowerToLowIR.allocPermanentString "old"
    let right = Js.IR.LowerToLowIR.allocPermanentString "young"
    if left = 3L || right = 3L then
        failwith "permanent string allocator was not initialized"
    let main =
        LetJsNewArray(r 0, [],
            setAllocEndToCurrent
                (LetJsNewArray(r 2, [Lit (smi 7L)],
                    LetPrim(r 10, LowBuiltin "str_concat", [Lit left; Lit right],
                        LetPrim(r 1, LowBuiltin "method_arr_push", [Vreg (r 0); Vreg (r 10)],
                            LetAtom(r 10, Lit 3L,
                                setAllocEndToCurrent
                                    (LetJsNewArray(r 3, [Lit (smi 8L)],
                                        LetPrim(r 4, LowBuiltin "arr_get_index", [Vreg (r 0); Lit 0L],
                                            LetPrim(ri 5, LowBuiltin "fsharp_string_length_value", [Vreg (r 4)],
                                                Return(Vreg (ri 5))))))))))))
    let run = runLow name main
    requireEq name 8L run.Result
    if run.GcDelta < 2L then
        failwithf "%s: expected at least two minor GCs, delta=%d" name run.GcDelta
    printOk name run

let private testArrayPushOldGrowthToYoungAfterGc () =
    let name = "push-old-growth-young-gc"
    Js.Program.ensureJitInitialized() |> ignore
    let left = Js.IR.LowerToLowIR.allocPermanentString "old"
    let right = Js.IR.LowerToLowIR.allocPermanentString "young"
    if left = 3L || right = 3L then
        failwith "permanent string allocator was not initialized"
    let afterSecondGc =
        LetJsNewArray(r 7, [Lit (smi 8L)],
            LetPrim(r 8, LowBuiltin "arr_get_index", [Vreg (r 0); Lit 4L],
                LetPrim(ri 9, LowBuiltin "fsharp_string_length_value", [Vreg (r 8)],
                    Return(Vreg (ri 9)))))
    let afterGrowthPush =
        LetAtom(r 10, Lit 3L,
            setAllocEndToCurrent afterSecondGc)
    let afterFirstGc =
        LetJsNewArray(r 5, [Lit (smi 7L)],
            LetPrim(r 10, LowBuiltin "str_concat", [Lit left; Lit right],
                LetPrim(r 6, LowBuiltin "method_arr_push", [Vreg (r 0); Vreg (r 10)],
                    afterGrowthPush)))
    let main =
        LetJsNewArray(r 0, [],
            LetPrim(r 1, LowBuiltin "method_arr_push", [Vreg (r 0); Lit (smi 1L)],
                LetPrim(r 2, LowBuiltin "method_arr_push", [Vreg (r 0); Lit (smi 2L)],
                    LetPrim(r 3, LowBuiltin "method_arr_push", [Vreg (r 0); Lit (smi 3L)],
                        LetPrim(r 4, LowBuiltin "method_arr_push", [Vreg (r 0); Lit (smi 4L)],
                            setAllocEndToCurrent afterFirstGc)))))
    let run = runLow name main
    requireEq name 8L run.Result
    if run.GcDelta < 2L then
        failwithf "%s: expected at least two minor GCs, delta=%d" name run.GcDelta
    printOk name run

let runAll () =
    printfn ""
    printfn "=============================================="
    printfn "  LowCodeGen Array Builtin Fast-Path Tests"
    printfn "=============================================="
    try
        testSmallArrayLengthGetHoleAndBounds ()
        testArrayFastPathsPreserveLiveRegs ()
        testLargeArrayLengthAndGet ()
        testLargeArrayAfterGc ()
        testArrayFastPathsAfterGc ()
        testArrayPushFastPathNoGrow ()
        testArrayPushFallbackGrowth ()
        testArrayPushOldToYoungAfterGc ()
        testArrayPushOldGrowthToYoungAfterGc ()
        printfn "  ARRAY BUILTIN FAST PATHS: ALL TESTS PASSED!"
        0
    with ex ->
        printfn "  ARRAY BUILTIN FAST PATH TEST FAILED: %s" ex.Message
        printfn "  %s" (ex.StackTrace.Split('\n').[0])
        1
