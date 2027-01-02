module TestCps.LinearCpsOptimizeTests

open Js.IR.Ident
open Js.IR.Linearity
open Js.IR.Types
open Js.IR.SemanticDomains

module CPS = Js.IR.CpsConvert
module HL = Js.IR.HighLang

let private withEnv name value f =
    let old = System.Environment.GetEnvironmentVariable name
    try
        System.Environment.SetEnvironmentVariable(name, value)
        f()
    finally
        System.Environment.SetEnvironmentVariable(name, old)

let private expect label condition =
    if condition then
        printfn "  PASS: %s" label
        0
    else
        printfn "  FAIL: %s" label
        1

let private cpsBuiltin domain name =
    CPS.CpsSemanticBuiltin(HL.semanticBuiltinRef domain name)

let private fsharpCpsBuiltin name =
    cpsBuiltin FSharpSemantics name

let private testCpsBuiltinRejectedBeforeLinearization () =
    let rejectsLegacy =
        try
            linearizePrim (CPS.CpsBuiltin "method_str_slice") |> ignore
            false
        with _ ->
            true
    let explicitPrim = linearizePrim (cpsBuiltin JavaScriptSemantics "method_str_slice")
    expect
        "linear CPS rejects legacy CPS builtins and accepts explicit semantic primitives"
        (rejectsLegacy
         && (match explicitPrim with
             | LSemanticBuiltin({ Domain = JavaScriptSemantics; Name = "method_str_slice" }) ->
                 true
             | _ ->
                 false))

let private testCpsSemanticBuiltinMismatchRejectedBeforeLinearization () =
    let mismatchRejected =
        try
            linearizePrim (CPS.CpsSemanticBuiltin({ Domain = JavaScriptSemantics; Name = "fsharp_array_len_smi" })) |> ignore
            false
        with _ ->
            true
    let validPreserved =
        match linearizePrim (CPS.CpsSemanticBuiltin({ Domain = FSharpSemantics; Name = "fsharp_array_len_smi" })) with
        | LSemanticBuiltin({ Domain = FSharpSemantics; Name = "fsharp_array_len_smi" }) -> true
        | _ -> false
    expect
        "linear CPS rejects mismatched semantic builtin domains before linearization"
        (mismatchRejected && validPreserved)

let private samePrimForTest target prim =
    match lprimBuiltinName target, lprimBuiltinName prim with
    | Some targetName, Some primName -> targetName = primName
    | _ -> prim = target

let rec private countPrim target expr =
    match expr with
    | LLetPrim(_, prim, _, body) ->
        (if samePrimForTest target prim then 1 else 0) + countPrim target body
    | LLetCont(_, _, _, contBody, body) ->
        countPrim target contBody + countPrim target body
    | LLetVal(_, _, body)
    | LLetLoad(_, _, _, _, body)
    | LStore(_, _, _, body)
    | LLetAllocBox(_, _, body)
    | LLetLoadBox(_, _, body)
    | LStoreBox(_, _, body)
    | LLetMakeClosure(_, _, _, body)
    | LLetEnvGet(_, _, _, body)
    | LLetJsPropGet(_, _, _, body)
    | LJsPropSet(_, _, _, body)
    | LLetJsPropGetDyn(_, _, _, body)
    | LJsPropSetDyn(_, _, _, body)
    | LLetJsNewArray(_, _, body)
    | LLetFuncAddr(_, _, body)
    | LLetICGet(_, _, _, _, body)
    | LPushCatch(_, body)
    | LPopCatch body
    | LGuard(_, _, _, body)
    | LCall(_, _, _, body)
    | LCallIndirect(_, _, _, body)
    | LJsCall(_, _, _, body)
    | LJsCallIndirect(_, _, _, body)
    | LJsClosureCall(_, _, _, body)
    | LInternalClosureCall(_, _, _, body) ->
        countPrim target body
    | LIfTaggedBool(_, thn, els)
    | LIfRawBool(_, thn, els) ->
        countPrim target thn + countPrim target els
    | LTry(body, catches, catchAll) ->
        countPrim target body
        + (catches |> List.sumBy (fun (_, _, handler) -> countPrim target handler))
        + (catchAll |> Option.map (countPrim target) |> Option.defaultValue 0)
    | LAppCont _
    | LThrow _
    | LTransfer _
    | LHalt _ ->
        0

let private bindsConstThenHalts expected expr =
    match expr with
    | LLetVal(v, LConst n, LHalt(LVar h)) ->
        v = h && n = expected
    | LHalt(LConst n) ->
        n = expected
    | _ ->
        false

let private testFreshFSharpArrayProjectionForwards () =
    let arr = Js.IR.Ident.make "arr" 7
    let value = Js.IR.Ident.make "value" 7
    let getPrim = LBuiltin "fsharp_array_get_index"
    let program: CPS.CpsProgram =
        { Functions = []
          Main =
            CPS.CpsLetPrim(
                arr,
                fsharpCpsBuiltin "fsharp_array_new:gc=0",
                [CPS.CpsConst 11L; CPS.CpsConst 22L],
                CPS.CpsLetPrim(
                    value,
                    fsharpCpsBuiltin "fsharp_array_get_index",
                    [CPS.CpsVar arr; CPS.CpsConst 1L],
                    CPS.CpsHalt(CPS.CpsVar value))) }
    let optimized =
        withEnv "JS_LINEAR_FSHARP_AGG" "1" (fun () -> linearizeProgram program)

    expect
        "linear CPS forwards fresh F# array element reads"
        (countPrim (LBuiltin "fsharp_array_new:gc=0") optimized.Main = 0
         && countPrim getPrim optimized.Main = 0
         && bindsConstThenHalts 22L optimized.Main)

let private testFreshFSharpArrayKnownLengthProjectionForwards () =
    let arr = Js.IR.Ident.make "arr" 11
    let value = Js.IR.Ident.make "value" 11
    let getPrim = LBuiltin "fsharp_array_get_index_raw_known_length"
    let program: CPS.CpsProgram =
        { Functions = []
          Main =
            CPS.CpsLetPrim(
                arr,
                fsharpCpsBuiltin "fsharp_array_new:gc=0",
                [CPS.CpsConst 11L; CPS.CpsConst 22L],
                CPS.CpsLetPrim(
                    value,
                    fsharpCpsBuiltin "fsharp_array_get_index_raw_known_length",
                    [CPS.CpsVar arr; CPS.CpsConst 1L; CPS.CpsConst 2L],
                    CPS.CpsHalt(CPS.CpsVar value))) }
    let optimized =
        withEnv "JS_LINEAR_FSHARP_AGG" "1" (fun () -> linearizeProgram program)

    expect
        "linear CPS forwards fresh F# known-length array element reads"
        (countPrim (LBuiltin "fsharp_array_new:gc=0") optimized.Main = 0
         && countPrim getPrim optimized.Main = 0
         && bindsConstThenHalts 22L optimized.Main)

let private testFreshFSharpArrayLengthForwards () =
    let arr = Js.IR.Ident.make "arr" 8
    let len = Js.IR.Ident.make "len" 8
    let lenPrim = LBuiltin "fsharp_array_len_smi"
    let program: CPS.CpsProgram =
        { Functions = []
          Main =
            CPS.CpsLetPrim(
                arr,
                fsharpCpsBuiltin "fsharp_array_new:gc=0",
                [CPS.CpsConst 11L; CPS.CpsConst 22L],
                CPS.CpsLetPrim(
                    len,
                    fsharpCpsBuiltin "fsharp_array_len_smi",
                    [CPS.CpsVar arr],
                    CPS.CpsHalt(CPS.CpsVar len))) }
    let optimized =
        withEnv "JS_LINEAR_FSHARP_AGG" "1" (fun () -> linearizeProgram program)

    expect
        "linear CPS forwards fresh F# array length reads"
        (countPrim (LBuiltin "fsharp_array_new:gc=0") optimized.Main = 0
         && countPrim lenPrim optimized.Main = 0
         && bindsConstThenHalts 17L optimized.Main)

let private testFreshFSharpPrivateUncheckedFieldGetForwards () =
    let tuple = Js.IR.Ident.make "tuple" 9
    let value = Js.IR.Ident.make "value" 9
    let ctorPrim = LBuiltin "fsharp_tuple_new:gc=0"
    let getPrim = LBuiltin "fsharp_private_immutable_field_get_unchecked"
    let program: CPS.CpsProgram =
        { Functions = []
          Main =
            CPS.CpsLetPrim(
                tuple,
                fsharpCpsBuiltin "fsharp_tuple_new:gc=0",
                [CPS.CpsConst 11L; CPS.CpsConst 22L],
                CPS.CpsLetPrim(
                    value,
                    fsharpCpsBuiltin "fsharp_private_immutable_field_get_unchecked",
                    [CPS.CpsVar tuple; CPS.CpsConst 1L],
                    CPS.CpsHalt(CPS.CpsVar value))) }
    let optimized =
        withEnv "JS_LINEAR_FSHARP_AGG" "1" (fun () -> linearizeProgram program)

    expect
        "linear CPS forwards fresh F# unchecked private field reads"
        (countPrim ctorPrim optimized.Main = 0
         && countPrim getPrim optimized.Main = 0
         && bindsConstThenHalts 22L optimized.Main)

let private testFreshFSharpPrivateUnionTagForwards () =
    let union = Js.IR.Ident.make "union" 10
    let tag = Js.IR.Ident.make "tag" 10
    let ctorPrim = LBuiltin "fsharp_union_new:Test.Union:Case:gc=0"
    let tagPrim = LBuiltin "fsharp_private_union_tag"
    let program: CPS.CpsProgram =
        { Functions = []
          Main =
            CPS.CpsLetPrim(
                union,
                fsharpCpsBuiltin "fsharp_union_new:Test.Union:Case:gc=0",
                [CPS.CpsConst 33L; CPS.CpsConst 44L],
                CPS.CpsLetPrim(
                    tag,
                    fsharpCpsBuiltin "fsharp_private_union_tag",
                    [CPS.CpsVar union],
                    CPS.CpsHalt(CPS.CpsVar tag))) }
    let optimized =
        withEnv "JS_LINEAR_FSHARP_AGG" "1" (fun () -> linearizeProgram program)

    expect
        "linear CPS forwards fresh F# private union tag reads"
        (countPrim ctorPrim optimized.Main = 0
         && countPrim tagPrim optimized.Main = 0
         && bindsConstThenHalts 33L optimized.Main)

/// A name may now appear at any number of use sites, so the aggregate scan must
/// keep recognising an aggregate after it has already been read through. Two
/// reads of distinct slots must both forward, and the constructor must still go.
let private testFreshFSharpAggregateReadTwiceForwardsBothSlots () =
    let arr = Js.IR.Ident.make "arr" 12
    let first = Js.IR.Ident.make "first" 12
    let second = Js.IR.Ident.make "second" 12
    let sum = Js.IR.Ident.make "sum" 12
    let getPrim = LBuiltin "fsharp_array_get_index"
    let program: CPS.CpsProgram =
        { Functions = []
          Main =
            CPS.CpsLetPrim(
                arr,
                fsharpCpsBuiltin "fsharp_array_new:gc=0",
                [CPS.CpsConst 11L; CPS.CpsConst 22L],
                CPS.CpsLetPrim(
                    first,
                    fsharpCpsBuiltin "fsharp_array_get_index",
                    [CPS.CpsVar arr; CPS.CpsConst 0L],
                    CPS.CpsLetPrim(
                        second,
                        fsharpCpsBuiltin "fsharp_array_get_index",
                        [CPS.CpsVar arr; CPS.CpsConst 1L],
                        CPS.CpsLetPrim(
                            sum,
                            CPS.CpsOp(IAdd W64),
                            [CPS.CpsVar first; CPS.CpsVar second],
                            CPS.CpsHalt(CPS.CpsVar sum))))) }
    let optimized =
        withEnv "JS_LINEAR_FSHARP_AGG" "1" (fun () -> linearizeProgram program)

    expect
        "linear CPS forwards both reads when one fresh F# aggregate is read twice"
        (countPrim (LBuiltin "fsharp_array_new:gc=0") optimized.Main = 0
         && countPrim getPrim optimized.Main = 0)

/// The same aggregate read through an alias binding: the alias and the original
/// name both refer to it, and neither is retired by being used.
let private testFreshFSharpAggregateReadThroughAliasAndOriginal () =
    let arr = Js.IR.Ident.make "arr" 13
    let alias = Js.IR.Ident.make "alias" 13
    let first = Js.IR.Ident.make "first" 13
    let second = Js.IR.Ident.make "second" 13
    let sum = Js.IR.Ident.make "sum" 13
    let getPrim = LBuiltin "fsharp_array_get_index"
    let program: CPS.CpsProgram =
        { Functions = []
          Main =
            CPS.CpsLetPrim(
                arr,
                fsharpCpsBuiltin "fsharp_array_new:gc=0",
                [CPS.CpsConst 11L; CPS.CpsConst 22L],
                CPS.CpsLetVal(
                    alias,
                    CPS.CpsVar arr,
                    CPS.CpsLetPrim(
                        first,
                        fsharpCpsBuiltin "fsharp_array_get_index",
                        [CPS.CpsVar alias; CPS.CpsConst 0L],
                        CPS.CpsLetPrim(
                            second,
                            fsharpCpsBuiltin "fsharp_array_get_index",
                            [CPS.CpsVar arr; CPS.CpsConst 1L],
                            CPS.CpsLetPrim(
                                sum,
                                CPS.CpsOp(IAdd W64),
                                [CPS.CpsVar first; CPS.CpsVar second],
                                CPS.CpsHalt(CPS.CpsVar sum)))))) }
    let optimized =
        withEnv "JS_LINEAR_FSHARP_AGG" "1" (fun () -> linearizeProgram program)

    expect
        "linear CPS forwards fresh F# aggregate reads through both an alias and the original"
        (countPrim (LBuiltin "fsharp_array_new:gc=0") optimized.Main = 0
         && countPrim getPrim optimized.Main = 0)

let private testFreshFSharpAggregateRepeatedVarSlotForwards () =
    let elem = Js.IR.Ident.make "elem" 14
    let arr = Js.IR.Ident.make "arr" 14
    let first = Js.IR.Ident.make "first" 14
    let second = Js.IR.Ident.make "second" 14
    let sum = Js.IR.Ident.make "sum" 14
    let ctorPrim = LBuiltin "fsharp_array_new:gc=0"
    let program: CPS.CpsProgram =
        { Functions = []
          Main =
            CPS.CpsLetPrim(
                elem,
                fsharpCpsBuiltin "fsharp_array_len_smi",
                [CPS.CpsConst 5L],
                CPS.CpsLetPrim(
                    arr,
                    fsharpCpsBuiltin "fsharp_array_new:gc=0",
                    [CPS.CpsVar elem; CPS.CpsConst 22L],
                    CPS.CpsLetPrim(
                        first,
                        fsharpCpsBuiltin "fsharp_array_get_index",
                        [CPS.CpsVar arr; CPS.CpsConst 0L],
                        CPS.CpsLetPrim(
                            second,
                            fsharpCpsBuiltin "fsharp_array_get_index",
                            [CPS.CpsVar arr; CPS.CpsConst 0L],
                            CPS.CpsLetPrim(
                                sum,
                                CPS.CpsOp(IAdd W64),
                                [CPS.CpsVar first; CPS.CpsVar second],
                                CPS.CpsHalt(CPS.CpsVar sum)))))) }
    let optimized =
        withEnv "JS_LINEAR_FSHARP_AGG" "1" (fun () -> linearizeProgram program)

    expect
        "linear CPS forwards repeated reads of the same variable-backed slot"
        (countPrim ctorPrim optimized.Main = 0
         && countPrim (LBuiltin "fsharp_array_get_index") optimized.Main = 0
         && countPrim (LBuiltin "fsharp_array_len_smi") optimized.Main = 1)

let private runtimeCpsBuiltin name =
    cpsBuiltin RuntimeSemantics name

let private smiLit (n: int64) = (n <<< 3) ||| 1L

let private runCpsJitWithGc label (program: CPS.CpsProgram) =
    let optimized =
        withEnv "JS_LINEAR_FSHARP_AGG" "1" (fun () -> linearizeProgram program)
#if TEST_NATIVE
    use table = new Js.Runtime.NativeFuncTable.NativeFuncTable(1024)
    let low =
        Js.Runtime.NativeFuncTable.withLoweringHooks table (fun () ->
            Js.IR.LowerToLowIR.lowerProgram optimized false false)
    use heap = new Js.NativeHostBackend.NativeHeapHost.NativeHeap(1 <<< 20)
    let result = Js.NativeHostBackend.NativeHeapHost.run heap table true low
    optimized, low, result, heap.GcCount
#else
    let low = Js.IR.LowerToLowIR.lowerProgram optimized true false
    let jit = Js.Program.ensureJitInitialized ()
    let func, _codeBytes = Js.Compile.Compile.compileLowProgramForTesting jit low
    let beforeGc = Js.Runtime.Builtins.gcMinorCount ()
    let result = Js.Compile.Compile.runWithHeapNamed ("cps-sroa-" + label) func
    let afterGc = Js.Runtime.Builtins.gcMinorCount ()
    optimized, low, result, afterGc - beforeGc
#endif

let private forceNextGcCps (body: CPS.CpsExpr) : CPS.CpsExpr =
    let ap = Js.IR.Ident.genStated "sroa_ap" ValueKind.RawAddr
    let ctx = Js.IR.Ident.genStated "sroa_ctx" ValueKind.RawAddr
    let endAddr = Js.IR.Ident.genStated "sroa_end" ValueKind.RawAddr
    CPS.CpsLetPrim(
        ap,
        runtimeCpsBuiltin "AllocPtr",
        [],
        CPS.CpsLetPrim(
            ctx,
            runtimeCpsBuiltin "CtxPtr",
            [],
            CPS.CpsLetPrim(
                endAddr,
                CPS.CpsOp(IAdd W64),
                [CPS.CpsVar ctx; CPS.CpsConst Js.IR.RuntimeContextLayout.AllocEnd],
                CPS.CpsStore(W64, CPS.CpsVar endAddr, CPS.CpsVar ap, body))))

let private testLocalRecordReferenceStore () =
    let ctor = "fsharp_record_new:Cell:gc=1"
    let setter = "fsharp_private_field_set_unchecked"
    let cell = genStated "cell" ValueKind.Ref
    let alias = genStated "alias" ValueKind.Ref
    let replacement = genStated "replacement" ValueKind.Ref
    let before = genStated "before" ValueKind.Value
    let after = genStated "after" ValueKind.Value
    let loaded = genStated "loaded" ValueKind.Value
    let result = genStated "result" ValueKind.Int
    let ignored = genStated "ignored" ValueKind.Int
    let bind v name args body = CPS.CpsLetPrim(v, fsharpCpsBuiltin name, args, body)
    let read v = bind v "fsharp_private_immutable_field_get" [CPS.CpsVar cell; CPS.CpsConst 0L]
    let write v = bind ignored setter [CPS.CpsVar alias; CPS.CpsConst 0L; CPS.CpsVar v]
    let program body : CPS.CpsProgram =
        { Functions = []
          Main =
            CPS.CpsLetAllocBox(replacement, CPS.CpsConst (smiLit 35L),
                bind cell ctor [CPS.CpsConst (smiLit 7L)] (
                    CPS.CpsLetVal(alias, CPS.CpsVar cell, read before body))) }
    let gcBox = genStated "gcBox" ValueKind.Ref
    let old = genStated "old" ValueKind.Value
    let body =
        CPS.CpsHalt(CPS.CpsVar result)
        |> fun rest -> CPS.CpsLetPrim(result, CPS.CpsOp(IAdd W64), [CPS.CpsVar old; CPS.CpsVar loaded], rest)
        |> fun rest -> CPS.CpsLetLoadBox(loaded, CPS.CpsVar after, rest)
        |> read after
        |> fun rest -> CPS.CpsLetLoadBox(old, CPS.CpsVar gcBox, rest)
        |> fun rest -> CPS.CpsLetAllocBox(gcBox, CPS.CpsVar before, rest)
        |> forceNextGcCps
        |> write replacement
    let opt, _, value, collections = runCpsJitWithGc "local-store" (program body)
    let k = gen "join"
    let joined =
        CPS.CpsLetCont(k, [], CPS.OneShot, read after (CPS.CpsHalt(CPS.CpsVar after)),
                       write replacement (CPS.CpsAppCont(k, [])))
    let retained expr =
        let opt = withEnv "JS_LINEAR_FSHARP_AGG" "1" (fun () -> linearizeProgram (program expr))
        countPrim (LBuiltin ctor) opt.Main = 1 && countPrim (LBuiltin setter) opt.Main = 1
    expect "local reference store preserves earlier reads and the replacement across collection"
        (value = smiLit 7L + smiLit 35L && collections > 0L
         && countPrim (LBuiltin ctor) opt.Main = 0 && countPrim (LBuiltin setter) opt.Main = 0)
    + expect "stores across joins, through self references or into escaping records stay observable"
        (retained joined
         && retained (write cell (read after (CPS.CpsHalt(CPS.CpsVar after))))
         && retained (write replacement (CPS.CpsHalt(CPS.CpsVar cell))))

let private testCrossBranchOptionSomeEliminated () =
    let buildProg condVal =
        let opt = Js.IR.Ident.genStated "opt" ValueKind.Ref
        let tag = Js.IR.Ident.genStated "tag" ValueKind.Int
        let isSome = Js.IR.Ident.genStated "isSome" ValueKind.Int
        let isNone = Js.IR.Ident.genStated "isNone" ValueKind.Int
        let payload = Js.IR.Ident.genStated "payload" ValueKind.Int
        let x = Js.IR.Ident.genStated "x" ValueKind.Int
        let res = Js.IR.Ident.genStated "res" ValueKind.Int
        { CPS.Functions = []
          CPS.Main =
            CPS.CpsLetVal(
                x,
                CPS.CpsConst (smiLit 35L),
                CPS.CpsLetPrim(
                    opt,
                    fsharpCpsBuiltin "fsharp_union_new:__FSharpOption:Some:gc=0",
                    [CPS.CpsConst (smiLit 1L); CPS.CpsVar x],
                    CPS.CpsLetPrim(
                        tag,
                        fsharpCpsBuiltin "fsharp_private_union_tag",
                        [CPS.CpsVar opt],
                        CPS.CpsLetPrim(
                            isSome,
                            CPS.CpsOp(ICmp(W64, Eq)),
                            [CPS.CpsVar tag; CPS.CpsConst (smiLit 1L)],
                            CPS.CpsIfRawBool(
                                CPS.CpsVar isSome,
                                CPS.CpsIfTaggedBool(
                                    CPS.CpsConst condVal,
                                    CPS.CpsLetPrim(
                                        payload,
                                        fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                                        [CPS.CpsVar opt; CPS.CpsConst 1L],
                                        CPS.CpsLetPrim(
                                            res,
                                            CPS.CpsOp(IAdd W64),
                                            [CPS.CpsVar payload; CPS.CpsConst (7L <<< 3)],
                                            CPS.CpsHalt(CPS.CpsVar res))),
                                    CPS.CpsLetPrim(
                                        isNone,
                                        CPS.CpsOp(ICmp(W64, Eq)),
                                        [CPS.CpsVar opt; CPS.CpsConst (smiLit 0L)],
                                        CPS.CpsIfRawBool(
                                            CPS.CpsVar isNone,
                                            CPS.CpsHalt(CPS.CpsConst (smiLit 999L)),
                                            CPS.CpsHalt(CPS.CpsConst (smiLit 12L))))),
                                CPS.CpsHalt(CPS.CpsConst (smiLit -1L))))))) }
    let opt1, _, r1, _ = runCpsJitWithGc "cross-branch-opt-true" (buildProg Tag.True)
    let _, _, r2, _ = runCpsJitWithGc "cross-branch-opt-false" (buildProg Tag.False)
    expect
        "cross-branch SROA eliminates __FSharpOption across LIfRawBool/LIfTaggedBool branches"
        (countPrim (LBuiltin "fsharp_union_new:__FSharpOption:Some:gc=0") opt1.Main = 0
         && countPrim (LBuiltin "fsharp_private_union_tag") opt1.Main = 0
         && countPrim (LBuiltin "fsharp_private_immutable_field_get_smi") opt1.Main = 0
         && r1 = smiLit 42L
         && r2 = smiLit 12L)

let private testCrossBranchRecordAcrossBranchesAndLocalLetCont () =
    let buildProg condVal =
        let pt = Js.IR.Ident.genStated "pt" ValueKind.Ref
        let x = Js.IR.Ident.genStated "x" ValueKind.Int
        let y = Js.IR.Ident.genStated "y" ValueKind.Int
        let k = Js.IR.Ident.gen "join_pt"
        let p = Js.IR.Ident.genStated "p" ValueKind.Int
        let fx = Js.IR.Ident.genStated "fx" ValueKind.Int
        let fx2 = Js.IR.Ident.genStated "fx2" ValueKind.Int
        let fy = Js.IR.Ident.genStated "fy" ValueKind.Int
        let sum = Js.IR.Ident.genStated "sum" ValueKind.Int
        { CPS.Functions = []
          CPS.Main =
            CPS.CpsLetVal(
                x,
                CPS.CpsConst 10L,
                CPS.CpsLetVal(
                    y,
                    CPS.CpsConst 20L,
                    CPS.CpsLetPrim(
                        pt,
                        fsharpCpsBuiltin "fsharp_record_new:Point:gc=0",
                        [CPS.CpsVar x; CPS.CpsVar y],
                        CPS.CpsLetCont(
                            k,
                            [p],
                            CPS.OneShot,
                            CPS.CpsLetPrim(
                                fy,
                                fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                                [CPS.CpsVar pt; CPS.CpsConst 1L],
                                CPS.CpsLetPrim(
                                    sum,
                                    CPS.CpsOp(IAdd W64),
                                    [CPS.CpsVar p; CPS.CpsVar fy],
                                    CPS.CpsHalt(CPS.CpsVar sum))),
                            CPS.CpsIfRawBool(
                                CPS.CpsConst condVal,
                                CPS.CpsLetPrim(
                                    fx,
                                    fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                                    [CPS.CpsVar pt; CPS.CpsConst 0L],
                                    CPS.CpsAppCont(k, [CPS.CpsVar fx])),
                                CPS.CpsLetPrim(
                                    fx2,
                                    fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                                    [CPS.CpsVar pt; CPS.CpsConst 0L],
                                    CPS.CpsAppCont(k, [CPS.CpsVar fx2]))))))) }
    let opt1, _, r1, _ = runCpsJitWithGc "cross-branch-rec-1" (buildProg 1L)
    let _, _, r0, _ = runCpsJitWithGc "cross-branch-rec-0" (buildProg 0L)
    expect
        "cross-branch SROA eliminates record across LIfRawBool and local OneShot LLetCont"
        (countPrim (LBuiltin "fsharp_record_new:Point:gc=0") opt1.Main = 0
         && countPrim (LBuiltin "fsharp_private_immutable_field_get_smi") opt1.Main = 0
         && r1 = 30L
         && r0 = 30L)

let private testCrossBranchShadowedSourceElemSnapshots () =
    let x = Js.IR.Ident.make "x" 15
    let y = Js.IR.Ident.make "y" 15
    let tup = Js.IR.Ident.genStated "tup" ValueKind.Ref
    let f0 = Js.IR.Ident.genStated "f0" ValueKind.Int
    let f1 = Js.IR.Ident.genStated "f1" ValueKind.Int
    let prog: CPS.CpsProgram =
        { Functions = []
          Main =
            CPS.CpsLetVal(
                x,
                CPS.CpsConst 11L,
                CPS.CpsLetVal(
                    y,
                    CPS.CpsConst 22L,
                    CPS.CpsLetPrim(
                        tup,
                        fsharpCpsBuiltin "fsharp_tuple_new:gc=0",
                        [CPS.CpsVar x; CPS.CpsVar y],
                        CPS.CpsLetVal(
                            x,
                            CPS.CpsConst 999L,
                            CPS.CpsIfRawBool(
                                CPS.CpsConst 1L,
                                CPS.CpsLetPrim(
                                    f0,
                                    fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                                    [CPS.CpsVar tup; CPS.CpsConst 0L],
                                    CPS.CpsHalt(CPS.CpsVar f0)),
                                CPS.CpsLetPrim(
                                    f1,
                                    fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                                    [CPS.CpsVar tup; CPS.CpsConst 1L],
                                    CPS.CpsHalt(CPS.CpsVar f1))))))) }
    let opt, _, res, _ = runCpsJitWithGc "cross-branch-snapshot" prog
    expect
        "cross-branch SROA snapshots shadowed source atoms before dropping constructor"
        (countPrim (LBuiltin "fsharp_tuple_new:gc=0") opt.Main = 0
         && res = 11L)

let private testJoinContOptionSomeNoneScalarizedWithRawPayload () =
    let buildProg condVal =
        let k = Js.IR.Ident.gen "join_opt"
        let opt = Js.IR.Ident.genStated "opt" ValueKind.Value
        let isNone = Js.IR.Ident.genStated "isNone" ValueKind.Int
        let payload = Js.IR.Ident.genStated "payload" ValueKind.Int
        let res = Js.IR.Ident.genStated "res" ValueKind.Int
        let x = Js.IR.Ident.genStated "x" ValueKind.Int
        let someVar = Js.IR.Ident.genStated "someVar" ValueKind.Ref
        { CPS.Functions = []
          CPS.Main =
            CPS.CpsLetCont(
                k,
                [opt],
                CPS.OneShot,
                CPS.CpsLetPrim(
                    isNone,
                    CPS.CpsOp(ICmp(W64, Eq)),
                    [CPS.CpsVar opt; CPS.CpsConst (smiLit 0L)],
                    CPS.CpsIfRawBool(
                        CPS.CpsVar isNone,
                        CPS.CpsHalt(CPS.CpsConst 0L),
                        CPS.CpsLetPrim(
                            payload,
                            fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                            [CPS.CpsVar opt; CPS.CpsConst 1L],
                            CPS.CpsLetPrim(
                                res,
                                CPS.CpsOp(IAdd W64),
                                [CPS.CpsVar payload; CPS.CpsConst 10L],
                                CPS.CpsHalt(CPS.CpsVar res))))),
                CPS.CpsIfRawBool(
                    CPS.CpsConst condVal,
                    CPS.CpsLetVal(
                        x,
                        CPS.CpsConst 32L,
                        CPS.CpsLetPrim(
                            someVar,
                            fsharpCpsBuiltin "fsharp_union_new:__FSharpOption:Some:gc=0",
                            [CPS.CpsConst (smiLit 1L); CPS.CpsVar x],
                            CPS.CpsAppCont(k, [CPS.CpsVar someVar]))),
                    CPS.CpsAppCont(k, [CPS.CpsConst (smiLit 0L)]))) }
    let opt1, _, r1, _ = runCpsJitWithGc "join-opt-some" (buildProg 1L)
    let opt0, _, r0, _ = runCpsJitWithGc "join-opt-none" (buildProg 0L)
    expect
        "join-continuation scalarizes __FSharpOption Some/None across branches"
        (countPrim (LBuiltin "fsharp_union_new:__FSharpOption:Some:gc=0") opt1.Main = 0
         && countPrim (LBuiltin "fsharp_private_immutable_field_get_smi") opt1.Main = 0
         && countPrim (LBuiltin "fsharp_union_new:__FSharpOption:Some:gc=0") opt0.Main = 0
         && r1 = 42L
         && r0 = 0L)

let private testJoinContOptionSomeNoneScalarizedWithGcRootPayloadAcrossGc () =
    let buildProg (condArg: int64) =
        let helperFn = Js.IR.Ident.withKind ValueKind.Value (Js.IR.Ident.src "opt_join_gc_helper")
        let condParam = Js.IR.Ident.genStated "condParam" ValueKind.Int
        let k = Js.IR.Ident.gen "join_root_opt"
        let opt = Js.IR.Ident.genStated "opt" ValueKind.Value
        let tag = Js.IR.Ident.genStated "tag" ValueKind.Int
        let isSome = Js.IR.Ident.genStated "isSome" ValueKind.Int
        let boxRec = Js.IR.Ident.genStated "boxRec" ValueKind.Ref
        let someVar = Js.IR.Ident.genStated "someVar" ValueKind.Ref
        let gcBox = Js.IR.Ident.genStated "gcBox" ValueKind.Ref
        let gcBoxVal = Js.IR.Ident.genStated "gcBoxVal" ValueKind.Value
        let gcZero = Js.IR.Ident.genStated "gcZero" ValueKind.Int
        let payload = Js.IR.Ident.genStated "payload" ValueKind.Value
        let fieldVal = Js.IR.Ident.genStated "fieldVal" ValueKind.Int
        let outSome = Js.IR.Ident.genStated "outSome" ValueKind.Int
        let outNone = Js.IR.Ident.genStated "outNone" ValueKind.Int
        let mainRet = Js.IR.Ident.genStated "mainRet" ValueKind.Value
        let kCall = Js.IR.Ident.gen "k_main"
        { CPS.Functions =
            [ { Name = helperFn
                Params = [condParam]
                Conv = FunConv.plain
                Body =
                    CPS.CpsLetCont(
                        k,
                        [opt],
                        CPS.OneShot,
                        forceNextGcCps (
                            CPS.CpsLetAllocBox(
                                gcBox,
                                CPS.CpsConst (smiLit 0L),
                                CPS.CpsLetLoadBox(
                                    gcBoxVal,
                                    CPS.CpsVar gcBox,
                                    CPS.CpsLetPrim(
                                        gcZero,
                                        CPS.CpsOp(ISub W64),
                                        [CPS.CpsVar gcBoxVal; CPS.CpsConst (smiLit 0L)],
                                        CPS.CpsLetPrim(
                                            tag,
                                            fsharpCpsBuiltin "fsharp_private_union_tag",
                                            [CPS.CpsVar opt],
                                            CPS.CpsLetPrim(
                                                isSome,
                                                CPS.CpsOp(ICmp(W64, Eq)),
                                                [CPS.CpsVar tag; CPS.CpsConst (smiLit 1L)],
                                                CPS.CpsIfRawBool(
                                                    CPS.CpsVar isSome,
                                                    CPS.CpsLetPrim(
                                                        payload,
                                                        fsharpCpsBuiltin "fsharp_private_immutable_field_get",
                                                        [CPS.CpsVar opt; CPS.CpsConst 1L],
                                                        CPS.CpsLetPrim(
                                                            fieldVal,
                                                            fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                                                            [CPS.CpsVar payload; CPS.CpsConst 0L],
                                                            CPS.CpsLetPrim(
                                                                outSome,
                                                                CPS.CpsOp(IAdd W64),
                                                                [CPS.CpsVar fieldVal; CPS.CpsVar gcZero],
                                                                CPS.CpsHalt(CPS.CpsVar outSome)))),
                                                    CPS.CpsLetPrim(
                                                        outNone,
                                                        CPS.CpsOp(IAdd W64),
                                                        [CPS.CpsConst (smiLit 55L); CPS.CpsVar gcZero],
                                                        CPS.CpsHalt(CPS.CpsVar outNone))))))))),
                        CPS.CpsIfRawBool(
                            CPS.CpsVar condParam,
                            CPS.CpsLetPrim(
                                boxRec,
                                fsharpCpsBuiltin "fsharp_record_new:Box:gc=0",
                                [CPS.CpsConst (smiLit 88L)],
                                CPS.CpsLetPrim(
                                    someVar,
                                    fsharpCpsBuiltin "fsharp_union_new:__FSharpOption:Some:gc=2",
                                    [CPS.CpsConst (smiLit 1L); CPS.CpsVar boxRec],
                                    CPS.CpsAppCont(k, [CPS.CpsVar someVar]))),
                            CPS.CpsAppCont(k, [CPS.CpsConst (smiLit 0L)]))) } ]
          CPS.Main =
            CPS.CpsLetCont(
                kCall,
                [mainRet],
                CPS.OneShot,
                CPS.CpsHalt(CPS.CpsVar mainRet),
                CPS.CpsAppFun(helperFn, [CPS.CpsConst condArg], kCall)) }
    let optSome, _, rSome, gcSome = runCpsJitWithGc "join-root-opt-some-gc" (buildProg 1L)
    let optNone, _, rNone, gcNone = runCpsJitWithGc "join-root-opt-none-gc" (buildProg 0L)
    let fnBodySome = optSome.Functions.Head.Body
    let fnBodyNone = optNone.Functions.Head.Body
    let ok =
        countPrim (LBuiltin "fsharp_union_new:__FSharpOption:Some:gc=2") fnBodySome = 0
        && countPrim (LBuiltin "fsharp_private_union_tag") fnBodySome = 0
        && countPrim (LBuiltin "fsharp_private_immutable_field_get") fnBodySome = 0
        && countPrim (LBuiltin "fsharp_union_new:__FSharpOption:Some:gc=2") fnBodyNone = 0
        && gcSome > 0L
        && gcNone > 0L
        && rSome = smiLit 88L
        && rNone = smiLit 55L
    if not ok then
        eprintfn
            "  [diag-gc-root-opt] ctorsSome=%d tagSome=%d getSome=%d ctorsNone=%d gcSome=%d gcNone=%d rSome=0x%X rNone=0x%X"
            (countPrim (LBuiltin "fsharp_union_new:__FSharpOption:Some:gc=2") fnBodySome)
            (countPrim (LBuiltin "fsharp_private_union_tag") fnBodySome)
            (countPrim (LBuiltin "fsharp_private_immutable_field_get") fnBodySome)
            (countPrim (LBuiltin "fsharp_union_new:__FSharpOption:Some:gc=2") fnBodyNone)
            gcSome
            gcNone
            rSome
            rNone
    expect
        "join-continuation scalarizes GC-root __FSharpOption payload and survives GC safely"
        ok

let private testJoinContUnionTagAndPayloadScalarized () =
    let buildProg condVal =
        let k = Js.IR.Ident.gen "join_du"
        let u = Js.IR.Ident.genStated "u" ValueKind.Ref
        let tag = Js.IR.Ident.genStated "tag" ValueKind.Int
        let isA = Js.IR.Ident.genStated "isA" ValueKind.Int
        let f1 = Js.IR.Ident.genStated "f1" ValueKind.Int
        let f1b = Js.IR.Ident.genStated "f1b" ValueKind.Int
        let f2 = Js.IR.Ident.genStated "f2" ValueKind.Int
        let sum = Js.IR.Ident.genStated "sum" ValueKind.Int
        let uA = Js.IR.Ident.genStated "uA" ValueKind.Ref
        let uB = Js.IR.Ident.genStated "uB" ValueKind.Ref
        { CPS.Functions = []
          CPS.Main =
            CPS.CpsLetCont(
                k,
                [u],
                CPS.OneShot,
                CPS.CpsLetPrim(
                    tag,
                    fsharpCpsBuiltin "fsharp_private_union_tag",
                    [CPS.CpsVar u],
                    CPS.CpsLetPrim(
                        isA,
                        CPS.CpsOp(ICmp(W64, Eq)),
                        [CPS.CpsVar tag; CPS.CpsConst (smiLit 0L)],
                        CPS.CpsIfRawBool(
                            CPS.CpsVar isA,
                            CPS.CpsLetPrim(
                                f1,
                                fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                                [CPS.CpsVar u; CPS.CpsConst 1L],
                                CPS.CpsHalt(CPS.CpsVar f1)),
                            CPS.CpsLetPrim(
                                f1b,
                                fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                                [CPS.CpsVar u; CPS.CpsConst 1L],
                                CPS.CpsLetPrim(
                                    f2,
                                    fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                                    [CPS.CpsVar u; CPS.CpsConst 2L],
                                    CPS.CpsLetPrim(
                                        sum,
                                        CPS.CpsOp(IAdd W64),
                                        [CPS.CpsVar f1b; CPS.CpsVar f2],
                                        CPS.CpsHalt(CPS.CpsVar sum))))))),
                CPS.CpsIfRawBool(
                    CPS.CpsConst condVal,
                    CPS.CpsLetPrim(
                        uA,
                        fsharpCpsBuiltin "fsharp_union_new:Test.DU:A:gc=0",
                        [CPS.CpsConst (smiLit 0L); CPS.CpsConst 77L],
                        CPS.CpsAppCont(k, [CPS.CpsVar uA])),
                    CPS.CpsLetPrim(
                        uB,
                        fsharpCpsBuiltin "fsharp_union_new:Test.DU:B:gc=0",
                        [CPS.CpsConst (smiLit 1L); CPS.CpsConst 15L; CPS.CpsConst 25L],
                        CPS.CpsAppCont(k, [CPS.CpsVar uB])))) }
    let optA, _, rA, _ = runCpsJitWithGc "join-du-a" (buildProg 1L)
    let _, _, rB, _ = runCpsJitWithGc "join-du-b" (buildProg 0L)
    expect
        "join-continuation scalarizes multi-case DU (tag, payload...) with dummy for missing slot"
        (countPrim (LBuiltin "fsharp_union_new:Test.DU:A:gc=0") optA.Main = 0
         && countPrim (LBuiltin "fsharp_union_new:Test.DU:B:gc=0") optA.Main = 0
         && countPrim (LBuiltin "fsharp_private_union_tag") optA.Main = 0
         && countPrim (LBuiltin "fsharp_private_immutable_field_get_smi") optA.Main = 0
         && rA = 77L
         && rB = 40L)

let private testJoinContRecordCopyUpdateScalarized () =
    let buildProg condVal =
        let k = Js.IR.Ident.gen "join_rec"
        let b = Js.IR.Ident.genStated "b" ValueKind.Ref
        let y = Js.IR.Ident.genStated "y" ValueKind.Int
        let a = Js.IR.Ident.genStated "a" ValueKind.Ref
        let ax = Js.IR.Ident.genStated "ax" ValueKind.Int
        let ay = Js.IR.Ident.genStated "ay" ValueKind.Int
        let sum = Js.IR.Ident.genStated "sum" ValueKind.Int
        let b1 = Js.IR.Ident.genStated "b1" ValueKind.Ref
        let b2 = Js.IR.Ident.genStated "b2" ValueKind.Ref
        { CPS.Functions = []
          CPS.Main =
            CPS.CpsLetCont(
                k,
                [b],
                CPS.OneShot,
                CPS.CpsLetPrim(
                    y,
                    fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                    [CPS.CpsVar b; CPS.CpsConst 1L],
                    CPS.CpsLetPrim(
                        a,
                        fsharpCpsBuiltin "fsharp_record_new:Pair:gc=0",
                        [CPS.CpsConst 100L; CPS.CpsVar y],
                        CPS.CpsLetPrim(
                            ax,
                            fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                            [CPS.CpsVar a; CPS.CpsConst 0L],
                            CPS.CpsLetPrim(
                                ay,
                                fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                                [CPS.CpsVar a; CPS.CpsConst 1L],
                                CPS.CpsLetPrim(
                                    sum,
                                    CPS.CpsOp(IAdd W64),
                                    [CPS.CpsVar ax; CPS.CpsVar ay],
                                    CPS.CpsHalt(CPS.CpsVar sum)))))),
                CPS.CpsIfRawBool(
                    CPS.CpsConst condVal,
                    CPS.CpsLetPrim(
                        b1,
                        fsharpCpsBuiltin "fsharp_record_new:Pair:gc=0",
                        [CPS.CpsConst 1L; CPS.CpsConst 23L],
                        CPS.CpsAppCont(k, [CPS.CpsVar b1])),
                    CPS.CpsLetPrim(
                        b2,
                        fsharpCpsBuiltin "fsharp_record_new:Pair:gc=0",
                        [CPS.CpsConst 2L; CPS.CpsConst 41L],
                        CPS.CpsAppCont(k, [CPS.CpsVar b2])))) }
    let opt1, _, r1, _ = runCpsJitWithGc "join-rec-copy-1" (buildProg 1L)
    let _, _, r2, _ = runCpsJitWithGc "join-rec-copy-2" (buildProg 0L)
    expect
        "join-continuation + SROA eliminates { a with ... } = b record copy allocations"
        (countPrim (LBuiltin "fsharp_record_new:Pair:gc=0") opt1.Main = 0
         && countPrim (LBuiltin "fsharp_private_immutable_field_get_smi") opt1.Main = 0
         && r1 = 123L
         && r2 = 141L)

let private testNegativeSafetyEscapingAggregatesNotEliminated () =
    let ctorName = "fsharp_record_new:Pair:gc=0"
    let ctorPrim = LBuiltin ctorName

    // 1. Returned aggregate
    let retAgg = Js.IR.Ident.genStated "retAgg" ValueKind.Ref
    let retProg: CPS.CpsProgram =
        { Functions = []
          Main =
            CPS.CpsLetPrim(
                retAgg,
                fsharpCpsBuiltin ctorName,
                [CPS.CpsConst 1L; CPS.CpsConst 2L],
                CPS.CpsHalt(CPS.CpsVar retAgg)) }
    let optRet = withEnv "JS_LINEAR_FSHARP_AGG" "1" (fun () -> linearizeProgram retProg)

    // 2. Stored into escaping heap aggregate / box
    let innerAgg = Js.IR.Ident.genStated "innerAgg" ValueKind.Ref
    let boxVar = Js.IR.Ident.genStated "boxVar" ValueKind.Ref
    let storeProg: CPS.CpsProgram =
        { Functions = []
          Main =
            CPS.CpsLetPrim(
                innerAgg,
                fsharpCpsBuiltin ctorName,
                [CPS.CpsConst 1L; CPS.CpsConst 2L],
                CPS.CpsLetAllocBox(
                    boxVar,
                    CPS.CpsVar innerAgg,
                    CPS.CpsHalt(CPS.CpsVar boxVar))) }
    let optStore = withEnv "JS_LINEAR_FSHARP_AGG" "1" (fun () -> linearizeProgram storeProg)

    // 3. Passed to call
    let calleeFn = Js.IR.Ident.withKind ValueKind.Int (Js.IR.Ident.src "take_pair")
    let calleeArg = Js.IR.Ident.genStated "arg" ValueKind.Ref
    let callAgg = Js.IR.Ident.genStated "callAgg" ValueKind.Ref
    let callRes = Js.IR.Ident.genStated "callRes" ValueKind.Int
    let kCall = Js.IR.Ident.gen "k_call"
    let callProg: CPS.CpsProgram =
        { Functions =
            [ { Name = calleeFn
                Params = [calleeArg]
                Conv = FunConv.plain
                Body = CPS.CpsHalt(CPS.CpsConst 7L) } ]
          Main =
            CPS.CpsLetCont(
                kCall,
                [callRes],
                CPS.OneShot,
                CPS.CpsHalt(CPS.CpsVar callRes),
                CPS.CpsLetPrim(
                    callAgg,
                    fsharpCpsBuiltin ctorName,
                    [CPS.CpsConst 1L; CPS.CpsConst 2L],
                    CPS.CpsAppFun(calleeFn, [CPS.CpsVar callAgg], kCall))) }
    let optCall = withEnv "JS_LINEAR_FSHARP_AGG" "1" (fun () -> linearizeProgram callProg)

    // 4. Mutated before projection (both straight-line and before LAppCont)
    let mutAgg = Js.IR.Ident.genStated "mutAgg" ValueKind.Ref
    let mutDummy = Js.IR.Ident.genStated "mutDummy" ValueKind.Int
    let mutRead = Js.IR.Ident.genStated "mutRead" ValueKind.Int
    let mutProg: CPS.CpsProgram =
        { Functions = []
          Main =
            CPS.CpsLetPrim(
                mutAgg,
                fsharpCpsBuiltin ctorName,
                [CPS.CpsConst 10L; CPS.CpsConst 20L],
                CPS.CpsLetPrim(
                    mutDummy,
                    fsharpCpsBuiltin "fsharp_private_field_set_smi_unchecked",
                    [CPS.CpsVar mutAgg; CPS.CpsConst 0L; CPS.CpsConst 99L],
                    CPS.CpsLetPrim(
                        mutRead,
                        fsharpCpsBuiltin "fsharp_private_field_get_smi_unchecked",
                        [CPS.CpsVar mutAgg; CPS.CpsConst 0L],
                        CPS.CpsHalt(CPS.CpsVar mutRead)))) }
    let optMut, _, mutResult, _ = runCpsJitWithGc "neg-mutated" mutProg

    // 5. Captured by an escaping continuation
    let escAgg = Js.IR.Ident.genStated "escAgg" ValueKind.Ref
    let escCont = Js.IR.Ident.gen "esc_k"
    let escDummy = Js.IR.Ident.genStated "escP" ValueKind.Int
    let escRead = Js.IR.Ident.genStated "escRead" ValueKind.Int
    let escProg: CPS.CpsProgram =
        { Functions = []
          Main =
            CPS.CpsLetPrim(
                escAgg,
                fsharpCpsBuiltin ctorName,
                [CPS.CpsConst 1L; CPS.CpsConst 2L],
                CPS.CpsLetCont(
                    escCont,
                    [escDummy],
                    CPS.Escaping,
                    CPS.CpsLetPrim(
                        escRead,
                        fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                        [CPS.CpsVar escAgg; CPS.CpsConst 0L],
                        CPS.CpsHalt(CPS.CpsVar escRead)),
                    CPS.CpsHalt(CPS.CpsVar escCont))) }
    let optEsc = withEnv "JS_LINEAR_FSHARP_AGG" "1" (fun () -> linearizeProgram escProg)

    // 6. Partial unknown LAppCont (Some x in one branch, unknown param in the other)
    let unkOpt = Js.IR.Ident.genStated "unkOpt" ValueKind.Value
    let kPart = Js.IR.Ident.gen "k_part"
    let pPart = Js.IR.Ident.genStated "pPart" ValueKind.Value
    let partTag = Js.IR.Ident.genStated "partTag" ValueKind.Int
    let partSome = Js.IR.Ident.genStated "partSome" ValueKind.Ref
    let partialProg: CPS.CpsProgram =
        { Functions =
            [ { Name = Js.IR.Ident.withKind ValueKind.Int (Js.IR.Ident.src "partial_join")
                Params = [unkOpt]
                Conv = FunConv.plain
                Body =
                    CPS.CpsLetCont(
                        kPart,
                        [pPart],
                        CPS.OneShot,
                        CPS.CpsLetPrim(
                            partTag,
                            fsharpCpsBuiltin "fsharp_private_union_tag",
                            [CPS.CpsVar pPart],
                            CPS.CpsHalt(CPS.CpsVar partTag)),
                        CPS.CpsIfRawBool(
                            CPS.CpsConst 1L,
                            CPS.CpsLetPrim(
                                partSome,
                                fsharpCpsBuiltin "fsharp_union_new:__FSharpOption:Some:gc=0",
                                [CPS.CpsConst (smiLit 1L); CPS.CpsConst 5L],
                                CPS.CpsAppCont(kPart, [CPS.CpsVar partSome])),
                            CPS.CpsAppCont(kPart, [CPS.CpsVar unkOpt]))) } ]
          Main = CPS.CpsHalt(CPS.CpsConst 0L) }
    let optPartial = withEnv "JS_LINEAR_FSHARP_AGG" "1" (fun () -> linearizeProgram partialProg)

    // 7. Conflicting GC root masks on join continuation slot (Int vs Ref)
    let kMix = Js.IR.Ident.gen "k_mix"
    let pMix = Js.IR.Ident.genStated "pMix" ValueKind.Value
    let mixTag = Js.IR.Ident.genStated "mixTag" ValueKind.Int
    let mixIsA = Js.IR.Ident.genStated "mixIsA" ValueKind.Int
    let mixInt = Js.IR.Ident.genStated "mixInt" ValueKind.Int
    let mixRef = Js.IR.Ident.genStated "mixRef" ValueKind.Value
    let mixCaseA = Js.IR.Ident.genStated "mixCaseA" ValueKind.Ref
    let mixCaseB = Js.IR.Ident.genStated "mixCaseB" ValueKind.Ref
    let mixStr = Js.IR.Ident.genStated "mixStr" ValueKind.Ref
    let mixedProg: CPS.CpsProgram =
        { Functions = []
          Main =
            CPS.CpsLetCont(
                kMix,
                [pMix],
                CPS.OneShot,
                CPS.CpsLetPrim(
                    mixTag,
                    fsharpCpsBuiltin "fsharp_private_union_tag",
                    [CPS.CpsVar pMix],
                    CPS.CpsLetPrim(
                        mixIsA,
                        CPS.CpsOp(ICmp(W64, Eq)),
                        [CPS.CpsVar mixTag; CPS.CpsConst (smiLit 0L)],
                        CPS.CpsIfRawBool(
                            CPS.CpsVar mixIsA,
                            CPS.CpsLetPrim(
                                mixInt,
                                fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                                [CPS.CpsVar pMix; CPS.CpsConst 1L],
                                CPS.CpsHalt(CPS.CpsVar mixInt)),
                            CPS.CpsLetPrim(
                                mixRef,
                                fsharpCpsBuiltin "fsharp_private_immutable_field_get",
                                [CPS.CpsVar pMix; CPS.CpsConst 1L],
                                CPS.CpsHalt(CPS.CpsConst (smiLit 2L)))))),
                CPS.CpsIfRawBool(
                    CPS.CpsConst 1L,
                    CPS.CpsLetPrim(
                        mixCaseA,
                        fsharpCpsBuiltin "fsharp_union_new:Mixed:A:gc=0",
                        [CPS.CpsConst (smiLit 0L); CPS.CpsConst 8L],
                        CPS.CpsAppCont(kMix, [CPS.CpsVar mixCaseA])),
                    CPS.CpsLetPrim(
                        mixStr,
                        fsharpCpsBuiltin "fsharp_tuple_new:gc=0",
                        [CPS.CpsConst (smiLit 3L)],
                        CPS.CpsLetPrim(
                            mixCaseB,
                            fsharpCpsBuiltin "fsharp_union_new:Mixed:B:gc=2",
                            [CPS.CpsConst (smiLit 1L); CPS.CpsVar mixStr],
                            CPS.CpsAppCont(kMix, [CPS.CpsVar mixCaseB]))))) }
    let optMixed, _, mixResult, _ = runCpsJitWithGc "neg-mixed-rootness" mixedProg

    expect
        "negative safety tests never eliminate escaping, mutated, partial-unknown, or mixed-rootness aggregates"
        (countPrim ctorPrim optRet.Main = 1
         && countPrim ctorPrim optStore.Main = 1
         && countPrim ctorPrim optCall.Main = 1
         && countPrim ctorPrim optMut.Main = 1
         && mutResult = 99L
         && countPrim ctorPrim optEsc.Main = 1
         && countPrim (LBuiltin "fsharp_union_new:__FSharpOption:Some:gc=0") optPartial.Functions.Head.Body = 1
         && countPrim (LBuiltin "fsharp_union_new:Mixed:A:gc=0") optMixed.Main = 1
         && countPrim (LBuiltin "fsharp_union_new:Mixed:B:gc=2") optMixed.Main = 1
         && mixResult = 8L)

let private testJoinContNestedOuterAndInnerScalarized () =
    let buildProg (condVal: int64) =
        let kOuter = Js.IR.Ident.gen "join_outer"
        let kInner = Js.IR.Ident.gen "join_inner"
        let outerOpt = Js.IR.Ident.genStated "outerOpt" ValueKind.Value
        let innerTup = Js.IR.Ident.genStated "innerTup" ValueKind.Ref
        let innerA = Js.IR.Ident.genStated "innerA" ValueKind.Int
        let innerB = Js.IR.Ident.genStated "innerB" ValueKind.Int
        let innerSum = Js.IR.Ident.genStated "innerSum" ValueKind.Int
        let outerSome = Js.IR.Ident.genStated "outerSome" ValueKind.Ref
        let tup1 = Js.IR.Ident.genStated "tup1" ValueKind.Ref
        let tup2 = Js.IR.Ident.genStated "tup2" ValueKind.Ref
        let outerTag = Js.IR.Ident.genStated "outerTag" ValueKind.Int
        let isOuterSome = Js.IR.Ident.genStated "isOuterSome" ValueKind.Int
        let outerVal = Js.IR.Ident.genStated "outerVal" ValueKind.Int
        { CPS.Functions = []
          CPS.Main =
            CPS.CpsLetCont(
                kOuter,
                [outerOpt],
                CPS.OneShot,
                CPS.CpsLetPrim(
                    outerTag,
                    fsharpCpsBuiltin "fsharp_private_union_tag",
                    [CPS.CpsVar outerOpt],
                    CPS.CpsLetPrim(
                        isOuterSome,
                        CPS.CpsOp(ICmp(W64, Eq)),
                        [CPS.CpsVar outerTag; CPS.CpsConst (smiLit 1L)],
                        CPS.CpsIfRawBool(
                            CPS.CpsVar isOuterSome,
                            CPS.CpsLetPrim(
                                outerVal,
                                fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                                [CPS.CpsVar outerOpt; CPS.CpsConst 1L],
                                CPS.CpsHalt(CPS.CpsVar outerVal)),
                            CPS.CpsHalt(CPS.CpsConst 9L)))),
                CPS.CpsLetCont(
                    kInner,
                    [innerTup],
                    CPS.OneShot,
                    CPS.CpsLetPrim(
                        innerA,
                        fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                        [CPS.CpsVar innerTup; CPS.CpsConst 0L],
                        CPS.CpsLetPrim(
                            innerB,
                            fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                            [CPS.CpsVar innerTup; CPS.CpsConst 1L],
                            CPS.CpsLetPrim(
                                innerSum,
                                CPS.CpsOp(IAdd W64),
                                [CPS.CpsVar innerA; CPS.CpsVar innerB],
                                CPS.CpsIfRawBool(
                                    CPS.CpsConst condVal,
                                    CPS.CpsLetPrim(
                                        outerSome,
                                        fsharpCpsBuiltin "fsharp_union_new:__FSharpOption:Some:gc=0",
                                        [CPS.CpsConst (smiLit 1L); CPS.CpsVar innerSum],
                                        CPS.CpsAppCont(kOuter, [CPS.CpsVar outerSome])),
                                    CPS.CpsAppCont(kOuter, [CPS.CpsConst (smiLit 0L)]))))),
                    CPS.CpsIfRawBool(
                        CPS.CpsConst condVal,
                        CPS.CpsLetPrim(
                            tup1,
                            fsharpCpsBuiltin "fsharp_tuple_new:gc=0",
                            [CPS.CpsConst 30L; CPS.CpsConst 12L],
                            CPS.CpsAppCont(kInner, [CPS.CpsVar tup1])),
                        CPS.CpsLetPrim(
                            tup2,
                            fsharpCpsBuiltin "fsharp_tuple_new:gc=0",
                            [CPS.CpsConst 10L; CPS.CpsConst 5L],
                            CPS.CpsAppCont(kInner, [CPS.CpsVar tup2]))))) }
    let opt1, _, r1, _ = runCpsJitWithGc "join-nested-1" (buildProg 1L)
    let opt0, _, r0, _ = runCpsJitWithGc "join-nested-0" (buildProg 0L)
    expect
        "nested outer + inner OneShot join continuations scalarize both without LAppCont arity mismatch"
        (countPrim (LBuiltin "fsharp_tuple_new:gc=0") opt1.Main = 0
         && countPrim (LBuiltin "fsharp_union_new:__FSharpOption:Some:gc=0") opt1.Main = 0
         && countPrim (LBuiltin "fsharp_tuple_new:gc=0") opt0.Main = 0
         && countPrim (LBuiltin "fsharp_union_new:__FSharpOption:Some:gc=0") opt0.Main = 0
         && r1 = 42L
         && r0 = 9L)

let private testJoinContDuplicateNameDoesNotMismatchArity () =
    let buildProg (branchCond: int64) (innerCond: int64) =
        let unknownParam = Js.IR.Ident.genStated "unknownParam" ValueKind.Value
        let kDup = Js.IR.Ident.gen "join_dup"
        let p1 = Js.IR.Ident.genStated "p1" ValueKind.Value
        let t1 = Js.IR.Ident.genStated "t1" ValueKind.Int
        let c1 = Js.IR.Ident.genStated "c1" ValueKind.Int
        let v1 = Js.IR.Ident.genStated "v1" ValueKind.Int
        let s1 = Js.IR.Ident.genStated "s1" ValueKind.Ref
        let p2 = Js.IR.Ident.genStated "p2" ValueKind.Value
        let t2 = Js.IR.Ident.genStated "t2" ValueKind.Int
        let c2 = Js.IR.Ident.genStated "c2" ValueKind.Int
        let v2 = Js.IR.Ident.genStated "v2" ValueKind.Int
        let s2 = Js.IR.Ident.genStated "s2" ValueKind.Ref
        let helperFn = Js.IR.Ident.withKind ValueKind.Value (Js.IR.Ident.src "join_dup_helper")
        let bCondParam = Js.IR.Ident.genStated "bCondParam" ValueKind.Int
        let iCondParam = Js.IR.Ident.genStated "iCondParam" ValueKind.Int
        let kMain = Js.IR.Ident.gen "k_main_dup"
        let mainRet = Js.IR.Ident.genStated "mainRet" ValueKind.Value
        { CPS.Functions =
            [ { Name = helperFn
                Params = [bCondParam; iCondParam; unknownParam]
                Conv = FunConv.plain
                Body =
                    CPS.CpsIfRawBool(
                        CPS.CpsVar bCondParam,
                        CPS.CpsLetCont(
                            kDup,
                            [p1],
                            CPS.OneShot,
                            CPS.CpsLetPrim(
                                t1,
                                fsharpCpsBuiltin "fsharp_private_union_tag",
                                [CPS.CpsVar p1],
                                CPS.CpsLetPrim(
                                    c1,
                                    CPS.CpsOp(ICmp(W64, Eq)),
                                    [CPS.CpsVar t1; CPS.CpsConst (smiLit 1L)],
                                    CPS.CpsIfRawBool(
                                        CPS.CpsVar c1,
                                        CPS.CpsLetPrim(
                                            v1,
                                            fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                                            [CPS.CpsVar p1; CPS.CpsConst 1L],
                                            CPS.CpsHalt(CPS.CpsVar v1)),
                                        CPS.CpsHalt(CPS.CpsConst 10L)))),
                            CPS.CpsIfRawBool(
                                CPS.CpsVar iCondParam,
                                CPS.CpsLetPrim(
                                    s1,
                                    fsharpCpsBuiltin "fsharp_union_new:__FSharpOption:Some:gc=0",
                                    [CPS.CpsConst (smiLit 1L); CPS.CpsConst 71L],
                                    CPS.CpsAppCont(kDup, [CPS.CpsVar s1])),
                                CPS.CpsAppCont(kDup, [CPS.CpsConst (smiLit 0L)]))),
                        CPS.CpsLetCont(
                            kDup,
                            [p2],
                            CPS.OneShot,
                            CPS.CpsLetPrim(
                                t2,
                                fsharpCpsBuiltin "fsharp_private_union_tag",
                                [CPS.CpsVar p2],
                                CPS.CpsLetPrim(
                                    c2,
                                    CPS.CpsOp(ICmp(W64, Eq)),
                                    [CPS.CpsVar t2; CPS.CpsConst (smiLit 1L)],
                                    CPS.CpsIfRawBool(
                                        CPS.CpsVar c2,
                                        CPS.CpsLetPrim(
                                            v2,
                                            fsharpCpsBuiltin "fsharp_private_immutable_field_get_smi",
                                            [CPS.CpsVar p2; CPS.CpsConst 1L],
                                            CPS.CpsHalt(CPS.CpsVar v2)),
                                        CPS.CpsHalt(CPS.CpsConst 20L)))),
                            CPS.CpsIfRawBool(
                                CPS.CpsVar iCondParam,
                                CPS.CpsLetPrim(
                                    s2,
                                    fsharpCpsBuiltin "fsharp_union_new:__FSharpOption:Some:gc=0",
                                    [CPS.CpsConst (smiLit 1L); CPS.CpsConst 82L],
                                    CPS.CpsAppCont(kDup, [CPS.CpsVar s2])),
                                CPS.CpsAppCont(kDup, [CPS.CpsVar unknownParam])))) } ]
          CPS.Main =
            CPS.CpsLetCont(
                kMain,
                [mainRet],
                CPS.OneShot,
                CPS.CpsHalt(CPS.CpsVar mainRet),
                CPS.CpsAppFun(helperFn, [CPS.CpsConst branchCond; CPS.CpsConst innerCond; CPS.CpsConst (smiLit 0L)], kMain)) }
    let optimized =
        withEnv "JS_LINEAR_FSHARP_AGG" "1" (fun () -> linearizeProgram (buildProg 1L 1L))
    expect
        "duplicate LLetCont continuation names across disjoint branches do not mix plans or arities"
        (countPrim (LBuiltin "fsharp_union_new:__FSharpOption:Some:gc=0") optimized.Functions.Head.Body = 2)

let runAll () =
    printfn "  Linear CPS Optimize Tests"
    [ testCpsBuiltinRejectedBeforeLinearization
      testCpsSemanticBuiltinMismatchRejectedBeforeLinearization
      testFreshFSharpArrayProjectionForwards
      testFreshFSharpArrayKnownLengthProjectionForwards
      testFreshFSharpArrayLengthForwards
      testFreshFSharpPrivateUncheckedFieldGetForwards
      testFreshFSharpPrivateUnionTagForwards
      testFreshFSharpAggregateReadTwiceForwardsBothSlots
      testFreshFSharpAggregateReadThroughAliasAndOriginal
      testFreshFSharpAggregateRepeatedVarSlotForwards
      testLocalRecordReferenceStore
      testCrossBranchOptionSomeEliminated
      testCrossBranchRecordAcrossBranchesAndLocalLetCont
      testCrossBranchShadowedSourceElemSnapshots
      testJoinContOptionSomeNoneScalarizedWithRawPayload
      testJoinContOptionSomeNoneScalarizedWithGcRootPayloadAcrossGc
      testJoinContUnionTagAndPayloadScalarized
      testJoinContRecordCopyUpdateScalarized
      testJoinContNestedOuterAndInnerScalarized
      testJoinContDuplicateNameDoesNotMismatchArity
      testNegativeSafetyEscapingAggregatesNotEliminated ]
    |> List.sumBy (fun test -> test())
