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

/// Reading the same variable-backed slot twice is not substitutable, so the
/// aggregate must be left alone rather than partially rewritten.
let private testFreshFSharpAggregateRepeatedVarSlotIsNotForwarded () =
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
        "linear CPS leaves a fresh F# aggregate alone when one variable slot is read twice"
        (countPrim ctorPrim optimized.Main = 1)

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
      testFreshFSharpAggregateRepeatedVarSlotIsNotForwarded ]
    |> List.sumBy (fun test -> test())
