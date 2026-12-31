module TestCps.LowIROptimizeTests

open System.Runtime.InteropServices
open Js.IR.LowIR
open Js.IR.LowIROptimize
open Js.IR.Types
open Js.IR.SemanticDomains
open TestRegs

module L = Js.IR.Linearity
module Lower = Js.IR.LowerToLowIR
module HL = Js.IR.HighLang

let private lFSharpBuiltin name =
    L.LSemanticBuiltin(HL.semanticBuiltinRef FSharpSemantics name)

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

let private samePrimForTest expected actual =
    match primopBuiltinName expected, primopBuiltinName actual with
    | Some expectedName, Some actualName -> expectedName = actualName
    | _ -> expected = actual

let private countPrim prim expr =
    let rec go e =
        match e with
        | LetPrim(_, prim', _, body) ->
            (if samePrimForTest prim prim' then 1 else 0) + go body
        | LetAtom(_, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | LetHeapLoad(_, _, _, _, body)
        | HeapStore(_, _, _, _, body)
        | LetAllocPtr(_, body)
        | SetAllocPtr(_, body)
        | LetFuncAddr(_, _, body)
        | LetArgCount(_, body)
        | LetArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | LetICSet(_, _, _, _, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | CallDirect(_, _, _, body)
        | JsCall(_, _, _, _, body)
        | JsCallIndirect(_, _, _, _, body)
        | Label(_, body)
        | PushCatch(_, body)
        | PopCatch body
        | LetJsNewArray(_, _, body)
        | LetHeapRecord(_, _, _, body) ->
            go body
        | CaseTaggedBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            go thn + go els
        | MultiLabel blocks ->
            blocks |> List.sumBy (fun (_, _, body) -> go body)
        | Loop(_, _, _, body, after) ->
            go body + go after
        | PushCatchFrame(_, _, body, afterBody) ->
            go body + go afterBody
        | Return _
        | Goto _
        | GotoArgs _
        | Throw _
        | ThrowWithUnwind _ ->
            0
    go expr

let private countCall func expr =
    let rec go e =
        match e with
        | Call(_, func', _, body) ->
            (if func' = func then 1 else 0) + go body
        | JsCall(_, func', _, _, body) ->
            (if func' = func then 1 else 0) + go body
        | LetAtom(_, _, body)
        | LetPrim(_, _, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | LetHeapLoad(_, _, _, _, body)
        | HeapStore(_, _, _, _, body)
        | LetAllocPtr(_, body)
        | SetAllocPtr(_, body)
        | LetFuncAddr(_, _, body)
        | LetArgCount(_, body)
        | LetArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | CallIndirect(_, _, _, body)
        | CallDirect(_, _, _, body)
        | JsCallIndirect(_, _, _, _, body)
        | Label(_, body)
        | PushCatch(_, body)
        | PopCatch body
        | LetJsNewArray(_, _, body)
        | LetHeapRecord(_, _, _, body) ->
            go body
        | CaseTaggedBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            go thn + go els
        | MultiLabel blocks ->
            blocks |> List.sumBy (fun (_, _, body) -> go body)
        | Loop(_, _, _, body, after) ->
            go body + go after
        | PushCatchFrame(_, _, body, afterBody) ->
            go body + go afterBody
        | Return _
        | Goto _
        | GotoArgs _
        | Throw _
        | ThrowWithUnwind _ ->
            0
    go expr

let private countCallIndirect expr =
    let rec go e =
        match e with
        | CallIndirect(_, _, _, body) ->
            1 + go body
        | LetAtom(_, _, body)
        | LetPrim(_, _, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | LetHeapLoad(_, _, _, _, body)
        | HeapStore(_, _, _, _, body)
        | LetAllocPtr(_, body)
        | SetAllocPtr(_, body)
        | LetFuncAddr(_, _, body)
        | LetArgCount(_, body)
        | LetArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | LetICSet(_, _, _, _, _, _, _, body)
        | Call(_, _, _, body)
        | CallDirect(_, _, _, body)
        | JsCall(_, _, _, _, body)
        | JsCallIndirect(_, _, _, _, body)
        | Label(_, body)
        | PushCatch(_, body)
        | PopCatch body
        | LetJsNewArray(_, _, body)
        | LetHeapRecord(_, _, _, body) ->
            go body
        | CaseTaggedBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            go thn + go els
        | MultiLabel blocks ->
            blocks |> List.sumBy (fun (_, _, body) -> go body)
        | Loop(_, _, _, body, after) ->
            go body + go after
        | PushCatchFrame(_, _, body, afterBody) ->
            go body + go afterBody
        | Return _
        | Goto _
        | GotoArgs _
        | Throw _
        | ThrowWithUnwind _ ->
            0
    go expr

let private countHeapLoad expr =
    let rec go e =
        match e with
        | LetHeapLoad(_, _, _, _, body) ->
            1 + go body
        | LetAtom(_, _, body)
        | LetPrim(_, _, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | HeapStore(_, _, _, _, body)
        | LetAllocPtr(_, body)
        | SetAllocPtr(_, body)
        | LetFuncAddr(_, _, body)
        | LetArgCount(_, body)
        | LetArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | LetICSet(_, _, _, _, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | CallDirect(_, _, _, body)
        | JsCall(_, _, _, _, body)
        | JsCallIndirect(_, _, _, _, body)
        | Label(_, body)
        | PushCatch(_, body)
        | PopCatch body
        | LetJsNewArray(_, _, body)
        | LetHeapRecord(_, _, _, body) ->
            go body
        | CaseTaggedBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            go thn + go els
        | MultiLabel blocks ->
            blocks |> List.sumBy (fun (_, _, body) -> go body)
        | Loop(_, _, _, body, after) ->
            go body + go after
        | PushCatchFrame(_, _, body, afterBody) ->
            go body + go afterBody
        | Return _
        | Goto _
        | GotoArgs _
        | Throw _
        | ThrowWithUnwind _ ->
            0
    go expr

let private countGoto target expr =
    let rec go e =
        match e with
        | Goto name ->
            if name = target then 1 else 0
        | GotoArgs(name, _) ->
            if name = target then 1 else 0
        | LetAtom(_, _, body)
        | LetPrim(_, _, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | LetHeapLoad(_, _, _, _, body)
        | HeapStore(_, _, _, _, body)
        | LetAllocPtr(_, body)
        | SetAllocPtr(_, body)
        | LetFuncAddr(_, _, body)
        | LetArgCount(_, body)
        | LetArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | LetICSet(_, _, _, _, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | CallDirect(_, _, _, body)
        | JsCall(_, _, _, _, body)
        | JsCallIndirect(_, _, _, _, body)
        | Label(_, body)
        | PushCatch(_, body)
        | PopCatch body
        | LetJsNewArray(_, _, body)
        | LetHeapRecord(_, _, _, body) ->
            go body
        | CaseTaggedBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            go thn + go els
        | MultiLabel blocks ->
            blocks |> List.sumBy (fun (_, _, body) -> go body)
        | Loop(_, _, _, body, after) ->
            go body + go after
        | PushCatchFrame(_, _, body, afterBody) ->
            go body + go afterBody
        | Return _
        | Goto _
        | GotoArgs _
        | Throw _
        | ThrowWithUnwind _ ->
            0
    go expr

let private countMultiLabelBlock target expr =
    let rec go e =
        match e with
        | MultiLabel blocks ->
            let here = blocks |> List.sumBy (fun (name, _, _) -> if name = target then 1 else 0)
            here + (blocks |> List.sumBy (fun (_, _, body) -> go body))
        | LetAtom(_, _, body)
        | LetPrim(_, _, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | LetHeapLoad(_, _, _, _, body)
        | HeapStore(_, _, _, _, body)
        | LetAllocPtr(_, body)
        | SetAllocPtr(_, body)
        | LetFuncAddr(_, _, body)
        | LetArgCount(_, body)
        | LetArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | LetICSet(_, _, _, _, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | CallDirect(_, _, _, body)
        | JsCall(_, _, _, _, body)
        | JsCallIndirect(_, _, _, _, body)
        | Label(_, body)
        | PushCatch(_, body)
        | PopCatch body
        | LetJsNewArray(_, _, body)
        | LetHeapRecord(_, _, _, body) ->
            go body
        | CaseTaggedBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            go thn + go els
        | Loop(_, _, _, body, after) ->
            go body + go after
        | PushCatchFrame(_, _, body, afterBody) ->
            go body + go afterBody
        | Return _
        | Goto _
        | GotoArgs _
        | Throw _
        | ThrowWithUnwind _ ->
            0
    go expr

let private countMultiLabels expr =
    let rec go e =
        match e with
        | MultiLabel blocks ->
            1 + (blocks |> List.sumBy (fun (_, _, body) -> go body))
        | LetAtom(_, _, body)
        | LetPrim(_, _, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | LetHeapLoad(_, _, _, _, body)
        | HeapStore(_, _, _, _, body)
        | LetAllocPtr(_, body)
        | SetAllocPtr(_, body)
        | LetFuncAddr(_, _, body)
        | LetArgCount(_, body)
        | LetArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | LetICSet(_, _, _, _, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | CallDirect(_, _, _, body)
        | JsCall(_, _, _, _, body)
        | JsCallIndirect(_, _, _, _, body)
        | Label(_, body)
        | PushCatch(_, body)
        | PopCatch body
        | LetJsNewArray(_, _, body)
        | LetHeapRecord(_, _, _, body) ->
            go body
        | CaseTaggedBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            go thn + go els
        | Loop(_, _, _, body, after) ->
            go body + go after
        | PushCatchFrame(_, _, body, afterBody) ->
            go body + go afterBody
        | Return _
        | Goto _
        | GotoArgs _
        | Throw _
        | ThrowWithUnwind _ ->
            0
    go expr

let private countLetAtomBinding target expr =
    let rec go e =
        match e with
        | LetAtom(v, _, body) ->
            (if v.Id = target then 1 else 0) + go body
        | LetPrim(_, _, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | LetHeapLoad(_, _, _, _, body)
        | HeapStore(_, _, _, _, body)
        | LetAllocPtr(_, body)
        | SetAllocPtr(_, body)
        | LetFuncAddr(_, _, body)
        | LetArgCount(_, body)
        | LetArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | LetICSet(_, _, _, _, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | CallDirect(_, _, _, body)
        | JsCall(_, _, _, _, body)
        | JsCallIndirect(_, _, _, _, body)
        | Label(_, body)
        | PushCatch(_, body)
        | PopCatch body
        | LetJsNewArray(_, _, body)
        | LetHeapRecord(_, _, _, body) ->
            go body
        | CaseTaggedBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            go thn + go els
        | MultiLabel blocks ->
            blocks |> List.sumBy (fun (_, _, body) -> go body)
        | Loop(_, _, _, body, after) ->
            go body + go after
        | PushCatchFrame(_, _, body, afterBody) ->
            go body + go afterBody
        | Return _
        | Goto _
        | GotoArgs _
        | Throw _
        | ThrowWithUnwind _ ->
            0
    go expr

let private countFSharpPackedAggregates expr =
    let rec go e =
        match e with
        | LetHeapRecord(_, _, _, body) ->
            1 + go body
        | LetAtom(_, _, body)
        | LetPrim(_, _, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | LetHeapLoad(_, _, _, _, body)
        | HeapStore(_, _, _, _, body)
        | LetAllocPtr(_, body)
        | SetAllocPtr(_, body)
        | LetFuncAddr(_, _, body)
        | LetArgCount(_, body)
        | LetArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | LetICSet(_, _, _, _, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | CallDirect(_, _, _, body)
        | JsCall(_, _, _, _, body)
        | JsCallIndirect(_, _, _, _, body)
        | Label(_, body)
        | PushCatch(_, body)
        | PopCatch body
        | LetJsNewArray(_, _, body) ->
            go body
        | CaseTaggedBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            go thn + go els
        | MultiLabel blocks ->
            blocks |> List.sumBy (fun (_, _, body) -> go body)
        | Loop(_, _, _, body, after) ->
            go body + go after
        | PushCatchFrame(_, _, body, afterBody) ->
            go body + go afterBody
        | Return _
        | Goto _
        | GotoArgs _
        | Throw _
        | ThrowWithUnwind _ ->
            0
    go expr

let private returnsLiteral expected expr =
    let rec go e =
        match e with
        | LetAtom(_, _, body)
        | LetPrim(_, _, _, body)
        | LetHeapRecord(_, _, _, body) ->
            go body
        | Return(Lit actual) -> actual = expected
        | _ -> false
    go expr

let private countCaseOn target expr =
    let rec go e =
        match e with
        | CaseTaggedBool(Vreg v, thn, els)
        | CaseRawBool(Vreg v, thn, els) ->
            (if v.Id = target then 1 else 0) + go thn + go els
        | CaseTaggedBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            go thn + go els
        | LetAtom(_, _, body)
        | LetPrim(_, _, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | LetHeapLoad(_, _, _, _, body)
        | HeapStore(_, _, _, _, body)
        | LetAllocPtr(_, body)
        | SetAllocPtr(_, body)
        | LetFuncAddr(_, _, body)
        | LetArgCount(_, body)
        | LetArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | LetICSet(_, _, _, _, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | CallDirect(_, _, _, body)
        | JsCall(_, _, _, _, body)
        | JsCallIndirect(_, _, _, _, body)
        | Label(_, body)
        | PushCatch(_, body)
        | PopCatch body
        | LetJsNewArray(_, _, body)
        | LetHeapRecord(_, _, _, body) ->
            go body
        | MultiLabel blocks ->
            blocks |> List.sumBy (fun (_, _, body) -> go body)
        | Loop(_, _, _, body, after) ->
            go body + go after
        | PushCatchFrame(_, _, body, afterBody) ->
            go body + go afterBody
        | Return _
        | Goto _
        | GotoArgs _
        | Throw _
        | ThrowWithUnwind _ ->
            0
    go expr

let private tryFindMultiLabelBlock target expr =
    let rec go e =
        match e with
        | MultiLabel blocks ->
            match blocks |> List.tryFind (fun (name, _, _) -> name = target) with
            | Some block -> Some block
            | None ->
                blocks
                |> List.tryPick (fun (_, _, body) -> go body)
        | LetAtom(_, _, body)
        | LetPrim(_, _, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | LetHeapLoad(_, _, _, _, body)
        | HeapStore(_, _, _, _, body)
        | LetAllocPtr(_, body)
        | SetAllocPtr(_, body)
        | LetFuncAddr(_, _, body)
        | LetArgCount(_, body)
        | LetArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | LetICSet(_, _, _, _, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | CallDirect(_, _, _, body)
        | JsCall(_, _, _, _, body)
        | JsCallIndirect(_, _, _, _, body)
        | Label(_, body)
        | PushCatch(_, body)
        | PopCatch body
        | LetJsNewArray(_, _, body)
        | LetHeapRecord(_, _, _, body) ->
            go body
        | CaseTaggedBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            match go thn with
            | Some _ as found -> found
            | None -> go els
        | Loop(_, _, _, body, after) ->
            match go body with
            | Some _ as found -> found
            | None -> go after
        | PushCatchFrame(_, _, body, afterBody) ->
            match go body with
            | Some _ as found -> found
            | None -> go afterBody
        | Return _
        | Goto _
        | GotoArgs _
        | Throw _
        | ThrowWithUnwind _ ->
            None
    go expr

let private optimize body =
    withEnv "JS_LOWIR_OPT_CSE" "1" (fun () ->
        let program = { Functions = []; Main = body }
        let optimized, stats = optimizeProgramWithStats program
        optimized.Main, stats)

let private testLowBuiltinRewriteUsesExplicitFSharpReplacementDomain () =
    let original = LowSemanticBuiltin({ Domain = FSharpSemantics; Name = "fsharp_array_get_index_raw" })
    let rewritten = lowBuiltinLike original "fsharp_array_get_index_raw_unchecked"
    expect
        "LowIR F# builtin rewrites create explicit F# semantic replacements"
        (primopBuiltinName rewritten = Some "fsharp_array_get_index_raw_unchecked"
         && primopSemanticDomain rewritten = FSharpSemantics)

let private testLowIRRejectsSemanticBuiltinDomainMismatchBeforeNormalization () =
    let body =
        LetPrim(
            r 1,
            LowSemanticBuiltin({ Domain = JavaScriptSemantics; Name = "fsharp_array_len_smi" }),
            [Vreg (r 0)],
            Return(Vreg (r 1)))
    let valid =
        LetPrim(
            r 1,
            LowSemanticBuiltin({ Domain = FSharpSemantics; Name = "fsharp_array_len_smi" }),
            [Vreg (r 0)],
            Return(Vreg (r 1)))
    let mismatchRejected =
        try
            normalizeSemanticBuiltins body |> ignore
            false
        with _ ->
            true
    let validNormalized =
        match normalizeSemanticBuiltins valid with
        | LetPrim(_, LowBuiltin "fsharp_array_len_smi", _, _) -> true
        | _ -> false
    expect
        "LowIR rejects mismatched semantic builtin domains before codegen normalization"
        (mismatchRejected && validNormalized)

let private testSemanticDomainValidationDeepValidChain () =
    let pending = VReg.pending 30001
    let source = VReg.stated 0 ValueKind.Ref
    let untouched = Return(Lit 0L)
    let mutable expr = Return(Vreg pending)
    for i in 1 .. 30000 do
        expr <- LetPrim(r i, LowSemanticBuiltin({ Domain = FSharpSemantics; Name = "fsharp_array_len_smi" }), [Vreg pending], expr)
    let normalized = normalizeSemanticBuiltins (CaseRawBool(Lit 1L, LetAtom(pending, Vreg source, expr), untouched))
    let resolved = resolvePendingKinds normalized
    let statedRef (v: VReg) = v.Id = pending.Id && v.Source = KindSource.Stated && v.Kind = ValueKind.Ref
    let rec check i = function
        | LetPrim(v, LowBuiltin "fsharp_array_len_smi", [Vreg operand], body) when v.Id = i && statedRef operand ->
            check (i - 1) body
        | Return(Vreg v) -> i = 0 && statedRef v
        | _ -> false
    expect "semantic normalization and pending-kind resolution rewrite a deep chain and share its unaffected sibling"
        (obj.ReferenceEquals(normalized, normalizeSemanticBuiltins normalized)
         && match resolved with
            | CaseRawBool(_, LetAtom(v, _, body), other) -> statedRef v && obj.ReferenceEquals(other, untouched) && check 30000 body
            | _ -> false)

let private testSemanticDomainValidationDeepInvalidChain () =
    let name = "fsharp_array_len_smi"
    let mutable expr =
        LetPrim(r 0, LowSemanticBuiltin({ Domain = JavaScriptSemantics; Name = name }), [Vreg (r 0)], Return(Lit 0L))
    for i in 1 .. 30000 do
        expr <- LetPrim(r i, LowSemanticBuiltin({ Domain = FSharpSemantics; Name = name }), [Vreg (r 0)], expr)
    let errors = validateSemanticBuiltinDomains expr
    let rejected =
        try
            requireSemanticBuiltinDomains "deep chain" expr |> ignore
            false
        with _ -> true
    expect "semantic domain validation rejects a mismatch at the end of a deep chain"
        (match errors with
         | [error] -> error.Contains(name) && rejected
         | _ -> false)

let private testSemanticDomainValidationTraversalOrder () =
    let names =
        [ "fsharp_array_len_smi"
          "fsharp_byte_array_len_smi"
          "fsharp_resize_array_len_smi"
          "fsharp_array_get_index_raw"
          "fsharp_array_set"
          "fsharp_byte_array_set_u8"
          "fsharp_resize_array_set"
          "fsharp_float_to_string" ]
    let invalid name body =
        LetPrim(r 0, LowSemanticBuiltin({ Domain = JavaScriptSemantics; Name = name }), [], body)
    let leaf name = invalid name (Return(Lit 0L))
    let expr =
        invalid names[0]
            (CaseRawBool(Lit 1L,
                MultiLabel [
                    "first", [], leaf names[1]
                    "second", [], Loop([], [], Lit 1L, leaf names[2], leaf names[3])
                ],
                PushCatchFrame(Lit 0L, "handler",
                    CaseTaggedBool(Lit 1L, leaf names[4], leaf names[5]),
                    PushCatch("handler", PopCatch(invalid names[6] (leaf names[7]))))))
    let errors = validateSemanticBuiltinDomains expr
    expect "semantic domain validation visits branches, labels, loops and catch continuations in order"
        (List.length errors = List.length names
         && List.forall2 (fun (name: string) (error: string) -> error.Contains(name)) names errors)

let private testLinearSemanticBuiltinMismatchRejectedBeforeLowIR () =
    let mismatchRejected =
        try
            Lower.lowerPrim (L.LSemanticBuiltin({ Domain = JavaScriptSemantics; Name = "fsharp_array_len_smi" })) |> ignore
            false
        with _ ->
            true
    let validLowered =
        match Lower.lowerPrim (L.LSemanticBuiltin({ Domain = FSharpSemantics; Name = "fsharp_array_len_smi" })) with
        | LowSemanticBuiltin({ Domain = FSharpSemantics; Name = "fsharp_array_len_smi" }) -> true
        | _ -> false
    expect
        "LowIR lowering rejects mismatched linear semantic builtin domains"
        (mismatchRejected && validLowered)

let private wholeProgramContract pinnedFunctions pinnedRuntime =
    { ProgramOptimizationContract.openWorld with
        WholeProgram = true
        IsPinnedFunction = fun name -> Set.contains name pinnedFunctions
        IsPinnedRuntimeContract = fun name -> Set.contains name pinnedRuntime }

let private directCallProgram name =
    { Functions =
        [ { Name = name
            Params = ps 2
            ThisParam = false
            EnvParam = false
            DirectCallAbi = true
            Body = LetPrim(r 2, LowOp(IAdd W64), [Vreg (r 0); Vreg (r 1)], Return(Vreg (r 2))) } ]
      Main = Call(r 10, name, [Lit 4L; Lit 5L], Return(Vreg (r 10))) }

let private simpleEffectDirectCallProgram name =
    { Functions =
        [ { Name = name
            Params = ps 1
            ThisParam = false
            EnvParam = false
            DirectCallAbi = true
            Body =
                LetPrim(
                    r 1,
                    LowBuiltin "fsharp_private_field_add_smi_unchecked",
                    [Vreg (r 0); Lit 1L; Lit 1L],
                    Return(Lit 25L)) } ]
      Main = Call(r 10, name, [Vreg (r 0)], Return(Vreg (r 10))) }

let private allocatingDirectCallProgram name =
    { Functions =
        [ { Name = name
            Params = ps 0
            ThisParam = false
            EnvParam = false
            DirectCallAbi = true
            Body = LetAllocPtr(r 1, Return(Vreg (r 1))) } ]
      Main = Call(r 10, name, [], Return(Vreg (r 10))) }

let private optimizeDirectWithEnv contract program =
    withEnv "JS_LOWIR_OPT_CSE" "0" (fun () ->
        withEnv "JS_CPS_WHOLE_PROGRAM" "1" (fun () ->
            withEnv "JS_LOWIR_INLINE_DIRECT" "1" (fun () ->
                optimizeProgramWithContractAndStats contract program)))

let private optimizeOpenWorldDirectWithEnv program =
    withEnv "JS_LOWIR_OPT_CSE" "0" (fun () ->
        withEnv "JS_LOWIR_INLINE_DIRECT" "1" (fun () ->
            optimizeProgramWithContractAndStats ProgramOptimizationContract.openWorld program))

let private singleUseOneShotLinearProgram () =
    let x = Js.IR.Ident.make "x" 1
    let k = Js.IR.Ident.make "K" 1
    let p = Js.IR.Ident.make "p" 1
    let r = Js.IR.Ident.make "r" 1
    { L.Functions = []
      L.Main =
        L.LLetVal(
            x,
            L.LConst 5L,
            L.LLetCont(
                k,
                [p],
                L.OneShot,
                L.LLetPrim(r, L.LOp(IAdd W64), [L.LVar p; L.LConst 1L], L.LHalt(L.LVar r)),
                L.LAppCont(k, [L.LVar x]))) }

let private lowerSingleUseOneShotWith envValue =
    withEnv "JS_LOWIR_INLINE_ONESHOT" envValue (fun () ->
        let low = Lower.lowerProgram (singleUseOneShotLinearProgram()) false false
        low.Main)

let private testLinearCseUncheckedStringChar () =
    let text = Js.IR.Ident.make "text" 2
    let index = Js.IR.Ident.make "index" 2
    let first = Js.IR.Ident.make "first" 2
    let isWs = Js.IR.Ident.make "isWs" 2
    let second = Js.IR.Ident.make "second" 2
    let program: L.LProgram =
        { L.Functions = []
          L.Main =
            L.LLetVal(
                text,
                L.LConst 100L,
                L.LLetVal(
                    index,
                    L.LConst 0L,
                    L.LLetPrim(
                        first,
                        lFSharpBuiltin "fsharp_string_char_code_at_unchecked",
                        [L.LVar text; L.LVar index],
                        L.LLetPrim(
                            isWs,
                            lFSharpBuiltin "fsharp_char_is_whitespace_ascii",
                            [L.LVar first],
                            L.LIfRawBool(
                                L.LVar isWs,
                                L.LHalt(L.LVar first),
                                L.LLetPrim(
                                    second,
                                    lFSharpBuiltin "fsharp_string_char_code_at_unchecked",
                                    [L.LVar text; L.LVar index],
                                    L.LHalt(L.LVar second))))))) }

    let lowered =
        withEnv "JS_LOWIR_OPT_CSE" "0" (fun () ->
            withEnv "JS_LINEAR_CPS_CSE" "1" (fun () ->
                Lower.lowerProgram program false false))

    expect
        "linear-to-LowIR CSE reuses unchecked string char reads"
        (countPrim (LowBuiltin "fsharp_string_char_code_at_unchecked") lowered.Main = 1)

let private testPurePrimitiveCse () =
    let add = LowOp(IAdd W64)
    let body =
        LetPrim(r 0, add, [Vreg (r 10); Vreg (r 11)],
            LetPrim(r 1, add, [Vreg (r 10); Vreg (r 11)],
                LetPrim(r 2, LowOp(IMul W64), [Vreg (r 0); Vreg (r 1)],
                    Return(Vreg (r 2)))))

    let optimized, stats = optimize body
    expect
        "duplicate pure LowIR primitive is value-numbered"
        (stats.PrimitiveCseReuses >= 1L && countPrim add optimized = 1)

let private testUpdatedOperandCse () =
    let a, b = ri 0, ri 1
    let add = LowOp(IAdd W64)
    let increment dst rest = LetPrim(dst, add, [Vreg a; Lit 3L], rest)
    let result, _ = optimize (increment a (increment b (Return(Vreg b))))
    expect "An in-place increment changes the operand of a subsequent increment"
        (countPrim add result = 2)

let private testEffectBoundary () =
    let add = LowOp(IAdd W64)
    let body =
        LetPrim(r 0, add, [Vreg (r 10); Vreg (r 11)],
            LetPrim(r 1, LowBuiltin "fsharp_private_field_set_smi", [Lit 3L; Lit 1L; Lit 9L],
                LetPrim(r 2, add, [Vreg (r 10); Vreg (r 11)],
                    LetPrim(r 3, LowOp(IMul W64), [Vreg (r 0); Vreg (r 2)],
                        Return(Vreg (r 3))))))

    let optimized, stats = optimize body
    expect
        "LowIR CSE clears across effectful primitives"
        (stats.PrimitiveCseReuses = 0L && countPrim add optimized = 2)

let private testImmutableFieldAndLengthValueNumbering () =
    let fieldGet = LowBuiltin "fsharp_private_immutable_field_get_unchecked"
    let stringLength = LowBuiltin "fsharp_string_length_unchecked_value"
    let body =
        LetAtom(r 30, Vreg (r 10),
            LetPrim(r 0, fieldGet, [Vreg (r 10); Lit 2L],
                LetPrim(r 1, fieldGet, [Vreg (r 30); Lit 2L],
                    LetPrim(r 2, stringLength, [Vreg (r 20)],
                        LetAtom(r 31, Vreg (r 20),
                            LetPrim(r 3, stringLength, [Vreg (r 31)],
                                LetPrim(r 4, LowOp(IAdd W64), [Vreg (r 1); Vreg (r 3)],
                                    Return(Vreg (r 4)))))))))

    let optimized, stats = optimize body
    expect
        "LowIR value-numbers immutable field and string length reads inside an effect segment"
        (stats.PrimitiveCseReuses >= 2L
         && countPrim fieldGet optimized = 1
         && countPrim stringLength optimized = 1)

let private testImmutableReadValueNumberingStopsAtEffectBoundary () =
    let fieldGet = LowBuiltin "fsharp_private_immutable_field_get_unchecked"
    let privateFieldGet = LowBuiltin "fsharp_private_immutable_field_get"
    let listHead = LowBuiltin "fsharp_list_head"
    let listTail = LowBuiltin "fsharp_list_tail"
    let stringLength = LowBuiltin "fsharp_string_length_unchecked_value"
    let body =
        LetPrim(r 0, fieldGet, [Vreg (r 10); Lit 2L],
            LetPrim(r 1, privateFieldGet, [Vreg (r 10); Lit 3L],
                LetPrim(r 2, listHead, [Vreg (r 12)],
                    LetPrim(r 3, listTail, [Vreg (r 12)],
                        LetPrim(r 4, stringLength, [Vreg (r 20)],
                            LetPrim(r 5, LowBuiltin "fsharp_private_field_set_smi", [Vreg (r 11); Lit 1L; Lit 9L],
                                LetPrim(r 6, fieldGet, [Vreg (r 10); Lit 2L],
                                    LetPrim(r 7, privateFieldGet, [Vreg (r 10); Lit 3L],
                                        LetPrim(r 8, listHead, [Vreg (r 12)],
                                            LetPrim(r 9, listTail, [Vreg (r 12)],
                                                LetPrim(r 13, stringLength, [Vreg (r 20)],
                                                    Return(Vreg (r 13)))))))))))))

    let optimized, stats = optimize body
    expect
        "LowIR stops mutable/weak/root field reads at effect boundaries while reusing immutable non-root string length"
        (stats.PrimitiveCseReuses = 1L
         && countPrim fieldGet optimized = 2
         && countPrim privateFieldGet optimized = 2
         && countPrim listHead optimized = 2
         && countPrim listTail optimized = 2
         && countPrim stringLength optimized = 1)

let private testLowOpDoesNotCrossAllocOrMultiLabel () =
    let add = LowOp(IAdd W64)
    let mul = LowOp(IMul W64)
    let strLen = LowBuiltin "fsharp_string_length_value"
    let acrossNewArray =
        LetPrim(r 0, add, [Vreg (r 10); Vreg (r 11)],
            LetPrim(r 1, strLen, [Vreg (r 12)],
                LetJsNewArray(r 2, [Vreg (r 10)],
                    LetPrim(r 3, add, [Vreg (r 10); Vreg (r 11)],
                        LetPrim(r 4, strLen, [Vreg (r 12)],
                            LetPrim(r 5, mul, [Vreg (r 0); Vreg (r 3)],
                                LetPrim(r 6, mul, [Vreg (r 4); Vreg (r 5)],
                                    Return(Vreg (r 6)))))))))
    let acrossMultiLabel =
        LetPrim(r 0, add, [Vreg (r 10); Vreg (r 11)],
            LetPrim(r 1, strLen, [Vreg (r 12)],
                MultiLabel [
                    "entry", [],
                        LetPrim(r 3, add, [Vreg (r 10); Vreg (r 11)],
                            LetPrim(r 4, strLen, [Vreg (r 12)],
                                LetPrim(r 5, mul, [Vreg (r 0); Vreg (r 3)],
                                    LetPrim(r 6, mul, [Vreg (r 4); Vreg (r 5)],
                                        Return(Vreg (r 6))))))
                ]))
    let optArr, statsArr = optimize acrossNewArray
    let optMl, statsMl = optimize acrossMultiLabel
    expect
        "LowIR clears LowOp across allocating nodes and MultiLabel while keeping immutable non-root string length"
        (statsArr.PrimitiveCseReuses = 1L
         && countPrim add optArr = 2
         && countPrim strLen optArr = 1
         && statsMl.PrimitiveCseReuses = 1L
         && countPrim add optMl = 2
         && countPrim strLen optMl = 1)

let private testIntegerIdentities () =
    let x = Vreg (ri 0)
    let folded op args = optimize (LetPrim(ri 1, LowOp op, args, Return(Vreg (ri 1)))) |> fst
    let identities =
        [ IMul W64, [Lit 1L; x]; IMul W64, [x; Lit 1L]; IAnd W64, [x; Lit -1L]
          IOr W64, [Lit 0L; x]; IXor W64, [x; Lit 0L]; ISub W64, [x; Lit 0L]
          IAdd W64, [x; Lit 0L]; IShr W64, [x; Lit 0L] ]
    let effect =
        LetLoad(ri 0, W64, Vreg (ra 2),
            LetPrim(ri 1, LowOp(IMul W64), [x; Lit 0L], Return(Vreg (ri 1))))
    let rebound =
        LetLoad(ri 0, W64, Vreg (ra 2),
            LetPrim(ri 1, LowOp(IMul W64), [x; Lit 1L],
                LetLoad(ri 0, W64, Vreg (ra 3), Return(Vreg (ri 1)))))
    let deadBits =
        LetPrim(ri 1, LowIntrinsic(IPopcnt W64), [x],
            LetPrim(ri 2, LowIntrinsic MemBarrier, [], Return x))
    expect "Integer identities preserve W32 truncation, operand order and effectful producers"
        ((identities |> List.forall (fun (op, args) -> folded op args = Return x))
         && folded (ISub W64) [Lit 0L; x] <> Return x
         && folded (IMul W32) [x; Lit 1L] <> Return x
         && folded (IMul W32) [Lit -1L; Lit 1L] = Return(Lit 0xFFFFFFFFL)
         && fst (optimize rebound) = rebound
         && fst (optimize deadBits) = LetPrim(ri 2, LowIntrinsic MemBarrier, [], Return x)
         && fst (optimize effect) = LetLoad(ri 0, W64, Vreg (ra 2), Return(Lit 0L)))

let private testInductionJump () =
    let i, next, poll = ri 1, ri 2, ri 3
    let bump tail = LetPrim(next, LowOp(IAdd W64), [Vreg i; Lit 8L], tail)
    let check tail = LetPrim(poll, LowBuiltin "__rbt_preempt_poll", [], tail)
    let lowered pars tail =
        match lowerGotoArgsToAssignments (MultiLabel ["loop", pars, bump tail]) with
        | MultiLabel [_, _, body] -> body
        | _ -> failwith "missing loop body"
    let back = GotoArgs("loop", [Vreg next])
    let expected tail = LetPrim(i, LowOp(IAdd W64), [Vreg i; Lit 8L], tail)
    let duplicate = lowered [i; ri 4] (GotoArgs("loop", [Vreg next; Vreg next]))
    let previous = lowered [i; ri 4] (GotoArgs("loop", [Vreg next; Vreg i]))
    let keepsTemporary = function LetPrim(v, _, _, _) -> v = next | _ -> false
    expect "Integer induction updates the loop home, retaining polls and parallel edge uses"
        (lowered [i] back = expected (Goto "loop")
         && lowered [i] (check back) = expected (check (Goto "loop"))
         && keepsTemporary duplicate && keepsTemporary previous)

let private testLiteralLowOpFolding () =
    let folded64Body =
        LetPrim(
            r 0,
            LowOp(IAdd W64),
            [Lit 2L; Lit 3L],
            LetPrim(
                r 1,
                LowOp(IShl W64),
                [Vreg (r 0); Lit 4L],
                LetPrim(
                    r 2,
                    LowOp(ICmp(W64, Eq)),
                    [Vreg (r 1); Lit 80L],
                    CaseRawBool(Vreg (r 2), Return(Lit 7L), Return(Lit 9L)))))
    let folded64, _ =
        optimize folded64Body
    let folded32, _ =
        optimize (LetPrim(r 0, LowOp(IMul W32), [Lit 4L; Lit 7L], Return(Vreg (r 0))))
    let signedCmp32, _ =
        optimize (LetPrim(r 0, LowOp(ICmp(W32, Gt)), [Lit -1L; Lit 1L], Return(Vreg (r 0))))
    let unsignedCmp32, _ =
        optimize (LetPrim(r 0, LowOp(ICmpU(W32, Gt)), [Lit -1L; Lit 1L], Return(Vreg (r 0))))
    let divZero, _ =
        optimize (LetPrim(r 0, LowOp(IDiv W64), [Lit 1L; Lit 0L], Return(Vreg (r 0))))

    expect
        "LowIR folds safe literal LowOp chains and keeps trapping literal ops"
        (folded64 = Return(Lit 7L)
         && folded32 = Return(Lit 28L)
         && signedCmp32 = Return(Lit 0L)
         && unsignedCmp32 = Return(Lit 1L)
         && countPrim (LowOp(IDiv W64)) divZero = 1)

let private testLiteralAtomForwardingFoldsBranch () =
    let body =
        LetAtom(r 0, Lit Tag.True, CaseTaggedBool(Vreg (r 0), Return(Lit 7L), Return(Lit 9L)))

    let optimized, stats = optimize body
    expect
        "LowIR forwards literal LetAtom bindings and folds exposed branches"
        (stats.LiteralBindingsForwarded = 1L
         && stats.BranchesFolded = 1L
         && optimized = Return(Lit 7L))

let private testLiteralAtomForwardingKeepsTaggedJsFalseTruthiness () =
    let body =
        LetAtom(r 0, Lit Tag.False, CaseTaggedBool(Vreg (r 0), Return(Lit 7L), Return(Lit 9L)))

    let optimized, stats = optimize body
    expect
        "LowIR folds tagged JS false as a JS-bool branch"
        (stats.LiteralBindingsForwarded = 1L
         && stats.BranchesFolded = 1L
         && optimized = Return(Lit 9L))

let private testLiteralAtomForwardingFoldsRawBoolBranchOnlyForCanonicalLiterals () =
    let rawFalse, rawFalseStats =
        optimize (LetAtom(r 0, Lit 0L, CaseRawBool(Vreg (r 0), Return(Lit 7L), Return(Lit 9L))))
    let rawTrue, rawTrueStats =
        optimize (LetAtom(r 0, Lit 1L, CaseRawBool(Vreg (r 0), Return(Lit 7L), Return(Lit 9L))))
    let nonCanonical, nonCanonicalStats =
        optimize (LetAtom(r 0, Lit 4L, CaseRawBool(Vreg (r 0), Return(Lit 7L), Return(Lit 9L))))

    expect
        "LowIR raw-bool branch folding is limited to canonical 0/1 literals"
        (rawFalse = Return(Lit 9L)
         && rawTrue = Return(Lit 7L)
         && nonCanonical = CaseRawBool(Lit 4L, Return(Lit 7L), Return(Lit 9L))
         && rawFalseStats.BranchesFolded = 1L
         && rawTrueStats.BranchesFolded = 1L
         && nonCanonicalStats.BranchesFolded = 0L)

let private testLiteralAtomForwardingOptOut () =
    let body =
        LetAtom(r 0, Lit Tag.True, CaseTaggedBool(Vreg (r 0), Return(Lit 7L), Return(Lit 9L)))

    let optimized, stats =
        withEnv "JS_LOWIR_OPT_LITERAL_ATOMS" "0" (fun () ->
            optimize body)

    expect
        "LowIR literal LetAtom forwarding has an opt-out"
        (stats.LiteralBindingsForwarded = 0L
         && countLetAtomBinding 0 optimized = 1)

let private aggregateFieldBody rest =
    LetHeapRecord(r 0, heapRecord "fsharp_tuple_new:gc=0",
        [Lit 11L; Lit 20L],
        rest)

let private testFSharpAggregateFieldForwarding () =
    let fieldGet = LowBuiltin "fsharp_private_immutable_field_get_unchecked"
    let body =
        aggregateFieldBody (
            LetPrim(r 1, fieldGet, [Vreg (r 0); Lit 1L],
                LetPrim(r 2, LowOp(IAdd W64), [Vreg (r 1); Lit 1L],
                    Return(Vreg (r 2)))))

    let optimized, stats = optimize body
    expect
        "LowIR forwards immutable field reads from fresh F# packed aggregates"
        (stats.FSharpAggregateFieldsForwarded = 1L
         && stats.DeadFSharpAggregatesRemoved = 1L
         && countPrim fieldGet optimized = 0
         && countFSharpPackedAggregates optimized = 0)

let private testFSharpArrayElementForwardingFromFreshAggregate () =
    let fieldGet = LowBuiltin "fsharp_array_get_index_raw"
    let body =
        LetHeapRecord(r 0, heapRecord "fsharp_array_new:gc=0",
            [Lit 11L; Lit 20L],
            LetPrim(r 1, fieldGet, [Vreg (r 0); Lit 1L],
                Return(Vreg (r 1))))

    let optimized, stats = optimize body
    expect
        "LowIR forwards F# array element reads from fresh packed aggregates"
        (stats.FSharpAggregateFieldsForwarded = 1L
         && stats.DeadFSharpAggregatesRemoved = 1L
         && countPrim fieldGet optimized = 0
         && countFSharpPackedAggregates optimized = 0)

let private testFSharpArrayLengthForwardingFromFreshAggregate () =
    let lenGet = LowBuiltin "fsharp_array_len_smi"
    let body =
        LetHeapRecord(r 0, heapRecord "fsharp_array_new:gc=0",
            [Lit 11L; Lit 20L],
            LetPrim(r 1, lenGet, [Vreg (r 0)],
                Return(Vreg (r 1))))

    let optimized, stats = optimize body
    expect
        "LowIR forwards F# array length reads from fresh packed aggregates"
        (stats.FSharpAggregateLengthsForwarded = 1L
         && stats.DeadFSharpAggregatesRemoved = 1L
         && countPrim lenGet optimized = 0
         && countFSharpPackedAggregates optimized = 0)

let private testFSharpArrayKnownLengthReadFromFreshAggregate () =
    let fieldGet = LowBuiltin "fsharp_array_get_index_raw"
    let knownLengthGet = LowBuiltin "fsharp_array_get_index_raw_known_length"
    let body =
        LetHeapRecord(r 0, heapRecord "fsharp_array_new:gc=0",
            [Lit 11L; Lit 20L],
            LetPrim(r 1, fieldGet, [Vreg (r 0); Vreg (r 99)],
                Return(Vreg (r 1))))

    let optimized, stats = optimize body
    expect
        "LowIR rewrites fresh F# array reads to known-length checked reads"
        (stats.FSharpArrayReadsKnownLength = 1L
         && stats.FSharpArrayReadsUnchecked = 0L
         && countPrim fieldGet optimized = 0
         && countPrim knownLengthGet optimized = 1)

let private testFSharpArrayUncheckedReadFromRangeProof () =
    let fieldGet = LowBuiltin "fsharp_array_get_index_raw"
    let uncheckedGet = LowBuiltin "fsharp_array_get_index_raw_unchecked"
    let body =
        LetHeapRecord(r 0, heapRecord "fsharp_array_new:gc=0",
            [Lit 11L; Lit 20L],
            LetAtom(r 2, Lit 7L,
                LetPrim(r 3, LowOp(IRem W32), [Vreg (r 2); Lit 2L],
                    LetPrim(r 4, fieldGet, [Vreg (r 0); Vreg (r 3)],
                        Return(Vreg (r 4))))))

    let optimized, stats = optimize body
    expect
        "LowIR rewrites range-proven fresh F# array reads to unchecked reads"
        (stats.FSharpArrayReadsUnchecked = 1L
         && stats.FSharpArrayReadsKnownLength = 0L
         && countPrim fieldGet optimized = 0
         && countPrim uncheckedGet optimized <= 1)

let private testFSharpByteArrayUncheckedReadFromRangeProof () =
    let fieldGet = LowBuiltin "fsharp_byte_array_get_u8_raw"
    let knownLengthGet = LowBuiltin "fsharp_byte_array_get_u8_known_length"
    let uncheckedGet = LowBuiltin "fsharp_byte_array_get_u8_unchecked"
    let body =
        LetHeapRecord(r 0, heapRecord "fsharp_byte_array_new",
            [Lit 18L; Lit 52L],
            LetAtom(r 2, Lit 7L,
                LetPrim(r 3, LowOp(IRem W32), [Vreg (r 2); Lit 2L],
                    LetPrim(r 4, fieldGet, [Vreg (r 0); Vreg (r 3)],
                        Return(Vreg (r 4))))))

    let optimized, stats = optimize body
    expect
        "LowIR rewrites range-proven F# byte-array reads to unchecked byte reads"
        (stats.FSharpArrayReadsUnchecked = 1L
         && stats.FSharpArrayReadsKnownLength = 0L
         && countPrim fieldGet optimized = 0
         && countPrim knownLengthGet optimized = 0
         && countPrim uncheckedGet optimized <= 1)

let private testFSharpByteArrayLiteralForwardingNormalizesU8 () =
    let fieldGet = LowBuiltin "fsharp_byte_array_get_u8_raw"
    let body =
        LetHeapRecord(r 0, heapRecord "fsharp_byte_array_new",
            [Lit 18L; Lit 300L; Lit -1L],
            LetPrim(r 1, fieldGet, [Vreg (r 0); Lit 1L],
                LetPrim(r 2, fieldGet, [Vreg (r 0); Lit 2L],
                    LetPrim(r 3, LowOp(IAdd W64), [Vreg (r 1); Vreg (r 2)],
                        Return(Vreg (r 3))))))

    let optimized, stats = optimize body
    expect
        "LowIR normalizes literal F# byte-array forwards to u8"
        (stats.FSharpAggregateFieldsForwarded = 2L
         && stats.DeadFSharpAggregatesRemoved = 1L
         && countPrim fieldGet optimized = 0
         && countFSharpPackedAggregates optimized = 0
         && returnsLiteral (44L + 255L) optimized)

let private testFSharpByteArrayBigEndianLaneForwardingFromFreshAggregate () =
    let u16Get = LowBuiltin "fsharp_byte_array_get_u16_be_unchecked"
    let u32Get = LowBuiltin "fsharp_byte_array_get_u32_be_unchecked"
    let body =
        LetHeapRecord(r 0, heapRecord "fsharp_byte_array_new",
            [Lit 0x12L; Lit 0x34L; Lit 0xFEL; Lit 0xDCL; Lit 0x6EL; Lit 0x61L; Lit 0x6DL; Lit 0x65L],
            LetPrim(r 1, u16Get, [Vreg (r 0); Lit 0L],
                LetPrim(r 2, u32Get, [Vreg (r 0); Lit 4L],
                    LetPrim(r 3, LowOp(IAdd W64), [Vreg (r 1); Vreg (r 2)],
                        Return(Vreg (r 3))))))

    let optimized, stats = optimize body
    expect
        "LowIR forwards F# byte-array big-endian lane reads from fresh aggregates"
        (stats.FSharpAggregateFieldsForwarded = 2L
         && stats.DeadFSharpAggregatesRemoved = 1L
         && countPrim u16Get optimized = 0
         && countPrim u32Get optimized = 0
         && countFSharpPackedAggregates optimized = 0)

let private byteArrayU16LaneBody rest =
    LetPrim(r 1, LowBuiltin "fsharp_byte_array_get_u8_unchecked", [Vreg (r 0); Vreg (r 2)],
        LetPrim(r 3, LowOp(IAnd W64), [Vreg (r 1); Lit 0xFFFFL],
            LetPrim(r 4, LowOp(IShl W16), [Vreg (r 3); Lit 8L],
                LetPrim(r 5, LowOp(IAdd W32), [Vreg (r 2); Lit 1L],
                    LetPrim(r 6, LowBuiltin "fsharp_byte_array_get_u8_unchecked", [Vreg (r 0); Vreg (r 5)],
                        LetPrim(r 7, LowOp(IAnd W64), [Vreg (r 6); Lit 0xFFFFL],
                            LetPrim(r 8, LowOp(IOr W16), [Vreg (r 4); Vreg (r 7)],
                                rest)))))))

let private testFSharpByteArrayU16LaneFold () =
    let u8Get = LowBuiltin "fsharp_byte_array_get_u8_unchecked"
    let u16Get = LowBuiltin "fsharp_byte_array_get_u16_be_unchecked"
    let optimized, stats = optimize (byteArrayU16LaneBody (Return(Vreg (r 8))))
    expect
        "LowIR folds adjacent unchecked F# byte-array reads into a u16 BE lane read"
        (stats.ByteArrayLaneReadsFolded = 1L
         && countPrim u8Get optimized = 0
         && countPrim u16Get optimized = 1
         && countPrim (LowOp(IOr W16)) optimized = 0
         && countPrim (LowOp(IShl W16)) optimized = 0)

let private testFSharpByteArrayU16LaneFoldKeepsLiveIntermediate () =
    let u8Get = LowBuiltin "fsharp_byte_array_get_u8_unchecked"
    let u16Get = LowBuiltin "fsharp_byte_array_get_u16_be_unchecked"
    let body =
        byteArrayU16LaneBody (
            LetPrim(r 9, LowOp(IAdd W64), [Vreg (r 8); Vreg (r 6)],
                Return(Vreg (r 9))))
    let optimized, stats = optimize body
    expect
        "LowIR does not fold byte-array u16 lanes when a byte temp remains live"
        (stats.ByteArrayLaneReadsFolded = 0L
         && countPrim u8Get optimized = 2
         && countPrim u16Get optimized = 0
         && countPrim (LowOp(IOr W16)) optimized = 1)

let private testFSharpByteArrayU16LaneFoldOptOut () =
    let u8Get = LowBuiltin "fsharp_byte_array_get_u8_unchecked"
    let u16Get = LowBuiltin "fsharp_byte_array_get_u16_be_unchecked"
    let optimized, stats =
        withEnv "JS_LOWIR_OPT_BYTE_ARRAY_LANES" "0" (fun () ->
            optimize (byteArrayU16LaneBody (Return(Vreg (r 8)))))
    expect
        "LowIR byte-array lane folding has an opt-out"
        (stats.ByteArrayLaneReadsFolded = 0L
         && countPrim u8Get optimized = 2
         && countPrim u16Get optimized = 0
         && countPrim (LowOp(IOr W16)) optimized = 1)

let private byteArrayU32LaneBodyWithMask mask rest =
    LetPrim(r 1, LowBuiltin "fsharp_byte_array_get_u8_unchecked", [Vreg (r 0); Vreg (r 2)],
        LetPrim(r 3, LowOp(IAnd W64), [Vreg (r 1); Lit mask],
            LetPrim(r 4, LowOp(IShl W32), [Vreg (r 3); Lit 24L],
                LetPrim(r 5, LowOp(IAdd W32), [Vreg (r 2); Lit 1L],
                    LetPrim(r 6, LowBuiltin "fsharp_byte_array_get_u8_unchecked", [Vreg (r 0); Vreg (r 5)],
                        LetPrim(r 7, LowOp(IAnd W64), [Vreg (r 6); Lit mask],
                            LetPrim(r 8, LowOp(IShl W32), [Vreg (r 7); Lit 16L],
                                LetPrim(r 9, LowOp(IOr W32), [Vreg (r 4); Vreg (r 8)],
                                    LetPrim(r 10, LowOp(IAdd W32), [Vreg (r 2); Lit 2L],
                                        LetPrim(r 11, LowBuiltin "fsharp_byte_array_get_u8_unchecked", [Vreg (r 0); Vreg (r 10)],
                                            LetPrim(r 12, LowOp(IAnd W64), [Vreg (r 11); Lit mask],
                                                LetPrim(r 13, LowOp(IShl W32), [Vreg (r 12); Lit 8L],
                                                    LetPrim(r 14, LowOp(IOr W32), [Vreg (r 9); Vreg (r 13)],
                                                        LetPrim(r 15, LowOp(IAdd W32), [Vreg (r 2); Lit 3L],
                                                            LetPrim(r 16, LowBuiltin "fsharp_byte_array_get_u8_unchecked", [Vreg (r 0); Vreg (r 15)],
                                                                LetPrim(r 17, LowOp(IAnd W64), [Vreg (r 16); Lit mask],
                                                                    LetPrim(r 18, LowOp(IOr W32), [Vreg (r 14); Vreg (r 17)],
                                                                        rest)))))))))))))))))

let private byteArrayU32LaneBody rest =
    byteArrayU32LaneBodyWithMask 0xFFL rest

let private testFSharpByteArrayU32LaneFold () =
    let u8Get = LowBuiltin "fsharp_byte_array_get_u8_unchecked"
    let u32Get = LowBuiltin "fsharp_byte_array_get_u32_be_unchecked"
    let optimized, stats = optimize (byteArrayU32LaneBody (Return(Vreg (r 18))))
    expect
        "LowIR folds adjacent unchecked F# byte-array reads into a u32 BE lane read"
        (stats.ByteArrayLaneReadsFolded = 1L
         && countPrim u8Get optimized = 0
         && countPrim u32Get optimized = 1
         && countPrim (LowOp(IOr W32)) optimized = 0
         && countPrim (LowOp(IShl W32)) optimized = 0)

let private testFSharpByteArrayU32LaneFoldFullUintMask () =
    let u8Get = LowBuiltin "fsharp_byte_array_get_u8_unchecked"
    let u32Get = LowBuiltin "fsharp_byte_array_get_u32_be_unchecked"
    let optimized, stats = optimize (byteArrayU32LaneBodyWithMask 0xFFFFFFFFL (Return(Vreg (r 18))))
    expect
        "LowIR folds F# uint32 byte-array lane assembly with full unsigned-clean masks"
        (stats.ByteArrayLaneReadsFolded = 1L
         && countPrim u8Get optimized = 0
         && countPrim u32Get optimized = 1
         && countPrim (LowOp(IOr W32)) optimized = 0
         && countPrim (LowOp(IShl W32)) optimized = 0)

let private testFSharpByteArrayU32LaneFoldKeepsLiveIntermediate () =
    let u8Get = LowBuiltin "fsharp_byte_array_get_u8_unchecked"
    let u32Get = LowBuiltin "fsharp_byte_array_get_u32_be_unchecked"
    let body =
        byteArrayU32LaneBody (
            LetPrim(r 19, LowOp(IAdd W64), [Vreg (r 18); Vreg (r 6)],
                Return(Vreg (r 19))))
    let optimized, stats = optimize body
    expect
        "LowIR does not fold byte-array u32 lanes when a byte temp remains live"
        (stats.ByteArrayLaneReadsFolded = 0L
         && countPrim u8Get optimized = 4
         && countPrim u32Get optimized = 0
         && countPrim (LowOp(IOr W32)) optimized = 3)

let private testFSharpByteArrayU32LaneFoldOptOut () =
    let u8Get = LowBuiltin "fsharp_byte_array_get_u8_unchecked"
    let u32Get = LowBuiltin "fsharp_byte_array_get_u32_be_unchecked"
    let optimized, stats =
        withEnv "JS_LOWIR_OPT_BYTE_ARRAY_LANES" "0" (fun () ->
            optimize (byteArrayU32LaneBody (Return(Vreg (r 18)))))
    expect
        "LowIR byte-array u32 lane folding respects the lane-fold opt-out"
        (stats.ByteArrayLaneReadsFolded = 0L
         && countPrim u8Get optimized = 4
         && countPrim u32Get optimized = 0
         && countPrim (LowOp(IOr W32)) optimized = 3)

let private byteArrayU16SignCleanBody rest =
    LetPrim(r 1, LowBuiltin "fsharp_byte_array_get_u16_be_unchecked", [Vreg (r 0); Vreg (r 2)],
        LetPrim(r 3, LowOp(IShl W64), [Vreg (r 1); Lit 32L],
            LetPrim(r 4, LowOp(IShr W64), [Vreg (r 3); Lit 32L],
                rest)))

let private testSignCleanFoldUsesTypedByteRange () =
    let optimized, stats = optimize (byteArrayU16SignCleanBody (Return(Vreg (r 4))))
    expect
        "LowIR folds non-negative W32 sign-clean after typed byte-array u16 reads"
        (stats.SignCleansFolded = 1L
         && countPrim (LowBuiltin "fsharp_byte_array_get_u16_be_unchecked") optimized = 1
         && countPrim (LowOp(IShl W64)) optimized = 0
         && countPrim (LowOp(IShr W64)) optimized = 0)

let private testSignCleanFoldKeepsLiveShift () =
    let body =
        byteArrayU16SignCleanBody (
            LetPrim(r 5, LowOp(IAdd W64), [Vreg (r 3); Vreg (r 4)],
                Return(Vreg (r 5))))
    let optimized, stats = optimize body
    expect
        "LowIR keeps sign-clean shift when the shifted temp remains live"
        (stats.SignCleansFolded = 1L
         && countPrim (LowOp(IShl W64)) optimized = 1
         && countPrim (LowOp(IShr W64)) optimized = 0)

let private testSignCleanFoldOptOut () =
    let optimized, stats =
        withEnv "JS_LOWIR_OPT_SIGN_CLEAN" "0" (fun () ->
            optimize (byteArrayU16SignCleanBody (Return(Vreg (r 4)))))
    expect
        "LowIR sign-clean folding has an opt-out"
        (stats.SignCleansFolded = 0L
         && countPrim (LowOp(IShl W64)) optimized = 1
         && countPrim (LowOp(IShr W64)) optimized = 1)

let private testFSharpArrayKnownLengthReadTightenedFromRangeProof () =
    let knownLengthGet = LowBuiltin "fsharp_array_get_index_raw_known_length"
    let uncheckedGet = LowBuiltin "fsharp_array_get_index_raw_unchecked"
    let body =
        LetHeapRecord(r 0, heapRecord "fsharp_array_new:gc=0",
            [Lit 11L; Lit 20L],
            LetAtom(r 2, Lit 7L,
                LetPrim(r 3, LowOp(IRem W32), [Vreg (r 2); Lit 2L],
                    LetPrim(r 4, knownLengthGet, [Vreg (r 0); Vreg (r 3); Lit 2L],
                        Return(Vreg (r 4))))))

    let optimized, stats = optimize body
    expect
        "LowIR tightens range-proven known-length F# array reads to unchecked reads"
        (stats.FSharpArrayReadsUnchecked = 1L
         && countPrim knownLengthGet optimized = 0
         && countPrim uncheckedGet optimized <= 1)

let private fsharpByteArrayIndexLoopBody fieldGet =
    let init =
        LetAtom(r 4, Lit 0L,
            LetAtom(r 5, Lit 0L,
                Goto "join"))
    let backedge =
        LetAtom(r 4, Vreg (r 11),
            LetAtom(r 5, Vreg (r 12),
                Goto "join"))
    let thenBody =
        LetPrim(r 7, LowBuiltin "fsharp_array_len_smi", [Vreg (r 1)],
            LetPrim(r 8, LowOp(IShr W64), [Vreg (r 7); Lit 3L],
                LetPrim(r 9, LowOp(IRem W32), [Vreg (r 5); Vreg (r 8)],
                    LetPrim(r 10, fieldGet, [Vreg (r 1); Vreg (r 9)],
                        LetPrim(r 11, LowOp(IAdd W64), [Vreg (r 4); Vreg (r 10)],
                            LetPrim(r 12, LowOp(IAdd W32), [Vreg (r 5); Lit 1L],
                                backedge))))))
    let joinBody =
        LetPrim(r 6, LowOp(ICmp(W32, Lt)), [Vreg (r 5); Vreg (r 0)],
            CaseRawBool(Vreg (r 6), thenBody, Return(Vreg (r 4))))
    LetHeapRecord(r 1, heapRecord "fsharp_array_new:gc=0",
        [Lit 18L; Lit 52L; Lit 254L; Lit 220L; Lit 110L; Lit 97L; Lit 109L; Lit 101L],
        MultiLabel [
            "__body", [], init
            "join", rs [4; 5], joinBody
        ])

let private testFSharpArrayUncheckedReadFromInductionRangeProof () =
    let fieldGet = LowBuiltin "fsharp_array_get_index_raw"
    let knownLengthGet = LowBuiltin "fsharp_array_get_index_raw_known_length"
    let uncheckedGet = LowBuiltin "fsharp_array_get_index_raw_unchecked"
    let body = fsharpByteArrayIndexLoopBody fieldGet

    let optimized, stats = optimize body
    expect
        "LowIR rewrites induction-range fresh F# array reads to unchecked reads"
        (stats.FSharpArrayReadsUnchecked = 1L
         && stats.FSharpArrayReadsKnownLength = 0L
         && countPrim fieldGet optimized = 0
         && countPrim knownLengthGet optimized = 0
         && countPrim uncheckedGet optimized = 1)

let private testFSharpArrayUncheckedReadFromFunctionInductionRangeProof () =
    let fieldGet = LowBuiltin "fsharp_array_get_index_raw"
    let knownLengthGet = LowBuiltin "fsharp_array_get_index_raw_known_length"
    let uncheckedGet = LowBuiltin "fsharp_array_get_index_raw_unchecked"
    let program =
        { Functions =
            [ { Name = "byteLoop"
                Params = ps 1
                ThisParam = false
                EnvParam = false
                DirectCallAbi = true
                Body = fsharpByteArrayIndexLoopBody fieldGet } ]
          Main = Call(r 10, "byteLoop", [Lit 100L], Return(Vreg (r 10))) }

    let optimized, stats =
        withEnv "JS_LOWIR_OPT_CSE" "1" (fun () ->
            optimizeProgramWithStats program)
    let optimizedBody =
        (optimized.Functions |> List.find (fun f -> f.Name = "byteLoop")).Body
    expect
        "LowIR tightens function-loop F# array reads after induction range proof"
        (stats.FSharpArrayReadsUnchecked >= 1L
         && countPrim fieldGet optimizedBody = 0
         && countPrim knownLengthGet optimizedBody = 0
         && countPrim uncheckedGet optimizedBody = 1)

let private testFSharpArrayUncheckedReadFromSignExtendedInductionRangeProof () =
    let fieldGet = LowBuiltin "fsharp_array_get_index_raw"
    let knownLengthGet = LowBuiltin "fsharp_array_get_index_raw_known_length"
    let uncheckedGet = LowBuiltin "fsharp_array_get_index_raw_unchecked"
    let init =
        LetAtom(r 4, Lit 0L,
            LetAtom(r 5, Lit 0L,
                Goto "join"))
    let backedge =
        LetAtom(r 4, Vreg (r 15),
            LetAtom(r 5, Vreg (r 16),
                Goto "join"))
    let thenBody =
        LetPrim(r 7, LowOp(IRem W32), [Vreg (r 5); Lit 8L],
            LetPrim(r 8, fieldGet, [Vreg (r 1); Vreg (r 7)],
                LetPrim(r 9, LowOp(IAdd W64), [Vreg (r 4); Vreg (r 8)],
                    LetPrim(r 10, LowOp(IShl W64), [Vreg (r 5); Lit 32L],
                        LetPrim(r 11, LowOp(IShr W64), [Vreg (r 10); Lit 32L],
                            LetPrim(r 12, LowOp(IShl W64), [Vreg (r 11); Lit 32L],
                                LetPrim(r 13, LowOp(IShr W64), [Vreg (r 12); Lit 32L],
                                    LetPrim(r 14, LowOp(IMul W64), [Vreg (r 13); Lit 3L],
                                        LetPrim(r 15, LowOp(IAdd W64), [Vreg (r 9); Vreg (r 14)],
                                            LetPrim(r 16, LowOp(IAdd W32), [Vreg (r 5); Lit 1L],
                                                backedge))))))))))
    let joinBody =
        LetPrim(r 6, LowOp(ICmp(W32, Lt)), [Vreg (r 5); Vreg (r 0)],
            CaseRawBool(Vreg (r 6), thenBody, Return(Vreg (r 4))))
    let body =
        LetHeapRecord(r 1, heapRecord "fsharp_array_new:gc=0",
            [Lit 18L; Lit 52L; Lit 254L; Lit 220L; Lit 110L; Lit 97L; Lit 109L; Lit 101L],
            MultiLabel [
                "__body", [], init
                "join", rs [4; 5], joinBody
            ])

    let optimized, stats = optimize body
    expect
        "LowIR keeps induction ranges through sign-extension noise"
        (stats.FSharpArrayReadsUnchecked = 1L
         && stats.FSharpArrayReadsKnownLength = 0L
         && stats.SignCleansFolded = 2L
         && countPrim fieldGet optimized = 0
         && countPrim knownLengthGet optimized = 0
         && countPrim uncheckedGet optimized = 1
         && countPrim (LowOp(IShl W64)) optimized = 0
         && countPrim (LowOp(IShr W64)) optimized = 0)

let private testSignedPowerOfTwoRemainderUsesMaskAfterInductionRangeProof () =
    let init =
        LetAtom(r 4, Lit 0L,
            LetAtom(r 5, Lit 0L,
                Goto "join"))
    let backedge =
        LetAtom(r 4, Vreg (r 8),
            LetAtom(r 5, Vreg (r 9),
                Goto "join"))
    let thenBody =
        LetPrim(r 7, LowOp(IRem W32), [Vreg (r 5); Lit 8L],
            LetPrim(r 8, LowOp(IAdd W64), [Vreg (r 4); Vreg (r 7)],
                LetPrim(r 9, LowOp(IAdd W32), [Vreg (r 5); Lit 1L],
                    backedge)))
    let joinBody =
        LetPrim(r 6, LowOp(ICmp(W32, Lt)), [Vreg (r 5); Vreg (r 0)],
            CaseRawBool(Vreg (r 6), thenBody, Return(Vreg (r 4))))
    let body =
        MultiLabel [
            "__body", [], init
            "join", rs [4; 5], joinBody
        ]

    let optimized, _ = optimize body
    expect
        "LowIR rewrites non-negative power-of-two signed remainder to mask"
        (countPrim (LowOp(IRem W32)) optimized = 0
         && countPrim (LowOp(IAnd W32)) optimized = 1)

let private testRootBearingDeadFSharpAggregateIsKept () =
    let fieldGet = LowBuiltin "fsharp_private_immutable_field_get_unchecked"
    let body =
        LetHeapRecord(r 0, heapRecord "fsharp_union_new:__FSharpOption:Some:gc=2",
            [Lit 9L; Vreg (r 20)],
            LetPrim(r 1, fieldGet, [Vreg (r 0); Lit 1L],
                Return(Vreg (r 1))))

    let optimized, stats = optimize body
    expect
        "LowIR keeps dead root-bearing F# aggregate allocations as GC lifetime boundaries"
        (stats.FSharpAggregateFieldsForwarded = 1L
         && stats.DeadFSharpAggregatesRemoved = 0L
         && countPrim fieldGet optimized = 0
         && countFSharpPackedAggregates optimized = 1)

let private testRootBearingFSharpArrayElementForwardingKeepsAggregate () =
    let fieldGet = LowBuiltin "fsharp_array_get_index"
    let body =
        LetHeapRecord(r 0, heapRecord "fsharp_array_new:gc=1",
            [Vreg (r 20)],
            LetPrim(r 1, fieldGet, [Vreg (r 0); Lit 0L],
                Return(Vreg (r 1))))

    let optimized, stats = optimize body
    expect
        "LowIR forwards root F# array element reads while keeping root-bearing aggregates"
        (stats.FSharpAggregateFieldsForwarded = 1L
         && stats.DeadFSharpAggregatesRemoved = 0L
         && countPrim fieldGet optimized = 0
         && countFSharpPackedAggregates optimized = 1)

let private testFSharpAggregateFieldForwardingClearsAcrossCall () =
    let fieldGet = LowBuiltin "fsharp_private_immutable_field_get_unchecked"
    let body =
        aggregateFieldBody (
            Call(r 9, "effectful", [Lit 1L],
                LetPrim(r 1, fieldGet, [Vreg (r 0); Lit 1L],
                    Return(Vreg (r 1)))))

    let optimized, stats = optimize body
    expect
        "LowIR does not forward fresh F# aggregate fields across effecting calls"
        (stats.FSharpAggregateFieldsForwarded = 0L
         && stats.DeadFSharpAggregatesRemoved = 0L
         && countPrim fieldGet optimized = 1
         && countFSharpPackedAggregates optimized = 1)

let private testFSharpAggregateFieldForwardingOptOut () =
    let fieldGet = LowBuiltin "fsharp_private_immutable_field_get_unchecked"
    let body =
        aggregateFieldBody (
            LetPrim(r 1, fieldGet, [Vreg (r 0); Lit 1L],
                Return(Vreg (r 1))))

    let optimized, stats =
        withEnv "JS_LOWIR_OPT_FSHARP_AGG_FIELD_FORWARD" "0" (fun () ->
            optimize body)

    expect
        "LowIR F# aggregate field forwarding has an opt-out"
        (stats.FSharpAggregateFieldsForwarded = 0L
         && stats.DeadFSharpAggregatesRemoved = 0L
         && countPrim fieldGet optimized = 1
         && countFSharpPackedAggregates optimized = 1)

let private smiFieldUpdateBody rest =
    LetPrim(r 0, LowBuiltin "fsharp_private_field_get_smi_unchecked", [Vreg (r 10); Lit 1L],
        LetPrim(r 1, LowOp(IShr W64), [Vreg (r 0); Lit 3L],
            LetPrim(r 2, LowOp(IAdd W64), [Vreg (r 1); Lit 1L],
                LetPrim(r 3, LowOp(IShl W64), [Vreg (r 2); Lit 3L],
                    LetPrim(r 4, LowOp(IOr W64), [Vreg (r 3); Lit 1L],
                        LetPrim(r 5, LowBuiltin "fsharp_private_field_set_smi_unchecked", [Vreg (r 10); Lit 1L; Vreg (r 4)],
                            rest))))))

let private testSmiFieldUpdateFold () =
    let optimized, stats = optimize (smiFieldUpdateBody (Return(Lit 0L)))
    let foldedPrim = LowBuiltin "fsharp_private_field_add_smi_unchecked"
    expect
        "LowIR folds private SMI field increment into in-place tagged add"
        (stats.SmiFieldUpdatesFolded = 1L
         && countPrim foldedPrim optimized = 1
         && countPrim (LowBuiltin "fsharp_private_field_get_smi_unchecked") optimized = 0
         && countPrim (LowBuiltin "fsharp_private_field_set_smi_unchecked") optimized = 0)

let private testSmiFieldUpdateFoldKeepsLiveIntermediate () =
    let optimized, stats = optimize (smiFieldUpdateBody (Return(Vreg (r 1))))
    expect
        "LowIR does not fold SMI field update when raw intermediate is live"
        (stats.SmiFieldUpdatesFolded = 0L
         && countPrim (LowBuiltin "fsharp_private_field_get_smi_unchecked") optimized = 1
         && countPrim (LowBuiltin "fsharp_private_field_set_smi_unchecked") optimized = 1)

let private testSmiFieldUpdateFoldOptOut () =
    let optimized, stats =
        withEnv "JS_LOWIR_OPT_SMI_FIELD_UPDATE" "0" (fun () ->
            optimize (smiFieldUpdateBody (Return(Lit 0L))))
    expect
        "LowIR SMI field update folding has an opt-out"
        (stats.SmiFieldUpdatesFolded = 0L
         && countPrim (LowBuiltin "fsharp_private_field_add_smi_unchecked") optimized = 0
         && countPrim (LowBuiltin "fsharp_private_field_set_smi_unchecked") optimized = 1)

let private smiRepackBody rest =
    LetPrim(r 0, LowBuiltin "fsharp_private_immutable_field_get_smi", [Vreg (r 10); Lit 3L],
        LetPrim(r 1, LowOp(IShr W64), [Vreg (r 0); Lit 3L],
            LetPrim(r 2, LowOp(IShl W64), [Vreg (r 1); Lit 32L],
                LetPrim(r 3, LowOp(IShr W64), [Vreg (r 2); Lit 32L],
                    LetPrim(r 4, LowOp(IShl W64), [Vreg (r 3); Lit 3L],
                        LetPrim(r 5, LowOp(IOr W64), [Vreg (r 4); Lit 1L],
                            rest))))))

let private testSmiRepackFold () =
    let optimized, stats = optimize (smiRepackBody (Return(Vreg (r 5))))
    expect
        "LowIR folds SMI untag/sign-clean/retag back to the tagged source"
        (stats.SmiRepacksFolded = 1L
         && countPrim (LowBuiltin "fsharp_private_immutable_field_get_smi") optimized = 1
         && countPrim (LowOp(IShr W64)) optimized = 0
         && countPrim (LowOp(IShl W64)) optimized = 0
         && countPrim (LowOp(IOr W64)) optimized = 0)

let private testSmiRepackFoldKeepsLiveIntermediate () =
    let optimized, stats = optimize (smiRepackBody (Return(Vreg (r 1))))
    expect
        "LowIR does not fold SMI repack when the raw intermediate is live"
        (stats.SmiRepacksFolded = 0L
         && countPrim (LowOp(IShr W64)) optimized >= 1)

let private testSmiRepackFoldOptOut () =
    let optimized, stats =
        withEnv "JS_LOWIR_OPT_SMI_REPACK" "0" (fun () ->
            optimize (smiRepackBody (Return(Vreg (r 5)))))
    expect
        "LowIR SMI repack folding has an opt-out"
        (stats.SmiRepacksFolded = 0L
         && countPrim (LowOp(IShr W64)) optimized >= 1
         && countPrim (LowOp(IShl W64)) optimized >= 1)

let private testSingleUseOneShotLoweringDefaultsOn () =
    let lowered = lowerSingleUseOneShotWith null
    expect
        "linear-to-LowIR inlines single-use one-shot continuations by default"
        (countMultiLabels lowered = 0)

let private testSingleUseOneShotLoweringCanBeDisabled () =
    let lowered = lowerSingleUseOneShotWith "0"
    expect
        "linear-to-LowIR one-shot continuation inlining has an opt-out"
        (countMultiLabels lowered > 0)

let private testJumpOnlyMultiLabelCleanup () =
    let body =
        MultiLabel [
            ("entry", [], Goto "skip")
            ("skip", [], Goto "done")
            ("done", [], Return(Lit 7L))
        ]

    let optimized, stats =
        withEnv "JS_LOWIR_OPT_JUMP_LABELS" "1" (fun () ->
            optimize body)

    expect
        "LowIR removes jump-only MultiLabel blocks and promotes jump-only entries"
        (stats.JumpLabelsRemoved = 2L
         && stats.GotosRetargeted = 1L
         && countMultiLabelBlock "entry" optimized = 0
         && countMultiLabelBlock "skip" optimized = 0
         && countMultiLabelBlock "done" optimized = 1
         && countGoto "skip" optimized = 0
         && countGoto "done" optimized = 0)

let private testJumpOnlyCatchLabelIsPinned () =
    let body =
        PushCatch(
            "handler",
            MultiLabel [
                ("entry", [], Goto "handler")
                ("handler", [], Goto "done")
                ("done", [], Return(Lit 9L))
            ])

    let optimized, stats =
        withEnv "JS_LOWIR_OPT_JUMP_LABELS" "1" (fun () ->
            optimize body)

    expect
        "LowIR jump-label cleanup preserves catch handler labels"
        (stats.JumpLabelsRemoved = 0L
         && countMultiLabelBlock "handler" optimized = 1
         && countGoto "handler" optimized = 1)

let private testDeepGenericLabelOptimization () =
    let depth = 12000
    let count, k, selector, dead, flag = ri 0, ri 1, ri 2, ri 3, ri 4
    let mutable edge = GotoArgs("constant", [Lit 17L; Vreg count; Vreg count])
    for _ in 1 .. depth do edge <- CaseRawBool(Vreg count, edge, Goto "via")
    let body =
        MultiLabel [
            "entry", [], LetArgCount(count, edge)
            "constant", [k; selector; dead],
                Call(r 5, "sink", [Vreg k], LetAtom(flag, Vreg selector, Goto "boolean"))
            "boolean", [flag], CaseRawBool(Vreg flag, Return(Lit 7L), Return(Lit 9L))
            "via", [], Goto "exit"
            "exit", [], Return(Lit 11L)
        ]
    // Exercise the generic pipeline as used by the wasm compiler, not the
    // F#-only peepholes that this test executable installs for its other cases.
    let before, after = packPassesBeforeCse, packPassesAfterCse
    let optimized, stats =
        try
            packPassesBeforeCse <- []
            packPassesAfterCse <- []
            optimize body
        finally
            packPassesBeforeCse <- before
            packPassesAfterCse <- after
    let intact =
        match optimized with
        | MultiLabel [("entry", [], LetArgCount(_, branches));
                      ("constant", [p], Call(_, "sink", [Lit 17L], CaseRawBool(Vreg c, Goto t, Goto f)));
                      ("boolean$bool_true", [], Return(Lit 7L));
                      ("boolean$bool_false", [], Return(Lit 9L)); ("exit", [], Return(Lit 11L))] ->
            let mutable node = branches
            let mutable n = 0
            let mutable scanning = true
            while scanning do
                match node with
                | CaseRawBool(Vreg v, next, Goto "exit") when v = count ->
                    n <- n + 1
                    node <- next
                | _ -> scanning <- false
            n = depth && p = selector && p.Kind = ValueKind.Int && c = p
            && t = "boolean$bool_true" && f = "boolean$bool_false"
            && (match node with GotoArgs("constant", [Vreg v]) -> v = count | _ -> false)
        | _ -> false
    expect "LowIR specializes, prunes and retargets edges under 12,000 nested branches"
        (intact && stats.LabelConstParamsSpecialized = 1L && stats.LabelBoolParamsSpecialized = 1L
         && stats.MultiLabelParamsRemoved = 1L && stats.JumpLabelsRemoved = 1L
         && stats.GotosRetargeted = int64 depth)

let private testConstantLabelParamSpecialized () =
    let body =
        MultiLabel [
            ("entry", [], LetAtom(r 10, Lit Tag.True, Goto "join"))
            ("other", [], LetAtom(r 10, Lit Tag.True, Goto "join"))
            ("join", rs [10], CaseTaggedBool(Vreg (r 10), Return(Lit 7L), Return(Lit 9L)))
        ]

    let optimized, stats = optimize body
    let joinHasNoParamsAndFolded =
        match tryFindMultiLabelBlock "join" optimized with
        | Some(_, pars, Return(Lit 7L)) -> pars.IsEmpty
        | _ -> false

    expect
        "LowIR specializes MultiLabel params with identical literal incoming assignments"
        (stats.LabelConstParamsSpecialized = 1L
         && stats.BranchesFolded >= 1L
         && countLetAtomBinding 10 optimized = 0
         && joinHasNoParamsAndFolded)

let private testSeveralConstantLabelParams () =
    let a, b = ri 10, ri 11
    let body =
        MultiLabel [
            "entry", [], GotoArgs("join", [Lit 17L; Lit 23L])
            "join", [a; b], Call(r 12, "sink", [Vreg b; Vreg a; Vreg b], Return(Vreg (r 12)))
        ]
    let optimized, stats = optimize body
    expect "LowIR specializes every constant label parameter in operand order"
        (stats.LabelConstParamsSpecialized = 2L
         && match tryFindMultiLabelBlock "join" optimized with
            | Some(_, [], Call(_, "sink", [Lit 23L; Lit 17L; Lit 23L], _)) -> true
            | _ -> false)

let private testGotoArgsLoweringRejectsOutOfScopeNestedLabel () =
    let mutable bad = GotoArgs("inner", [Lit 7L])
    for i = 2 to 30001 do bad <- LetAtom(r i, Lit 0L, bad)
    let body =
        MultiLabel [
            ("outer", [], MultiLabel [
                ("inner", rs [1], Return(Vreg (r 1)))
            ])
            ("bad", [], bad)
        ]

    let rejectsOutOfScopeJump =
        try
            lowerGotoArgsToAssignments body |> ignore
            false
        with ex ->
            ex.Message.Contains("inner")

    expect
        "LowIR GotoArgs lowering rejects jumps to nested labels outside lexical scope"
        rejectsOutOfScopeJump

let private testPrunedMultiLabelParamsDropGotoArgs () =
    let body =
        MultiLabel [
            ("entry", [], GotoArgs("join", [Vreg (r 20); Vreg (r 21)]))
            ("join", rs [10; 11], Return(Vreg (r 10)))
        ]

    let optimized, stats = optimize body
    let entryDropsDeadArg =
        match tryFindMultiLabelBlock "entry" optimized with
        | Some(_, [], GotoArgs("join", [Vreg v])) -> v = r 20
        | _ -> false
    let joinDropsDeadParam =
        match tryFindMultiLabelBlock "join" optimized with
        | Some(_, [p], Return(Vreg v)) -> p = r 10 && v = r 10
        | _ -> false
    let desugarsAfterPrune =
        try
            lowerGotoArgsToAssignments optimized |> ignore
            true
        with _ ->
            false

    expect
        "LowIR MultiLabel param pruning drops matching GotoArgs edge arguments"
        (stats.MultiLabelParamsRemoved >= 1L
         && entryDropsDeadArg
         && joinDropsDeadParam
         && desugarsAfterPrune)

let private testConstantLabelParamKeepsMixedIncomingValues () =
    let body =
        MultiLabel [
            ("entry", [], LetAtom(r 10, Lit Tag.True, Goto "join"))
            ("other", [], LetAtom(r 10, Lit Tag.False, Goto "join"))
            ("join", rs [10], CaseTaggedBool(Vreg (r 10), Return(Lit 7L), Return(Lit 9L)))
        ]

    let optimized, stats =
        withEnv "JS_LOWIR_OPT_BOOL_LABEL_PARAMS" "0" (fun () -> optimize body)
    let joinStillHasParam =
        match tryFindMultiLabelBlock "join" optimized with
        | Some(_, pars, CaseTaggedBool(Vreg v, _, _)) -> v = r 10 && pars = rs [10]
        | _ -> false

    expect
        "LowIR does not specialize MultiLabel params with mixed incoming literals"
        (stats.LabelConstParamsSpecialized = 0L
         && countLetAtomBinding 10 optimized = 2
         && joinStillHasParam)

let private testBoolLabelParamSplitCompareSelector () =
    let cmp = LowOp(ICmp(W64, Eq))
    let body =
        MultiLabel [
            ("entry", [],
             LetPrim(r 1, cmp, [Vreg (r 20); Vreg (r 21)],
                LetAtom(r 10, Vreg (r 1), Goto "join")))
            ("join", rs [10], CaseRawBool(Vreg (r 10), Return(Lit 7L), Return(Lit 9L)))
        ]

    let optimized, stats = optimize body
    let joinRemoved = tryFindMultiLabelBlock "join" optimized |> Option.isNone
    let trueBlockExists = tryFindMultiLabelBlock "join$bool_true" optimized |> Option.isSome
    let falseBlockExists = tryFindMultiLabelBlock "join$bool_false" optimized |> Option.isSome

    expect
        "LowIR splits boolean selector label params and exposes compare branch"
        (stats.LabelBoolParamsSpecialized = 1L
         && stats.CompareBranchesExposed >= 1L
         && countLetAtomBinding 10 optimized = 0
         && countGoto "join" optimized = 0
         && joinRemoved
         && trueBlockExists
         && falseBlockExists)

let private testBoolLabelParamSplitRewritesGotoArgsAfterPrim () =
    let cmp = LowOp(ICmp(W64, Ne))
    let body =
        MultiLabel [
            ("entry", [],
             LetPrim(r 1, cmp, [Vreg (r 20); Lit 0L], GotoArgs("join", [Vreg (r 1)])))
            ("join", rs [10], CaseRawBool(Vreg (r 10), Return(Lit 7L), Return(Lit 9L)))
        ]

    let optimized, stats = optimize body
    let joinRemoved = tryFindMultiLabelBlock "join" optimized |> Option.isNone
    let trueBlockExists = tryFindMultiLabelBlock "join$bool_true" optimized |> Option.isSome
    let falseBlockExists = tryFindMultiLabelBlock "join$bool_false" optimized |> Option.isSome
    let desugars =
        try
            lowerGotoArgsToAssignments optimized |> ignore
            true
        with _ ->
            false

    expect
        "LowIR bool label-param splitting rewrites terminal GotoArgs after primitive selectors"
        (stats.LabelBoolParamsSpecialized = 1L
         && countGoto "join" optimized = 0
         && joinRemoved
         && trueBlockExists
         && falseBlockExists
         && desugars)

let private testSelectorWithPayload () =
    let body edge otherwise =
        MultiLabel [
            "entry", [], LetPrim(ri 1, LowOp(ICmp(W32, Lt)), [Vreg (ri 2); Lit 8L], edge)
            "join", [r 3; ri 8; ri 4; r 5], CaseRawBool(Vreg (ri 4), Return(Vreg (r 3)), otherwise)
        ]
    let call = GotoArgs("join", [Vreg (r 6); Lit 42L; Vreg (ri 1); Vreg (r 7)])
    let optimized, stats = optimize (body call (Return(Vreg (r 5))))
    // The predicates choose different payloads. DCE must project both
    // applications in the same order as their respective formals.
    let selects label source =
        match tryFindMultiLabelBlock label optimized with
        | Some (_, [p], Return(Vreg v)) when p = v && p.Kind = ValueKind.Value ->
            match tryFindMultiLabelBlock "entry" optimized with
            | Some (_, [], LetPrim(_, _, _, CaseRawBool(_, yes, no))) ->
                (if source = 6 then yes else no) = GotoArgs(label, [Vreg (r source)])
            | _ -> false
        | _ -> false
    let _, live = optimize (body call (Return(Vreg (ri 4))))
    let _, implicit = optimize (body (Goto "join") (Return(Vreg (r 5))))
    // Neither the arguments of a nested homonym nor its binders belong
    // to the outer application, even when their arities differ.
    let nested = MultiLabel ["inner", [], GotoArgs("join", [Vreg (r 9)])
                             "join", [r 10], Return(Vreg (r 10))]
    let _, shadowed = optimize (body call nested)
    expect "LowIR selector splitting preserves each arm's payload and rejects implicit or live predicates"
        (stats.LabelConstParamsSpecialized = 1L && stats.LabelBoolParamsSpecialized = 1L
         && selects "join$bool_true" 6 && selects "join$bool_false" 7
         && live.LabelBoolParamsSpecialized = 0L && implicit.LabelBoolParamsSpecialized = 0L
         && shadowed.LabelBoolParamsSpecialized = 0L)

let private testNestedPredicateJoin () =
    let body after =
        MultiLabel [
            "entry", [], CaseRawBool(Vreg (r 0),
                LetPrim(r 1, LowOp(ICmpU(W32, Lt)), [Vreg (r 2); Lit 3L],
                    LetAtom(r 3, Vreg (r 1), GotoArgs("join", [Vreg (r 3)]))),
                GotoArgs("join", [Lit 0L]))
            "join", rs [10], MultiLabel [
                "test", [], CaseRawBool(Vreg (r 10), GotoArgs("end", [Lit 7L]), GotoArgs("end", [Lit 9L]))
                "end", rs [11], after
            ]
        ]
    let optimized, stats = optimize (body (Return(Vreg (r 11))))
    let protectedJoin after =
        let _, s = optimize (body after)
        s.LabelBoolParamsSpecialized = 0L
    expect "LowIR threads copied 32-bit predicates through nested joins, preserving re-entry and live values"
        (stats.CompareBranchesExposed > 0L && stats.LabelBoolParamsSpecialized = 1L
         && countGoto "join" optimized = 0
         && (tryFindMultiLabelBlock "end" optimized |> Option.isSome)
         && protectedJoin (Return(Vreg (r 10)))
         && protectedJoin (Goto "test"))

let private testBoolLabelParamSplitMixedLiterals () =
    let body =
        MultiLabel [
            ("entry", [], LetAtom(r 10, Lit Tag.True, Goto "join"))
            ("other", [], LetAtom(r 10, Lit Tag.False, Goto "join"))
            ("join", rs [10], CaseTaggedBool(Vreg (r 10), Return(Lit 7L), Return(Lit 9L)))
        ]

    let optimized, stats = optimize body
    let trueBlockExists = tryFindMultiLabelBlock "join$bool_true" optimized |> Option.isSome
    let falseBlockExists = tryFindMultiLabelBlock "join$bool_false" optimized |> Option.isSome
    expect
        "LowIR splits boolean selector label params with mixed literal callers"
        (stats.LabelBoolParamsSpecialized = 1L
         && countLetAtomBinding 10 optimized = 0
         && countGoto "join" optimized = 0
         && trueBlockExists
         && falseBlockExists)

let private testBoolLabelParamSplitKeepsTaggedJsFalseTruthiness () =
    let body =
        MultiLabel [
            ("entry", [], LetAtom(r 10, Lit Tag.False, Goto "join"))
            ("other", [], LetAtom(r 10, Lit Tag.True, Goto "join"))
            ("join", rs [10], CaseTaggedBool(Vreg (r 10), Return(Lit 7L), Return(Lit 9L)))
        ]

    let optimized, stats = optimize body
    let taggedFalseSiteGoesFalse =
        match tryFindMultiLabelBlock "entry" optimized with
        | Some(_, [], Goto "join$bool_false") -> true
        | _ ->
            match optimized with
            | MultiLabel(("join$bool_false", [], _) :: _) -> true
            | _ -> false
    let trueBlockExists = tryFindMultiLabelBlock "join$bool_true" optimized |> Option.isSome
    let falseBlockExists = tryFindMultiLabelBlock "join$bool_false" optimized |> Option.isSome
    expect
        "LowIR bool label-param splitting treats tagged JS false as false"
        (stats.LabelBoolParamsSpecialized = 1L
         && countLetAtomBinding 10 optimized = 0
         && countGoto "join" optimized = 0
         && taggedFalseSiteGoesFalse
         && trueBlockExists
         && falseBlockExists)

let private testBoolLabelParamPreservesProtectedCatchLabel () =
    let body =
        PushCatch(
            "handler",
            MultiLabel [
                ("entry", [], LetAtom(r 10, Lit Tag.True, Goto "handler"))
                ("handler", rs [10], CaseTaggedBool(Vreg (r 10), Return(Lit 7L), Return(Lit 9L)))
            ])

    let optimized, stats = optimize body
    let handlerStillHasParam =
        match tryFindMultiLabelBlock "handler" optimized with
        | Some(_, pars, CaseTaggedBool(Vreg v, _, _)) -> v = r 10 && pars = rs [10]
        | _ -> false

    expect
        "LowIR bool label-param splitting preserves catch handler labels"
        (stats.LabelBoolParamsSpecialized = 0L
         && countLetAtomBinding 10 optimized = 1
         && handlerStillHasParam)

let private testConstantLabelParamPreservesProtectedCatchLabel () =
    let body =
        PushCatch(
            "handler",
            MultiLabel [
                ("entry", [], LetAtom(r 10, Lit 1L, Goto "handler"))
                ("handler", rs [10], Return(Vreg (r 10)))
            ])

    let optimized, stats = optimize body
    let handlerStillHasParam =
        match tryFindMultiLabelBlock "handler" optimized with
        | Some(_, pars, Return(Vreg v)) -> v = r 10 && pars = rs [10]
        | _ -> false

    expect
        "LowIR constant label-param specialization preserves catch handler labels"
        (stats.LabelConstParamsSpecialized = 0L
         && countLetAtomBinding 10 optimized = 1
         && handlerStillHasParam)

let private testRawPredicateRetest () =
    let retest = LowOp(ICmp(W32, Ne))
    let branch input =
        LetPrim(ri 3, retest, [input; Lit 0L],
            CaseRawBool(Vreg (ri 3), Return(input), Return(Lit 7L)))
    let cmp = LowOp(ICmpU(W64, Lt))
    let args = [Vreg (ri 0); Vreg (ri 1)]
    let fused, _ = optimize (LetPrim(ri 2, cmp, args, branch (Vreg (ri 2))))
    // An arbitrary i64 can have only its upper half set. Its i32 test
    // must still truncate, even when a full-width branch would be true.
    let unknown, _ = optimize (branch (Vreg (ri 0)))
    expect "LowIR fuses a raw predicate retest but preserves i32 truncation"
        (fused = LetPrim(ri 2, cmp, args, CaseRawBool(Vreg (ri 2), Return(Lit 1L), Return(Lit 7L)))
         && countPrim retest unknown = 1)

let private testCompareBranchExposedThroughEntryMultiLabel () =
    let cmp = LowOp(ICmp(W64, Eq))
    let body =
        LetPrim(
            r 2,
            cmp,
            [Vreg (r 0); Lit 7L],
            MultiLabel [
                ("entry", [], CaseRawBool(Vreg (r 2), Return(Lit 1L), Return(Lit 0L)))
                ("done", [], Return(Lit 9L))
            ])

    let optimized, stats =
        withEnv "JS_LOWIR_OPT_EXPOSE_COMPARE_BRANCH" "1" (fun () ->
            optimize body)

    let exposedShape =
        match optimized with
        | MultiLabel(("entry", [], LetPrim(a, prim, args, CaseRawBool(Vreg b, Return(Lit 1L), Return(Lit 0L)))) :: _) ->
            a = r 2 && b = r 2 && prim = cmp && args = [Vreg (r 0); Lit 7L]
        | _ ->
            false

    expect
        "LowIR exposes entry compare branches for codegen"
        (stats.CompareBranchesExposed >= 1L && exposedShape)

let private testReferencedEntryCompareBranchNotExposed () =
    let cmp = LowOp(ICmp(W64, Eq))
    let body =
        LetPrim(
            r 2,
            cmp,
            [Vreg (r 0); Lit 7L],
            MultiLabel [
                ("entry", [], CaseRawBool(Vreg (r 2), Return(Lit 1L), Return(Lit 0L)))
                ("ref", [], Throw("entry", Lit 0L))
            ])

    let optimized, stats =
        withEnv "JS_LOWIR_OPT_EXPOSE_COMPARE_BRANCH" "1" (fun () ->
            optimize body)

    let keptOuterCompare =
        match optimized with
        | LetPrim(a, prim, args, MultiLabel _) ->
            a = r 2 && prim = cmp && args = [Vreg (r 0); Lit 7L]
        | _ ->
            false

    expect
        "LowIR keeps referenced entry compare outside MultiLabel"
        (stats.CompareBranchesExposed = 0L && keptOuterCompare)

let private testCompareBranchSubstitutesDominatedConditionUses () =
    let cmp = LowOp(ICmp(W64, Eq))
    let body =
        LetPrim(
            r 2,
            cmp,
            [Vreg (r 0); Lit 7L],
            CaseRawBool(
                Vreg (r 2),
                Return(Vreg (r 2)),
                CaseRawBool(Vreg (r 2), Return(Lit 2L), Return(Vreg (r 2)))))

    let optimized, stats =
        withEnv "JS_LOWIR_OPT_EXPOSE_COMPARE_BRANCH" "1" (fun () ->
            optimize body)

    let simplifiedShape =
        match optimized with
        | LetPrim(a, prim, args, CaseRawBool(Vreg b, Return(Lit 1L), Return(Lit 0L))) ->
            a = r 2 && b = r 2 && prim = cmp && args = [Vreg (r 0); Lit 7L]
        | _ ->
            false

    expect
        "LowIR substitutes dominated compare-result uses in branch arms"
        (stats.CompareBranchesExposed >= 1L
         && simplifiedShape
         && countCaseOn 2 optimized = 1)

let private testDeepCompareArms () =
    let depth = 12000
    let root = r 0
    let shared = Return(Vreg root)
    let mutable body =
        Call(r (depth + 1), "sink", [Vreg (ri 1); Vreg (ri depth); Vreg root], shared)
    for i = depth downto 1 do
        let v = ri i
        body <- LetPrim(v, LowOp(ICmp(W64, Eq)), [Vreg root; Lit(int64 i)],
                        CaseRawBool(Vreg v, body, Return(Vreg v)))
    let optimized, stats = withEnv "JS_LOWIR_OPT_EXPOSE_COMPARE_BRANCH" "1" (fun () -> exposeCompareBranches body)
    let mutable current = optimized
    let mutable i = 1
    while i <= depth do
        match current with
        | LetPrim(v, _, _, CaseRawBool(Vreg c, next, Return(Lit 0L))) when v = ri i && c = v ->
            current <- next
            i <- i + 1
        | _ -> i <- depth + 2
    expect "LowIR propagates 12,000 nested compare facts without copying each suffix"
        (i = depth + 1 && stats.CompareBranchesExposed = int64 depth
         && match current with
            | Call(result, _, [Lit 1L; Lit 1L; Vreg arg], cont) ->
                result.Kind = ValueKind.Value && arg = root && arg.Kind = ValueKind.Value
                && obj.ReferenceEquals(cont, shared)
            | _ -> false)

let private testCompareFactScopes () =
    let v = ri 1
    let read = Return(Vreg v)
    let body =
        LetPrim(v, LowOp(ICmp(W64, Eq)), [Vreg (r 0); Lit 7L],
            CaseRawBool(Vreg v,
                MultiLabel [
                    "entry", [], Loop([v], [Vreg v], Lit 1L, read, read)
                    "shadow", [v], read
                    "assign", [], Call(v, "read", [Vreg v], read)
                ], read))
    let optimized, _ = withEnv "JS_LOWIR_OPT_EXPOSE_COMPARE_BRANCH" "1" (fun () -> exposeCompareBranches body)
    expect "LowIR compare facts stop at rebindings without leaking between siblings"
        (match optimized with
         | LetPrim(_, _, _, CaseRawBool(_, MultiLabel [
               ("entry", [], Loop(_, [Lit 1L], _, loopRead, Return(Lit 1L)));
               ("shadow", [_], paramRead);
               ("assign", [], Call(_, _, [Lit 1L], callRead))
           ], Return(Lit 0L))) ->
             [loopRead; paramRead; callRead] |> List.forall (fun e -> obj.ReferenceEquals(e, read))
         | _ -> false)

let private testCompareBranchSubstitutionOptOut () =
    let cmp = LowOp(ICmp(W64, Eq))
    let body =
        LetPrim(
            r 2,
            cmp,
            [Vreg (r 0); Lit 7L],
            CaseRawBool(Vreg (r 2), Return(Lit 1L), CaseRawBool(Vreg (r 2), Return(Lit 2L), Return(Lit 0L))))

    let optimized, stats =
        withEnv "JS_LOWIR_OPT_EXPOSE_COMPARE_BRANCH" "0" (fun () ->
            optimize body)

    expect
        "LowIR compare branch substitution has an opt-out"
        (stats.CompareBranchesExposed = 0L && countCaseOn 2 optimized = 2)

let private testDefaultOptimizerDoesNotUseEnvAsWholeProgramContract () =
    let program = directCallProgram "privateAdd"
    let optimized, stats =
        withEnv "JS_CPS_WHOLE_PROGRAM" "1" (fun () ->
            withEnv "JS_LOWIR_INLINE_DIRECT" "1" (fun () ->
                withEnv "JS_LOWIR_INLINE_SIMPLE_DIRECT" "0" (fun () ->
                    optimizeProgramWithStats program)))
    expect
        "LowIR direct-call inlining requires explicit optimization contract"
        (stats.DirectCallsInlined = 0L
         && optimized.Functions.Length = 1
         && countCall "privateAdd" optimized.Main = 1)

let private testSimpleDirectCallInlinesInOpenWorld () =
    let program = simpleEffectDirectCallProgram "advanceState"
    let optimized, stats =
        withEnv "JS_LOWIR_INLINE_SIMPLE_DIRECT" "1" (fun () ->
            optimizeOpenWorldDirectWithEnv program)
    expect
        "LowIR inlines simple direct helpers without whole-program assumptions"
        (stats.DirectCallsInlined = 1L
         && stats.DirectFunctionsRemoved = 1L
         && optimized.Functions.IsEmpty
         && countCall "advanceState" optimized.Main = 0
         && countPrim (LowBuiltin "fsharp_private_field_add_smi_unchecked") optimized.Main = 1)

let private testBranchingDirectCallsShareSuffix () =
    let cell = Marshal.AllocHGlobal(24)
    try
        let slot offset = Lit(int64 cell + offset)
        let choose name flag branch delta : FunDef =
            let x = ri 7 // positional arguments, not register indices
            { Name = name; Params = [flag; x]; ThisParam = false; EnvParam = false; DirectCallAbi = true
              Body = branch (Vreg flag,
                         LetPrim(x, LowOp(IAdd W64), [Vreg x; Lit delta], Return(Vreg x)),
                         Return(Vreg x)) }
        let sink : FunDef =
            { Name = "accumulate"; Params = [ri 0]; ThisParam = false; EnvParam = false; DirectCallAbi = true
              Body = LetLoad(ri 1, W64, slot 16L,
                         LetPrim(ri 2, LowOp(IAdd W64), [Vreg (ri 0); Vreg (ri 1)],
                             Store(W64, slot 16L, Vreg (ri 2), Return(Vreg (ri 2))))) }
        let calls =
            Call(ri 2, "rawChoice", [Vreg (ri 0); Lit 10L],
                Call(ri 3, "taggedChoice", [Vreg (r 1); Vreg (ri 2)],
                    Call(ri 4, sink.Name, [Vreg (ri 3)], GotoArgs("$inline0", [Vreg (ri 4)]))))
        let program =
            { Functions = [choose "rawChoice" (ri 3) CaseRawBool 5L; choose "taggedChoice" (r 3) CaseTaggedBool 7L; sink]
              Main = MultiLabel [
                  "entry", [], LetLoad(ri 0, W64, slot 0L, LetLoad(r 1, W64, slot 8L, calls))
                  "$inline0", [ri 5], Return(Vreg (ri 5)) ] }
        let optimized, stats =
            withEnv "JS_LOWIR_INLINE_SIMPLE_DIRECT" "1" (fun () ->
                withEnv "JS_LOWIR_INLINE_DIRECT" "1" (fun () -> optimizeProgramWithStats program))
        let shapeOk = stats.DirectCallsInlined = 2L && countCall sink.Name optimized.Main = 1
        let code, _ = Js.Compile.Compile.compileLowProgramForTesting (Js.Program.ensureJitInitialized()) optimized
        let outcomesOk =
            [0L, Tag.False, 11L; 0L, Tag.True, 18L; 1L, Tag.False, 16L; 1L, Tag.True, 23L]
            |> List.forall (fun (raw, tagged, expected) ->
                Marshal.WriteInt64(cell, 0, raw)
                Marshal.WriteInt64(cell, 8, tagged)
                Marshal.WriteInt64(cell, 16, 1L)
                Js.Compile.Compile.runWithHeapNamed "inline-branch-join" code = expected
                && Marshal.ReadInt64(cell, 16) = expected)
        expect "Chained branching direct calls emit one suffix and pass each selected value to it" (shapeOk && outcomesOk)
    finally
        Marshal.FreeHGlobal(cell)

let private testSimpleDirectCallInlineOptOut () =
    let program = simpleEffectDirectCallProgram "advanceState"
    let optimized, stats =
        withEnv "JS_LOWIR_INLINE_SIMPLE_DIRECT" "0" (fun () ->
            optimizeOpenWorldDirectWithEnv program)
    expect
        "LowIR simple direct inlining has an opt-out"
        (stats.DirectCallsInlined = 0L
         && optimized.Functions.Length = 1
         && countCall "advanceState" optimized.Main = 1)

let private testSimpleDirectCallDoesNotInlineAllocation () =
    let program = allocatingDirectCallProgram "allocatingHelper"
    let optimized, stats = optimizeOpenWorldDirectWithEnv program
    expect
        "LowIR simple direct inlining does not inline allocating helpers"
        (stats.DirectCallsInlined = 0L
         && optimized.Functions.Length = 1
         && countCall "allocatingHelper" optimized.Main = 1)

let private testExplicitWholeProgramContractInlinesPrivateDirectCall () =
    let program = directCallProgram "privateAdd"
    let contract = wholeProgramContract Set.empty Set.empty
    let optimized, stats = optimizeDirectWithEnv contract program
    expect
        "LowIR direct-call inlining works for private functions under explicit whole-program contract"
        (stats.DirectCallsInlined = 1L
         && stats.DirectFunctionsRemoved = 1L
         && optimized.Functions.IsEmpty
         && countCall "privateAdd" optimized.Main = 0)

let private testPinnedFunctionIsNotInlinedOrRemoved () =
    let program = directCallProgram "exportedLayoutEntry"
    let contract = wholeProgramContract (Set.singleton "exportedLayoutEntry") Set.empty
    let optimized, stats = optimizeDirectWithEnv contract program
    expect
        "LowIR direct-call inlining preserves pinned shared/exported functions"
        (stats.DirectCallsInlined = 0L
         && optimized.Functions.Length = 1
         && countCall "exportedLayoutEntry" optimized.Main = 1)

let private testPinnedRuntimeNameIsNotInlinedOrRemoved () =
    let program = directCallProgram "str_eq"
    let contract = wholeProgramContract Set.empty (Set.singleton "str_eq")
    let optimized, stats = optimizeDirectWithEnv contract program
    expect
        "LowIR direct-call inlining preserves pinned runtime builtin names"
        (stats.DirectCallsInlined = 0L
         && optimized.Functions.Length = 1
         && countCall "str_eq" optimized.Main = 1)

let private testPendingJoinResolvesToIncomingKinds () =
    // join(x) receives a fresh allocation and a tagged value: x is a Value; y only literals: an Int.
    let x = VReg.pending 3
    let y = VReg.pending 4
    let alloc = VReg.stated 1 ValueKind.Ref
    let value = VReg.stated 2 ValueKind.Value
    let body =
        resolvePendingKinds
            (MultiLabel(
                [ "entry", [], LetJsNewArray(alloc, [], CaseRawBool(Lit 1L, GotoArgs("join", [Vreg alloc; Lit 3L]), GotoArgs("join", [Vreg value; Lit 5L])))
                  "join", [x; y], Return(Vreg x) ]))
    let pars =
        match body with
        | MultiLabel [ _; (_, pars, Return(Vreg ret)) ] -> Some(pars, ret)
        | _ -> None
    expect "pending join parameters take the join of their incoming kinds"
        (match pars with
         | Some([px; py], ret) ->
            px.Kind = ValueKind.Value && px.Source = KindSource.Stated
            && py.Kind = ValueKind.Int && ret.Kind = ValueKind.Value && not (VReg.isPending ret)
         | _ -> false)
    + expect "resolved kinds verify" (verifyKinds "join" [value] body |> List.isEmpty)

let private testKindVerifierReportsTwoKindsForOneRegister () =
    let body = LetAtom(VReg.stated 1 ValueKind.Int, Lit 0L, Return(Vreg(VReg.stated 1 ValueKind.Value)))
    expect "the kind verifier reports a register number with two kinds"
        (verifyKinds "two-kinds" [] body |> List.isEmpty |> not)
    + expect "the kind verifier reports a pending register"
        (verifyKinds "pending" [] (LetAtom(VReg.pending 1, Lit 0L, Return(Lit 0L))) |> List.isEmpty |> not)

let private testDirectCallInlinesSixParamsAndWidenedNodeBudget () =
    let contract = wholeProgramContract Set.empty Set.empty
    // Build a clean 30-node 6-param chain (>24, <=48)
    let makeChain nodes name paramCount =
        let pars = ps paramCount
        let mutable tail = Return(Vreg (ri (paramCount + nodes - 2)))
        for idx = nodes - 2 downto 1 do
            let prev = if idx = 1 then ri 0 else ri (paramCount + idx - 1)
            let nextArg = if idx < paramCount then Vreg (ri idx) else Lit (int64 idx)
            tail <- LetPrim(ri (paramCount + idx), LowOp(IAdd W64), [Vreg prev; nextArg], tail)
        { Name = name; Params = pars; ThisParam = false; EnvParam = false; DirectCallAbi = true; Body = tail }

    let sixFn = makeChain 30 "addSix30" 6
    let twoCallSixProg =
        { Functions = [sixFn]
          Main =
            Call(ri 10, "addSix30", [Lit 1L; Lit 2L; Lit 3L; Lit 4L; Lit 5L; Lit 6L],
                Call(ri 11, "addSix30", [Vreg (ri 10); Lit 1L; Lit 1L; Lit 1L; Lit 1L; Lit 1L],
                    Return(Vreg (ri 11)))) }
    let optSix, statsSix = optimizeDirectWithEnv contract twoCallSixProg

    let largeSingle = makeChain 64 "singleLarge64" 2
    let singleProg =
        { Functions = [largeSingle]
          Main = Call(ri 10, "singleLarge64", [Vreg (ri 0); Vreg (ri 1)], Return(Vreg (ri 10))) }
    let optSingle, statsSingle = optimizeDirectWithEnv contract singleProg

    let largeMulti = makeChain 64 "multiLarge64" 2
    let multiProg =
        { Functions = [largeMulti]
          Main =
            Call(ri 10, "multiLarge64", [Vreg (ri 0); Vreg (ri 1)],
                Call(ri 11, "multiLarge64", [Vreg (ri 10); Vreg (ri 1)], Return(Vreg (ri 11)))) }
    let optMulti, statsMulti = optimizeDirectWithEnv contract multiProg

    expect
        "LowIR direct-call inlining widens parameter cap to 6, multi-call cap to 48, and single-call cap above 48"
        (statsSix.DirectCallsInlined = 2L
         && statsSix.DirectFunctionsRemoved = 1L
         && optSix.Functions.IsEmpty
         && statsSingle.DirectCallsInlined = 1L
         && statsSingle.DirectFunctionsRemoved = 1L
         && optSingle.Functions.IsEmpty
         && statsMulti.DirectCallsInlined = 0L
         && optMulti.Functions.Length = 1)

let private testDirectCallInlinesLetHeapRecordAndPreservesPinnedAndAddressTakenUnderGcVerify () =
    let tupleRec = heapRecord "fsharp_tuple_new:gc=0"
    let makePair : FunDef =
        { Name = "makePair"
          Params = [ri 0; ri 1]
          ThisParam = false
          EnvParam = false
          DirectCallAbi = true
          Body = LetHeapRecord(r 2, tupleRec, [Vreg (ri 0); Vreg (ri 1)], Return(Vreg (r 2))) }
    let makeBranchPair : FunDef =
        { Name = "makeBranchPair"
          Params = [ri 0; ri 1; ri 2]
          ThisParam = false
          EnvParam = false
          DirectCallAbi = true
          Body =
            CaseRawBool(
                Vreg (ri 0),
                LetHeapRecord(r 3, tupleRec, [Vreg (ri 1); Vreg (ri 2)], Return(Vreg (r 3))),
                LetHeapRecord(r 4, tupleRec, [Vreg (ri 2); Vreg (ri 1)], Return(Vreg (r 4)))) }
    let pinnedEntry : FunDef =
        { Name = "documentMain"
          Params = [ri 0]
          ThisParam = false
          EnvParam = false
          DirectCallAbi = true
          Body = LetPrim(ri 1, LowOp(IAdd W64), [Vreg (ri 0); Lit 10L], Return(Vreg (ri 1))) }
    let closureTarget : FunDef =
        { Name = "closureSlotTarget"
          Params = [r 0; ri 1]
          ThisParam = false
          EnvParam = true
          DirectCallAbi = true
          Body = Return(Vreg (ri 1)) }
    let addrTarget : FunDef =
        { Name = "addrTakenTarget"
          Params = [ri 0]
          ThisParam = false
          EnvParam = false
          DirectCallAbi = false
          Body = Return(Vreg (ri 0)) }
    let closureRecord : HeapRecord =
        { Ctor = "closureSlotTarget"
          Kind = Js.IR.BuiltinMetadata.ClosureSlots 3L
          RootMask = None }
    let forceGc tail =
        LetAllocPtr(ra 90,
            LetPrim(ra 91, LowBuiltin "CtxPtr", [],
                LetPtrAdd(ra 92, Vreg (ra 91), Lit Js.Runtime.Context.ContextOffsets.AllocEnd,
                    Store(W64, Vreg (ra 92), Vreg (ra 90),
                        LetJsNewArray(r 93, [Lit 9L], tail)))))
    let mainTail =
        Return(Vreg (ri 21))
        |> fun k -> LetPrim(ri 21, LowOp(IAdd W64), [Vreg (ri 19); Vreg (ri 20)], k)
        |> fun k -> LetPrim(ri 20, LowOp(IAdd W64), [Vreg (ri 17); Vreg (ri 18)], k)
        |> fun k -> LetPrim(ri 19, LowOp(IAdd W64), [Vreg (ri 15); Vreg (ri 16)], k)
        |> fun k -> LetPrim(ri 18, LowBuiltin "fsharp_private_immutable_field_get_raw", [Vreg (r 12); Lit 0L], k)
        |> fun k -> LetPrim(ri 17, LowBuiltin "fsharp_private_immutable_field_get_raw", [Vreg (r 11); Lit 1L], k)
        |> fun k -> LetPrim(ri 16, LowBuiltin "fsharp_private_immutable_field_get_raw", [Vreg (r 10); Lit 0L], k)
        |> fun k -> Call(ri 15, "documentMain", [Lit 5L], k)
        |> fun k -> LetFuncAddr(ra 14, "addrTakenTarget", k)
        |> fun k -> LetHeapRecord(r 13, closureRecord, [Lit 3L; Lit 3L; Lit 3L], k)
        |> forceGc
        |> fun k -> Call(r 12, "makeBranchPair", [Lit 0L; Lit 50L; Lit 60L], k)
        |> fun k -> Call(r 11, "makeBranchPair", [Lit 1L; Lit 30L; Lit 40L], k)
        |> fun k -> Call(r 10, "makePair", [Lit 10L; Lit 20L], k)
    let program : Program =
        { Functions = [makePair; makeBranchPair; pinnedEntry; closureTarget; addrTarget]
          Main = mainTail }
    let contract = wholeProgramContract (Set.singleton "documentMain") Set.empty
    let optimized, stats = optimizeDirectWithEnv contract program
    let keptNames = optimized.Functions |> List.map (fun f -> f.Name) |> Set.ofList
    let shapeOk =
        stats.DirectCallsInlined = 3L
        && stats.DirectFunctionsRemoved = 2L
        && countCall "makePair" optimized.Main = 0
        && countCall "makeBranchPair" optimized.Main = 0
        && keptNames = Set.ofList ["documentMain"; "closureSlotTarget"; "addrTakenTarget"]
    let code, _ = Js.Compile.Compile.compileLowProgramForTesting (Js.Program.ensureJitInitialized()) optimized
    let beforeGc = Js.Runtime.Builtins.gcMinorCount()
    let result = Js.Compile.Compile.runWithHeapNamed "inline-heaprecord-gc" code
    let afterGc = Js.Runtime.Builtins.gcMinorCount()
    // 15 + 10 + 40 + 60 = 125
    expect
        "LowIR inlines LetHeapRecord direct calls (including branching) and preserves pinned/ClosureSlot/address-taken targets under GC"
        (shapeOk && result = 125L && afterGc > beforeGc)

let private testInternalClosureCallDevirtualizesToDirectCallUnderGcVerify () =
    let jit = Js.Program.ensureJitInitialized()
    Js.Compile.Compile.compileLowProgramForTesting jit { Functions = []; Main = Return(Lit 0L) } |> ignore
    let contract = wholeProgramContract Set.empty Set.empty
    let addTarget = Js.IR.Ident.make "closureAddTarget" 1 |> Js.IR.Ident.withKind ValueKind.Int
    let altTarget = Js.IR.Ident.make "closureAltTarget" 1 |> Js.IR.Ident.withKind ValueKind.Int
    let env1 = Js.IR.Ident.make "env1" 1 |> Js.IR.Ident.withKind ValueKind.Ref
    let arg1 = Js.IR.Ident.make "arg1" 1 |> Js.IR.Ident.withKind ValueKind.Int
    let capRead1 = Js.IR.Ident.make "capTuple1" 1 |> Js.IR.Ident.withKind ValueKind.Ref
    let field1 = Js.IR.Ident.make "field1" 1 |> Js.IR.Ident.withKind ValueKind.Int
    let sum1 = Js.IR.Ident.make "sum1" 1 |> Js.IR.Ident.withKind ValueKind.Int

    let env2 = Js.IR.Ident.make "env2" 1 |> Js.IR.Ident.withKind ValueKind.Ref
    let arg2 = Js.IR.Ident.make "arg2" 1 |> Js.IR.Ident.withKind ValueKind.Int
    let capRead2 = Js.IR.Ident.make "capTuple2" 1 |> Js.IR.Ident.withKind ValueKind.Ref
    let field2 = Js.IR.Ident.make "field2" 1 |> Js.IR.Ident.withKind ValueKind.Int
    let sum2 = Js.IR.Ident.make "sum2" 1 |> Js.IR.Ident.withKind ValueKind.Int

    let tuple = Js.IR.Ident.make "tupleObj" 1 |> Js.IR.Ident.withKind ValueKind.Ref
    let clos = Js.IR.Ident.make "closVar" 1 |> Js.IR.Ident.withKind ValueKind.Ref
    let closAlias = Js.IR.Ident.make "closAlias" 1 |> Js.IR.Ident.withKind ValueKind.Ref
    let cond = Js.IR.Ident.make "branchCond" 1 |> Js.IR.Ident.withKind ValueKind.Int
    let res = Js.IR.Ident.make "callRes" 1
    let allocReg = Js.IR.Ident.make "allocPtr" 1 |> Js.IR.Ident.withKind ValueKind.RawAddr
    let ctxReg = Js.IR.Ident.make "ctxPtr" 1 |> Js.IR.Ident.withKind ValueKind.RawAddr
    let endReg = Js.IR.Ident.make "allocEndPtr" 1 |> Js.IR.Ident.withKind ValueKind.RawAddr
    let dummyArr = Js.IR.Ident.make "gcArr" 1 |> Js.IR.Ident.withKind ValueKind.Ref

    let forceGcExpr tail =
        L.LLetPrim(allocReg, L.LSemanticBuiltin(HL.semanticBuiltinRef RuntimeSemantics "AllocPtr"), [],
            L.LLetPrim(ctxReg, L.LSemanticBuiltin(HL.semanticBuiltinRef RuntimeSemantics "CtxPtr"), [],
                L.LLetPrim(endReg, L.LOp(IAdd W64), [L.LVar ctxReg; L.LConst Js.Runtime.Context.ContextOffsets.AllocEnd],
                    L.LStore(W64, L.LVar endReg, L.LVar allocReg,
                        L.LLetJsNewArray(dummyArr, [L.LConst 9L], tail)))))

    let branchFn = Js.IR.Ident.make "closureBranchDispatch" 1 |> Js.IR.Ident.withKind ValueKind.Int
    let branchCond = Js.IR.Ident.make "branchCond" 1 |> Js.IR.Ident.withKind ValueKind.Int
    let branchArg = Js.IR.Ident.make "branchArg" 1 |> Js.IR.Ident.withKind ValueKind.Int
    let branchTuple = Js.IR.Ident.make "branchTuple" 1 |> Js.IR.Ident.withKind ValueKind.Ref
    let branchClos = Js.IR.Ident.make "branchClos" 1 |> Js.IR.Ident.withKind ValueKind.Ref
    let branchClosAlias = Js.IR.Ident.make "branchClosAlias" 1 |> Js.IR.Ident.withKind ValueKind.Ref
    let thnClos = Js.IR.Ident.make "thnClos" 1 |> Js.IR.Ident.withKind ValueKind.Ref
    let thnClosAlias = Js.IR.Ident.make "thnClosAlias" 1 |> Js.IR.Ident.withKind ValueKind.Ref
    let branchRes = Js.IR.Ident.make "branchRes" 1
    let mainRes = Js.IR.Ident.make "mainRes" 1 |> Js.IR.Ident.withKind ValueKind.Int

    let linear : L.LProgram =
        { Functions =
            [ { Name = addTarget
                Params = [env1; arg1]
                Conv = { HasThis = false; HasEnv = true }
                Body =
                    L.LLetEnvGet(capRead1, env1, 0,
                        L.LLetPrim(field1, lFSharpBuiltin "fsharp_private_immutable_field_get_raw", [L.LVar capRead1; L.LConst 0L],
                            L.LLetPrim(sum1, L.LOp(IAdd W64), [L.LVar field1; L.LVar arg1],
                                L.LHalt(L.LVar sum1)))) }
              { Name = altTarget
                Params = [env2; arg2]
                Conv = { HasThis = false; HasEnv = true }
                Body =
                    L.LLetEnvGet(capRead2, env2, 0,
                        L.LLetPrim(field2, lFSharpBuiltin "fsharp_private_immutable_field_get_raw", [L.LVar capRead2; L.LConst 1L],
                            L.LLetPrim(sum2, L.LOp(IAdd W64), [L.LVar field2; L.LVar arg2],
                                L.LHalt(L.LVar sum2)))) }
              { Name = branchFn
                Params = [branchCond; branchTuple; branchArg]
                Conv = { HasThis = false; HasEnv = false }
                Body =
                    L.LLetMakeClosure(branchClos, addTarget, [L.LVar branchTuple],
                        L.LLetVal(branchClosAlias, L.LVar branchClos,
                            L.LIfRawBool(
                                L.LVar branchCond,
                                L.LLetMakeClosure(thnClos, altTarget, [L.LVar branchTuple],
                                    L.LLetVal(thnClosAlias, L.LVar thnClos,
                                        L.LInternalClosureCall(branchRes, L.LVar thnClosAlias, [L.LVar branchArg], L.LHalt(L.LVar branchRes)))),
                                L.LInternalClosureCall(branchRes, L.LVar branchClosAlias, [L.LVar branchArg], L.LHalt(L.LVar branchRes))))) } ]
          Main =
            L.LLetPrim(tuple, lFSharpBuiltin "fsharp_tuple_new:gc=0", [L.LConst 35L; L.LConst 100L],
                L.LLetMakeClosure(clos, addTarget, [L.LVar tuple],
                    L.LLetVal(closAlias, L.LVar clos,
                        forceGcExpr(
                            L.LInternalClosureCall(res, L.LVar closAlias, [L.LConst 7L],
                                L.LCall(mainRes, branchFn, [L.LConst 0L; L.LVar tuple; L.LVar res],
                                    L.LHalt(L.LVar mainRes))))))) }

    let lowNoInline =
        withEnv "JS_LOWIR_OPT_CSE" "1" (fun () ->
            withEnv "JS_LOWIR_INLINE_DIRECT" "0" (fun () ->
                Lower.lowerProgramWithOptimizationContract contract linear true false))
    let branchLowFn = lowNoInline.Functions |> List.tryFind (fun f -> f.Name = Js.IR.Ident.toLabel branchFn)
    let loweredShapeOk =
        countCall (Js.IR.Ident.toLabel addTarget) lowNoInline.Main = 1
        && countCallIndirect lowNoInline.Main = 0
        && (match branchLowFn with
            | Some bf ->
                countCall (Js.IR.Ident.toLabel addTarget) bf.Body = 1
                && countCall (Js.IR.Ident.toLabel altTarget) bf.Body = 1
                && countCallIndirect bf.Body = 0
            | None -> false)

    let lowOptimized =
        withEnv "JS_LOWIR_OPT_CSE" "1" (fun () ->
            withEnv "JS_LOWIR_INLINE_DIRECT" "1" (fun () ->
                Lower.lowerProgramWithOptimizationContract contract linear true false))
    let code, _ = Js.Compile.Compile.compileLowProgramForTesting jit lowOptimized
    let beforeGc = Js.Runtime.Builtins.gcMinorCount()
    let result = Js.Compile.Compile.runWithHeapNamed "linear-closure-devirt-gc" code
    let afterGc = Js.Runtime.Builtins.gcMinorCount()
    expect
        "LInternalClosureCall with known LLetMakeClosure lowers directly to Low.Call without branch leaks and survives GC"
        (loweredShapeOk && result = 77L && afterGc > beforeGc)

let private testLowIRClosureCallIndirectDevirtualizesInlinesAndForwardsCapturesUnderGcVerify () =
    let tupleRec = heapRecord "fsharp_tuple_new:gc=0"
    let inlinedClosure : FunDef =
        { Name = "inlinedClosure"
          Params = [r 0; ri 1]
          ThisParam = false
          EnvParam = true
          DirectCallAbi = true
          Body =
            LetHeapLoad(r 2, W32, Vreg (r 0), Lower.ClosureLayout.captureOffset 0,
                LetPrim(ri 3, LowBuiltin "fsharp_private_immutable_field_get_raw", [Vreg (r 2); Lit 0L],
                    LetPrim(ri 4, LowOp(IAdd W64), [Vreg (ri 3); Vreg (ri 1)],
                        Return(Vreg (ri 4))))) }
    let nonInlinedTarget : FunDef =
        { Name = "nonInlinedClosureTarget"
          Params = [r 0; ri 1]
          ThisParam = false
          EnvParam = true
          DirectCallAbi = true
          Body = Return(Vreg (ri 1)) }
    let inlinedClosureRec : HeapRecord =
        { Ctor = "inlinedClosure"
          Kind = Js.IR.BuiltinMetadata.ClosureSlots 3L
          RootMask = None }
    let nonInlinedClosureRec : HeapRecord =
        { Ctor = "nonInlinedClosureTarget"
          Kind = Js.IR.BuiltinMetadata.ClosureSlots 5L
          RootMask = None }
    let forceGc tail =
        LetAllocPtr(ra 90,
            LetPrim(ra 91, LowBuiltin "CtxPtr", [],
                LetPtrAdd(ra 92, Vreg (ra 91), Lit Js.Runtime.Context.ContextOffsets.AllocEnd,
                    Store(W64, Vreg (ra 92), Vreg (ra 90),
                        LetJsNewArray(r 93, [Lit 9L], tail)))))
    let mainExpr =
        LetHeapRecord(r 10, tupleRec, [Lit 30L; Lit 40L],
            forceGc (
                LetHeapRecord(r 11, inlinedClosureRec, [Lit 3L; Lit 3L; Lit 3L; Vreg (r 10)],
                    LetHeapRecord(r 14, nonInlinedClosureRec, [Lit 3L; Lit 3L; Lit 3L],
                        LetAtom(r 12, Vreg (r 11),
                            forceGc (
                                LetHeapLoad(ri 20, W32, Vreg (r 12), Lower.ClosureLayout.FuncIdxOffset,
                                    LetPrim(ri 21, LowOp(IAnd W64), [Vreg (ri 20); Lit ~~~7L],
                                        LetPrim(ra 22, LowOp(IAdd W64), [Lit 0L; Vreg (ri 21)],
                                            LetLoad(ra 23, W64, Vreg (ra 22),
                                                CallIndirect(ri 24, Vreg (ra 23), [Vreg (r 12); Lit 12L],
                                                    Return(Vreg (ri 24)))))))))))))
    let program : Program =
        { Functions = [inlinedClosure; nonInlinedTarget]
          Main = mainExpr }
    let contract = wholeProgramContract Set.empty Set.empty
    let optimized, _ =
        withEnv "JS_LOWIR_OPT_CSE" "1" (fun () ->
            withEnv "JS_CPS_WHOLE_PROGRAM" "1" (fun () ->
                withEnv "JS_LOWIR_INLINE_DIRECT" "1" (fun () ->
                    optimizeProgramWithContractAndStats contract program)))
    let keptNames = optimized.Functions |> List.map (fun f -> f.Name) |> Set.ofList
    let kindErrors =
        verifyKinds "main" [] optimized.Main
        @ (optimized.Functions |> List.collect (fun f -> verifyKinds f.Name f.Params f.Body))
    let shapeOk =
        countCallIndirect optimized.Main = 0
        && countHeapLoad optimized.Main = 0
        && countCall "inlinedClosure" optimized.Main = 0
        && keptNames = Set.ofList ["inlinedClosure"; "nonInlinedClosureTarget"]
        && List.isEmpty kindErrors

    // Verify incompatible-kind capture loads are NOT forwarded (must preserve zero verifyKinds errors).
    let mismatchProg : Program =
        { Functions = []
          Main =
            LetHeapRecord(r 1, inlinedClosureRec, [Lit 3L; Lit 3L; Lit 3L; Vreg (ri 0)],
                LetHeapLoad(r 2, W32, Vreg (r 1), Lower.ClosureLayout.captureOffset 0,
                    Return(Vreg (r 2)))) }
    let mismatchOpt, _ =
        withEnv "JS_LOWIR_OPT_CSE" "1" (fun () ->
            optimizeProgramWithContractAndStats contract mismatchProg)
    let mismatchSafe =
        countHeapLoad mismatchOpt.Main = 1
        && List.isEmpty (verifyKinds "mismatch" [ri 0] mismatchOpt.Main)

    let code, _ = Js.Compile.Compile.compileLowProgramForTesting (Js.Program.ensureJitInitialized()) optimized
    let beforeGc = Js.Runtime.Builtins.gcMinorCount()
    let result = Js.Compile.Compile.runWithHeapNamed "lowir-closure-devirt-gc" code
    let afterGc = Js.Runtime.Builtins.gcMinorCount()
    expect
        "LowIR devirtualizes ClosureSlots CallIndirect, inlines EnvParam callee, forwards captures, and preserves non-inlined targets under GC"
        (shapeOk && mismatchSafe && result = 42L && afterGc > beforeGc)

let private jsMkSmi (n: int32) = int64 ((n <<< 3) ||| int32 Tag.Smi)

let private runJsFold expr =
    let pass = Js.JavaScriptBackend.LowIRPasses.beforeCse |> List.find (fun p -> p.Name = "js-fold")
    pass.Run expr

let private runJsLicm expr =
    let pass = Js.JavaScriptBackend.LowIRPasses.afterCse |> List.find (fun p -> p.Name = "js-licm")
    pass.Run expr

let private rv id = VReg.stated id ValueKind.Value

let private jsReturnsConst expected expr =
    let rec go env e =
        match e with
        | LetAtom(v, Lit lit, body) -> go (Map.add v.Id lit env) body
        | LetAtom(v, Vreg src, body) ->
            match Map.tryFind src.Id env with
            | Some lit -> go (Map.add v.Id lit env) body
            | None -> go env body
        | LetPrim(_, _, _, body)
        | LetHeapRecord(_, _, _, body) -> go env body
        | Return(Lit actual) -> actual = expected
        | Return(Vreg v) -> Map.tryFind v.Id env = Some expected
        | _ -> false
    go Map.empty expr

let private testJsFoldArithAndCmpConstants () =
    let makeBin op a b =
        LetPrim(rv 1, LowJsOp op, [Lit a; Lit b], Return(Vreg (rv 1)))
    let check op a b expected =
        let out, stats = runJsFold (makeBin op a b)
        jsReturnsConst expected out && stats.PrimitiveBindingsRemoved = 1L
    let checkUnfolded op a b =
        let out, stats = runJsFold (makeBin op a b)
        countPrim (LowJsOp op) out = 1 && stats.PrimitiveBindingsRemoved = 0L
    let ok =
        check JsAdd (jsMkSmi 3) (jsMkSmi 4) (jsMkSmi 7)
        && check JsSub (jsMkSmi 10) (jsMkSmi 3) (jsMkSmi 7)
        && check JsMul (jsMkSmi -3) (jsMkSmi 4) (jsMkSmi -12)
        && check JsMul (jsMkSmi 0) (jsMkSmi 0) (jsMkSmi 0)
        && check JsDiv (jsMkSmi -42) (jsMkSmi 6) (jsMkSmi -7)
        && check JsMod (jsMkSmi -13) (jsMkSmi 5) (jsMkSmi -3)
        && check JsMod (jsMkSmi 12) (jsMkSmi -3) (jsMkSmi 0)
        && check JsAdd Tag.True (jsMkSmi 4) (jsMkSmi 5)
        && check JsAdd Tag.Null (jsMkSmi 4) (jsMkSmi 4)
        && checkUnfolded JsAdd Tag.Undefined (jsMkSmi 5)
        && check JsLt (jsMkSmi 2) (jsMkSmi 5) Tag.True
        && check JsLe (jsMkSmi 5) (jsMkSmi 5) Tag.True
        && check JsGt (jsMkSmi 2) (jsMkSmi 5) Tag.False
        && check JsGe (jsMkSmi 6) (jsMkSmi 5) Tag.True
        && check JsLt Tag.Undefined (jsMkSmi 5) Tag.False
        && check JsStrictEq Tag.Null Tag.Undefined Tag.False
        && check JsStrictEq Tag.Undefined Tag.Undefined Tag.True
        && check JsStrictEq (jsMkSmi 0) Tag.False Tag.False
        && check JsStrictEq (jsMkSmi 5) (jsMkSmi 5) Tag.True
        && check JsStrictNe (jsMkSmi 5) (jsMkSmi 6) Tag.True
        // Negative-zero and 29-bit Smi overflow guards must NOT fold.
        && checkUnfolded JsMul (jsMkSmi -1) (jsMkSmi 0)
        && checkUnfolded JsMul (jsMkSmi 0) (jsMkSmi -1)
        && checkUnfolded JsMul Tag.False (jsMkSmi -1)
        && checkUnfolded JsDiv (jsMkSmi 0) (jsMkSmi -3)
        && checkUnfolded JsDiv (jsMkSmi 7) (jsMkSmi 2)
        && checkUnfolded JsDiv (jsMkSmi 1) Tag.False
        && checkUnfolded JsDiv (jsMkSmi -268435456) (jsMkSmi -1)
        && checkUnfolded JsMod (jsMkSmi -12) (jsMkSmi 3)
        && checkUnfolded JsMod (jsMkSmi 1) (jsMkSmi 0)
        && checkUnfolded JsAdd (jsMkSmi 268435455) (jsMkSmi 1)
        && checkUnfolded JsSub (jsMkSmi -268435456) (jsMkSmi 1)
        && checkUnfolded JsMul (jsMkSmi 16384) (jsMkSmi 16384)
    expect "JS LowIR folds exact arithmetic and comparisons, guarding -0, fractions and Smi overflow" ok

let private testJsFoldArithmeticIdentities () =
    let smi n = Lit(jsMkSmi n)
    let x = Vreg (rv 1)
    let masked mask body =
        LetPrim(rv 1, javaScriptLowBuiltin "js_bitand", [Vreg (rv 0); smi mask], body)
    let binary op a b = LetPrim(rv 2, LowJsOp op, [a; b], Return(Vreg (rv 2)))
    let fold e = runJsFold e |> fst
    let identity op a b =
        match fold (masked 255 (binary op a b)) with
        | LetPrim(_, p, _, LetAtom(v, src, Return(Vreg r))) ->
            primopBuiltinName p = Some "js_bitand" && v = r && src = x
        | _ -> false
    let neg n = fold (LetPrim(rv 2, LowJsOp JsNeg, [smi n], Return(Vreg (rv 2))))
    let unproven op a b =
        let body = binary op a b
        fold body = body && fold (masked -1 body) = masked -1 body
    let mutableLoop =
        LetAtom(rv 1, smi 5,
            MultiLabel [
                "head", [], LetPrim(rv 2, LowJsOp JsAdd, [x; smi 0],
                                LetAtom(rv 1, Vreg (rv 0), CaseTaggedBool(Vreg (rv 3), Goto "head", Return(Vreg (rv 2)))))
            ])
    expect "JS LowIR keeps coercing masks, folds proven Smi identities and rejects unknown, mutable and signed-zero cases"
        (identity JsAdd x (smi 0) && identity JsAdd (smi 0) x
         && identity JsSub x (smi 0) && identity JsMul (smi 1) x && identity JsDiv x (smi 1)
         && jsReturnsConst (jsMkSmi 0) (fold (masked 255 (binary JsSub x x)))
         && jsReturnsConst (jsMkSmi -7) (neg 7)
         && countPrim (LowJsOp JsNeg) (neg 0) = 1
         && countPrim (LowJsOp JsNeg) (neg -268435456) = 1
         && unproven JsAdd x (smi 0) && unproven JsSub x x
         && unproven JsMul (smi 1) x && unproven JsDiv x (smi 1)
         && countPrim (LowJsOp JsMul) (fold (masked 255 (binary JsMul x (smi 0)))) = 1
         && countPrim (LowJsOp JsAdd) (fold mutableLoop) = 1)

let private testJsFoldKnownSmiBitwiseAndStrictEqSelf () =
    // Known Smi via LetAtom literal: bitor(x, 0), bitand(x, -1), to_numeric(x), to_number_runtime(x) all fold.
    let smiChain =
        LetAtom(rv 1, Lit (jsMkSmi 42),
            LetPrim(rv 2, LowBuiltin "js_bitor", [Vreg (rv 1); Lit (jsMkSmi 0)],
                LetPrim(rv 3, LowBuiltin "js_bitand", [Vreg (rv 2); Lit (jsMkSmi -1)],
                    LetPrim(rv 4, LowBuiltin "to_numeric", [Vreg (rv 3)],
                        LetPrim(rv 5, LowBuiltin "to_number_runtime", [Vreg (rv 4)],
                            LetPrim(rv 6, LowJsOp JsStrictEq, [Vreg (rv 5); Vreg (rv 5)],
                                Return(Vreg (rv 6))))))))
    let smiOut, smiStats = runJsFold smiChain
    let smiOk =
        countPrim (LowBuiltin "js_bitor") smiOut = 0
        && countPrim (LowBuiltin "js_bitand") smiOut = 0
        && countPrim (LowBuiltin "to_numeric") smiOut = 0
        && countPrim (LowBuiltin "to_number_runtime") smiOut = 0
        && countPrim (LowJsOp JsStrictEq) smiOut = 0
        && jsReturnsConst Tag.True smiOut
        && smiStats.PrimitiveBindingsRemoved = 5L
        && List.isEmpty (verifyKinds "jsFoldSmi" [] smiOut)

    // Unknown VReg: MUST NOT fold bitor(x, 0), bitand(x, -1), to_numeric(x), or NaN-unsafe x === x / x !== x.
    let unkChain =
        LetPrim(rv 1, LowBuiltin "js_bitor", [Vreg (rv 0); Lit (jsMkSmi 0)],
            LetPrim(rv 2, LowBuiltin "js_bitand", [Vreg (rv 0); Lit (jsMkSmi -1)],
                LetPrim(rv 3, LowBuiltin "to_numeric", [Vreg (rv 0)],
                    LetPrim(rv 4, LowJsOp JsStrictEq, [Vreg (rv 0); Vreg (rv 0)],
                        LetPrim(rv 5, LowJsOp JsStrictNe, [Vreg (rv 0); Vreg (rv 0)],
                            Return(Vreg (rv 5)))))))
    let unkOut, unkStats = runJsFold unkChain
    let unkOk =
        countPrim (LowBuiltin "js_bitor") unkOut = 1
        && countPrim (LowBuiltin "js_bitand") unkOut = 1
        && countPrim (LowBuiltin "to_numeric") unkOut = 1
        && countPrim (LowJsOp JsStrictEq) unkOut = 1
        && countPrim (LowJsOp JsStrictNe) unkOut = 1
        && unkStats.PrimitiveBindingsRemoved = 0L

    // KnownBool from comparison: strict-eq self folds to true, toBoolean(b) folds away.
    let boolSelf =
        LetPrim(rv 2, LowJsOp JsLt, [Vreg (rv 0); Vreg (rv 1)],
            LetPrim(rv 3, LowBuiltin "toBoolean", [Vreg (rv 2)],
                LetPrim(rv 4, LowJsOp JsStrictEq, [Vreg (rv 3); Vreg (rv 3)],
                    Return(Vreg (rv 4)))))
    let boolOut, _ = runJsFold boolSelf
    let boolOk =
        countPrim (LowBuiltin "toBoolean") boolOut = 0
        && countPrim (LowJsOp JsStrictEq) boolOut = 0
        && List.isEmpty (verifyKinds "jsFoldBool" [rv 0; rv 1] boolOut)

    // js_shl overflow and js_ushr must NOT fold to Smi.
    let shiftOverflow =
        LetPrim(rv 1, LowBuiltin "js_shl", [Lit (jsMkSmi 1); Lit (jsMkSmi 28)],
            LetPrim(rv 2, LowBuiltin "js_ushr", [Lit (jsMkSmi -1); Lit (jsMkSmi 0)],
                Return(Vreg (rv 2))))
    let shiftOut, shiftStats = runJsFold shiftOverflow
    let shiftOk =
        countPrim (LowBuiltin "js_shl") shiftOut = 1
        && countPrim (LowBuiltin "js_ushr") shiftOut = 1
        && shiftStats.PrimitiveBindingsRemoved = 0L

    expect "JS LowIR fold simplifies known-Smi/bool identities and preserves NaN, unknown, and shift-overflow safety"
        (smiOk && unkOk && boolOk && shiftOk)

let private testJsFoldCaseTaggedBoolAndOptOut () =
    let trueCase = CaseTaggedBool(Lit Tag.True, Return(Lit 11L), Return(Lit 22L))
    let falseCase = CaseTaggedBool(Lit Tag.False, Return(Lit 11L), Return(Lit 22L))
    // LowCodeGen branches on Tag.False (4) only; non-bool constants must NOT be folded as JS falsy!
    let nullCase = CaseTaggedBool(Lit Tag.Null, Return(Lit 11L), Return(Lit 22L))
    let smiZeroCase = CaseTaggedBool(Lit (jsMkSmi 0), Return(Lit 11L), Return(Lit 22L))
    // toBoolean(null) folds to Tag.False, which then folds CaseTaggedBool to else branch.
    let toBoolCase =
        LetPrim(rv 1, LowBuiltin "toBoolean", [Lit Tag.Null],
            CaseTaggedBool(Vreg (rv 1), Return(Lit 11L), Return(Lit 22L)))
    let tOut, tStats = runJsFold trueCase
    let fOut, fStats = runJsFold falseCase
    let nOut, nStats = runJsFold nullCase
    let zOut, zStats = runJsFold smiZeroCase
    let bOut, bStats = runJsFold toBoolCase
    let disabledOut, disabledStats =
        withEnv "JS_LOWIR_OPT_JS_FOLD" "0" (fun () ->
            runJsFold (LetPrim(rv 1, LowJsOp JsAdd, [Lit (jsMkSmi 2); Lit (jsMkSmi 3)], Return(Vreg (rv 1)))))
    expect "JS LowIR fold folds boolean CaseTaggedBool and toBoolean, preserves non-bool CaseTaggedBool, and honors JS_LOWIR_OPT_JS_FOLD=0"
        (returnsLiteral 11L tOut && tStats.BranchesFolded = 1L
         && returnsLiteral 22L fOut && fStats.BranchesFolded = 1L
         && (match nOut with CaseTaggedBool _ -> true | _ -> false) && nStats.BranchesFolded = 0L
         && (match zOut with CaseTaggedBool _ -> true | _ -> false) && zStats.BranchesFolded = 0L
         && returnsLiteral 22L bOut && bStats.BranchesFolded = 1L && bStats.PrimitiveBindingsRemoved = 1L
         && countPrim (LowJsOp JsAdd) disabledOut = 1 && disabledStats.PrimitiveBindingsRemoved = 0L)

let private testJsFoldForwardJoinTaggedBools () =
    let toBoolean = LowBuiltin "toBoolean"
    let param, cond = rv 10, rv 11
    let unknown = Vreg (rv 1)
    let branch = CaseTaggedBool(Vreg cond, Return(Lit 7L), Return(Lit 9L))
    let test = LetPrim(cond, toBoolean, [Vreg param], branch)
    let jump atom = GotoArgs("join", [atom])
    let compare = LetPrim(rv 4, LowJsOp JsLt, [Vreg (rv 2); Vreg (rv 3)], jump (Vreg (rv 4)))
    let joinOf yes no body =
        MultiLabel [
            "entry", [], CaseTaggedBool(Vreg (rv 0), yes, no)
            "join", [param], body
        ]
    let folds yes no expectedBody expectedBranches =
        let out, stats = runJsFold (joinOf yes no test)
        out = joinOf yes no expectedBody
        && stats.PrimitiveBindingsRemoved = 1L
        && stats.BranchesFolded = expectedBranches
        && List.isEmpty (verifyKinds "jsFoldJoin" [rv 0; rv 1; rv 2; rv 3] out)
    let unchanged e =
        let out, stats = runJsFold e
        out = e && stats.PrimitiveBindingsRemoved = 0L && stats.BranchesFolded = 0L

    let yes, no = jump (Lit Tag.True), jump (Lit Tag.False)
    // Differing booleans prove the type only: the conversion goes, the branch stays.
    let isBool = LetAtom(cond, Vreg param, branch)
    // The header is visited before its backedge, so a boolean seed proves nothing.
    let backedge atom = GotoArgs("head", [atom])
    let loop back rest =
        let head =
            LetPrim(cond, toBoolean, [Vreg param],
                CaseTaggedBool(Vreg cond, back, Return(Vreg param)))
        MultiLabel(("entry", [], GotoArgs("head", [Lit Tag.True])) :: ("head", [param], head) :: rest)
    expect "JS LowIR fold drops toBoolean at a forward join of tagged booleans, and the branch when all edges agree"
        (folds yes no isBool 0L
         && folds compare no isBool 0L
         && folds yes compare isBool 0L
         && folds yes yes (LetAtom(cond, Lit Tag.True, Return(Lit 7L))) 1L
         && folds no no (LetAtom(cond, Lit Tag.False, Return(Lit 9L))) 1L)
    + expect "JS LowIR fold keeps toBoolean at a forward join with any unproven edge, whatever the edge order"
        (unchanged (joinOf (jump unknown) yes test)
         && unchanged (joinOf yes (jump unknown) test)
         && unchanged (joinOf (jump unknown) compare test)
         && unchanged (joinOf compare (jump unknown) test)
         // Boolean edges after an unknown one must not restore the fact.
         && unchanged (joinOf (jump unknown) (CaseTaggedBool(Vreg (rv 2), yes, no)) test)
         && unchanged (joinOf (jump (Lit Tag.Null)) yes test)
         && unchanged (joinOf yes (jump (Lit (jsMkSmi 0))) test))
    + expect "JS LowIR fold keeps toBoolean at a loop header with a nonboolean backedge"
        (unchanged (loop (backedge (Lit (jsMkSmi 0))) [])
         && unchanged (loop (backedge unknown) [])
         && unchanged (loop (Goto "latch") ["latch", [], backedge unknown]))

let private testJsFoldBranchOnNegatedBool () =
    let jsNot = javaScriptLowBuiltin "js_not"
    let param, neg = rv 10, rv 11
    let seven, nine = Return(Lit 7L), Return(Lit 9L)
    let negated body = LetPrim(neg, jsNot, [Vreg param], body)
    let jump atom = GotoArgs("join", [atom])
    let joinOf no body =
        MultiLabel [
            "entry", [], CaseTaggedBool(Vreg (rv 0), jump (Lit Tag.True), jump no)
            "join", [param], body
        ]
    let bools = joinOf (Lit Tag.False)
    let folds body expected =
        let out, stats = runJsFold (bools body)
        out = bools expected
        && stats.PrimitiveBindingsRemoved = 1L
        && List.isEmpty (verifyKinds "jsFoldNegation" [rv 0; rv 1] out)
    let unchanged e = fst (runJsFold e) = e
    let onNeg = CaseTaggedBool(Vreg neg, nine, seven)
    let onParam = CaseTaggedBool(Vreg param, seven, nine)
    let grouped test tail = MultiLabel ["test", [], test; "tail", [], tail]
    let rebinds = LetAtom(param, Vreg (rv 1), Goto "test")
    expect "JS LowIR fold branches on a proven boolean instead of its negation, also across a label entry"
        (folds (negated onNeg) onParam
         && folds (negated (grouped onNeg nine)) (grouped onParam nine))
    + expect "JS LowIR fold keeps a negation of an unproven operand, with another use, or whose operand is rebound"
        (unchanged (joinOf (Vreg (rv 1)) (negated onNeg))
         && unchanged (bools (negated (CaseTaggedBool(Vreg neg, Return(Vreg neg), seven))))
         && unchanged (bools (negated (grouped onNeg (Return(Vreg neg)))))
         && unchanged (bools (negated (grouped onNeg rebinds))))

let private testJsLicmStringLengthCseAndHoist () =
    let strLen = LowBuiltin "js_string_length_value"
    let s = rv 0
    // Straight-line CSE succeeds even across JsCall and LetICSet because JS strings are immutable.
    let straightLine =
        LetPrim(ri 1, strLen, [Vreg s],
            JsCall(rv 2, "sideEffect", Lit Tag.Undefined, [Vreg s],
                LetICSet(rv 3, Vreg s, Lit Tag.Undefined, Lit (jsMkSmi 1), 123L, 0L, false,
                    LetPrim(ri 4, strLen, [Vreg s],
                        LetPrim(ri 5, LowOp(IAdd W64), [Vreg (ri 1); Vreg (ri 4)],
                            Return(Vreg (ri 5)))))))
    let slOut, slStats = runJsLicm straightLine

    // Loop hoisting: invariant js_string_length_value(s) inside a MultiLabel loop with JsCall IS hoisted.
    let loopBody =
        MultiLabel [
            "entry", [], GotoArgs("hdr", [Lit 0L])
            "hdr", [ri 10],
                CaseRawBool(Vreg (ri 10),
                    LetPrim(ri 11, strLen, [Vreg s],
                        JsCall(rv 12, "bodyFn", Lit Tag.Undefined, [Vreg (ri 11)],
                            GotoArgs("hdr", [Vreg (ri 10)]))),
                    Return(Lit 0L))
        ]
    let lpOut, lpStats = runJsLicm loopBody
    let hoistedAboveLoop =
        match lpOut with
        | LetPrim(v, prim, [Vreg arg], MultiLabel _) ->
            v.Id = 11 && primopBuiltinName prim = Some "js_string_length_value" && arg.Id = 0
        | _ -> false

    expect "JS LowIR LICM CSEs and loop-hoists immutable js_string_length_value across JsCall and LetICSet"
        (countPrim strLen slOut = 1 && slStats.PrimitiveCseReuses = 1L
         && countPrim strLen lpOut = 1 && lpStats.PrimitiveCseReuses = 1L && hoistedAboveLoop
         && List.isEmpty (verifyKinds "jsLicmStrLen" [s] slOut)
         && List.isEmpty (verifyKinds "jsLicmStrLenLoop" [s] lpOut))

let private testJsLicmEnvSlotGetSafetyAndHoist () =
    let envGet = LowBuiltin "baseline_env_slot_get"
    let envSet = LowBuiltin "baseline_env_slot_set"
    // 1. Straight-line forwarding (3-arg real form) succeeds with no intervening effect.
    let fwd =
        LetPrim(rv 1, envGet, [Lit 0L; Lit 1L; Lit 2L],
            LetPrim(ri 2, LowOp(IAdd W64), [Lit 1L; Lit 2L],
                LetPrim(rv 3, envGet, [Lit 0L; Lit 1L; Lit 2L],
                    Return(Vreg (rv 3)))))
    let fwdOut, fwdStats = runJsLicm fwd

    // 2. Pure MultiLabel loop hoists baseline_env_slot_get.
    let pureLoop =
        MultiLabel [
            "entry", [], GotoArgs("hdr", [Lit 0L])
            "hdr", [ri 10],
                CaseRawBool(Vreg (ri 10),
                    LetPrim(rv 11, envGet, [Lit 0L; Lit 1L; Lit 2L],
                        GotoArgs("hdr", [Vreg (ri 10)])),
                    Return(Lit 0L))
        ]
    let pureLoopOut, pureLoopStats = runJsLicm pureLoop
    let pureHoisted =
        match pureLoopOut with
        | LetPrim(v, prim, _, MultiLabel _) ->
            v.Id = 11 && primopBuiltinName prim = Some "baseline_env_slot_get"
        | _ -> false

    // 3. Blocked across env_slot_set, Call, JsCall, LetICGet, LetICSet (both straight-line and loop).
    let blockedBy (barrier: Expr -> Expr) =
        let sl =
            LetPrim(rv 1, envGet, [Lit 0L; Lit 1L; Lit 2L],
                barrier (LetPrim(rv 3, envGet, [Lit 0L; Lit 1L; Lit 2L], Return(Vreg (rv 3)))))
        let lp =
            MultiLabel [
                "entry", [], GotoArgs("hdr", [Lit 0L])
                "hdr", [ri 10],
                    CaseRawBool(Vreg (ri 10),
                        barrier (LetPrim(rv 11, envGet, [Lit 0L; Lit 1L; Lit 2L], GotoArgs("hdr", [Vreg (ri 10)]))),
                        Return(Lit 0L))
            ]
        let slOut, _ = runJsLicm sl
        let lpOut, lpStats = runJsLicm lp
        let notHoisted = match lpOut with MultiLabel _ -> true | _ -> false
        countPrim envGet slOut = 2 && notHoisted && lpStats.PrimitiveCseReuses = 0L

    let blockedSet = blockedBy (fun next -> LetPrim(rv 5, envSet, [Lit 0L; Lit 1L; Lit 2L; Lit (jsMkSmi 9)], next))
    let blockedCall = blockedBy (fun next -> Call(rv 5, "helper", [], next))
    let blockedJsCall = blockedBy (fun next -> JsCall(rv 5, "fn", Lit Tag.Undefined, [], next))
    let blockedICGet = blockedBy (fun next -> LetICGet(rv 5, Vreg (rv 0), 42L, 0L, next))
    let blockedICSet = blockedBy (fun next -> LetICSet(rv 5, Vreg (rv 0), Lit Tag.Undefined, Lit (jsMkSmi 1), 42L, 0L, false, next))

    // 4. Env switch disables LICM cleanly.
    let disabledOut, disabledStats =
        withEnv "JS_LOWIR_OPT_JS_LICM" "0" (fun () -> runJsLicm fwd)

    expect "JS LowIR LICM forwards/hoists pure baseline_env_slot_get, blocks on env_set/Call/JsCall/LetICGet/LetICSet, and honors JS_LOWIR_OPT_JS_LICM=0"
        (countPrim envGet fwdOut = 1 && fwdStats.PrimitiveCseReuses = 1L
         && countPrim envGet pureLoopOut = 1 && pureLoopStats.PrimitiveCseReuses = 1L && pureHoisted
         && blockedSet && blockedCall && blockedJsCall && blockedICGet && blockedICSet
         && countPrim envGet disabledOut = 2 && disabledStats.PrimitiveCseReuses = 0L
         && List.isEmpty (verifyKinds "jsLicmEnv" [rv 0] fwdOut)
         && List.isEmpty (verifyKinds "jsLicmEnvLoop" [rv 0] pureLoopOut))

let private testJsLicmDisjointEnvWrites () =
    let get, set = javaScriptLowBuiltin "baseline_env_slot_get", javaScriptLowBuiltin "baseline_env_slot_set"
    let read id body = LetPrim(rv id, get, [Lit 0L; Lit 1L; Lit 2L], body)
    let write fn slot body = LetPrim(rv 4, set, [fn; Lit 1L; slot; Vreg (rv 0)], body)
    let forward fn slot =
        let e = read 1 (write fn slot (read 2 (Return(Vreg (rv 2)))))
        runJsLicm e |> fst |> countPrim get
    let loop fn slot =
        MultiLabel [
            "entry", [], Goto "head"
            "head", [], read 1 (CaseTaggedBool(Vreg (rv 0), write fn slot (Goto "head"), Return(Vreg (rv 1))))
        ]
    let hoisted = runJsLicm (loop (Lit 0L) (Lit 3L)) |> fst
    let blocked fn slot =
        let e = loop fn slot
        fst (runJsLicm e) = e && forward fn slot = 2
    let reentry =
        read 1 (MultiLabel [
            "head", [], read 2 (CaseTaggedBool(Vreg (rv 0), write (Lit 0L) (Lit 2L) (Goto "head"), Return(Vreg (rv 2))))
        ])
    expect "JS LowIR keeps disjoint captured reads across writes but rejects aliasing, dynamic slots and entry backedges"
        ((match hoisted with
          | LetPrim(v, p, _, MultiLabel _) -> v = rv 1 && p = get
          | _ -> false)
         && countPrim set hoisted = 1 && forward (Lit 0L) (Lit 3L) = 1
         && List.isEmpty (verifyKinds "env-write-loop" [rv 0] hoisted)
         && blocked (Lit 0L) (Lit 2L) && blocked (Lit 0L) (Vreg (ri 6))
         && blocked (Vreg (rv 5)) (Lit 3L)
         && countPrim get (fst (runJsLicm reentry)) = 2)

let private testJsLicmGuardedReads () =
    let get = javaScriptLowBuiltin "baseline_env_slot_get"
    let read id body = LetPrim(rv id, get, [Lit 0L; Lit 1L; Lit 2L], body)
    let test op body = LetPrim(rv 2, LowJsOp op, [Vreg (rv 1); Vreg (rv 0)], body)
    let reload = read 3 (Return(Vreg (rv 3)))
    let forward = LetAtom(rv 3, Vreg (rv 1), Return(Vreg (rv 3)))
    let write body =
        LetPrim(rv 4, javaScriptLowBuiltin "baseline_env_slot_set",
                [Lit 0L; Lit 0L; Lit 2L; Vreg (rv 0)], body)
    let opt e = fst (runJsLicm e)
    let guarded op yes no = read 1 (test op (CaseTaggedBool(Vreg (rv 2), yes, no)))
    let branch = opt (guarded JsStrictEq (write reload) reload)
    let loop body = MultiLabel ["entry", [], Goto "head"; "head", [], body]
    let check back =
        LetPrim(rv 2, javaScriptLowBuiltin "js_not", [Vreg (rv 1)],
                CaseTaggedBool(Vreg (rv 2), back, Return(Vreg (rv 1))))
    let back = Goto "head"
    let kept e = opt e = e
    expect "JS LowIR reuses captured values across non-coercing guards, isolating effects and shadowing to their arms"
        (branch = guarded JsStrictEq (write reload) forward
         && List.isEmpty (verifyKinds "guarded-read" [rv 0] branch)
         && opt (guarded JsStrictNe (LetAtom(rv 1, Lit Tag.Null, reload)) reload)
            = guarded JsStrictNe (LetAtom(rv 1, Lit Tag.Null, reload)) forward
         && kept (guarded JsEq reload reload)
         && kept (guarded JsLt reload reload)
         && opt (loop (read 1 (check back))) = read 1 (loop (check back))
         && kept (loop (read 1 (check (write back))))
         && kept (loop (read 1 (check (Call(rv 4, "effect", [], back))))))

let private testJsLicmMandatoryHeapLoad () =
    let ptr = Vreg (rv 0)
    let load p body = LetHeapLoad(rv 2, W32, p, 4L, body)
    let back = GotoArgs("head", [Vreg (rv 1)])
    let tail = CaseTaggedBool(Vreg (rv 1), back, Return(Vreg (rv 2)))
    let loop body = MultiLabel ["start", [], GotoArgs("head", [ptr]); "head", [rv 1], body]
    let moved = runJsLicm (loop (load ptr tail)) |> fst
    let kept body =
        let e = loop body
        fst (runJsLicm e) = e
    expect "JS LowIR hoists a mandatory invariant heap field, never a guarded, varying, aliased or collecting read"
        (moved = load ptr (loop tail)
         && List.isEmpty (verifyKinds "heap-field-loop" [rv 0] moved)
         && kept (CaseTaggedBool(Vreg (rv 1), load ptr back, Return(ptr)))
         && kept (load (Vreg (rv 1)) tail)
         && kept (load ptr (HeapStore(W32, Vreg (rv 1), 4L, ptr, tail)))
         && kept (load ptr (LetJsNewArray(rv 3, [], tail)))
         && kept (load ptr (Call(rv 3, "effect", [], tail)))
         && kept (load ptr (LetPrim(ri 3, LowOp(IDiv W64), [Lit 1L; Vreg (ri 4)], tail))))

let private testJsDeadStores () =
    let ptr, value = Vreg (rv 0), Vreg (rv 1)
    let first rest = HeapStore(W32, ptr, 4L, value, rest)
    let last p w offset = HeapStore(w, p, offset, Lit Tag.Null, Return(value))
    let overwrite = last ptr W32 4L
    let pure body = LetPrim(ri 3, LowOp(IAdd W64), [Lit 1L; Lit 2L], body)
    let opt e = fst (runJsLicm e)
    let kept body = opt (first body) = first body
    let set = javaScriptLowBuiltin "baseline_env_slot_set"
    let write id slot src rest = LetPrim(rv id, set, [Lit 0L; Lit 1L; slot; src], rest)
    let one rest = write 4 (Lit 2L) value rest
    let two = write 5 (Lit 2L) (Lit Tag.Null) (Return(Vreg (rv 4)))
    let read = LetPrim(rv 6, javaScriptLowBuiltin "baseline_env_slot_get", [Lit 0L; Lit 1L; Lit 2L], two)
    let different = write 5 (Lit 3L) (Lit Tag.Null) (Return(Vreg (rv 4)))
    let folded = opt (one two)
    expect "JS LowIR drops exact overwrites, retaining the last barrier, live setter result and observable intermediate writes"
        (opt (first (pure overwrite)) = pure overwrite
         && kept (last ptr W16 4L) && kept (last ptr W32 8L)
         && kept (last (Vreg (rv 7)) W32 4L)
         && kept (LetAtom(rv 0, value, overwrite))
         && kept (LetHeapLoad(rv 3, W32, Vreg (rv 7), 4L, overwrite))
         && kept (LetAllocPtr(VReg.stated 3 ValueKind.RawAddr, overwrite))
         && kept (LetPrim(ri 3, LowOp(IRem W64), [Lit 1L; Vreg (ri 4)], overwrite))
         && kept (PushCatch("catch", overwrite))
         && kept (JsCall(rv 3, "effect", ptr, [], overwrite))
         && folded = LetAtom(rv 4, value, two)
         && List.isEmpty (verifyKinds "live-set-result" [rv 1] folded)
         && opt (one read) = one read && opt (one different) = one different)

let private runJsIv expr =
    let pass = Js.JavaScriptBackend.LowIRPasses.afterCse |> List.find (fun p -> p.Name = "js-iv")
    pass.Run expr |> fst

let private jsCounter start cmp limit stepOp amount =
    MultiLabel [
        "entry", [], GotoArgs("loop", [start])
        "loop", [rv 1],
            LetPrim(rv 2, LowJsOp cmp, [Vreg (rv 1); limit],
                CaseTaggedBool(Vreg (rv 2),
                    LetPrim(rv 3, LowJsOp stepOp, [Vreg (rv 1); amount], GotoArgs("loop", [Vreg (rv 3)])),
                    Return(Vreg (rv 1))))
    ]

let private hasTaggedCounterStep lowered =
    countPrim (LowOp(IAdd W32)) lowered = 1
    && countPrim (LowOp(IShl W32)) lowered = 0
    && countPrim (LowOp(IShr W64)) lowered = 0

let private testJsTaggedCounter () =
    let smi n = Lit(jsMkSmi n)
    let check expr expected =
        let lowered = runJsIv expr
        let code, _ =
            Js.Compile.Compile.compileLowProgramForTesting (Js.Program.ensureJitInitialized())
                { Functions = []; Main = lowered }
        let result = Js.Compile.Compile.runWithHeapNamed "js-iv" code
        List.isEmpty (verifyKinds "js-iv" [] lowered)
        && countPrim (LowJsOp JsAdd) lowered = 0 && countPrim (LowJsOp JsSub) lowered = 0
        && hasTaggedCounterStep lowered
        && uint32 result = uint32 (jsMkSmi expected)

    // The JS frontend emits !!(i < limit) and a ToNumeric + tag guard + join
    // for i++. A second loop parameter must still receive a tagged copy of i.
    let jump v = GotoArgs("updated", [Vreg v])
    let update =
        MultiLabel [
            "dispatch", [],
                CaseRawBool(Vreg (ri 8),
                    LetPrim(rv 9, LowJsOp JsAdd, [Vreg (rv 6); smi 1], jump (rv 9)),
                    LetPrim(rv 10, LowBuiltin "js_increment", [Vreg (rv 6)], jump (rv 10)))
            "updated", [rv 11], GotoArgs("loop", [Vreg (rv 1); Vreg (rv 11)])
        ]
    let body =
        LetPrim(rv 6, javaScriptLowBuiltin "to_numeric", [Vreg (rv 1)],
            LetPrim(ri 7, LowOp(IAnd W64), [Vreg (rv 6); Lit Tag.Mask],
                LetPrim(ri 8, LowOp(ICmp(W64, Eq)), [Vreg (ri 7); Lit Tag.Smi], update)))
    let guarded =
        MultiLabel [
            "entry", [], GotoArgs("loop", [smi 99; smi -3])
            "loop", [rv 0; rv 1],
                LetPrim(rv 2, LowJsOp JsGt, [smi 3; Vreg (rv 1)],
                    LetPrim(rv 3, javaScriptLowBuiltin "js_not", [Vreg (rv 2)],
                        LetPrim(rv 4, LowJsOp JsNot, [Vreg (rv 3)],
                            CaseTaggedBool(Vreg (rv 4), body, Return(Vreg (rv 0))))))
        ]
    let up = jsCounter (smi 268435450) JsLt (smi 268435454) JsAdd (smi 2)
    let down = jsCounter (smi -268435450) JsGe (smi -268435456) JsSub (smi 1)
    let disabled = withEnv "JS_LOWIR_OPT_JS_IV" "0" (fun () -> runJsIv up)
    expect "JS LowIR steps tagged Smi counters directly, preserving signed exits and loop-carried uses"
        (check up 268435454
         && check (jsCounter (smi -268435456) JsLt (smi 0) JsSub (smi -268435456)) 0
         && check (jsCounter (smi 3) JsGe (smi -1) JsSub (smi 2)) -3
         && check (jsCounter (smi -3) JsGt (smi 0) JsSub (smi 1)) -3
         && check guarded 2
         && countPrim (LowBuiltin "to_numeric") (runJsIv guarded) = 0
         && countPrim (LowJsOp JsSub) (runJsIv down) = 1
         && countPrim (LowJsOp JsAdd) disabled = 1)

let private testJsIntegerReduction () =
    let smi n = Lit(jsMkSmi n)
    let reduction seed start limit =
        MultiLabel [
            "entry", [], GotoArgs("loop", [smi seed; smi start])
            "loop", [rv 0; rv 1],
                LetPrim(rv 2, LowJsOp JsGe, [Vreg (rv 1); smi limit],
                    CaseTaggedBool(Vreg (rv 2),
                        LetPrim(rv 3, LowJsOp JsAdd, [Vreg (rv 0); Vreg (rv 1)],
                            LetPrim(rv 4, LowJsOp JsSub, [Vreg (rv 1); smi 3],
                                GotoArgs("loop", [Vreg (rv 3); Vreg (rv 4)]))),
                        Return(Vreg (rv 0))))
        ] |> runJsIv
    let check seed start limit expected =
        let body = reduction seed start limit
        let code, _ = Js.Compile.Compile.compileLowProgramForTesting (Js.Program.ensureJitInitialized())
                          { Functions = []; Main = body }
        let result = Js.Compile.Compile.runWithHeapNamed "js-integer-reduction" code
        List.isEmpty (verifyKinds "js-integer-reduction" [] body)
        && countPrim (LowJsOp JsAdd) body = 0
        && uint32 result = uint32 (jsMkSmi expected)
    expect "Descending reductions retag signed results and preserve overflow fallback"
        (check -10 4 -3 -7 && check -9 -2 0 -9
         && countPrim (LowJsOp JsAdd) (reduction 268435455 1 1) = 1
         && countPrim (LowJsOp JsAdd) (reduction -268435456 -1 -1) = 1)

let private testJsBackedgeCounter () =
    let cell = Marshal.AllocHGlobal(8)
    try
        let smi n = Lit(jsMkSmi n)
        let jit = Js.Program.ensureJitInitialized()
        let compile input =
            let program = optimizeProgram { Functions = []; Main = input }
            let code, _ = Js.Compile.Compile.compileLowProgramForTesting jit program
            code, program.Main
        let run expr cases =
            let code, lowered = compile (LetLoad(rv 0, W64, Lit(int64 cell), expr))
            let outcomes =
                cases |> List.forall (fun (seed: int64, expected: int64) ->
                    Marshal.WriteInt64(cell, seed)
                    let actual = Js.Compile.Compile.runWithHeapNamed "js-iv-backedge" code
                    uint32 actual = uint32 expected)
            outcomes && List.isEmpty (verifyKinds "js-iv-backedge" [] lowered)
            && hasTaggedCounterStep lowered

        // Reduced B71 OSR shape: two carried values, !!test, a computed
        // read's side exit, an inner join and both ++ arms jumping directly
        // to the loop header. The accumulator must see the tagged iv.
        let back v = GotoArgs("loop", [Vreg (rv 10); Vreg v])
        let update =
            LetPrim(rv 11, javaScriptLowBuiltin "to_numeric", [Vreg (rv 2)],
                LetPrim(ri 12, LowOp(IAnd W64), [Vreg (rv 11); Lit Tag.Mask],
                    LetPrim(ri 13, LowOp(ICmp(W64, Eq)), [Vreg (ri 12); Lit Tag.Smi],
                        CaseRawBool(Vreg (ri 13),
                            LetPrim(rv 14, LowJsOp JsAdd, [Vreg (rv 11); smi 1], back (rv 14)),
                            LetPrim(rv 15, javaScriptLowBuiltin "js_increment", [Vreg (rv 11)], back (rv 15))))))
        let join =
            MultiLabel [
                "select", [],
                    LetPrim(ri 8, LowOp(ICmp(W32, Eq)), [Vreg (rv 6); smi 0],
                        CaseRawBool(Vreg (ri 8), GotoArgs("value", [smi 4]), GotoArgs("value", [Vreg (rv 6)])))
                "value", [rv 9], LetPrim(rv 10, LowJsOp JsAdd, [Vreg (rv 1); Vreg (rv 9)], update)
            ]
        let body =
            LetPrim(rv 6, LowJsOp JsMod, [Vreg (rv 2); smi 3],
                LetPrim(ri 7, LowOp(ICmp(W32, Eq)), [Vreg (rv 6); smi -1],
                    CaseRawBool(Vreg (ri 7), Return(Vreg (rv 1)), join)))
        let loop =
            MultiLabel [
                "entry", [], GotoArgs("loop", [smi 7; Vreg (rv 0)])
                "loop", [rv 1; rv 2],
                    LetPrim(rv 3, LowJsOp JsLt, [Vreg (rv 2); smi 3],
                        LetPrim(rv 4, javaScriptLowBuiltin "js_not", [Vreg (rv 3)],
                            LetPrim(rv 5, javaScriptLowBuiltin "js_not", [Vreg (rv 4)],
                                CaseTaggedBool(Vreg (rv 5), body, Return(Vreg (rv 1))))))
            ]
        let down = jsCounter (Vreg (rv 0)) JsGe (smi -4) JsSub (smi 2)
        // A boxed number above Smi max must go through JS even when the
        // very first decrement brings the value back into the Smi range.
        let boxed, _ =
            compile (LetPrim(rv 0, LowJsOp JsAdd, [smi 268435455; smi 1],
                        jsCounter (Vreg (rv 0)) JsGt (smi 268435454) JsSub (smi 1)))
        let result = Js.Compile.Compile.runWithHeapNamed "js-iv-boxed" boxed |> int32 |> Js.Value.Tagged.toNumber
        expect "JS LowIR guards OSR counters once, preserving nested joins, coercions, signed steps and side exits"
            (run loop [jsMkSmi 0, jsMkSmi 14; jsMkSmi 2, jsMkSmi 9; jsMkSmi 3, jsMkSmi 7
                       jsMkSmi -2, jsMkSmi 5; Tag.True, jsMkSmi 10; Tag.Undefined, jsMkSmi 7]
             && run down [jsMkSmi -1, jsMkSmi -5; int64 (uint32 (jsMkSmi -2)), jsMkSmi -6
                          jsMkSmi -7, jsMkSmi -7; Tag.False, jsMkSmi -6; Tag.Undefined, Tag.Undefined]
             && result = 268435454.0)
    finally
        Marshal.FreeHGlobal(cell)

let private testJsInvariantCounterLimit () =
    let smi n = Lit(jsMkSmi n)
    let limit = Vreg (rv 4)
    let cell = Marshal.AllocHGlobal(16)
    try
        let run loop cases =
            let lowered =
                LetLoad(rv 0, W64, Lit(int64 cell), LetLoad(rv 4, W64, Lit(int64 cell + 8L), loop))
                |> runJsIv
            let code, _ =
                Js.Compile.Compile.compileLowProgramForTesting (Js.Program.ensureJitInitialized())
                    { Functions = []; Main = lowered }
            List.isEmpty (verifyKinds "js-iv-limit" [] lowered)
            && hasTaggedCounterStep lowered
            && (cases |> List.forall (fun (start: int64, bound: int64, expected: int64) ->
                Marshal.WriteInt64(cell, start)
                Marshal.WriteInt64(cell, 8, bound)
                let actual = Js.Compile.Compile.runWithHeapNamed "js-iv-limit" code
                uint32 actual = uint32 expected))
        let up = jsCounter (Vreg (rv 0)) JsLt limit JsAdd (smi 1)
        let down =
            MultiLabel [
                "entry", [], GotoArgs("loop", [smi 2])
                "loop", [rv 1],
                    LetPrim(rv 2, LowJsOp JsLt, [limit; Vreg (rv 1)],
                        CaseTaggedBool(Vreg (rv 2),
                            LetPrim(rv 3, LowJsOp JsSub, [Vreg (rv 1); smi 1], GotoArgs("loop", [Vreg (rv 3)])),
                            Return(Vreg (rv 1))))
            ]
        let counterFailures =
          expect "JS counter guards both OSR inputs, signed limits, mirrored comparisons and coercing fallback"
            (run up [jsMkSmi -5, int64 (uint32 (jsMkSmi -2)), jsMkSmi -2
                     jsMkSmi 268435453, jsMkSmi 268435455, jsMkSmi 268435455
                     jsMkSmi -1, Tag.True, jsMkSmi 1
                     Tag.Undefined, jsMkSmi 3, Tag.Undefined
                     jsMkSmi 3, Tag.Undefined, jsMkSmi 3]
             && run down [0L, jsMkSmi -3, jsMkSmi -3; 0L, Tag.False, jsMkSmi 0])

        // [a; b; i] <- [b; i; i + 1]: a trails i by two iterations, so it
        // returns the uncoerced start. The bound is limit + 1, which can be
        // coerced, NaN, or a boxed number that i reaches by leaving Smi range.
        let carries =
            LetPrim(rv 8, LowJsOp JsAdd, [limit; smi 1],
                MultiLabel [
                    "entry", [], GotoArgs("loop", [Lit Tag.Null; Vreg (rv 0); Vreg (rv 0)])
                    "loop", [rv 6; rv 7; rv 1],
                        LetPrim(rv 2, LowJsOp JsGt, [Vreg (rv 8); Vreg (rv 1)],
                            CaseTaggedBool(Vreg (rv 2),
                                LetPrim(rv 3, LowJsOp JsAdd, [Vreg (rv 1); smi 1],
                                    GotoArgs("loop", [Vreg (rv 7); Vreg (rv 1); Vreg (rv 3)])),
                                Return(Vreg (rv 6))))
                ])
        let carryFailures =
          expect "JS counter guards keep every carried value in both modes, for coerced, NaN and boxed inputs"
            (run carries [jsMkSmi 0, jsMkSmi 2, jsMkSmi 1
                          int64 (uint32 (jsMkSmi -2)), jsMkSmi 0, jsMkSmi -1
                          Tag.True, jsMkSmi 2, Tag.True
                          Tag.False, jsMkSmi 2, jsMkSmi 1
                          jsMkSmi 0, Tag.True, jsMkSmi 0
                          jsMkSmi 0, Tag.Undefined, Tag.Null
                          Tag.Undefined, jsMkSmi 2, Tag.Null
                          jsMkSmi 268435453, jsMkSmi 268435455, jsMkSmi 268435454])

        // Cross the Smi boundary partway through the loop. Replaying a
        // completed iteration or skipping the overflowing one changes the sum.
        let reduction =
            MultiLabel [
                "entry", [], GotoArgs("loop", [smi 268435452; smi 1])
                "loop", [rv 0; rv 1],
                    LetPrim(rv 2, LowJsOp JsLt, [Vreg (rv 1); limit],
                        CaseTaggedBool(Vreg (rv 2),
                            LetPrim(rv 3, LowJsOp JsAdd, [Vreg (rv 0); Vreg (rv 1)],
                                LetPrim(rv 5, LowJsOp JsAdd, [Vreg (rv 1); smi 1],
                                    GotoArgs("loop", [Vreg (rv 3); Vreg (rv 5)]))),
                            Return(Vreg (rv 0))))
            ]
        let lowered = LetLoad(rv 4, W64, Lit(int64 cell), reduction) |> runJsIv
        let code, _ =
            Js.Compile.Compile.compileLowProgramForTesting (Js.Program.ensureJitInitialized())
                { Functions = []; Main = lowered }
        let sum bound =
            Marshal.WriteInt64(cell, bound)
            Js.Compile.Compile.runWithHeapNamed "js-iv-sum" code |> int32 |> Js.Value.Tagged.toNumber
        counterFailures + carryFailures +
          expect "JS runtime-bound reduction resumes at the overflowing iteration"
            (List.isEmpty (verifyKinds "js-iv-sum" [] lowered)
             && countPrim (LowOp(IAdd W32)) lowered >= 2
             && sum (jsMkSmi 3) = 268435455.
             && sum (jsMkSmi 5) = 268435462.
             && sum Tag.Undefined = 268435452.)
    finally
        Marshal.FreeHGlobal(cell)

let private testJsCounterFallbacks () =
    let smi n = Lit(jsMkSmi n)
    let unchanged e = runJsIv e = e
    let loop yes no =
        MultiLabel [
            "entry", [], GotoArgs("loop", [smi 0])
            "loop", [rv 1], LetPrim(rv 2, LowJsOp JsLt, [Vreg (rv 1); smi 8], CaseTaggedBool(Vreg (rv 2), yes, no))
        ]
    let step = LetPrim(rv 3, LowJsOp JsAdd, [Vreg (rv 1); smi 1], GotoArgs("loop", [Vreg (rv 3)]))
    let exit = Return(Vreg (rv 1))
    let bypass = GotoArgs("loop", [Vreg (rv 0)])
    let rebound =
        MultiLabel [
            "entry", [], GotoArgs("loop", [smi 0])
            "loop", [rv 1],
                LetPrim(rv 2, LowJsOp JsLt, [Vreg (rv 1); Vreg (rv 0)],
                    CaseTaggedBool(Vreg (rv 2), LetAtom(rv 0, Lit Tag.Undefined, step), exit))
        ]
    expect "JS LowIR preserves overflow, possible -0, coercions, alternate inputs, live predicates and rebindings"
        (unchanged (jsCounter (smi 268435454) JsLe (smi 268435455) JsAdd (smi 1))
         && unchanged (jsCounter (smi 268435454) JsLt (smi 268435455) JsAdd (smi 2))
         && unchanged (jsCounter (smi -268435455) JsGt (smi -268435456) JsSub (smi 2))
         && unchanged (jsCounter (smi 0) JsLt (smi 8) JsMul (smi -1))
         && unchanged (jsCounter (Vreg (rv 0)) JsLe (smi 268435455) JsAdd (smi 1))
         && unchanged (jsCounter (Vreg (rv 0)) JsGt (smi -268435456) JsSub (smi 2))
         && unchanged (jsCounter (Vreg (ri 0)) JsLt (smi 8) JsAdd (smi 1))
         && unchanged (jsCounter (smi 0) JsLe (Vreg (rv 0)) JsAdd (smi 1))
         && unchanged (jsCounter (smi 0) JsLt (Vreg (rv 0)) JsAdd (smi 2))
         && unchanged (jsCounter (smi 0) JsLt (Vreg (ri 0)) JsAdd (smi 1))
         && unchanged rebound
         && unchanged (jsCounter (smi 0) JsLt (smi 8) JsAdd (Lit Tag.True))
         && unchanged (jsCounter (smi 0) JsLt (smi 8) JsSub (smi 1))
         && unchanged (loop step bypass)
         && unchanged (loop (CaseTaggedBool(Vreg (rv 0), step, bypass)) exit)
         && unchanged (loop step (Return(Vreg (rv 2))))
         && unchanged (loop (LetAtom(rv 1, Vreg (rv 0), step)) exit))

let private testJsIntegerPrefix () =
    let smi n = Lit(jsMkSmi n)
    let r n = Vreg (rv n)
    let mul, add, sub, band = LowJsOp JsMul, LowJsOp JsAdd, LowJsOp JsSub, LowBuiltin "js_bitand"
    let chain ops tail =
        List.foldBack (fun (v, op, a, b) rest -> LetPrim(rv v, op, [a; b], rest)) ops tail
    // [i; x; y; acc], starting from the unknown x = v20 and y = v21. JsMod is
    // not a prefix operation, so it stands for an arbitrary shared tail.
    let loop ops nextX nextY observed =
        let tail =
            chain [ 16, LowJsOp JsMod, observed, smi 1009
                    17, add, r 4, r 16
                    18, add, r 1, smi 1 ]
                (GotoArgs("loop", [r 18; nextX; nextY; r 17]))
        MultiLabel [
            "entry", [], GotoArgs("loop", [smi 0; r 20; r 21; smi 0])
            "loop", [rv 1; rv 2; rv 3; rv 4],
                LetPrim(rv 5, LowJsOp JsLt, [r 1; smi 3],
                    CaseTaggedBool(r 5, chain ops tail, Return(r 4)))
        ]
    let recurrence =
        [ 6, mul, r 2, smi 109
          7, add, r 6, smi 89
          8, band, r 7, smi 8191
          9, mul, r 3, smi 173
          10, add, r 9, r 8
          11, add, r 10, smi 37
          12, band, smi 8191, r 11
          13, mul, r 8, r 8
          14, mul, r 12, r 12
          15, add, r 13, r 14 ]
    let compute = loop recurrence (r 8) (r 12) (r 15)
    let expected x0 y0 =
        let mask (n: float) = if System.Double.IsNaN n then 0. else float (int64 n &&& 8191L)
        let mutable x, y, acc = x0, y0, 0
        for _ in 1 .. 3 do
            x <- mask (x * 109. + 89.)
            y <- mask (y * 173. + x + 37.)
            acc <- acc + int (x * x + y * y) % 1009
        jsMkSmi acc
    let rawMuls e = countPrim (LowOp(IMul W32)) (runJsIv e)

    let cell = Marshal.AllocHGlobal(16)
    try
        let run divisor =
            let load v offset body = LetLoad(rv v, W64, Lit(int64 cell + offset), body)
            let input =
                match divisor with
                | Some n -> load 22 0L (LetPrim(rv 20, LowJsOp JsDiv, [r 22; smi n], load 21 8L compute))
                | None -> load 20 0L (load 21 8L compute)
            let lowered = runJsIv input
            let code, _ =
                Js.Compile.Compile.compileLowProgramForTesting (Js.Program.ensureJitInitialized())
                    { Functions = []; Main = lowered }
            let check (x: int64) (y: int64) x0 y0 =
                Marshal.WriteInt64(cell, x)
                Marshal.WriteInt64(cell, 8, y)
                let actual = Js.Compile.Compile.runWithHeapNamed "js-integer-prefix" code
                uint32 actual = uint32 (expected x0 y0)
            List.isEmpty (verifyKinds "js-integer-prefix" [] lowered), lowered, check
        let kindsOk, lowered, check = run None
        let halfKindsOk, _, checkHalf = run (Some 2)
        let results =
            expect "JS integer prefixes agree with doubles for wrapping Smis and for every fallback input"
                (kindsOk && halfKindsOk
                 && check (jsMkSmi 1) (jsMkSmi 7) 1. 7.
                 && check (jsMkSmi 268435455) (jsMkSmi -268435456) 268435455. -268435456.
                 && check (int64 (uint32 (jsMkSmi -3))) (jsMkSmi 0) -3. 0.
                 && check Tag.True (jsMkSmi 7) 1. 7.
                 && check (jsMkSmi 5) Tag.Undefined 5. nan
                 && check Tag.Null Tag.False 0. 0.
                 && checkHalf (jsMkSmi 3) (jsMkSmi 7) 1.5 7.
                 && checkHalf (jsMkSmi -5) (jsMkSmi -7) -2.5 -7.)
        // Each input is tested once, and only the prefix has a second copy.
        let shape =
            expect "JS integer prefixes copy neither the tail nor the comparison"
                (countPrim (LowOp(IMul W32)) lowered = 4
                 && countPrim mul lowered = 4
                 && countPrim band lowered = 2
                 && countPrim (LowJsOp JsMod) lowered = 1
                 && countPrim (LowOp(ICmp(W32, Lt))) lowered = 1
                 && countPrim (LowOp(ICmpU(W64, Le))) lowered = 2)
        let bounded = [ 6, band, r 2, smi 7; 7, band, r 3, smi 7 ]
        // (x & 7) - (y & 7) can be negative while x & 7 is 0.
        let negativeZero = bounded @ [ 8, sub, r 6, r 7; 9, mul, r 8, r 6; 10, mul, r 9, smi 3 ]
        let outsideSmi =
            [ 6, mul, r 2, smi 3; 7, band, r 6, smi 268435455; 8, band, r 3, smi 7
              9, add, r 7, r 8; 10, mul, r 9, smi 5 ]
        let inexact =
            [ 6, mul, r 2, r 3; 7, band, r 6, smi 7; 8, band, r 3, smi 7
              9, mul, r 7, r 8; 10, add, r 9, smi 1 ]
        let oneMask =
            [ 6, mul, r 2, smi 3; 7, band, r 6, smi 7; 8, mul, r 7, r 7
              9, add, r 8, smi 1; 10, add, r 9, r 7 ]
        let provenInputs = bounded @ [ 8, mul, r 6, r 7; 9, add, r 8, r 6; 10, add, r 9, r 7 ]
        let declined ops = rawMuls (loop ops (r 7) (r 8) (r 10)) = 0
        let declines =
            expect "JS integer prefixes decline -0, large or inexact results and unprofitable chains"
                (List.forall declined [negativeZero; outsideSmi; inexact; oneMask; provenInputs])
        results + shape + declines
    finally
        Marshal.FreeHGlobal(cell)

let private testJsPackLowIRPassesWired () =
    Js.Program.ensureJitInitialized () |> ignore
    let hasFold = packPassesBeforeCse |> List.exists (fun p -> p.Name = "js-fold")
    let hasLicm = packPassesAfterCse |> List.exists (fun p -> p.Name = "js-licm")
    let expr =
        LetPrim(rv 1, LowJsOp JsAdd, [Lit (jsMkSmi 20); Lit (jsMkSmi 22)],
            LetPrim(ri 2, LowBuiltin "js_string_length_value", [Vreg (rv 0)],
                LetPrim(ri 3, LowBuiltin "js_string_length_value", [Vreg (rv 0)],
                    LetPrim(ri 4, LowOp(IAdd W64), [Vreg (ri 2); Vreg (ri 3)],
                        Return(Vreg (ri 4))))))
    let opt, _ = optimize expr
    expect "JavaScriptPack registers js-fold and js-licm and runs cleanly through optimizeProgram"
        (hasFold && hasLicm
         && countPrim (LowJsOp JsAdd) opt = 0
         && countPrim (LowBuiltin "js_string_length_value") opt = 1
         && List.isEmpty (verifyKinds "jsPackWired" [rv 0] opt))

let runAll () =
    printfn ""
    printfn "=========================================="
    printfn "  LowIR Optimize Tests"
    printfn "=========================================="
    [ testPendingJoinResolvesToIncomingKinds
      testKindVerifierReportsTwoKindsForOneRegister
      testLowBuiltinRewriteUsesExplicitFSharpReplacementDomain
      testLowIRRejectsSemanticBuiltinDomainMismatchBeforeNormalization
      testSemanticDomainValidationDeepValidChain
      testSemanticDomainValidationDeepInvalidChain
      testSemanticDomainValidationTraversalOrder
      testLinearSemanticBuiltinMismatchRejectedBeforeLowIR
      testPurePrimitiveCse
      testUpdatedOperandCse
      testEffectBoundary
      testImmutableFieldAndLengthValueNumbering
      testImmutableReadValueNumberingStopsAtEffectBoundary
      testLowOpDoesNotCrossAllocOrMultiLabel
      testIntegerIdentities
      testInductionJump
      testLiteralLowOpFolding
      testLiteralAtomForwardingFoldsBranch
      testLiteralAtomForwardingKeepsTaggedJsFalseTruthiness
      testLiteralAtomForwardingFoldsRawBoolBranchOnlyForCanonicalLiterals
      testLiteralAtomForwardingOptOut
      testFSharpAggregateFieldForwarding
      testFSharpArrayElementForwardingFromFreshAggregate
      testFSharpArrayLengthForwardingFromFreshAggregate
      testFSharpArrayKnownLengthReadFromFreshAggregate
      testFSharpArrayUncheckedReadFromRangeProof
      testFSharpByteArrayUncheckedReadFromRangeProof
      testFSharpByteArrayLiteralForwardingNormalizesU8
      testFSharpByteArrayBigEndianLaneForwardingFromFreshAggregate
      testFSharpByteArrayU16LaneFold
      testFSharpByteArrayU16LaneFoldKeepsLiveIntermediate
      testFSharpByteArrayU16LaneFoldOptOut
      testFSharpByteArrayU32LaneFold
      testFSharpByteArrayU32LaneFoldFullUintMask
      testFSharpByteArrayU32LaneFoldKeepsLiveIntermediate
      testFSharpByteArrayU32LaneFoldOptOut
      testSignCleanFoldUsesTypedByteRange
      testSignCleanFoldKeepsLiveShift
      testSignCleanFoldOptOut
      testFSharpArrayKnownLengthReadTightenedFromRangeProof
      testFSharpArrayUncheckedReadFromInductionRangeProof
      testFSharpArrayUncheckedReadFromFunctionInductionRangeProof
      testFSharpArrayUncheckedReadFromSignExtendedInductionRangeProof
      testSignedPowerOfTwoRemainderUsesMaskAfterInductionRangeProof
      testRootBearingDeadFSharpAggregateIsKept
      testRootBearingFSharpArrayElementForwardingKeepsAggregate
      testFSharpAggregateFieldForwardingClearsAcrossCall
      testFSharpAggregateFieldForwardingOptOut
      testSmiFieldUpdateFold
      testSmiFieldUpdateFoldKeepsLiveIntermediate
      testSmiFieldUpdateFoldOptOut
      testSmiRepackFold
      testSmiRepackFoldKeepsLiveIntermediate
      testSmiRepackFoldOptOut
      testSingleUseOneShotLoweringDefaultsOn
      testSingleUseOneShotLoweringCanBeDisabled
      testLinearCseUncheckedStringChar
      testJumpOnlyMultiLabelCleanup
      testJumpOnlyCatchLabelIsPinned
      testDeepGenericLabelOptimization
      testConstantLabelParamSpecialized
      testSeveralConstantLabelParams
      testGotoArgsLoweringRejectsOutOfScopeNestedLabel
      testPrunedMultiLabelParamsDropGotoArgs
      testConstantLabelParamKeepsMixedIncomingValues
      testConstantLabelParamPreservesProtectedCatchLabel
      testBoolLabelParamSplitCompareSelector
      testBoolLabelParamSplitRewritesGotoArgsAfterPrim
      testSelectorWithPayload
      testNestedPredicateJoin
      testBoolLabelParamSplitMixedLiterals
      testBoolLabelParamSplitKeepsTaggedJsFalseTruthiness
      testBoolLabelParamPreservesProtectedCatchLabel
      testRawPredicateRetest
      testCompareBranchExposedThroughEntryMultiLabel
      testReferencedEntryCompareBranchNotExposed
      testCompareBranchSubstitutesDominatedConditionUses
      testDeepCompareArms
      testCompareFactScopes
      testCompareBranchSubstitutionOptOut
      testDefaultOptimizerDoesNotUseEnvAsWholeProgramContract
      testSimpleDirectCallInlinesInOpenWorld
      testBranchingDirectCallsShareSuffix
      testSimpleDirectCallInlineOptOut
      testSimpleDirectCallDoesNotInlineAllocation
      testExplicitWholeProgramContractInlinesPrivateDirectCall
      testPinnedFunctionIsNotInlinedOrRemoved
      testPinnedRuntimeNameIsNotInlinedOrRemoved
      testDirectCallInlinesSixParamsAndWidenedNodeBudget
      testDirectCallInlinesLetHeapRecordAndPreservesPinnedAndAddressTakenUnderGcVerify
      testInternalClosureCallDevirtualizesToDirectCallUnderGcVerify
      testLowIRClosureCallIndirectDevirtualizesInlinesAndForwardsCapturesUnderGcVerify
      testJsFoldArithAndCmpConstants
      testJsFoldArithmeticIdentities
      testJsFoldKnownSmiBitwiseAndStrictEqSelf
      testJsFoldCaseTaggedBoolAndOptOut
      testJsFoldForwardJoinTaggedBools
      testJsFoldBranchOnNegatedBool
      testJsLicmStringLengthCseAndHoist
      testJsLicmEnvSlotGetSafetyAndHoist
      testJsLicmDisjointEnvWrites
      testJsLicmGuardedReads
      testJsLicmMandatoryHeapLoad
      testJsDeadStores
      testJsTaggedCounter
      testJsIntegerReduction
      testJsInvariantCounterLimit
      testJsBackedgeCounter
      testJsCounterFallbacks
      testJsIntegerPrefix
      testJsPackLowIRPassesWired ]
    |> List.sumBy (fun test -> test ())
