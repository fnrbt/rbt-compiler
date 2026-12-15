module TestCps.LowCodeGenStringBuiltinTests

open System.Runtime.InteropServices
open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.IR.Types
open Js.IR.SemanticDomains
open Js.Runtime.Context
module HL = Js.IR.HighLang

let private intLit n = HL.Lit(HL.LInt n)
let private strLit s = HL.Lit(HL.LString s)
let private ident name = Js.IR.Ident.src name
/// A binder of a builtin result that is a JS value (a string): its kind is stated here, since
/// the builtin metadata does not declare one for every runtime method.
let private jsValueIdent name = Js.IR.Ident.withKind ValueKind.Value (Js.IR.Ident.src name)
let private smi n = intLit ((n <<< 3) ||| 1L)
let private builtin (name, args) =
    match HL.builtinSemanticDomain name with
    | domain when domain = UnknownSemantics ->
        failwithf "string builtin test helper '%s' has no semantic-domain classification" name
    | domain ->
        HL.SemanticBuiltin(HL.semanticBuiltinRef domain name, args)

/// A builtin whose result is a JS value and whose metadata declares no result kind
/// (a runtime method, a string constructor): bound to a binder that states the kind,
/// since a register no one states a kind for is an error.
let private valueBuiltinCount = ref 0
let private valueBuiltin (name, args) =
    valueBuiltinCount.Value <- valueBuiltinCount.Value + 1
    let v = jsValueIdent (sprintf "__value%d" valueBuiltinCount.Value)
    HL.Let([v], builtin(name, args), HL.Var v)

type private RunResult = {
    Result: int64
    GcDelta: int64
}

let private runHighLangWithGc label expr =
    let jit = Js.Program.ensureJitInitialized()
    let backend = X64Backend() :> IBackend
    let addr = Js.Compile.Compile.compileIRToMachineCode backend jit expr
    let func = Marshal.GetDelegateForFunctionPointer<Js.Compile.Compile.CompiledFuncWithHeap>(addr)
    let beforeGc = Js.Runtime.Builtins.gcMinorCount()
    let result = Js.Compile.Compile.runWithHeapNamed ("cps-string-builtin-" + label) func
    let afterGc = Js.Runtime.Builtins.gcMinorCount()
    { Result = result
      GcDelta = afterGc - beforeGc }

let private runHighLang label expr =
    (runHighLangWithGc label expr).Result

let private requireEq name expected actual =
    if actual <> expected then
        failwithf "%s: expected %d, got %d" name expected actual

let private requireGc name run =
    if run.GcDelta <= 0L then
        failwithf "%s: expected at least one minor GC, delta=%d" name run.GcDelta

let private forceNextGc body =
    let ap = ident "__ap"
    let ctx = ident "__ctx"
    HL.Let([ap], builtin("AllocPtr", []),
        HL.Let([ctx], builtin("CtxPtr", []),
            HL.Seq(
                HL.Store(W64, HL.Op(IAdd W64, [HL.Var ctx; intLit ContextOffsets.AllocEnd]), HL.Var ap),
                body)))

let private indexOfChar text ch start =
    builtin("fsharp_string_index_of_char", [strLit text; intLit (int64 (int ch)); intLit start])

let private uncheckedLength text =
    builtin("fsharp_string_length_unchecked_value", [strLit text])

let private uncheckedCharAt text index =
    builtin("fsharp_string_char_code_at_unchecked", [strLit text; intLit index])

let private startsWith text prefix =
    builtin("fsharp_string_starts_with", [strLit text; strLit prefix])

let private endsWith text suffix =
    builtin("fsharp_string_ends_with", [strLit text; strLit suffix])

let private eqLit text (literal: string) =
    let args =
        strLit text
        :: intLit (int64 literal.Length)
        :: (literal |> Seq.map (fun ch -> intLit (int64 (int ch))) |> Seq.toList)
    builtin("fsharp_string_eq_lit", args)

let private eqLitValueExpr value (literal: string) =
    let args =
        value
        :: intLit (int64 literal.Length)
        :: (literal |> Seq.map (fun ch -> intLit (int64 (int ch))) |> Seq.toList)
    builtin("fsharp_string_eq_lit_value", args)

let private eqLitValue text literal =
    eqLitValueExpr (strLit text) literal

let private eqLowerLit text (literal: string) =
    let args =
        strLit text
        :: intLit (int64 literal.Length)
        :: (literal |> Seq.map (fun ch -> intLit (int64 (int ch))) |> Seq.toList)
    builtin("fsharp_string_eq_lower_lit", args)

let private startsWithLit text (literal: string) =
    let args =
        strLit text
        :: intLit (int64 literal.Length)
        :: (literal |> Seq.map (fun ch -> intLit (int64 (int ch))) |> Seq.toList)
    builtin("fsharp_string_starts_with_lit", args)

let private startsWithLowerLit text (literal: string) =
    let args =
        strLit text
        :: intLit (int64 literal.Length)
        :: (literal |> Seq.map (fun ch -> intLit (int64 (int ch))) |> Seq.toList)
    builtin("fsharp_string_starts_with_lower_lit", args)

let private endsWithLit text (literal: string) =
    let args =
        strLit text
        :: intLit (int64 literal.Length)
        :: (literal |> Seq.map (fun ch -> intLit (int64 (int ch))) |> Seq.toList)
    builtin("fsharp_string_ends_with_lit", args)

let private endsWithLowerLit text (literal: string) =
    let args =
        strLit text
        :: intLit (int64 literal.Length)
        :: (literal |> Seq.map (fun ch -> intLit (int64 (int ch))) |> Seq.toList)
    builtin("fsharp_string_ends_with_lower_lit", args)

let private splitRemoveEmpty text sep =
    valueBuiltin("method_str_split_remove_empty", [strLit text; strLit sep])

let private stringIndexOf textExpr needleExpr start =
    HL.Op(IShr W64, [valueBuiltin("method_str_indexOf", [textExpr; needleExpr; smi start]); intLit 3L])

let private arrLen arrayExpr =
    builtin("arr_len", [arrayExpr])

let private arrGet arrayExpr index =
    valueBuiltin("arr_get_index", [arrayExpr; intLit index])

let private stringValueEq left right =
    HL.Op(ICmp(W64, Eq), [valueBuiltin("str_eq", [left; right]); intLit 5L])

let private forwardedStringLength value =
    let abs = ident "forwarded_abs"
    HL.Let([abs], builtin("heap_abs_from_ref", [value]),
        HL.Op(IShrU W64, [HL.Load(W32, LoadKind.stated ValueKind.Int, HL.Var abs); intLit 8L]))

let private forwardedStringChar value index =
    let abs = ident "forwarded_abs"
    HL.Let([abs], builtin("heap_abs_from_ref", [value]),
        HL.Load(W16, LoadKind.stated ValueKind.Int, HL.Op(IAdd W64, [HL.Var abs; intLit (4L + index * 2L)])))

let private forwardedStringChecksum value (text: string) =
    text
    |> Seq.mapi (fun i _ ->
        HL.Op(IMul W64, [forwardedStringChar value (int64 i); intLit (int64 (i + 1))]))
    |> Seq.reduce (fun acc item -> HL.Op(IAdd W64, [acc; item]))

let private charPred builtinName ch =
    builtin(builtinName, [intLit (int64 (int ch))])

let private testCharPredicateCases () =
    let cases =
        [ "char-ws-space", charPred "fsharp_char_is_whitespace_ascii" ' ', 1L
          "char-ws-letter", charPred "fsharp_char_is_whitespace_ascii" 'a', 0L
          "char-digit-5", charPred "fsharp_char_is_digit_ascii" '5', 1L
          "char-digit-x", charPred "fsharp_char_is_digit_ascii" 'x', 0L
          "char-hex-F", charPred "fsharp_char_is_hex_digit_ascii" 'F', 1L
          "char-hex-g", charPred "fsharp_char_is_hex_digit_ascii" 'g', 0L
          "char-letter-Z", charPred "fsharp_char_is_letter_ascii" 'Z', 1L
          "char-letter-7", charPred "fsharp_char_is_letter_ascii" '7', 0L
          "char-alnum-7", charPred "fsharp_char_is_letter_or_digit_ascii" '7', 1L
          "char-css-ident-dash", charPred "fsharp_char_is_css_ident_start_ascii" '-', 1L
          "char-css-ident-num", charPred "fsharp_char_is_css_ident_start_ascii" '7', 0L
          "char-css-ident-char-num", charPred "fsharp_char_is_css_ident_char_ascii" '7', 1L
          "char-html-ident-colon", charPred "fsharp_char_is_html_ident_char_ascii" ':', 1L
          "char-html-attr-ok", charPred "fsharp_char_is_html_attr_name_ascii" 'a', 1L
          "char-html-attr-space", charPred "fsharp_char_is_html_attr_name_ascii" ' ', 0L
          "char-html-attr-equals", charPred "fsharp_char_is_html_attr_name_ascii" '=', 0L ]
    for name, expr, expected in cases do
        requireEq name expected (runHighLang name expr)
        printfn "  [string-builtin] %-24s ok result=%d" name expected

let private testUncheckedLengthAndCharCases () =
    let cases =
        [ "unchecked-len", uncheckedLength "abcdef", 6L
          "unchecked-char", uncheckedCharAt "abcdef" 2L, int64 (int 'c') ]
    for name, expr, expected in cases do
        requireEq name expected (runHighLang name expr)
        printfn "  [string-builtin] %-24s ok result=%d" name expected

let private testUncheckedStringPreservesLiveRegs () =
    let s = ident "s"
    let a = ident "a"
    let b = ident "b"
    let c = ident "c"
    let d = ident "d"
    let e = ident "e"
    let f = ident "f"
    let g = ident "g"
    let len = ident "len"
    let ch = ident "ch"
    let vars = [a; b; c; d; e; f; g; len; ch]
    let sum =
        vars
        |> List.map HL.Var
        |> List.reduce (fun acc value -> HL.Op(IAdd W64, [acc; value]))
    let expr =
        HL.Let([s], strLit "abcdef",
            HL.Let([a], intLit 10L,
                HL.Let([b], intLit 20L,
                    HL.Let([c], intLit 30L,
                        HL.Let([d], intLit 40L,
                            HL.Let([e], intLit 50L,
                                HL.Let([f], intLit 60L,
                                    HL.Let([g], intLit 70L,
                                        HL.Let([len], builtin("fsharp_string_length_unchecked_value", [HL.Var s]),
                                            HL.Let([ch], builtin("fsharp_string_char_code_at_unchecked", [HL.Var s; intLit 3L]),
                                                sum))))))))))
    let expected = 10L + 20L + 30L + 40L + 50L + 60L + 70L + 6L + int64 (int 'd')
    requireEq "unchecked-preserve-regs" expected (runHighLang "unchecked-preserve-regs" expr)
    printfn "  [string-builtin] %-24s ok result=%d" "unchecked-preserve-regs" expected

let private testCaseConversionAfterGc () =
    let input = ident "input"
    let lower = jsValueIdent "lower"
    let upper = jsValueIdent "upper"
    let lowerExpr =
        HL.Let([input], strLit "HeLLo-WORLD",
            forceNextGc
                (HL.Let([lower], builtin("method_str_toLowerCase", [HL.Var input]),
                    eqLitValueExpr (HL.Var lower) "hello-world")))
    let lowerRun = runHighLangWithGc "tolower-after-gc" lowerExpr
    requireEq "tolower-after-gc" 1L lowerRun.Result
    requireGc "tolower-after-gc" lowerRun
    printfn "  [string-builtin] %-24s ok result=%d gc=%d" "tolower-after-gc" lowerRun.Result lowerRun.GcDelta

    let upperExpr =
        HL.Let([input], strLit "HeLLo-world",
            forceNextGc
                (HL.Let([upper], builtin("method_str_toUpperCase", [HL.Var input]),
                    eqLitValueExpr (HL.Var upper) "HELLO-WORLD")))
    let upperRun = runHighLangWithGc "toupper-after-gc" upperExpr
    requireEq "toupper-after-gc" 1L upperRun.Result
    requireGc "toupper-after-gc" upperRun
    printfn "  [string-builtin] %-24s ok result=%d gc=%d" "toupper-after-gc" upperRun.Result upperRun.GcDelta

let private htmlYardstickFixture () =
    let sb = System.Text.StringBuilder()
    sb.Append("<!doctype html><html><head><title>yardstick</title></head><body>") |> ignore
    for i in 1 .. 180 do
        sb.Append("<section class=\"card\" data-index=\"") |> ignore
        sb.Append(i) |> ignore
        sb.Append("\"><h2>Item ") |> ignore
        sb.Append(i) |> ignore
        sb.Append("</h2><p>Layout parser benchmark text ") |> ignore
        sb.Append(i) |> ignore
        sb.Append("</p><img src=\"/asset") |> ignore
        sb.Append(i) |> ignore
        sb.Append(".png\"/><ul><li>A</li><li>B</li><li>C</li></ul></section>") |> ignore
    sb.Append("<script>globalThis.documentWorldYardstick = 1;</script>") |> ignore
    sb.Append("</body></html>") |> ignore
    sb.ToString()

let private testDynamicNeedleSurvivesAllocatingStringBuiltin () =
    let input = htmlYardstickFixture()
    let start = int64 (input.IndexOf("<script>", System.StringComparison.Ordinal) + "<script>".Length)
    let expected = int64 (input.IndexOf("</script", int start, System.StringComparison.Ordinal))
    let source = ident "source"
    let needle = jsValueIdent "needle"
    let lower = jsValueIdent "lower"
    let idx = ident "idx"
    let expr =
        HL.Let([source], strLit input,
            HL.Let([needle], builtin("str_concat", [strLit "</"; strLit "script"]),
                forceNextGc
                    (HL.Let([lower], builtin("method_str_toLowerCase", [HL.Var source]),
                        HL.Let([idx], stringIndexOf (HL.Var lower) (HL.Var needle) start, HL.Var idx)))))
    let run = runHighLangWithGc "dynamic-needle-indexof-after-gc" expr
    requireEq "dynamic-needle-indexof-after-gc" expected run.Result
    requireGc "dynamic-needle-indexof-after-gc" run
    printfn "  [string-builtin] %-24s ok result=%d gc=%d" "dynamic-needle-indexof-after-gc" run.Result run.GcDelta

let private testDynamicNeedleForwardedStringCases () =
    let input = htmlYardstickFixture()
    let source = ident "source"
    let needle = jsValueIdent "needle"
    let lower = jsValueIdent "lower"

    let afterAlloc body =
        HL.Let([source], strLit input,
            HL.Let([needle], builtin("str_concat", [strLit "</"; strLit "script"]),
                forceNextGc
                    (HL.Let([lower], builtin("method_str_toLowerCase", [HL.Var source]), body))))

    let lenExpr = afterAlloc (forwardedStringLength (HL.Var needle))
    let lenRun = runHighLangWithGc "dynamic-needle-forwarded-len-after-gc" lenExpr
    requireEq "dynamic-needle-forwarded-len-after-gc" 8L lenRun.Result
    requireGc "dynamic-needle-forwarded-len-after-gc" lenRun
    printfn "  [string-builtin] %-24s ok result=%d gc=%d" "dynamic-needle-forwarded-len-after-gc" lenRun.Result lenRun.GcDelta

    let charExpr = afterAlloc (forwardedStringChar (HL.Var needle) 0L)
    let charRun = runHighLangWithGc "dynamic-needle-forwarded-char-after-gc" charExpr
    requireEq "dynamic-needle-forwarded-char-after-gc" (int64 (int '<')) charRun.Result
    requireGc "dynamic-needle-forwarded-char-after-gc" charRun
    printfn "  [string-builtin] %-24s ok result=%d gc=%d" "dynamic-needle-forwarded-char-after-gc" charRun.Result charRun.GcDelta

    let checksumExpected =
        "</script"
        |> Seq.mapi (fun i ch -> int64 (i + 1) * int64 (int ch))
        |> Seq.sum
    let checksumExpr = afterAlloc (forwardedStringChecksum (HL.Var needle) "</script")
    let checksumRun = runHighLangWithGc "dynamic-needle-forwarded-sum-after-gc" checksumExpr
    requireEq "dynamic-needle-forwarded-sum-after-gc" checksumExpected checksumRun.Result
    requireGc "dynamic-needle-forwarded-sum-after-gc" checksumRun
    printfn "  [string-builtin] %-24s ok result=%d gc=%d" "dynamic-needle-forwarded-sum-after-gc" checksumRun.Result checksumRun.GcDelta

    let eqExpr = afterAlloc (stringValueEq (HL.Var needle) (strLit "</script"))
    let eqRun = runHighLangWithGc "dynamic-needle-eq-after-gc" eqExpr
    requireEq "dynamic-needle-eq-after-gc" 1L eqRun.Result
    requireGc "dynamic-needle-eq-after-gc" eqRun
    printfn "  [string-builtin] %-24s ok result=%d gc=%d" "dynamic-needle-eq-after-gc" eqRun.Result eqRun.GcDelta

    let haystackExpr = afterAlloc (stringIndexOf (HL.Var needle) (strLit "script") 0L)
    let haystackRun = runHighLangWithGc "dynamic-needle-haystack-after-gc" haystackExpr
    requireEq "dynamic-needle-haystack-after-gc" 2L haystackRun.Result
    requireGc "dynamic-needle-haystack-after-gc" haystackRun
    printfn "  [string-builtin] %-24s ok result=%d gc=%d" "dynamic-needle-haystack-after-gc" haystackRun.Result haystackRun.GcDelta

    let searchExpr = afterAlloc (stringIndexOf (strLit "</script") (HL.Var needle) 0L)
    let searchRun = runHighLangWithGc "dynamic-needle-search-after-gc" searchExpr
    requireEq "dynamic-needle-search-after-gc" 0L searchRun.Result
    requireGc "dynamic-needle-search-after-gc" searchRun
    printfn "  [string-builtin] %-24s ok result=%d gc=%d" "dynamic-needle-search-after-gc" searchRun.Result searchRun.GcDelta

let private testIndexOfCharCases () =
    let cases =
        [ "found-first", indexOfChar "abc&def" '&' 0L, 3L
          "found-from-start", indexOfChar "alpha beta" 'a' 1L, 4L
          "not-found", indexOfChar "abcdef" '&' 0L, -1L
          "start-at-length", indexOfChar "abcdef" 'a' 6L, -1L ]
    for name, expr, expected in cases do
        requireEq name expected (runHighLang name expr)
        printfn "  [string-builtin] %-24s ok result=%d" name expected

let private testIndexOfCharPreservesLiveRegs () =
    let s = ident "s"
    let a = ident "a"
    let b = ident "b"
    let c = ident "c"
    let d = ident "d"
    let e = ident "e"
    let f = ident "f"
    let g = ident "g"
    let idx = ident "idx"
    let vars = [a; b; c; d; e; f; g; idx]
    let sum =
        vars
        |> List.map HL.Var
        |> List.reduce (fun acc value -> HL.Op(IAdd W64, [acc; value]))
    let expr =
        HL.Let([s], strLit "abc&def",
            HL.Let([a], intLit 10L,
                HL.Let([b], intLit 20L,
                    HL.Let([c], intLit 30L,
                        HL.Let([d], intLit 40L,
                            HL.Let([e], intLit 50L,
                                HL.Let([f], intLit 60L,
                                    HL.Let([g], intLit 70L,
                                        HL.Let([idx], builtin("fsharp_string_index_of_char", [HL.Var s; intLit 38L; intLit 0L]),
                                            sum)))))))))
    let expected = 10L + 20L + 30L + 40L + 50L + 60L + 70L + 3L
    requireEq "preserve-live-regs" expected (runHighLang "preserve-live-regs" expr)
    printfn "  [string-builtin] %-24s ok result=%d" "preserve-live-regs" expected

let private testEqLiteralCases () =
    let cases =
        [ "eq-lit-true", eqLit "aliceblue" "aliceblue", 1L
          "eq-lit-false-char", eqLit "aliceblue" "alicegreen", 0L
          "eq-lit-false-len", eqLit "red" "rebeccapurple", 0L
          "eq-lit-empty", eqLit "" "", 1L
          "eq-lit-value-true", eqLitValue "aliceblue" "aliceblue", 1L
          "eq-lit-value-false-char", eqLitValue "aliceblue" "alicegreen", 0L
          "eq-lit-value-false-len", eqLitValue "red" "rebeccapurple", 0L
          "eq-lit-value-empty", eqLitValue "" "", 1L
          "eq-lit-value-null", eqLitValueExpr (HL.Lit HL.LNull) "red", 0L ]
    for name, expr, expected in cases do
        requireEq name expected (runHighLang name expr)
        printfn "  [string-builtin] %-24s ok result=%d" name expected

let private testEqLiteralValuePreservesLiveRegs () =
    let s = ident "s"
    let a = ident "a"
    let b = ident "b"
    let c = ident "c"
    let d = ident "d"
    let e = ident "e"
    let f = ident "f"
    let g = ident "g"
    let eq = ident "eq"
    let vars = [a; b; c; d; e; f; g; eq]
    let sum =
        vars
        |> List.map HL.Var
        |> List.reduce (fun acc value -> HL.Op(IAdd W64, [acc; value]))
    let expr =
        HL.Let([s], strLit "blue",
            HL.Let([a], intLit 10L,
                HL.Let([b], intLit 20L,
                    HL.Let([c], intLit 30L,
                        HL.Let([d], intLit 40L,
                            HL.Let([e], intLit 50L,
                                HL.Let([f], intLit 60L,
                                    HL.Let([g], intLit 70L,
                                        HL.Let([eq], eqLitValueExpr (HL.Var s) "blue",
                                            sum)))))))))
    let expected = 10L + 20L + 30L + 40L + 50L + 60L + 70L + 1L
    requireEq "eq-lit-value-preserve-regs" expected (runHighLang "eq-lit-value-preserve-regs" expr)
    printfn "  [string-builtin] %-24s ok result=%d" "eq-lit-value-preserve-regs" expected

let private testEqLowerLiteralCases () =
    let cases =
        [ "eq-lower-lit-true-upper", eqLowerLit "URL" "url", 1L
          "eq-lower-lit-true-mixed", eqLowerLit "Url" "url", 1L
          "eq-lower-lit-false-char", eqLowerLit "urn" "url", 0L
          "eq-lower-lit-false-len", eqLowerLit "urlx" "url", 0L
          "eq-lower-lit-rgb", eqLowerLit "rgb" "url", 0L
          "eq-lower-lit-calc", eqLowerLit "calc" "url", 0L
          "eq-lower-lit-linear-gradient", eqLowerLit "linear-gradient" "url", 0L
          "eq-lower-lit-empty", eqLowerLit "" "", 1L
          "eq-lower-lit-punct", eqLowerLit "u-r" "u-r", 1L ]
    for name, expr, expected in cases do
        requireEq name expected (runHighLang name expr)
        printfn "  [string-builtin] %-24s ok result=%d" name expected

let private testPrefixSuffixCases () =
    let cases =
        [ "starts-true", startsWith "linear-gradient" "linear", 1L
          "starts-false", startsWith "radial-gradient" "linear", 0L
          "starts-empty", startsWith "calc" "", 1L
          "starts-longer", startsWith "rgb" "rgba", 0L
          "ends-true", endsWith "calc(1px)" ")", 1L
          "ends-false", endsWith "calc(1px)" "px", 0L
          "ends-empty", endsWith "calc" "", 1L
          "ends-longer", endsWith "rgb" "xrgb", 0L ]
    for name, expr, expected in cases do
        requireEq name expected (runHighLang name expr)
        printfn "  [string-builtin] %-24s ok result=%d" name expected

let private testPrefixSuffixLiteralCases () =
    let cases =
        [ "starts-lit-true", startsWithLit "linear-gradient" "linear", 1L
          "starts-lit-false", startsWithLit "radial-gradient" "linear", 0L
          "starts-lit-empty", startsWithLit "calc" "", 1L
          "starts-lit-longer", startsWithLit "rgb" "rgba", 0L
          "ends-lit-true", endsWithLit "calc(1px)" ")", 1L
          "ends-lit-false", endsWithLit "calc(1px)" "px", 0L
          "ends-lit-empty", endsWithLit "calc" "", 1L
          "ends-lit-longer", endsWithLit "rgb" "xrgb", 0L ]
    for name, expr, expected in cases do
        requireEq name expected (runHighLang name expr)
        printfn "  [string-builtin] %-24s ok result=%d" name expected

let private testPrefixSuffixLowerLiteralCases () =
    let cases =
        [ "starts-lower-lit-upper", startsWithLowerLit "RGB(255,0,0)" "rgb(", 1L
          "starts-lower-lit-mixed", startsWithLowerLit "rGbA(0,0,0,1)" "rgba(", 1L
          "starts-lower-lit-false", startsWithLowerLit "hsl(0,0%,0%)" "rgb(", 0L
          "starts-lower-lit-empty", startsWithLowerLit "calc" "", 1L
          "ends-lower-lit-upper", endsWithLowerLit "12PX" "px", 1L
          "ends-lower-lit-mixed", endsWithLowerLit "rotate(90DEG)" "deg)", 1L
          "ends-lower-lit-false", endsWithLowerLit "12em" "px", 0L
          "ends-lower-lit-empty", endsWithLowerLit "calc" "", 1L ]
    for name, expr, expected in cases do
        requireEq name expected (runHighLang name expr)
        printfn "  [string-builtin] %-24s ok result=%d" name expected

let private testPrefixSuffixPreservesLiveRegs () =
    let s = ident "s"
    let p = ident "p"
    let q = ident "q"
    let a = ident "a"
    let b = ident "b"
    let c = ident "c"
    let d = ident "d"
    let e = ident "e"
    let f = ident "f"
    let g = ident "g"
    let starts = ident "starts"
    let ends = ident "ends"
    let vars = [a; b; c; d; e; f; g; starts; ends]
    let sum =
        vars
        |> List.map HL.Var
        |> List.reduce (fun acc value -> HL.Op(IAdd W64, [acc; value]))
    let expr =
        HL.Let([s], strLit "linear-gradient",
            HL.Let([p], strLit "linear",
                HL.Let([q], strLit "gradient",
                    HL.Let([a], intLit 10L,
                        HL.Let([b], intLit 20L,
                            HL.Let([c], intLit 30L,
                                HL.Let([d], intLit 40L,
                                    HL.Let([e], intLit 50L,
                                        HL.Let([f], intLit 60L,
                                            HL.Let([g], intLit 70L,
                                                HL.Let([starts], builtin("fsharp_string_starts_with", [HL.Var s; HL.Var p]),
                                                    HL.Let([ends], builtin("fsharp_string_ends_with", [HL.Var s; HL.Var q]),
                                                        sum))))))))))))
    let expected = 10L + 20L + 30L + 40L + 50L + 60L + 70L + 1L + 1L
    requireEq "preserve-prefix-suffix-regs" expected (runHighLang "preserve-prefix-suffix-regs" expr)
    printfn "  [string-builtin] %-24s ok result=%d" "preserve-prefix-suffix-regs" expected

let private testSplitRemoveEmptyCases () =
    let makeCase name text sep expectedParts =
        let arr = ident (name + "_arr")
        let partChecks =
            expectedParts
            |> List.mapi (fun i expected -> stringValueEq (arrGet (HL.Var arr) (int64 i)) (strLit expected))
        let score =
            (arrLen (HL.Var arr)) :: partChecks
            |> List.reduce (fun acc value -> HL.Op(IAdd W64, [acc; value]))
        let expr = HL.Let([arr], splitRemoveEmpty text sep, score)
        let expected = int64 expectedParts.Length * 2L
        name, expr, expected
    let cases =
        [ makeCase "split-nonempty-basic" "left top" " " ["left"; "top"]
          makeCase "split-nonempty-repeated" "  a  b " " " ["a"; "b"]
          makeCase "split-nonempty-none" "center" " " ["center"]
          makeCase "split-nonempty-empty" "" " " []
          makeCase "split-nonempty-empty-sep" "abc" "" ["a"; "b"; "c"] ]
    for name, expr, expected in cases do
        requireEq name expected (runHighLang name expr)
        printfn "  [string-builtin] %-24s ok result=%d" name expected

let private expectStringValue name expected expr =
    requireEq name 1L (runHighLang name (stringValueEq expr (strLit expected)))
    printfn "  [string-builtin] %-24s ok value=%s" name expected

let private expectRawValue name expected expr =
    requireEq name expected (runHighLang name expr)
    printfn "  [string-builtin] %-24s ok result=%d" name expected

let private testFSharpScalarToStringCases () =
    expectStringValue "fsharp-int-string-zero" "0" (valueBuiltin("fsharp_int64_to_string", [intLit 0L]))
    expectStringValue "fsharp-int-string-pos" "123456789" (valueBuiltin("fsharp_int64_to_string", [intLit 123456789L]))
    expectStringValue "fsharp-int-string-neg" "-42" (valueBuiltin("fsharp_int64_to_string", [intLit -42L]))
    expectStringValue "fsharp-int-string-min" "-9223372036854775808" (valueBuiltin("fsharp_int64_to_string", [intLit System.Int64.MinValue]))
    expectStringValue "fsharp-char-string" "A" (valueBuiltin("fsharp_char_to_string", [intLit 65L]))

let private testFSharpIntegerParseOkCases () =
    expectRawValue "fsharp-int-parse-max-ok" 1L (builtin("fsharp_int64_parse_ok_raw", [strLit "9223372036854775807"]))
    expectRawValue "fsharp-int-parse-min-ok" 1L (builtin("fsharp_int64_parse_ok_raw", [strLit "-9223372036854775808"]))
    expectRawValue "fsharp-int-parse-pos-overflow" 0L (builtin("fsharp_int64_parse_ok_raw", [strLit "9223372036854775808"]))
    expectRawValue "fsharp-int-parse-neg-overflow" 0L (builtin("fsharp_int64_parse_ok_raw", [strLit "-9223372036854775809"]))
    expectRawValue "fsharp-int-parse-hex-max-ok" 1L (builtin("fsharp_int64_parse_radix_ok_raw", [strLit "7fffffffffffffff"; intLit 16L]))
    expectRawValue "fsharp-int-parse-hex-min-ok" 1L (builtin("fsharp_int64_parse_radix_ok_raw", [strLit "-8000000000000000"; intLit 16L]))
    expectRawValue "fsharp-int-parse-hex-overflow" 0L (builtin("fsharp_int64_parse_radix_ok_raw", [strLit "8000000000000000"; intLit 16L]))
    expectRawValue "fsharp-uint-parse-max-ok" 1L (builtin("fsharp_uint64_parse_ok_raw", [strLit "18446744073709551615"]))
    expectRawValue "fsharp-uint-parse-overflow" 0L (builtin("fsharp_uint64_parse_ok_raw", [strLit "18446744073709551616"]))
    expectRawValue "fsharp-uint-parse-neg" 0L (builtin("fsharp_uint64_parse_ok_raw", [strLit "-1"]))
    expectRawValue "fsharp-uint-parse-hex-max-ok" 1L (builtin("fsharp_uint64_parse_radix_ok_raw", [strLit "ffffffffffffffff"; intLit 16L]))
    expectRawValue "fsharp-uint-parse-hex-overflow" 0L (builtin("fsharp_uint64_parse_radix_ok_raw", [strLit "10000000000000000"; intLit 16L]))
    expectRawValue "fsharp-float-parse-nan-ok" 1L (builtin("fsharp_float_parse_ok_raw", [strLit "NaN"]))
    expectRawValue "fsharp-float-parse-inf-ok" 1L (builtin("fsharp_float_parse_ok_raw", [strLit "-Infinity"]))
    expectRawValue "fsharp-float-parse-exp-ok" 1L (builtin("fsharp_float_parse_ok_raw", [strLit "1.25e+2"]))
    expectRawValue "fsharp-float-parse-bad" 0L (builtin("fsharp_float_parse_ok_raw", [strLit "not-a-number"]))
    expectRawValue "fsharp-float-parse-bad-exp" 0L (builtin("fsharp_float_parse_ok_raw", [strLit "1e"]))

let private testFSharpScalarToStringAfterGc () =
    let name = "fsharp-int-string-after-gc"
    let s = ident "fsharp_string_result"
    let expr =
        HL.Let(
            [s],
            forceNextGc (valueBuiltin("fsharp_int64_to_string", [intLit 987654321L])),
            stringValueEq (HL.Var s) (strLit "987654321"))
    let run = runHighLangWithGc name expr
    requireEq name 1L run.Result
    requireGc name run
    printfn "  [string-builtin] %-24s ok result=%d gc=%d" name run.Result run.GcDelta

let private testFSharpStringBuilderToStringCases () =
    let builderExpr =
        HL.JsNewArray [
            smi (int64 (int 'a'))
            strLit "bc"
            smi (int64 (int 'd')) ]
    expectStringValue
        "fsharp-string-builder-mixed"
        "abcd"
        (valueBuiltin("fsharp_string_builder_to_string", [builderExpr]))
    expectStringValue
        "fsharp-string-builder-empty"
        ""
        (valueBuiltin("fsharp_string_builder_to_string", [HL.JsNewArray []]))

let private testFSharpStringBuilderToStringAfterGc () =
    let name = "fsharp-string-builder-after-gc"
    let builder = ident "fsharp_string_builder"
    let result = ident "fsharp_string_builder_result"
    let expr =
        HL.Let(
            [builder],
            HL.JsNewArray [
                smi (int64 (int 'a'))
                strLit "bc"
                smi (int64 (int 'd')) ],
            forceNextGc
                (HL.Let(
                    [result],
                    valueBuiltin("fsharp_string_builder_to_string", [HL.Var builder]),
                    stringValueEq (HL.Var result) (strLit "abcd"))))
    let run = runHighLangWithGc name expr
    requireEq name 1L run.Result
    requireGc name run
    printfn "  [string-builtin] %-24s ok result=%d gc=%d" name run.Result run.GcDelta

let runAll () =
    printfn ""
    printfn "=========================================="
    printfn "  LowCodeGen String Builtin Tests"
    printfn "=========================================="
    testCharPredicateCases ()
    testUncheckedLengthAndCharCases ()
    testUncheckedStringPreservesLiveRegs ()
    testCaseConversionAfterGc ()
    testDynamicNeedleForwardedStringCases ()
    testDynamicNeedleSurvivesAllocatingStringBuiltin ()
    testIndexOfCharCases ()
    testIndexOfCharPreservesLiveRegs ()
    testEqLiteralCases ()
    testEqLiteralValuePreservesLiveRegs ()
    testEqLowerLiteralCases ()
    testPrefixSuffixCases ()
    testPrefixSuffixLiteralCases ()
    testPrefixSuffixLowerLiteralCases ()
    testPrefixSuffixPreservesLiveRegs ()
    testSplitRemoveEmptyCases ()
    testFSharpScalarToStringCases ()
    testFSharpIntegerParseOkCases ()
    testFSharpScalarToStringAfterGc ()
    testFSharpStringBuilderToStringCases ()
    testFSharpStringBuilderToStringAfterGc ()
    printfn "  STRING BUILTINS: ALL TESTS PASSED!"
    0
