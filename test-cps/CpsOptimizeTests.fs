module TestCps.CpsOptimizeTests

open Js.IR.CpsConvert
open Js.IR.CpsOptimize
open Js.IR.Ident
open Js.IR.Types

let private expect label condition =
    if condition then
        printfn "  PASS: %s" label
        0
    else
        printfn "  FAIL: %s" label
        1

let private cleanupOnlyOptions =
    { AdminContinuations = false
      ForwardContinuations = false
      InlineSingleUseContinuations = false
      InlineSmallMultiUseContinuations = false
      PruneContinuationParams = false
      Cleanup = true
      FoldConstantBranches = true
      PurePrimitiveDce = false
      RemoveUnusedContinuations = false
      ContifyFunctions = false
      InlineFunctions = false
      DropDeadFunctions = false
      CommuteContinuations = false
      FoldConstructors = false
      GvnSccp = false
      Licm = false
      Lsr = false
      Sink = false
      VerifyAfterEveryPass = true
      MaxIterations = 1
      MaxInlineNodes = 80L
      MaxMultiInlineNodes = 1L
      MaxMultiInlineTotalNodes = 24L
      MaxMultiInlineUses = 8 }

let private optimizeMain main =
    let program = { Functions = []; Main = main }
    let optimized, stats = optimizeProgramWithOptions cleanupOnlyOptions program
    optimized.Main, stats

let private intHalt n =
    CpsHalt(CpsConst n)

let private testConstantIfFoldsOnlyJsBoolLiterals () =
    let jsFalse, jsFalseStats =
        optimizeMain (CpsIfTaggedBool(CpsConst Tag.False, intHalt 10L, intHalt 20L))
    let jsTrue, jsTrueStats =
        optimizeMain (CpsIfTaggedBool(CpsConst Tag.True, intHalt 10L, intHalt 20L))
    let rawFalse, rawFalseStats =
        optimizeMain (CpsIfTaggedBool(CpsConst 0L, intHalt 10L, intHalt 20L))
    let rawTrue, rawTrueStats =
        optimizeMain (CpsIfTaggedBool(CpsConst 1L, intHalt 10L, intHalt 20L))

    expect
        "CPS JS-bool If folding is limited to tagged JS booleans"
        (jsFalse = intHalt 20L
         && jsTrue = intHalt 10L
         && rawFalse = CpsIfTaggedBool(CpsConst 0L, intHalt 10L, intHalt 20L)
         && rawTrue = CpsIfTaggedBool(CpsConst 1L, intHalt 10L, intHalt 20L)
         && jsFalseStats.BranchesFolded = 1L
         && jsTrueStats.BranchesFolded = 1L
         && rawFalseStats.BranchesFolded = 0L
         && rawTrueStats.BranchesFolded = 0L)

let private testConstantRawBoolIfFoldsOnlyCanonicalLiterals () =
    let rawFalse, rawFalseStats =
        optimizeMain (CpsIfRawBool(CpsConst 0L, intHalt 10L, intHalt 20L))
    let rawTrue, rawTrueStats =
        optimizeMain (CpsIfRawBool(CpsConst 1L, intHalt 10L, intHalt 20L))
    let nonCanonical, nonCanonicalStats =
        optimizeMain (CpsIfRawBool(CpsConst 4L, intHalt 10L, intHalt 20L))

    expect
        "CPS raw-bool If folding is limited to canonical 0/1 booleans"
        (rawFalse = intHalt 20L
         && rawTrue = intHalt 10L
         && nonCanonical = CpsIfRawBool(CpsConst 4L, intHalt 10L, intHalt 20L)
         && rawFalseStats.BranchesFolded = 1L
         && rawTrueStats.BranchesFolded = 1L
         && nonCanonicalStats.BranchesFolded = 0L)

let private testCleanupCollapsesAliasChains () =
    let y = src "y"
    let x = src "x"
    let z = src "z"
    let optimized, stats =
        optimizeMain (
            CpsLetVal(
                x,
                CpsVar y,
                CpsLetVal(
                    z,
                    CpsVar x,
                    CpsHalt(CpsVar z))))

    expect
        "CPS cleanup collapses alias chains in one pass"
        (optimized = CpsHalt(CpsVar y)
         && stats.LetBindingsRemoved = 2L)

let private testCleanupRespectsBinderShadowing () =
    let y = src "y"
    let x = src "x"
    let optimized, stats =
        optimizeMain (
            CpsLetVal(
                x,
                CpsVar y,
                CpsLetVal(
                    x,
                    CpsConst 7L,
                    CpsHalt(CpsVar x))))

    expect
        "CPS cleanup respects binder shadowing"
        (optimized = CpsLetVal(x, CpsConst 7L, CpsHalt(CpsVar x))
         && stats.LetBindingsRemoved = 1L)

let private testDemandCascade () =
    let a, b, c = src "a", src "b", src "c"
    let compute op =
        let tree =
            CpsLetVal(a, CpsConst 7L,
                CpsLetPrim(b, CpsOp (IAdd W64), [CpsVar a; CpsConst 1L],
                    CpsLetPrim(c, CpsOp op, [CpsVar b; CpsConst 0L],
                        CpsIfRawBool(CpsConst 0L, CpsHalt(CpsVar c), intHalt 3L))))
        let result, _ = optimizeProgramWithOptions { cleanupOnlyOptions with PurePrimitiveDce = true } { Functions = []; Main = tree }
        result.Main
    expect "One cleanup eliminates the unused dependency chain but retains a trapping operand and its inputs"
        (compute (IMul W64) = intHalt 3L &&
         match compute (IDiv W64) with
         | CpsLetVal(_, _, CpsLetPrim(_, _, _, CpsLetPrim(_, CpsOp (IDiv W64), _, CpsHalt(CpsConst 3L)))) -> true
         | _ -> false)

let private testRecursiveArguments () =
    let k, flag, x, unused = src "loop", src "flag", src "x", src "unused"
    let entry = CpsAppCont(k, [CpsConst 1L; CpsVar(src "start"); CpsVar(src "seed")])
    let recur value = CpsAppCont(k, [value; CpsVar(src "next"); CpsVar unused])
    let loop kind back =
        let body =
            CpsIfRawBool(CpsVar flag,
                CpsIfRawBool(CpsVar x, back, CpsHalt(CpsVar x)), intHalt 99L)
        CpsLetCont(k, [flag; x; unused], kind, body, entry)
    let run expr =
        let result, _ =
            optimizeProgramWithOptions { cleanupOnlyOptions with PruneContinuationParams = true }
                { Functions = []; Main = expr }
        result.Main
    let expected =
        CpsLetCont(k, [x], OneShot,
            CpsIfRawBool(CpsVar x, CpsAppCont(k, [CpsVar(src "next")]), CpsHalt(CpsVar x)),
            CpsAppCont(k, [CpsVar(src "start")]))
    let keepsFlag back =
        match run (loop OneShot back) with
        | CpsLetCont(_, [p; q], _, CpsIfRawBool(CpsVar f, _, _), CpsAppCont(_, [CpsConst 1L; _])) ->
            p = flag && q = x && f = flag
        | _ -> false
    let same = recur (CpsVar flag)
    let escaping = loop Escaping same
    expect "Recursive CPS drops forwarded-only parameters and folds invariant entry facts"
        (run (loop OneShot same) = expected && run (loop OneShot (recur (CpsConst 1L))) = expected)
    + expect "Recursive CPS respects changed, shadowed and escaping arguments"
        (keepsFlag (CpsIfRawBool(CpsVar x, same, recur (CpsConst 0L)))
         && keepsFlag (CpsLetVal(flag, CpsConst 0L, same))
         && run escaping = escaping)

let private testDeepSelfUseAfterShadowedBranch () =
    let k, p, x = src "again", src "parameter", src "tmp"
    // Shadowing in the first arm must not hide the recursive call in its sibling.
    let mutable recur = CpsAppCont(k, [CpsVar p])
    for _ in 1..2048 do recur <- CpsLetVal(x, CpsConst 1L, recur)
    let enter = CpsLetVal(p, CpsConst 42L, CpsAppCont(k, [CpsVar p]))
    let first = CpsLetVal(k, CpsConst 0L, CpsHalt(CpsVar k))
    let expr = CpsLetCont(k, [p], OneShot, CpsIfRawBool(CpsVar p, first, recur), enter)
    let result, _ = optimizeExpr expr
    expect "Deep recursion remains bound after shadowing in another arm"
        (match result with CpsLetCont(bound, _, _, _, _) -> bound = k | _ -> false)

let private deepGuard = CpsVar(src "guard")
let private otherArm = intHalt -1L

let private nestBranches leaf =
    let mutable term = leaf
    for _ in 1..24000 do term <- CpsIfRawBool(deepGuard, term, otherArm)
    term

let private hasDeepLeaf predicate expr =
    let rec check n term =
        match term with
        | CpsIfRawBool(cond, thn, els) when n > 0 && cond = deepGuard && obj.ReferenceEquals(els, otherArm) ->
            check (n - 1) thn
        | _ -> n = 0 && predicate term
    check 24000 expr

let private allPasses =
    { cleanupOnlyOptions with
        AdminContinuations = true; ForwardContinuations = true
        InlineSingleUseContinuations = true; InlineSmallMultiUseContinuations = true
        PruneContinuationParams = true; RemoveUnusedContinuations = true; PurePrimitiveDce = true }

let private testDeepUnchangedProgram () =
    let program = { Functions = []; Main = nestBranches (intHalt 17L) }
    let result, _ = optimizeProgramWithOptions allPasses program
    expect "All CPS passes retain a deep program with no rewrite candidates"
        (obj.ReferenceEquals(result, program))

let private testDeepAdminCascade () =
    let k, inner, p = src "outer", src "inner", src "p"
    let entry = CpsLetVal(p, CpsConst 42L, CpsAppCont(inner, [CpsVar p]))
    let expose = CpsLetCont(inner, [p], OneShot, CpsAppCont(k, [CpsVar p]), entry)
    let cascade = CpsLetCont(k, [p], OneShot, CpsHalt(CpsVar p), expose)
    let handler h = { Name = src "handler"; Conv = FunConv.plain; Params = []; Body = h }
    let region h = CpsTry(intHalt 1L, [2, [], CpsLetRec([handler h], intHalt 3L)], Some(intHalt 4L))
    let result, removed = optimizeExpr (nestBranches (region cascade))
    expect "Deep administrative rewrites expose parents and retain handler and function order"
        (removed = 2L && hasDeepLeaf ((=) (region (CpsLetVal(p, CpsConst 42L, CpsHalt(CpsVar p))))) result)

let private testDeepInlineSite () =
    let k, p = src "k", src "p"
    let expr = CpsLetCont(k, [p], OneShot, CpsHalt(CpsVar p), nestBranches (CpsAppCont(k, [CpsConst 99L])))
    let result, stats = optimizeProgramWithOptions allPasses { Functions = []; Main = expr }
    expect "Single-use continuation beta-reduces at a deep call site"
        (stats.ContinuationsInlined = 1L && stats.ContinuationBetaSubstitutions = 1L
         && hasDeepLeaf ((=) (intHalt 99L)) result.Main)

let runAll () =
    printfn ""
    printfn "=========================================="
    printfn "  CPS Optimize Tests"
    printfn "=========================================="
    [ testConstantIfFoldsOnlyJsBoolLiterals
      testConstantRawBoolIfFoldsOnlyCanonicalLiterals
      testCleanupCollapsesAliasChains
      testCleanupRespectsBinderShadowing
      testDemandCascade
      testRecursiveArguments
      testDeepSelfUseAfterShadowedBranch
      testDeepUnchangedProgram
      testDeepAdminCascade
      testDeepInlineSite ]
    |> List.sumBy (fun test -> test ())
