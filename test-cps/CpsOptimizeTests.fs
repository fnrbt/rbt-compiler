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
      Dse = false
      Sink = false
      WholeProgram = false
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

let private testBasicAaAndStoreToLoadForwarding () =
    let p1, p2, a, b, v1, v2, out =
        Js.IR.Ident.genStated "p1" ValueKind.RawAddr, Js.IR.Ident.genStated "p2" ValueKind.RawAddr,
        Js.IR.Ident.genStated "a" ValueKind.RawAddr, Js.IR.Ident.genStated "b" ValueKind.Int,
        Js.IR.Ident.genStated "v1" ValueKind.Int, Js.IR.Ident.genStated "v2" ValueKind.Int,
        Js.IR.Ident.genStated "out" ValueKind.Int
    // 1. Fresh AllocBytes(16) store at +0, non-aliasing store at +8, load at +0 -> forwards 42L!
    let expr1 =
        CpsLetPrim(a, CpsSemanticBuiltin { Domain = Js.IR.SemanticDomains.RuntimeSemantics; Name = "AllocBytes" }, [CpsConst 16L],
            CpsLetPrim(p1, CpsOp(IAdd W64), [CpsVar a; CpsConst 0L],
                CpsLetPrim(p2, CpsOp(IAdd W64), [CpsVar a; CpsConst 8L],
                    CpsStore(W64, CpsVar p1, CpsConst 42L,
                        CpsStore(W64, CpsVar p2, CpsConst 99L,
                            CpsLetLoad(v1, W64, LoadKind.stated ValueKind.Int, CpsVar p1,
                                CpsLetLoad(v2, W64, LoadKind.stated ValueKind.Int, CpsVar p2,
                                    CpsLetPrim(out, CpsOp(IAdd W64), [CpsVar v1; CpsVar v2],
                                        CpsHalt(CpsVar out)))))))))
    let res1, gs1 = Js.IR.CpsPasses.sccpGvnPass { Functions = []; Main = expr1 }
    // 2. AllocBox -> LoadBox forwards init; second AllocBytes clears MemGvn (GC safety!)
    let bx, lb1, lb2, alc2 =
        Js.IR.Ident.genStated "bx" ValueKind.Ref, Js.IR.Ident.genStated "lb1" ValueKind.Int,
        Js.IR.Ident.genStated "lb2" ValueKind.Int, Js.IR.Ident.genStated "alc2" ValueKind.RawAddr
    let expr2 =
        CpsLetAllocBox(bx, CpsConst 77L,
            CpsLetLoadBox(lb1, CpsVar bx,
                CpsLetPrim(alc2, CpsSemanticBuiltin { Domain = Js.IR.SemanticDomains.RuntimeSemantics; Name = "AllocBytes" }, [CpsConst 16L],
                    CpsLetLoadBox(lb2, CpsVar bx,
                        CpsHalt(CpsVar lb2)))))
    let _, gs2 = Js.IR.CpsPasses.sccpGvnPass { Functions = []; Main = expr2 }
    expect (sprintf "BasicAA + store-to-load forwarding (fwd1=%d const1=%d fwd2=%d)" gs1.MemForwarded gs1.ConstantsFolded gs2.MemForwarded)
        (gs1.MemForwarded = 2L && gs1.ConstantsFolded >= 1L && gs2.MemForwarded = 1L
         && (match Js.IR.CpsOptimize.verifyCpsProgram true res1 with Ok () -> true | Error _ -> false))

let private testBackwardDse () =
    let p, q, x, ld =
        Js.IR.Ident.genStated "p" ValueKind.RawAddr, Js.IR.Ident.genStated "q" ValueKind.RawAddr,
        Js.IR.Ident.genStated "x" ValueKind.Int, Js.IR.Ident.genStated "ld" ValueKind.Int
    // Overwritten store dropped; store read before overwrite kept.
    let exprDrop =
        CpsStore(W64, CpsVar p, CpsConst 1L,
            CpsStore(W64, CpsVar p, CpsConst 2L,
                CpsHalt(CpsConst 0L)))
    let resDrop, dsDrop = Js.IR.CpsPasses.dsePass { Functions = [ { Name = Js.IR.Ident.gen "dse_fn"; Params = [p; q; x]; Conv = FunConv.plain; Body = exprDrop } ]; Main = CpsHalt(CpsConst 0L) }
    let exprKeep =
        CpsStore(W64, CpsVar p, CpsConst 1L,
            CpsLetLoad(ld, W64, LoadKind.stated ValueKind.Int, CpsVar q,
                CpsStore(W64, CpsVar p, CpsConst 2L,
                    CpsHalt(CpsVar ld))))
    let _, dsKeep = Js.IR.CpsPasses.dsePass { Functions = []; Main = exprKeep }
    // Diamond: both arms overwrite p -> preceding store dropped!
    let exprDiam =
        CpsStore(W64, CpsVar p, CpsConst 1L,
            CpsIfRawBool(CpsVar x,
                CpsStore(W64, CpsVar p, CpsConst 2L, CpsHalt(CpsConst 2L)),
                CpsStore(W64, CpsVar p, CpsConst 3L, CpsHalt(CpsConst 3L))))
    let _, dsDiam = Js.IR.CpsPasses.dsePass { Functions = []; Main = exprDiam }
    // Guard barrier preserves store observable on deopt.
    let exprGuard =
        CpsStore(W64, CpsVar p, CpsConst 1L,
            CpsGuard(CpsVar x, 1, [CpsVar p],
                CpsStore(W64, CpsVar p, CpsConst 2L, CpsHalt(CpsConst 0L))))
    let _, dsGuard = Js.IR.CpsPasses.dsePass { Functions = []; Main = exprGuard }
    expect (sprintf "Backward DSE (drop=%d keep=%d diam=%d guard=%d)" dsDrop.StoresRemoved dsKeep.StoresRemoved dsDiam.StoresRemoved dsGuard.StoresRemoved)
        (dsDrop.StoresRemoved = 1L && dsKeep.StoresRemoved = 0L && dsDiam.StoresRemoved = 1L && dsGuard.StoresRemoved = 0L
         && (match Js.IR.CpsOptimize.verifyCpsProgram true resDrop with Ok () -> true | Error _ -> false))

let private testInstCombineDeep () =
    let x, t1, t2, t3, t4, t5, t6, t7, w, m, eq, sh1, sh2 =
        Js.IR.Ident.genStated "x" ValueKind.Int, Js.IR.Ident.genStated "t1" ValueKind.Int,
        Js.IR.Ident.genStated "t2" ValueKind.Int, Js.IR.Ident.genStated "t3" ValueKind.Int,
        Js.IR.Ident.genStated "t4" ValueKind.Int, Js.IR.Ident.genStated "t5" ValueKind.Int,
        Js.IR.Ident.genStated "t6" ValueKind.Int, Js.IR.Ident.genStated "t7" ValueKind.Int,
        Js.IR.Ident.genStated "w" ValueKind.RawAddr, Js.IR.Ident.genStated "m" ValueKind.Int,
        Js.IR.Ident.genStated "eq" ValueKind.Int, Js.IR.Ident.genStated "sh1" ValueKind.Int,
        Js.IR.Ident.genStated "sh2" ValueKind.Int
    // (x + 3) + 5 -> x + 8; x * 8 -> x << 3; ((x << 2) << 3) -> x << 5;
    // (w32_load & 0xFFFFFFFF) -> w32_load; ((x & 7) == 8) -> 0; FloatAdd(1.5, 2.5) -> 4.0
    let f1 = System.BitConverter.DoubleToInt64Bits 1.5
    let f2 = System.BitConverter.DoubleToInt64Bits 2.5
    let fExpected = System.BitConverter.DoubleToInt64Bits 4.0
    let expr =
        CpsLetPrim(t1, CpsOp(IAdd W64), [CpsVar x; CpsConst 3L],
            CpsLetPrim(t2, CpsOp(IAdd W64), [CpsVar t1; CpsConst 5L],
                CpsLetPrim(t3, CpsOp(IMul W64), [CpsVar x; CpsConst 8L],
                    CpsLetPrim(sh1, CpsOp(IShl W64), [CpsVar x; CpsConst 2L],
                        CpsLetPrim(sh2, CpsOp(IShl W64), [CpsVar sh1; CpsConst 3L],
                            CpsLetLoad(t4, W32, LoadKind.stated ValueKind.Int, CpsVar w,
                                CpsLetPrim(t5, CpsOp(IAnd W64), [CpsVar t4; CpsConst 0xFFFFFFFFL],
                                    CpsLetPrim(m, CpsOp(IAnd W64), [CpsVar x; CpsConst 7L],
                                        CpsLetPrim(eq, CpsOp(ICmp(W64, Eq)), [CpsVar m; CpsConst 8L],
                                            CpsLetPrim(t6, CpsIntrinsic FloatAdd, [CpsConst f1; CpsConst f2],
                                                CpsLetPrim(t7, CpsOp(IAdd W64), [CpsVar t5; CpsVar eq],
                                                    CpsHalt(CpsVar t6))))))))))))
    let res, gs = Js.IR.CpsPasses.sccpGvnPass { Functions = []; Main = expr }
    let hasConst target e =
        let mutable ok = false
        let rec walk = function
            | CpsHalt (CpsConst c) when c = target -> ok <- true
            | CpsLetVal(_, _, b) | CpsLetPrim(_, _, _, b) | CpsLetLoad(_, _, _, _, b) -> walk b
            | _ -> ()
        walk e
        ok
    expect (sprintf "InstCombine deep (simp=%d const=%d floatFold=%b)" gs.ExprsSimplified gs.ConstantsFolded (hasConst fExpected res.Main))
        (gs.ExprsSimplified >= 5L && gs.ConstantsFolded >= 1L && hasConst fExpected res.Main)

let private testGuardedPreheaderLicm () =
    let n, ptr, kLoop, i, acc, c, inv, acc2, i2 =
        Js.IR.Ident.genStated "n" ValueKind.Int, Js.IR.Ident.genStated "ptr" ValueKind.RawAddr,
        Js.IR.Ident.genStated "kLoop" ValueKind.Int, Js.IR.Ident.genStated "i" ValueKind.Int,
        Js.IR.Ident.genStated "acc" ValueKind.Int, Js.IR.Ident.genStated "c" ValueKind.Int,
        Js.IR.Ident.genStated "inv" ValueKind.Int, Js.IR.Ident.genStated "acc2" ValueKind.Int,
        Js.IR.Ident.genStated "i2" ValueKind.Int
    let expr =
        CpsLetCont(kLoop, [i; acc], OneShot,
            CpsLetPrim(c, CpsOp(ICmp(W64, Lt)), [CpsVar i; CpsVar n],
                CpsIfRawBool(CpsVar c,
                    CpsLetLoad(inv, W64, LoadKind.stated ValueKind.Int, CpsVar ptr,
                        CpsLetPrim(acc2, CpsOp(IAdd W64), [CpsVar acc; CpsVar inv],
                            CpsLetPrim(i2, CpsOp(IAdd W64), [CpsVar i; CpsConst 1L],
                                CpsAppCont(kLoop, [CpsVar i2; CpsVar acc2])))),
                    CpsHalt(CpsVar acc))),
            CpsAppCont(kLoop, [CpsConst 0L; CpsConst 0L]))
    let prog = { Functions = [ { Name = Js.IR.Ident.gen "gp_test"; Params = [n; ptr]; Conv = FunConv.plain; Body = expr } ]; Main = CpsHalt(CpsConst 0L) }
    let opt, ls = Js.IR.CpsPasses.licmPass prog
    let verifyOk = match Js.IR.CpsOptimize.verifyCpsProgram true opt with Ok () -> true | Error _ -> false
    // Ensure load sits INSIDE a CpsIfRawBool (0-iteration safe!) and hoisted count >= 1
    let loadGuardedByIf =
        let rec findIf = function
            | CpsIfRawBool (_, thn, _) ->
                let rec hasLoad = function
                    | CpsLetLoad _ -> true
                    | CpsLetVal (_, _, b) | CpsLetPrim (_, _, _, b) | CpsGuard (_, _, _, b) -> hasLoad b
                    | _ -> false
                hasLoad thn
            | CpsLetCont (_, _, _, _, b) | CpsLetVal (_, _, b) | CpsLetPrim (_, _, _, b) -> findIf b
            | _ -> false
        findIf opt.Functions.Head.Body
    expect (sprintf "Guarded-preheader LICM (hoisted=%d guarded=%b verify=%b)" ls.Hoisted loadGuardedByIf verifyOk)
        (ls.Hoisted >= 1L && loadGuardedByIf && verifyOk)

let private testDominatedGuardEliminationAndRangeAnalysis () =
    let obj, i, n =
        Js.IR.Ident.genStated "obj" ValueKind.Value,
        Js.IR.Ident.genStated "i" ValueKind.Int,
        Js.IR.Ident.genStated "n" ValueKind.Int
    let nn1, m1, h1, ok1 =
        Js.IR.Ident.genStated "nn1" ValueKind.Int, Js.IR.Ident.genStated "m1" ValueKind.Int,
        Js.IR.Ident.genStated "h1" ValueKind.Int, Js.IR.Ident.genStated "ok1" ValueKind.Int
    let nn2, m2, h2, ok2 =
        Js.IR.Ident.genStated "nn2" ValueKind.Int, Js.IR.Ident.genStated "m2" ValueKind.Int,
        Js.IR.Ident.genStated "h2" ValueKind.Int, Js.IR.Ident.genStated "ok2" ValueKind.Int
    let ge0, lt1000, inRng, ip1, ltU =
        Js.IR.Ident.genStated "ge0" ValueKind.Int, Js.IR.Ident.genStated "lt1000" ValueKind.Int,
        Js.IR.Ident.genStated "inRng" ValueKind.Int, Js.IR.Ident.genStated "ip1" ValueKind.Int,
        Js.IR.Ident.genStated "ltU" ValueKind.Int
    let ovf = Js.IR.Ident.genStated "ovf" ValueKind.Int
    let site = 77
    // 1) Duplicate isNonNull && isHeap check on the same obj -> second check folds away
    let dupGuardExpr =
        CpsLetPrim(nn1, CpsOp(ICmp(W64, Ne)), [CpsVar obj; CpsConst 0L],
            CpsLetPrim(m1, CpsOp(IAnd W64), [CpsVar obj; CpsConst 7L],
                CpsLetPrim(h1, CpsOp(ICmp(W64, Eq)), [CpsVar m1; CpsConst 0L],
                    CpsLetPrim(ok1, CpsOp(IAnd W64), [CpsVar nn1; CpsVar h1],
                        CpsGuard(CpsVar ok1, site, [CpsVar obj],
                            CpsLetPrim(nn2, CpsOp(ICmp(W64, Ne)), [CpsVar obj; CpsConst 0L],
                                CpsLetPrim(m2, CpsOp(IAnd W64), [CpsVar obj; CpsConst 7L],
                                    CpsLetPrim(h2, CpsOp(ICmp(W64, Eq)), [CpsVar m2; CpsConst 0L],
                                        CpsLetPrim(ok2, CpsOp(IAnd W64), [CpsVar nn2; CpsVar h2],
                                            CpsGuard(CpsVar ok2, site, [CpsVar obj],
                                                CpsHalt(CpsVar obj)))))))))))
    let dupOpt, dupStats = Js.IR.CpsPasses.sccpGvnPass { Functions = [ { Name = Js.IR.Ident.gen "dup_g"; Params = [obj]; Conv = FunConv.plain; Body = dupGuardExpr } ]; Main = CpsHalt(CpsConst 0L) }
    let rec countGuards = function
        | CpsGuard(_, _, _, b) -> 1 + countGuards b
        | CpsLetPrim(_, _, _, b) | CpsLetVal(_, _, b) -> countGuards b
        | _ -> 0
    let dupGuardsLeft = countGuards dupOpt.Functions.Head.Body
    let dupVerify = match Js.IR.CpsOptimize.verifyCpsProgram true dupOpt with Ok () -> true | Error _ -> false

    // 2) Range analysis: 0 <= i < 1000 -> i <u 1000 folds to 1, and i + 1 Smi overflow check folds away
    let rangeExpr =
        CpsLetPrim(ge0, CpsOp(ICmp(W64, Ge)), [CpsVar i; CpsConst 0L],
            CpsLetPrim(lt1000, CpsOp(ICmp(W64, Lt)), [CpsVar i; CpsConst 1000L],
                CpsLetPrim(inRng, CpsOp(IAnd W64), [CpsVar ge0; CpsVar lt1000],
                    CpsGuard(CpsVar inRng, site, [CpsVar i],
                        CpsLetPrim(ip1, CpsOp(IAdd W64), [CpsVar i; CpsConst 1L],
                            CpsLetPrim(ovf, CpsOp(ICmp(W64, Le)), [CpsVar ip1; CpsConst 268435455L],
                                CpsGuard(CpsVar ovf, site, [CpsVar i],
                                    CpsLetPrim(ltU, CpsOp(ICmpU(W64, Lt)), [CpsVar i; CpsConst 1000L],
                                        CpsGuard(CpsVar ltU, site, [CpsVar i],
                                            CpsHalt(CpsVar ip1))))))))))
    let rngOpt, rngStats = Js.IR.CpsPasses.sccpGvnPass { Functions = [ { Name = Js.IR.Ident.gen "rng_g"; Params = [i; n]; Conv = FunConv.plain; Body = rangeExpr } ]; Main = CpsHalt(CpsConst 0L) }
    let rngGuardsLeft = countGuards rngOpt.Functions.Head.Body
    let rngVerify = match Js.IR.CpsOptimize.verifyCpsProgram true rngOpt with Ok () -> true | Error _ -> false

    expect (sprintf "Dominated guards & range analysis (dupGuards=%d dupFold=%d dupBce=%d dupV=%b | rngGuards=%d rngConst=%d rngBce=%d rngV=%b)"
                dupGuardsLeft dupStats.BranchesFolded dupStats.BceFolded dupVerify
                rngGuardsLeft rngStats.ConstantsFolded rngStats.BceFolded rngVerify)
        (dupGuardsLeft = 1 && dupVerify && rngGuardsLeft = 1 && rngVerify)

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
      testDeepInlineSite
      testBasicAaAndStoreToLoadForwarding
      testBackwardDse
      testInstCombineDeep
      testGuardedPreheaderLicm
      testDominatedGuardEliminationAndRangeAnalysis ]
    |> List.sumBy (fun test -> test ())
