/// Wave 3 — Functional CPS / Linear-CPS Powerhouse Unit & Multi-Arch CodeGen Tests
///
/// Covers:
/// 1. Real Affine / Single-Use & Escape Analysis in Linearity.fs + structural soundness verifier
///    (positive + negative escaping-closure/escaping-tuple/mutated-record/corrupted-annotation cases).
/// 2. CPS IR structural verifier (scoping, arity, unbound cont/value rejection).
/// 3. Kennedy-style Functional CPS passes:
///    - Fluet-Weeks Contification (CpsProgram.Functions Case A & B + CpsLetRec)
///    - Non-recursive CPS function beta-inlining
///    - Commuting conversions + constructor/projection/tag fusion (0 heap ctors on Option/tuple!)
///    - Mutable record soundness guard
/// 4. Worker/Wrapper unboxing in FSharpLinearPasses (positive unbox + negative escaping guard).
/// 5. Non-escaping stack allocation (`LowIR.LetStackAlloc`) & read-only box forwarding
///    (zero heap allocation, passes no-heap checks, executes natively).
/// 6. General Tail-Call Optimization (`LowIR.TailCall` + mutual recursion 1,000,000 calls in O(1) stack).
/// 7. Decision-tree & pure-PIC jump-table switch lowering (`LowIR.Switch`) across x86_64, ARM64, and PPC64-BE
///    (0 relocs in AotSymbolic PIC mode + native x86_64 execution of 32-case dense & 16-case sparse switches).
module TestCps.Wave3LinearCpsTests

open System
open System.Collections.Generic
open Js.IR
open Js.IR.Types
open Js.IR.CompileTarget
open Js.IR.Ident
open Js.IR.CpsConvert
open Js.IR.CpsOptimize
open Js.IR.Linearity
open Js.IR.SemanticDomains

module Low = Js.IR.LowIR
module LCG = Js.IR.LowCodeGen

let private expect label condition =
    if condition then
        printfn "  PASS: %s" label
        0
    else
        printfn "  FAIL: %s" label
        1

let private fsharpCpsBuiltin name =
    CpsSemanticBuiltin { Domain = FSharpSemantics; Name = name }

let private fsharpLBuiltin name =
    LSemanticBuiltin { Domain = FSharpSemantics; Name = name }

let private smi (n: int64) = (n <<< 3) ||| 1L

let private genI name = Ident.genStated name ValueKind.Int
let private genR name = Ident.genStated name ValueKind.Ref
let private genV name = Ident.genStated name ValueKind.Value
let private genK name = Ident.gen name

let private countCpsNodes (pred: CpsExpr -> bool) (expr: CpsExpr) =
    let mutable n = 0
    let st = Stack<CpsExpr>()
    st.Push expr
    while st.Count > 0 do
        let node = st.Pop()
        if pred node then n <- n + 1
        match node with
        | CpsLetVal(_, _, b) | CpsLetPrim(_, _, _, b) | CpsLetLoad(_, _, _, _, b) | CpsStore(_, _, _, b)
        | CpsLetAllocBox(_, _, b) | CpsLetLoadBox(_, _, b) | CpsStoreBox(_, _, b)
        | CpsLetMakeClosure(_, _, _, b) | CpsLetEnvGet(_, _, b)
        | CpsLetJsPropGet(_, _, _, b) | CpsJsPropSet(_, _, _, b)
        | CpsLetJsPropGetDyn(_, _, _, b) | CpsJsPropSetDyn(_, _, _, b)
        | CpsLetJsNewArray(_, _, b) | CpsLetFuncAddr(_, _, b) | CpsLetICGet(_, _, _, _, b)
        | CpsPushCatch(_, b) | CpsPopCatch b | CpsGuard(_, _, _, b) -> st.Push b
        | CpsLetCont(_, _, _, cb, b) -> st.Push b; st.Push cb
        | CpsIfTaggedBool(_, t, e) | CpsIfRawBool(_, t, e) -> st.Push e; st.Push t
        | CpsTry(b, cs, ca) ->
            ca |> Option.iter st.Push
            for _, _, h in cs do st.Push h
            st.Push b
        | CpsLetRec(fs, b) ->
            st.Push b
            for f in fs do st.Push f.Body
        | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _ | CpsAppJsFunIndirect _
        | CpsAppJsClosure _ | CpsAppInternalClosure _ | CpsAppCont _ | CpsThrow _ | CpsTransfer _ | CpsHalt _ -> ()
    n

let private countLowNodes (pred: Low.Expr -> bool) (expr: Low.Expr) =
    let mutable n = 0
    let st = Stack<Low.Expr>()
    st.Push expr
    while st.Count > 0 do
        let node = st.Pop()
        if pred node then n <- n + 1
        match node with
        | Low.LetAtom(_, _, b) | Low.LetPrim(_, _, _, b) | Low.LetLoad(_, _, _, b) | Low.Store(_, _, _, b)
        | Low.LetPtrAdd(_, _, _, b) | Low.LetHeapLoad(_, _, _, _, b) | Low.HeapStore(_, _, _, _, b)
        | Low.LetAllocPtr(_, b) | Low.SetAllocPtr(_, b) | Low.LetStackAlloc(_, _, b)
        | Low.LetArgCount(_, b) | Low.LetArgsBase(_, b) | Low.LetJsNewArray(_, _, b)
        | Low.LetHeapRecord(_, _, _, b) | Low.LetICGet(_, _, _, _, b) | Low.LetICSet(_, _, _, _, _, _, _, b)
        | Low.Call(_, _, _, b) | Low.CallIndirect(_, _, _, b) | Low.CallDirect(_, _, _, b)
        | Low.JsCall(_, _, _, _, b) | Low.JsCallIndirect(_, _, _, _, b)
        | Low.Label(_, b) | Low.PushCatch(_, b) | Low.PopCatch b | Low.LetFuncAddr(_, _, b) ->
            st.Push b
        | Low.CaseTaggedBool(_, t, e) | Low.CaseRawBool(_, t, e) -> st.Push e; st.Push t
        | Low.Switch(_, _, cases, def) ->
            st.Push def
            for _, b in cases do st.Push b
        | Low.MultiLabel labels ->
            for _, _, b in labels do st.Push b
        | Low.PushCatchFrame(_, _, b, h) -> st.Push h; st.Push b
        | Low.Loop(_, _, _, b, cont) -> st.Push cont; st.Push b
        | Low.Goto _ | Low.GotoArgs _ | Low.Return _ | Low.Throw _ | Low.ThrowWithUnwind _ | Low.TailCall _ | Low.TailJump _ -> ()
    n

let private fullWave3CpsOptions =
    { AdminContinuations = true
      ForwardContinuations = true
      InlineSingleUseContinuations = true
      InlineSmallMultiUseContinuations = true
      PruneContinuationParams = true
      Cleanup = true
      FoldConstantBranches = true
      PurePrimitiveDce = true
      RemoveUnusedContinuations = true
      ContifyFunctions = true
      InlineFunctions = true
      DropDeadFunctions = true
      CommuteContinuations = true
      FoldConstructors = true
      GvnSccp = true
      Licm = true
      Lsr = true
      Dse = true
      Sink = true
      WholeProgram = false
      VerifyAfterEveryPass = true
      MaxIterations = 8
      MaxInlineNodes = 80L
      MaxMultiInlineNodes = 1L
      MaxMultiInlineTotalNodes = 24L
      MaxMultiInlineUses = 8 }

// ============================================================================
// 1. Linearity & Escape Analysis Soundness Tests
// ============================================================================

let private testLinearityMultiplicityAndEscape () =
    let dead = genI "dead"
    let once = genI "once"
    let twice = genI "twice"
    let tupLocal = genR "tupLocal"
    let tupCont = genR "tupCont"
    let tupEsc = genR "tupEsc"
    let clo = genR "clo"
    let bxRo = genR "bxRo"
    let bxMut = genR "bxMut"
    let f0 = genI "f0"
    let f1 = genI "f1"
    let vRo = genI "vRo"
    let vMut = genI "vMut"
    let s1 = genI "s1"
    let s2 = genI "s2"
    let k = genK "k"
    let kp = genR "kp"
    let kf = genI "kf"
    let res = genI "res"
    let fnEsc = genI "fnEsc"

    let expr =
        LLetVal(dead, LConst 99L,
        LLetVal(once, LConst 10L,
        LLetVal(twice, LConst 20L,
        LLetPrim(tupLocal, fsharpLBuiltin "fsharp_tuple_new:2", [LVar once; LVar twice],
        LLetPrim(f0, fsharpLBuiltin "fsharp_private_immutable_field_get", [LVar tupLocal; LConst 0L],
        LLetPrim(f1, fsharpLBuiltin "fsharp_private_immutable_field_get", [LVar tupLocal; LConst 1L],
        LLetAllocBox(bxRo, LVar f0,
        LLetLoadBox(vRo, LVar bxRo,
        LLetAllocBox(bxMut, LVar f1,
        LStoreBox(LVar bxMut, LVar twice,
        LLetLoadBox(vMut, LVar bxMut,
        LLetPrim(tupEsc, fsharpLBuiltin "fsharp_tuple_new:2", [LConst 1L; LConst 2L],
        LLetMakeClosure(clo, fnEsc, [LVar tupEsc],
        LLetCont(k, [kp], Linearity.OneShot,
            LLetPrim(kf, fsharpLBuiltin "fsharp_private_immutable_field_get", [LVar kp; LConst 0L],
            LLetPrim(s1, LOp(IAdd W64), [LVar vRo; LVar vMut],
            LLetPrim(s2, LOp(IAdd W64), [LVar s1; LVar kf],
            LCall(res, fnEsc, [LVar clo; LVar s2],
            LHalt(LVar res))))),
            LLetPrim(tupCont, fsharpLBuiltin "fsharp_tuple_new:2", [LConst 3L; LConst 4L],
            LAppCont(k, [LVar tupCont]))))))))))))))))

    let analysis = Linearity.analyzeExpr [] expr
    let verifyOk =
        match Linearity.verifyAnalysis [] expr analysis with
        | Ok () -> true
        | Error errs ->
            printfn "  verifyAnalysis errors: %A" errs
            false

    let getInfo id = analysis.Bindings.[id]
    let checks =
        verifyOk
        && (getInfo dead).Uses = Zero
        && (getInfo once).Uses = One
        && (getInfo twice).Uses = Many
        && (getInfo tupLocal).Escape = EscapeState.LocalNonEscaping
        && (getInfo tupLocal).IsReadOnly
        && (getInfo bxRo).Escape = EscapeState.LocalNonEscaping
        && (getInfo bxRo).IsReadOnly
        && (getInfo bxMut).Escape = EscapeState.LocalNonEscaping
        && not (getInfo bxMut).IsReadOnly
        && (getInfo tupCont).Escape = EscapeState.ContOnly
        && (getInfo tupEsc).Escape = EscapeState.Escaping
        && (getInfo clo).Escape = EscapeState.Escaping

    // Negative verifier test: corrupt tupEsc to LocalNonEscaping -> verifyAnalysis MUST reject!
    let corruptedBindings = Dictionary<Ident, BindingInfo>(analysis.Bindings)
    corruptedBindings.[tupEsc] <- { corruptedBindings.[tupEsc] with Escape = EscapeState.LocalNonEscaping }
    let badAnalysis1 = { analysis with Bindings = corruptedBindings }
    let rejectedBadEscape =
        match Linearity.verifyAnalysis [] expr badAnalysis1 with
        | Error (_ :: _) -> true
        | _ -> false

    // Negative verifier test: corrupt `twice` to UsageMultiplicity.One -> verifyAnalysis MUST reject!
    let corruptedBindings2 = Dictionary<Ident, BindingInfo>(analysis.Bindings)
    corruptedBindings2.[twice] <- { corruptedBindings2.[twice] with Uses = One }
    let badAnalysis2 = { analysis with Bindings = corruptedBindings2 }
    let rejectedBadUse =
        match Linearity.verifyAnalysis [] expr badAnalysis2 with
        | Error (_ :: _) -> true
        | _ -> false

    let ok = checks && rejectedBadEscape && rejectedBadUse
    if not ok then
        printfn "  [diag-lin] verifyOk=%b dead=%A once=%A twice=%A tupLocal=(%A,%b) bxRo=(%A,%b) bxMut=(%A,%b) tupCont=%A tupEsc=%A clo=%A rejEsc=%b rejUse=%b"
            verifyOk (getInfo dead).Uses (getInfo once).Uses (getInfo twice).Uses
            (getInfo tupLocal).Escape (getInfo tupLocal).IsReadOnly
            (getInfo bxRo).Escape (getInfo bxRo).IsReadOnly
            (getInfo bxMut).Escape (getInfo bxMut).IsReadOnly
            (getInfo tupCont).Escape (getInfo tupEsc).Escape (getInfo clo).Escape
            rejectedBadEscape rejectedBadUse
    expect "Linearity.analyzeExpr exact Zero/One/Many + LocalNonEscaping/ContOnly/Escaping + verifier soundness" ok

let private testInterproceduralEscapeSoundness () =
    let fLocal = genI "fLocal"
    let fEsc = genI "fEsc"
    let p1 = genR "p1"
    let p2 = genR "p2"
    let r1 = genI "r1"
    let t1 = genR "t1"
    let t2 = genR "t2"
    let call1 = genI "call1"
    let call2 = genR "call2"
    let prog : LProgram =
        { Functions =
            [ { Name = fLocal; Params = [p1]; Conv = FunConv.plain
                Body = LLetPrim(r1, fsharpLBuiltin "fsharp_private_immutable_field_get", [LVar p1; LConst 0L], LHalt(LVar r1)) }
              { Name = fEsc; Params = [p2]; Conv = FunConv.plain
                Body = LHalt(LVar p2) } ]
          Main =
            LLetPrim(t1, fsharpLBuiltin "fsharp_tuple_new:2", [LConst 11L; LConst 22L],
            LCall(call1, fLocal, [LVar t1],
            LLetPrim(t2, fsharpLBuiltin "fsharp_tuple_new:2", [LVar call1; LConst 33L],
            LCall(call2, fEsc, [LVar t2],
            LHalt(LVar call2))))) }
    let pa = Linearity.analyzeProgram prog
    let verOk =
        match Linearity.verifyProgramAnalysis prog pa with
        | Ok () -> true
        | Error errs ->
            printfn "  verifyProgramAnalysis errors: %A" errs
            false
    let t1Info = pa.Main.Bindings.[t1]
    let t2Info = pa.Main.Bindings.[t2]
    expect "Linearity.analyzeProgram interprocedural summary distinguishes non-escaping vs escaping callee params"
        (verOk
         && pa.ParamEscapes.[fLocal].[0] = EscapeState.LocalNonEscaping
         && pa.ParamEscapes.[fEsc].[0] = EscapeState.Escaping
         && t1Info.Escape = EscapeState.LocalNonEscaping
         && t2Info.Escape = EscapeState.Escaping)

// ============================================================================
// 2. CPS IR Verifier Tests
// ============================================================================

let private testCpsIrVerifier () =
    let k = genK "k"
    let p = genI "p"
    let unboundK = genK "unboundK"
    let unboundV = genI "unboundV"

    let goodProg : CpsProgram =
        { Functions = []
          Main = CpsLetCont(k, [p], CpsConvert.OneShot, CpsHalt(CpsVar p), CpsAppCont(k, [CpsConst 42L])) }
    let badArity : CpsProgram =
        { Functions = []
          Main = CpsLetCont(k, [p], CpsConvert.OneShot, CpsHalt(CpsVar p), CpsAppCont(k, [CpsConst 1L; CpsConst 2L])) }
    let badCont : CpsProgram =
        { Functions = []
          Main = CpsAppCont(unboundK, [CpsConst 1L]) }
    let badVar : CpsProgram =
        { Functions = []
          Main = CpsHalt(CpsVar unboundV) }

    expect "CpsOptimize.verifyCpsProgram accepts valid IR and rejects arity mismatch / unbound cont / unbound var"
        ((verifyCpsProgram true goodProg).IsOk
         && (verifyCpsProgram true badArity).IsError
         && (verifyCpsProgram true badCont).IsError
         && (verifyCpsProgram true badVar).IsError)

// ============================================================================
// 3. Kennedy-Style Functional CPS Passes (Contification, Commuting, Ctor Fusion)
// ============================================================================

let private testCpsContificationAndBetaInlining () =
    // Case A: tail-recursive sumLoop(n, acc) in prog.Functions called from Main -> contified into CpsLetCont!
    let loopFn = genI "sumLoop"
    let n = genI "n"
    let acc = genI "acc"
    let cond = genI "cond"
    let n1 = genI "n1"
    let acc1 = genI "acc1"
    let kSelf = genK "kSelf"
    let rSelf = genI "rSelf"
    let kMain = genK "kMain"
    let rMain = genI "rMain"

    let progCaseA : CpsProgram =
        { Functions =
            [ { Name = loopFn; Params = [n; acc]; Conv = FunConv.plain
                Body =
                    CpsLetPrim(cond, CpsOp(ICmp(W64, Le)), [CpsVar n; CpsConst 0L],
                    CpsIfRawBool(CpsVar cond,
                        CpsHalt(CpsVar acc),
                        CpsLetPrim(n1, CpsOp(ISub W64), [CpsVar n; CpsConst 1L],
                        CpsLetPrim(acc1, CpsOp(IAdd W64), [CpsVar acc; CpsVar n],
                        CpsLetCont(kSelf, [rSelf], CpsConvert.OneShot, CpsHalt(CpsVar rSelf),
                        CpsAppFun(loopFn, [CpsVar n1; CpsVar acc1], kSelf)))))) } ]
          Main =
            CpsLetCont(kMain, [rMain], CpsConvert.OneShot, CpsHalt(CpsVar rMain),
            CpsAppFun(loopFn, [CpsConst 100L; CpsConst 0L], kMain)) }

    let optA, statsA = optimizeProgramWithOptions fullWave3CpsOptions progCaseA
    let appFunsLeftA = countCpsNodes (function CpsAppFun _ -> true | _ -> false) optA.Main
    let letContsA = countCpsNodes (function CpsLetCont _ -> true | _ -> false) optA.Main

    // Case B: recursive helper called from two branches sharing a single OneShot continuation `kJoin`!
    let loopFnB = genI "loopB"
    let kJoin = genK "kJoin"
    let jRes = genI "jRes"
    let jOut = genI "jOut"
    let flag = genI "flag"
    let progCaseB : CpsProgram =
        { Functions =
            [ { Name = loopFnB; Params = [n; acc]; Conv = FunConv.plain
                Body =
                    CpsLetPrim(cond, CpsOp(ICmp(W64, Le)), [CpsVar n; CpsConst 0L],
                    CpsIfRawBool(CpsVar cond,
                        CpsHalt(CpsVar acc),
                        CpsLetPrim(n1, CpsOp(ISub W64), [CpsVar n; CpsConst 1L],
                        CpsLetPrim(acc1, CpsOp(IAdd W64), [CpsVar acc; CpsVar n],
                        CpsLetCont(kSelf, [rSelf], CpsConvert.OneShot, CpsHalt(CpsVar rSelf),
                        CpsAppFun(loopFnB, [CpsVar n1; CpsVar acc1], kSelf)))))) } ]
          Main =
            CpsLetVal(flag, CpsConst 1L,
            CpsLetCont(kJoin, [jRes], CpsConvert.OneShot,
                CpsLetPrim(jOut, CpsOp(IAdd W64), [CpsVar jRes; CpsConst 7L], CpsHalt(CpsVar jOut)),
                CpsIfRawBool(CpsVar flag,
                    CpsAppFun(loopFnB, [CpsConst 10L; CpsConst 0L], kJoin),
                    CpsAppFun(loopFnB, [CpsConst 20L; CpsConst 0L], kJoin)))) }

    let optB, statsB = optimizeProgramWithOptions fullWave3CpsOptions progCaseB
    let appFunsLeftB = countCpsNodes (function CpsAppFun _ -> true | _ -> false) optB.Main

    // Local CpsLetRec contification test
    let localRecFn = genI "localRec"
    let progLetRec : CpsProgram =
        { Functions = []
          Main =
            CpsLetRec(
                [ { Name = localRecFn; Params = [n; acc]; Conv = FunConv.plain
                    Body =
                        CpsLetPrim(cond, CpsOp(ICmp(W64, Le)), [CpsVar n; CpsConst 0L],
                        CpsIfRawBool(CpsVar cond,
                            CpsHalt(CpsVar acc),
                            CpsLetPrim(n1, CpsOp(ISub W64), [CpsVar n; CpsConst 1L],
                            CpsLetPrim(acc1, CpsOp(IAdd W64), [CpsVar acc; CpsVar n],
                            CpsLetCont(kSelf, [rSelf], CpsConvert.OneShot, CpsHalt(CpsVar rSelf),
                            CpsAppFun(localRecFn, [CpsVar n1; CpsVar acc1], kSelf)))))) } ],
                CpsLetCont(kMain, [rMain], CpsConvert.OneShot, CpsHalt(CpsVar rMain),
                CpsAppFun(localRecFn, [CpsConst 50L; CpsConst 0L], kMain))) }
    let optRec, statsRec = optimizeProgramWithOptions fullWave3CpsOptions progLetRec
    let letRecLeft = countCpsNodes (function CpsLetRec _ -> true | _ -> false) optRec.Main

    expect "Fluet-Weeks Contification turns Case A, Case B, and CpsLetRec recursive functions into CpsLetCont loops"
        (statsA.FunctionsContified = 1L && appFunsLeftA = 0 && letContsA >= 1 && optA.Functions.IsEmpty
         && statsB.FunctionsContified = 1L && appFunsLeftB = 0
         && statsRec.FunctionsContified = 1L && letRecLeft = 0)

let private testCommutingConversionAndCtorFusion () =
    // match (if cond then Some x else None) with Some v -> v + 1 | None -> 0
    // Must commute `kMatch` into both branches, fold tag & field gets, fold constant tag checks,
    // and eliminate ALL Option heap allocations (0 ctors, 0 tag checks, 0 field gets)!
    let fn = genI "optPipeline"
    let cond = genI "cond"
    let x = genI "x"
    let kMatch = genK "kMatch"
    let optParam = genR "optParam"
    let tag = genI "tag"
    let isSome = genI "isSome"
    let payload = genI "payload"
    let plus1 = genI "plus1"
    let someBox = genR "someBox"
    let noneBox = genR "noneBox"

    let prog : CpsProgram =
        { Functions =
            [ { Name = fn; Params = [cond; x]; Conv = FunConv.plain
                Body =
                    CpsLetCont(kMatch, [optParam], CpsConvert.OneShot,
                        CpsLetPrim(tag, fsharpCpsBuiltin "fsharp_private_union_tag", [CpsVar optParam],
                        CpsLetPrim(isSome, CpsOp(ICmp(W64, Eq)), [CpsVar tag; CpsConst (smi 1L)],
                        CpsIfRawBool(CpsVar isSome,
                            CpsLetPrim(payload, fsharpCpsBuiltin "fsharp_private_immutable_field_get", [CpsVar optParam; CpsConst 1L],
                            CpsLetPrim(plus1, CpsOp(IAdd W64), [CpsVar payload; CpsConst 1L],
                            CpsHalt(CpsVar plus1))),
                            CpsHalt(CpsConst 0L)))),
                        CpsIfRawBool(CpsVar cond,
                            CpsLetPrim(someBox, fsharpCpsBuiltin "fsharp_union_new:__FSharpOption:Some:gc=0", [CpsConst (smi 1L); CpsVar x],
                            CpsAppCont(kMatch, [CpsVar someBox])),
                            CpsLetPrim(noneBox, fsharpCpsBuiltin "fsharp_union_new:__FSharpOption:None:gc=0", [CpsConst (smi 0L)],
                            CpsAppCont(kMatch, [CpsVar noneBox])))) } ]
          Main = CpsHalt(CpsConst 0L) }

    let opt, stats = optimizeProgramWithOptions { fullWave3CpsOptions with DropDeadFunctions = false } prog
    let fnBody = opt.Functions.Head.Body
    let ctorsLeft = countCpsNodes (function CpsLetPrim(_, CpsSemanticBuiltin sb, _, _) when sb.Name.StartsWith("fsharp_union_new:") -> true | _ -> false) fnBody
    let tagsLeft = countCpsNodes (function CpsLetPrim(_, CpsSemanticBuiltin sb, _, _) when sb.Name = "fsharp_private_union_tag" -> true | _ -> false) fnBody
    let getsLeft = countCpsNodes (function CpsLetPrim(_, CpsSemanticBuiltin sb, _, _) when sb.Name = "fsharp_private_immutable_field_get" -> true | _ -> false) fnBody

    // Mutable record soundness check: record field mutated via fsharp_private_field_set_raw MUST NOT fold!
    let recVar = genR "recVar"
    let ignored = genI "ignored"
    let readVal = genI "readVal"
    let mutRecProg : CpsProgram =
        { Functions = []
          Main =
            CpsLetPrim(recVar, fsharpCpsBuiltin "fsharp_record_new:MutCell:gc=0", [CpsConst 10L],
            CpsLetPrim(ignored, fsharpCpsBuiltin "fsharp_private_field_set_raw", [CpsVar recVar; CpsConst 0L; CpsConst 42L],
            CpsLetPrim(readVal, fsharpCpsBuiltin "fsharp_private_immutable_field_get_raw", [CpsVar recVar; CpsConst 0L],
            CpsHalt(CpsVar readVal)))) }
    let optMut, _ = optimizeProgramWithOptions fullWave3CpsOptions mutRecProg
    let mutReadLeft = countCpsNodes (function CpsLetPrim(_, CpsSemanticBuiltin sb, _, _) when sb.Name = "fsharp_private_immutable_field_get_raw" -> true | _ -> false) optMut.Main

    // Regression 1: mutable record wrapped in an immutable tuple and passed to a call MUST NOT fold!
    let recWrap = genR "recWrap"
    let pairVar = genR "pairVar"
    let mutatePairFn = genI "mutate_pair"
    let kAfterCall = genI "kAfterCall"
    let callIgnored = genI "callIgnored"
    let wrapRead = genI "wrapRead"
    let mutWrapProg : CpsProgram =
        { Functions = []
          Main =
            CpsLetPrim(recWrap, fsharpCpsBuiltin "fsharp_record_new:MutBox:gc=0", [CpsConst 10L],
            CpsLetPrim(pairVar, fsharpCpsBuiltin "fsharp_tuple_new:gc=1", [CpsVar recWrap; CpsConst 0L],
            CpsLetCont(kAfterCall, [callIgnored], CpsConvert.OneShot,
                CpsLetPrim(wrapRead, fsharpCpsBuiltin "fsharp_compact_field_get", [CpsVar recWrap; CpsConst 0L],
                CpsHalt(CpsVar wrapRead)),
                CpsAppFun(mutatePairFn, [CpsVar pairVar], kAfterCall)))) }
    let optMutWrap, _ = optimizeProgramWithOptions fullWave3CpsOptions mutWrapProg
    let mutWrapReadLeft = countCpsNodes (function CpsLetPrim(_, CpsSemanticBuiltin sb, _, _) when sb.Name = "fsharp_compact_field_get" -> true | _ -> false) optMutWrap.Main

    // Regression 2: mutable record aliased and mutated in a CpsLetCont visited before its alias binding MUST NOT fold!
    let recAlias = genR "recAlias"
    let aliasVar = genR "aliasVar"
    let kMut = genI "kMut"
    let aliasSetRes = genI "aliasSetRes"
    let aliasRead = genI "aliasRead"
    let mutAliasProg : CpsProgram =
        { Functions = []
          Main =
            CpsLetPrim(recAlias, fsharpCpsBuiltin "fsharp_record_new:MutBox:gc=0", [CpsConst 10L],
            CpsLetCont(kMut, [], CpsConvert.OneShot,
                CpsLetPrim(aliasSetRes, fsharpCpsBuiltin "fsharp_private_field_set_unchecked", [CpsVar aliasVar; CpsConst 0L; CpsConst 99L],
                CpsLetPrim(aliasRead, fsharpCpsBuiltin "fsharp_compact_field_get", [CpsVar recAlias; CpsConst 0L],
                CpsHalt(CpsVar aliasRead))),
                CpsLetVal(aliasVar, CpsVar recAlias,
                CpsAppCont(kMut, [])))) }
    let optMutAlias, _ = optimizeProgramWithOptions fullWave3CpsOptions mutAliasProg
    let mutAliasReadLeft = countCpsNodes (function CpsLetPrim(_, CpsSemanticBuiltin sb, _, _) when sb.Name = "fsharp_compact_field_get" -> true | _ -> false) optMutAlias.Main

    let ok =
        stats.CommutingConversions >= 1L
        && stats.ConstructorsFolded >= 2L
        && ctorsLeft = 0 && tagsLeft = 0 && getsLeft = 0
        && mutReadLeft = 1
        && mutWrapReadLeft = 1
        && mutAliasReadLeft = 1
    if not ok then
        printfn "  [diag-commute] commute=%d folded=%d ctors=%d tags=%d gets=%d mutRead=%d mutWrap=%d mutAlias=%d"
            stats.CommutingConversions stats.ConstructorsFolded ctorsLeft tagsLeft getsLeft mutReadLeft mutWrapReadLeft mutAliasReadLeft
    expect "Commuting conversion + ctor fusion eliminates 100% of Option allocs/tags/gets while keeping mutable records sound" ok

// ============================================================================
// 4. Worker/Wrapper Unboxing Tests
// ============================================================================

let private testWorkerWrapperUnboxing () =
    let prevWw = System.Environment.GetEnvironmentVariable("JS_LINEAR_WORKER_WRAPPER")
    System.Environment.SetEnvironmentVariable("JS_LINEAR_WORKER_WRAPPER", "1")
    try
    let wwPass =
        Js.FSharpBackend.LinearPasses.programPasses
        |> List.find (fun p -> p.Name = "fsharp-worker-wrapper-unboxing")

    // Positive: non-escaping tuple parameter `p` unpacked at call sites -> worker created & calls unboxed!
    let addPair = genI "addPair"
    let p = genR "p"
    let a = genI "a"
    let b = genI "b"
    let sum = genI "sum"
    let tup1 = genR "tup1"
    let tup2 = genR "tup2"
    let r1 = genI "r1"
    let r2 = genI "r2"
    let tot = genI "tot"
    let progPos : LProgram =
        { Functions =
            [ { Name = addPair; Params = [p]; Conv = FunConv.plain
                Body =
                    LLetPrim(a, fsharpLBuiltin "fsharp_private_immutable_field_get", [LVar p; LConst 0L],
                    LLetPrim(b, fsharpLBuiltin "fsharp_private_immutable_field_get", [LVar p; LConst 1L],
                    LLetPrim(sum, LOp(IAdd W64), [LVar a; LVar b],
                    LHalt(LVar sum)))) } ]
          Main =
            LLetPrim(tup1, fsharpLBuiltin "fsharp_tuple_new:2", [LConst 10L; LConst 20L],
            LCall(r1, addPair, [LVar tup1],
            LLetPrim(tup2, fsharpLBuiltin "fsharp_tuple_new:2", [LConst 30L; LConst 40L],
            LCall(r2, addPair, [LVar tup2],
            LLetPrim(tot, LOp(IAdd W64), [LVar r1; LVar r2],
            LHalt(LVar tot)))))) }

    let outPos = wwPass.Run progPos
    let statsPos = Js.FSharpBackend.LinearPasses.lastWorkerWrapperStats
    let workerExists = outPos.Functions |> List.exists (fun f -> f.Params.Length = 2)

    // Negative: escaping tuple parameter returned by callee -> MUST NOT unbox!
    let idPair = genI "idPair"
    let pEsc = genR "pEsc"
    let tupEsc = genR "tupEsc"
    let rEsc = genR "rEsc"
    let progNeg : LProgram =
        { Functions =
            [ { Name = idPair; Params = [pEsc]; Conv = FunConv.plain
                Body = LHalt(LVar pEsc) } ]
          Main =
            LLetPrim(tupEsc, fsharpLBuiltin "fsharp_tuple_new:2", [LConst 1L; LConst 2L],
            LCall(rEsc, idPair, [LVar tupEsc],
            LHalt(LVar rEsc))) }
    let _ = wwPass.Run progNeg
    let statsNeg = Js.FSharpBackend.LinearPasses.lastWorkerWrapperStats

    expect "Worker/Wrapper unboxes non-escaping tuple params into scalar worker args and preserves escaping params"
        (statsPos.WorkersCreated >= 1L && statsPos.CallSitesUnboxed = 2L && statsPos.ParamsUnboxed >= 1L && workerExists
         && statsNeg.WorkersCreated = 0L)
    finally
        System.Environment.SetEnvironmentVariable("JS_LINEAR_WORKER_WRAPPER", prevWw)

// ============================================================================
// 5. Non-Escaping Stack Allocation (LetStackAlloc) & Read-Only Box Forwarding
// ============================================================================

let private testNonEscapingStackAllocAndRoBox () =
    let bxMut = genR "bxMut"
    let bxRo = genR "bxRo"
    let v1 = genI "v1"
    let v2 = genI "v2"
    let v3 = genI "v3"
    let res = genI "res"
    let lprog : LProgram =
        { Functions = []
          Main =
            LLetAllocBox(bxRo, LConst 100L,
            LLetAllocBox(bxMut, LConst 10L,
            LLetLoadBox(v1, LVar bxMut,
            LLetPrim(v2, LOp(IAdd W64), [LVar v1; LConst 32L],
            LStoreBox(LVar bxMut, LVar v2,
            LLetLoadBox(v3, LVar bxMut,
            LLetLoadBox(res, LVar bxRo,
            LLetPrim(v1, LOp(IAdd W64), [LVar v3; LVar res],
            LHalt(LVar v1))))))))) }

    let low = Js.IR.LowerToLowIR.lowerProgram lprog false false
    let stackAllocsInLow = countLowNodes (function Low.LetStackAlloc _ -> true | _ -> false) low.Main
    let heapAllocsInLow = countLowNodes (function Low.LetAllocPtr _ -> true | _ -> false) low.Main
    let noAllocPass = Js.IR.IrVerify.noAllocationPass "no-alloc-stack-test" BuiltinRegistry.empty (fun name -> name = "<main>") false
    let noAllocOk = (noAllocPass.Verify low).IsEmpty

    let savedVerify = LCG.postRaVerifyEnabled
    LCG.postRaVerifyEnabled <- true
    LCG.resetWave3CodegenDiagCounters ()
    let value, gcCount, _ =
        try
            Js.Runtime.SemispaceRuntime.compileAndRun (1 <<< 16) true None BuiltinRegistry.empty low
        finally
            LCG.postRaVerifyEnabled <- savedVerify
    let emittedStackAllocs = LCG.diagStackAllocsEmitted

    expect "LocalNonEscaping mutable box lowers to LetStackAlloc (0 heap allocs, noAlloc clean, native 142)"
        (stackAllocsInLow = 1 && heapAllocsInLow = 0 && noAllocOk && emittedStackAllocs >= 1L && value = 142L && gcCount = 0)

// ============================================================================
// 6. General Tail-Call Optimization (Mutual Recursion 1,000,000 Calls O(1) Stack)
// ============================================================================

let private testMutualTailCallO1Stack () =
    let ri i = Low.VReg.stated i ValueKind.Int
    // even(n) = if n == 0 then 1 else odd(n - 1)
    // odd(n)  = if n == 0 then 0 else even(n - 1)
    let evenFn : Low.FunDef =
        { Name = "w3_even"
          Params = [ri 0]
          ThisParam = false; EnvParam = false; DirectCallAbi = true
          Body =
            Low.LetPrim(ri 1, Low.LowOp(ICmp(W64, Eq)), [Low.Vreg(ri 0); Low.Lit 0L],
            Low.CaseRawBool(Low.Vreg(ri 1),
                Low.Return(Low.Lit 1L),
                Low.LetPrim(ri 2, Low.LowOp(ISub W64), [Low.Vreg(ri 0); Low.Lit 1L],
                Low.Call(ri 3, "w3_odd", [Low.Vreg(ri 2)], Low.Return(Low.Vreg(ri 3)))))) }
    let oddFn : Low.FunDef =
        { Name = "w3_odd"
          Params = [ri 0]
          ThisParam = false; EnvParam = false; DirectCallAbi = true
          Body =
            Low.LetPrim(ri 1, Low.LowOp(ICmp(W64, Eq)), [Low.Vreg(ri 0); Low.Lit 0L],
            Low.CaseRawBool(Low.Vreg(ri 1),
                Low.Return(Low.Lit 0L),
                Low.LetPrim(ri 2, Low.LowOp(ISub W64), [Low.Vreg(ri 0); Low.Lit 1L],
                Low.Call(ri 3, "w3_even", [Low.Vreg(ri 2)], Low.Return(Low.Vreg(ri 3)))))) }

    let buildProg (n: int64) : Low.Program =
        { Functions = [evenFn; oddFn]
          Main = Low.Call(ri 0, "w3_even", [Low.Lit n], Low.Return(Low.Vreg(ri 0))) }

    let rewritten = Low.rewriteSiblingTailCalls false Set.empty (buildProg 1_000_000L)
    let tcCount = rewritten.Functions |> List.sumBy (fun f -> countLowNodes (function Low.TailCall _ -> true | _ -> false) f.Body)

    let savedVerify = LCG.postRaVerifyEnabled
    LCG.postRaVerifyEnabled <- true
    LCG.resetWave3CodegenDiagCounters ()
    let rEven, rOdd, emittedTco =
        try
            let eVal, _, _ = Js.Runtime.SemispaceRuntime.compileAndRun (1 <<< 16) true None BuiltinRegistry.empty (buildProg 1_000_000L)
            let oVal, _, _ = Js.Runtime.SemispaceRuntime.compileAndRun (1 <<< 16) true None BuiltinRegistry.empty (buildProg 999_999L)
            eVal, oVal, LCG.diagTailCallsEmitted
        finally
            LCG.postRaVerifyEnabled <- savedVerify

    expect "General sibling TCO executes 1,000,000 mutual tail calls (even/odd) in O(1) stack with PostRaVerify"
        (tcCount = 2 && emittedTco >= 4L && rEven = 1L && rOdd = 0L)

// ============================================================================
// 7. Decision-Tree & Pure-PIC Jump-Table Switch Lowering (x86_64 + ARM64 + PPC64-BE)
// ============================================================================

let private buildDenseEqualityChain (nCases: int) : Low.FunDef =
    let ri i = Low.VReg.stated i ValueKind.Int
    let scrut = ri 0
    let mutable acc = Low.Return(Low.Lit -1L)
    for k = nCases - 1 downto 0 do
        let c = ri (10 + k)
        acc <-
            Low.LetPrim(c, Low.LowOp(ICmp(W64, Eq)), [Low.Vreg scrut; Low.Lit (int64 k)],
            Low.CaseRawBool(Low.Vreg c, Low.Return(Low.Lit (int64 (k * 100 + 7))), acc))
    { Name = "dense_switch"
      Params = [scrut]
      ThisParam = false; EnvParam = false; DirectCallAbi = true
      Body = acc }

let private buildSparseSwitch (nCases: int) : Low.FunDef =
    let ri i = Low.VReg.stated i ValueKind.Int
    let scrut = ri 0
    let cases = [ for k in 0 .. nCases - 1 -> int64 (k * 100), Low.Return(Low.Lit (int64 (k * 13 + 5))) ]
    { Name = "sparse_switch"
      Params = [scrut]
      ThisParam = false; EnvParam = false; DirectCallAbi = true
      Body = Low.Switch(W64, Low.Vreg scrut, cases, Low.Return(Low.Lit -99L)) }

let private testSwitchJumpTableAndDecisionTreeMultiArch () =
    let ri i = Low.VReg.stated i ValueKind.Int
    let denseFn = buildDenseEqualityChain 32
    let sparseFn = buildSparseSwitch 16

    // 1. Verify recognizeSwitches turns 32-case CaseRawBool chain into a single 32-case LowIR.Switch!
    let rawProg : Low.Program = { Functions = [denseFn]; Main = Low.Call(ri 0, "dense_switch", [Low.Lit 17L], Low.Return(Low.Vreg(ri 0))) }
    let recProg = Low.recognizeSwitches rawProg
    let recognizedDense =
        match recProg.Functions.Head.Body with
        | Low.Switch(W64, _, cases, _) -> cases.Length = 32
        | _ -> false

    // 2. Verify PIC multi-arch codegen (x86_64, ARM64, PPC64-BE) emits jump tables with 0 relocations!
    let compilePicFor (arch: Js.Asm.Target.Arch) (prog: Low.Program) =
        let target = { Arch = arch; Gc = GcPolicy.semispaceCheney; Link = AotSymbolic }
        Js.Asm.Target.withTarget arch (fun () ->
            CompileTarget.withTarget target (fun () ->
                LCG.resetWave3CodegenDiagCounters ()
                let code, sites, _ = LCG.compileProgramToBytesWithSites (Js.Asm.Backend.current ()) BuiltinRegistry.empty prog false
                code.Length, sites.Length, LCG.diagSwitchJumpTablesEmitted, LCG.diagSwitchDecisionTreesEmitted))

    let x64Len, x64Sites, x64Jt, _ = compilePicFor Js.Asm.Target.X64 rawProg
    let armLen, armSites, armJt, _ = compilePicFor Js.Asm.Target.Arm64 rawProg
    let ppcLen, ppcSites, ppcJt, _ = compilePicFor Js.Asm.Target.Ppc64BE rawProg

    let sparseProg : Low.Program = { Functions = [sparseFn]; Main = Low.Call(ri 0, "sparse_switch", [Low.Lit 700L], Low.Return(Low.Vreg(ri 0))) }
    let _, spX64Sites, spX64Jt, spX64Dt = compilePicFor Js.Asm.Target.X64 sparseProg
    let _, spArmSites, _, spArmDt = compilePicFor Js.Asm.Target.Arm64 sparseProg
    let _, spPpcSites, _, spPpcDt = compilePicFor Js.Asm.Target.Ppc64BE sparseProg

    // 3. Execute BOTH dense 32-case switch AND sparse 16-case switch natively on x86_64 over all inputs + misses!
    let savedVerify = LCG.postRaVerifyEnabled
    LCG.postRaVerifyEnabled <- true
    let mutable denseAllExact = true
    let mutable sparseAllExact = true
    try
        // Build a single native program that loops over -2..35 and checks every single dense switch case!
        let sumDenseProg : Low.Program =
            { Functions = [denseFn]
              Main =
                Low.LetAtom(ri 1, Low.Lit -2L,
                Low.LetAtom(ri 2, Low.Lit 0L,
                Low.MultiLabel [
                    "loop", [ri 1; ri 2],
                    Low.LetPrim(ri 3, Low.LowOp(ICmp(W64, Lt)), [Low.Vreg(ri 1); Low.Lit 36L],
                    Low.CaseRawBool(Low.Vreg(ri 3),
                        Low.Call(ri 4, "dense_switch", [Low.Vreg(ri 1)],
                        Low.LetPrim(ri 5, Low.LowOp(IAdd W64), [Low.Vreg(ri 2); Low.Vreg(ri 4)],
                        Low.LetPrim(ri 6, Low.LowOp(IAdd W64), [Low.Vreg(ri 1); Low.Lit 1L],
                        Low.GotoArgs("loop", [Low.Vreg(ri 6); Low.Vreg(ri 5)])))),
                        Low.Return(Low.Vreg(ri 2))))
                ])) }
        let expectedDense =
            [ -2 .. 35 ] |> List.sumBy (fun k -> if k >= 0 && k < 32 then int64 (k * 100 + 7) else -1L)
        let gotDense, _, _ = Js.Runtime.SemispaceRuntime.compileAndRun (1 <<< 16) true None BuiltinRegistry.empty sumDenseProg
        if gotDense <> expectedDense then
            printfn "  dense mismatch: expected=%d got=%d" expectedDense gotDense
            denseAllExact <- false

        let sumSparseProg : Low.Program =
            { Functions = [sparseFn]
              Main =
                Low.LetAtom(ri 1, Low.Lit -50L,
                Low.LetAtom(ri 2, Low.Lit 0L,
                Low.MultiLabel [
                    "loop", [ri 1; ri 2],
                    Low.LetPrim(ri 3, Low.LowOp(ICmp(W64, Lt)), [Low.Vreg(ri 1); Low.Lit 1650L],
                    Low.CaseRawBool(Low.Vreg(ri 3),
                        Low.Call(ri 4, "sparse_switch", [Low.Vreg(ri 1)],
                        Low.LetPrim(ri 5, Low.LowOp(IAdd W64), [Low.Vreg(ri 2); Low.Vreg(ri 4)],
                        Low.LetPrim(ri 6, Low.LowOp(IAdd W64), [Low.Vreg(ri 1); Low.Lit 50L],
                        Low.GotoArgs("loop", [Low.Vreg(ri 6); Low.Vreg(ri 5)])))),
                        Low.Return(Low.Vreg(ri 2))))
                ])) }
        let expectedSparse =
            [ for x in -50 .. 50 .. 1600 ->
                if x >= 0 && x <= 1500 && x % 100 = 0 then int64 ((x / 100) * 13 + 5) else -99L ]
            |> List.sum
        let gotSparse, _, _ = Js.Runtime.SemispaceRuntime.compileAndRun (1 <<< 16) true None BuiltinRegistry.empty sumSparseProg
        if gotSparse <> expectedSparse then
            printfn "  sparse mismatch: expected=%d got=%d" expectedSparse gotSparse
            sparseAllExact <- false
    finally
        LCG.postRaVerifyEnabled <- savedVerify

    let ok =
        recognizedDense
        && x64Len > 0 && x64Sites = 0 && x64Jt >= 1L
        && armLen > 0 && armSites = 0 && armJt >= 1L
        && ppcLen > 0 && ppcSites = 0 && ppcJt >= 1L
        && spX64Sites = 0 && spX64Jt = 0L && spX64Dt >= 1L
        && spArmSites = 0 && spArmDt >= 1L
        && spPpcSites = 0 && spPpcDt >= 1L
        && denseAllExact && sparseAllExact
    if not ok then
        printfn "  [diag-sw] rec=%b x64=(%d,%d,%d) arm=(%d,%d,%d) ppc=(%d,%d,%d) spX64=(%d,%d,%d) spArm=(%d,%d) spPpc=(%d,%d) denseEx=%b sparseEx=%b"
            recognizedDense x64Len x64Sites x64Jt armLen armSites armJt ppcLen ppcSites ppcJt
            spX64Sites spX64Jt spX64Dt spArmSites spArmDt spPpcSites spPpcDt denseAllExact sparseAllExact
    expect "Dense 32-case jump-table & sparse 16-case decision-tree lower PIC-clean (0 relocs) on x64/ARM64/PPC64 and execute bit-exact" ok

let runAll () =
    printfn "=== Wave 3 Linear-CPS / Functional Powerhouse Unit & Multi-Arch Tests ==="
    let failures =
        testLinearityMultiplicityAndEscape ()
        + testInterproceduralEscapeSoundness ()
        + testCpsIrVerifier ()
        + testCpsContificationAndBetaInlining ()
        + testCommutingConversionAndCtorFusion ()
        + testWorkerWrapperUnboxing ()
        + testNonEscapingStackAllocAndRoBox ()
        + testMutualTailCallO1Stack ()
        + testSwitchJumpTableAndDecisionTreeMultiArch ()
    printfn "=== Wave3LinearCpsTests: %s (%d failures) ===" (if failures = 0 then "ALL PASSED" else "FAILED") failures
    failures
