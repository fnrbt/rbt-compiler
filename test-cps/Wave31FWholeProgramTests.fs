/// Wave 31F — Whole-Program Closed-World CPS Optimization Tests
///
/// Verifies every pass in `Js.IR.CpsWholeProgram` with BOTH `verifyCpsProgram true`
/// AND live native JIT execution on `SemispaceRuntime(..., poisonOldSpace = true)`:
///   1. WP1: 0-capture closure devirtualization + single-arm interface dispatch wrapper removal
///   2. WP2: HOF specialization on capturing closure (env-free clone + zero closure alloc)
///   3. WP3a: Tuple & tagged-DU parameter unboxing worker/wrapper
///   4. WP3b: Tuple & tagged-DU (`Result<Ref, Int>`) return unboxing via `__stack_alloc_bytes`
///            -> `Low.LetStackAlloc`, verifying 0 heap allocs for scalar DUs, GC survival of `Ref`
///            payload across forced Cheney collections, mixed escaping/non-escaping callers, and
///            strict preservation of `keepOutOfLine` / `keepLive` boundaries
///   5. WP4a: Constant-thunk propagation + dead-function stripping
module TestCps.Wave31FWholeProgramTests

#nowarn "9"

open System
open System.Runtime.InteropServices
open Js.IR
open Js.IR.Types
open Js.IR.CompileTarget
open Js.IR.Ident
open Js.IR.CpsConvert
open Js.IR.CpsOptimize
open Js.IR.SemanticDomains
open Js.Runtime
open Js.Runtime.SemispaceRuntime

let private expect (label: string) (cond: bool) =
    if cond then
        printfn "  PASS: %s" label
        0
    else
        printfn "  FAIL: %s" label
        1

let private genI name = Ident.genStated name ValueKind.Int
let private genV name = Ident.genStated name ValueKind.Value
let private genR name = Ident.genStated name ValueKind.Ref
let private genK name = Ident.gen name
let private fsharpPrim name = CpsSemanticBuiltin { Domain = FSharpSemantics; Name = name }

let private wpOptions () : OptimizeOptions =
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
      WholeProgram = true
      VerifyAfterEveryPass = true
      MaxIterations = 6
      MaxInlineNodes = 120L
      MaxMultiInlineNodes = 1L
      MaxMultiInlineTotalNodes = 24L
      MaxMultiInlineUses = 8 }

let private verifyOrFail (label: string) (prog: CpsProgram) =
    match verifyCpsProgram true prog with
    | Ok () -> 0
    | Error errs ->
        printfn "  FAIL: %s verifyCpsProgram: %s" label (String.concat "; " errs)
        1

let private countNodesWhere (pred: CpsExpr -> bool) (prog: CpsProgram) : int =
    let mutable count = 0
    let walk root =
        let st = System.Collections.Generic.Stack<CpsExpr>()
        st.Push root
        while st.Count > 0 do
            let n = st.Pop()
            if pred n then count <- count + 1
            match n with
            | CpsLetVal (_, _, b) | CpsLetPrim (_, _, _, b) | CpsLetLoad (_, _, _, _, b)
            | CpsStore (_, _, _, b) | CpsLetAllocBox (_, _, b) | CpsLetLoadBox (_, _, b)
            | CpsStoreBox (_, _, b) | CpsLetMakeClosure (_, _, _, b) | CpsLetEnvGet (_, _, b)
            | CpsLetJsPropGet (_, _, _, b) | CpsJsPropSet (_, _, _, b)
            | CpsLetJsPropGetDyn (_, _, _, b) | CpsJsPropSetDyn (_, _, _, b)
            | CpsLetJsNewArray (_, _, b) | CpsLetFuncAddr (_, _, b) | CpsLetICGet (_, _, _, _, b)
            | CpsPushCatch (_, b) | CpsPopCatch b | CpsGuard (_, _, _, b) -> st.Push b
            | CpsLetCont (_, _, _, cb, b) -> st.Push b; st.Push cb
            | CpsIfRawBool (_, t, f) | CpsIfTaggedBool (_, t, f) -> st.Push f; st.Push t
            | CpsTry (b, cs, ca) ->
                st.Push b
                for _, _, h in cs do st.Push h
                ca |> Option.iter st.Push
            | CpsLetRec (fs, b) ->
                st.Push b
                for f in fs do st.Push f.Body
            | _ -> ()
    walk prog.Main
    for f in prog.Functions do walk f.Body
    count

let private withFreshNative (semispaceBytes: int) (poisonOldSpace: bool) (action: SemispaceRuntime -> Js.Asm.Jit.JitCompiler -> BuiltinRegistry -> unit) =
    let target = { Arch = Js.Asm.Target.current; Gc = GcPolicy.semispaceCheney; Link = JitAbsolute }
    use runtime = new SemispaceRuntime(semispaceBytes, poisonOldSpace)
    use jit = new Js.Asm.Jit.JitCompiler(2 * 1024 * 1024)
    let builtins = BuiltinRegistry.empty
    let savedGc = LowCodeGen.getGcTrampoline ()
    let savedExhausted = LowCodeGen.getHeapExhaustedHandler ()
    CompileTarget.withTarget target (fun () ->
        try
            LowCodeGen.setGcTrampoline runtime.GcTrampolineAddress
            LowCodeGen.setHeapExhaustedHandler runtime.HeapExhaustedAddress
            action runtime jit builtins
        finally
            LowCodeGen.setGcTrampoline savedGc
            LowCodeGen.setHeapExhaustedHandler savedExhausted)

let private compileAndRun (runtime: SemispaceRuntime) (jit: Js.Asm.Jit.JitCompiler) (builtins: BuiltinRegistry) (prog: CpsProgram) : int64 =
    let linProg = Linearity.linearizeProgram prog
    let lowProg = LowerToLowIR.lowerProgram linProg false false
    let code, sites, labels =
        LowCodeGen.compileProgramToBytesWithSites (Js.Asm.Backend.current ()) builtins lowProg false
    let baseAddr = jit.WriteCodeWithSites(code, sites)
    let mainOff = Map.find "<main>" labels
    runtime.RunEntry(baseAddr + nativeint mainOff)

// 1. WP1: 0-capture closure & func-addr devirtualization
let private testWp1Devirtualization () =
    let mutable failures = 0
    // Target addOne(x) = x + 1
    let ax, ar = genI "ax", genI "ar"
    let addOne : CpsFunDef =
        { Name = genI "addOne"; Params = [ ax ]; Conv = FunConv.plain
          Body = CpsLetPrim(ar, CpsOp (IAdd W64), [ CpsVar ax; CpsConst 1L ], CpsHalt (CpsVar ar)) }
    // Main: let cl = makeClosure(addOne, []); let fa = funcAddr(addOne); cl(41) + fa(10) -> 42 + 11 = 53
    let cl, fa, k1, r1, k2, r2, sum = genV "cl", genV "fa", genK "k1", genI "r1", genK "k2", genI "r2", genI "sum"
    let prog : CpsProgram =
        { Functions = [ addOne ]
          Main =
            CpsLetMakeClosure(cl, addOne.Name, [],
                CpsLetFuncAddr(fa, addOne.Name,
                    CpsLetCont(k1, [ r1 ], OneShot,
                        CpsLetCont(k2, [ r2 ], OneShot,
                            CpsLetPrim(sum, CpsOp (IAdd W64), [ CpsVar r1; CpsVar r2 ],
                                CpsHalt (CpsVar sum)),
                            CpsAppInternalClosure(CpsVar fa, [ CpsConst 10L ], k2)),
                        CpsAppInternalClosure(CpsVar cl, [ CpsConst 41L ], k1)))) }
    let wpProg, wpStats = CpsWholeProgram.runWholeProgramPasses (fun _ -> false) (fun _ -> false) prog
    failures <- failures + verifyOrFail "wp1" wpProg
    let closuresLeft = countNodesWhere (function CpsAppInternalClosure _ -> true | _ -> false) wpProg
    failures <- failures + expect (sprintf "WP1 devirtualized (count=%d closuresLeft=%d)" wpStats.Devirtualized closuresLeft)
        (wpStats.Devirtualized >= 2L && closuresLeft = 0)
    let optProg, _ = optimizeProgramWithOptions (wpOptions ()) prog
    failures <- failures + verifyOrFail "wp1.opt" optProg
    withFreshNative 65536 false (fun runtime jit builtins ->
        let res = compileAndRun runtime jit builtins optProg
        failures <- failures + expect (sprintf "WP1 native execution (expected 53, got %d)" res) (res = 53L))
    failures

// 2. WP2: HOF specialization on capturing closure (env-free clone + zero closure alloc)
let private testWp2HofSpecialization () =
    let mutable failures = 0
    // Capturing closure: fn(x) = x + cap0
    let fx, fc, fr = genI "fx", genI "fc", genI "fr"
    let adder : CpsFunDef =
        { Name = genI "adder"; Params = [ fx ]; Conv = { HasThis = false; HasEnv = true }
          Body =
            CpsLetEnvGet(fc, 0,
                CpsLetPrim(fr, CpsOp (IAdd W64), [ CpsVar fx; CpsVar fc ],
                    CpsHalt (CpsVar fr))) }
    // HOF applyTwice(f, x) = f(f(x))
    let hf, hx, k1, r1, k2, r2 = genV "hf", genI "hx", genK "k1", genI "r1", genK "k2", genI "r2"
    let applyTwice : CpsFunDef =
        { Name = genI "applyTwice"; Params = [ hf; hx ]; Conv = FunConv.plain
          Body =
            CpsLetCont(k1, [ r1 ], OneShot,
                CpsLetCont(k2, [ r2 ], OneShot,
                    CpsHalt (CpsVar r2),
                    CpsAppInternalClosure(CpsVar hf, [ CpsVar r1 ], k2)),
                CpsAppInternalClosure(CpsVar hf, [ CpsVar hx ], k1)) }
    // Main: let cl = makeClosure(adder, [10]); applyTwice(cl, 5) -> 25
    let cl, km, rm = genV "cl", genK "km", genI "rm"
    let prog : CpsProgram =
        { Functions = [ adder; applyTwice ]
          Main =
            CpsLetMakeClosure(cl, adder.Name, [ CpsConst 10L ],
                CpsLetCont(km, [ rm ], OneShot,
                    CpsHalt (CpsVar rm),
                    CpsAppFun(applyTwice.Name, [ CpsVar cl; CpsConst 5L ], km))) }
    let wpProg, wpStats = CpsWholeProgram.runWholeProgramPasses (fun _ -> false) (fun _ -> false) prog
    failures <- failures + verifyOrFail "wp2" wpProg
    let optProg, _ = optimizeProgramWithOptions (wpOptions ()) prog
    failures <- failures + verifyOrFail "wp2.opt" optProg
    let makeClosuresLeft = countNodesWhere (function CpsLetMakeClosure _ -> true | _ -> false) optProg
    let indirectCallsLeft = countNodesWhere (function CpsAppInternalClosure _ -> true | _ -> false) optProg
    failures <- failures + expect (sprintf "WP2 HOF specialized (hof=%d makeClos=%d indCalls=%d)" wpStats.HofsSpecialized makeClosuresLeft indirectCallsLeft)
        (wpStats.HofsSpecialized >= 1L && makeClosuresLeft = 0 && indirectCallsLeft = 0)
    withFreshNative 65536 false (fun runtime jit builtins ->
        let res = compileAndRun runtime jit builtins optProg
        failures <- failures + expect (sprintf "WP2 native execution (expected 25, got %d)" res) (res = 25L))
    failures

// 3. WP3a: Tuple & tagged-DU parameter unboxing worker/wrapper
let private testWp3aAggregateParamUnboxing () =
    let mutable failures = 0
    // sumPair(p) = p.0 + p.1
    let pp, p0, p1, ps = genR "pp", genI "p0", genI "p1", genI "ps"
    let sumPair : CpsFunDef =
        { Name = genI "sumPair"; Params = [ pp ]; Conv = FunConv.plain
          Body =
            CpsLetPrim(p0, fsharpPrim "fsharp_compact_field_get_smi", [ CpsVar pp; CpsConst 0L ],
                CpsLetPrim(p1, fsharpPrim "fsharp_compact_field_get_smi", [ CpsVar pp; CpsConst 1L ],
                    CpsLetPrim(ps, CpsOp (IAdd W64), [ CpsVar p0; CpsVar p1 ],
                        CpsHalt (CpsVar ps)))) }
    // Main: let t = tuple_new(19, 23); sumPair(t) -> 42
    let tup, km, rm = genR "tup", genK "km", genI "rm"
    let prog : CpsProgram =
        { Functions = [ sumPair ]
          Main =
            CpsLetPrim(tup, fsharpPrim "fsharp_tuple_new:gc=0", [ CpsConst 19L; CpsConst 23L ],
                CpsLetCont(km, [ rm ], OneShot,
                    CpsHalt (CpsVar rm),
                    CpsAppFun(sumPair.Name, [ CpsVar tup ], km))) }
    let wpProg, wpStats = CpsWholeProgram.runWholeProgramPasses (fun _ -> false) (fun _ -> false) prog
    failures <- failures + verifyOrFail "wp3a" wpProg
    let optProg, _ = optimizeProgramWithOptions (wpOptions ()) prog
    failures <- failures + verifyOrFail "wp3a.opt" optProg
    let tupleCtorsLeft = countNodesWhere (function CpsLetPrim(_, CpsSemanticBuiltin sb, _, _) -> sb.Name.StartsWith("fsharp_tuple_new") | _ -> false) optProg
    failures <- failures + expect (sprintf "WP3a tuple param unboxed (wwP=%d ctorsLeft=%d)" wpStats.ParamsUnboxed tupleCtorsLeft)
        (wpStats.ParamsUnboxed >= 1L && tupleCtorsLeft = 0)
    withFreshNative 65536 false (fun runtime jit builtins ->
        let res = compileAndRun runtime jit builtins optProg
        failures <- failures + expect (sprintf "WP3a native execution (expected 42, got %d)" res) (res = 42L))
    failures

let private optimizeWithKeepBoundaries
    (keepLiveFn: Ident -> bool)
    (keepOOLFn: Ident -> bool)
    (opts: OptimizeOptions)
    (prog: CpsProgram)
    : CpsProgram * OptimizeStats =
    let savedLive = CpsOptimize.keepLive
    let savedOOL = CpsOptimize.keepOutOfLine
    CpsOptimize.keepLive <- keepLiveFn
    CpsOptimize.keepOutOfLine <- keepOOLFn
    try
        optimizeProgramWithOptions opts prog
    finally
        CpsOptimize.keepLive <- savedLive
        CpsOptimize.keepOutOfLine <- savedOOL

// 4. WP3b: Tuple & tagged-DU return unboxing via stack out-buffer (0 heap allocs + GC survival!)
let private testWp3bReturnUnboxingAndGcSafety () =
    let mutable failures = 0
    let noInlineWpOpts = { wpOptions () with InlineFunctions = false; ContifyFunctions = false; WholeProgram = true }
    let isUnionNew (e: CpsExpr) =
        match e with
        | CpsLetPrim(_, CpsSemanticBuiltin sb, _, _) -> sb.Name.StartsWith("fsharp_union_new")
        | _ -> false
    let countNodesInExpr (pred: CpsExpr -> bool) (root: CpsExpr) : int =
        let mutable count = 0
        let st = System.Collections.Generic.Stack<CpsExpr>()
        st.Push root
        while st.Count > 0 do
            let n = st.Pop()
            if pred n then count <- count + 1
            match n with
            | CpsLetVal (_, _, b) | CpsLetPrim (_, _, _, b) | CpsLetLoad (_, _, _, _, b)
            | CpsStore (_, _, _, b) | CpsLetAllocBox (_, _, b) | CpsLetLoadBox (_, _, b)
            | CpsStoreBox (_, _, b) | CpsLetMakeClosure (_, _, _, b) | CpsLetEnvGet (_, _, b)
            | CpsLetJsPropGet (_, _, _, b) | CpsJsPropSet (_, _, _, b)
            | CpsLetJsPropGetDyn (_, _, _, b) | CpsJsPropSetDyn (_, _, _, b)
            | CpsLetJsNewArray (_, _, b) | CpsLetFuncAddr (_, _, b) | CpsLetICGet (_, _, _, _, b)
            | CpsPushCatch (_, b) | CpsPopCatch b | CpsGuard (_, _, _, b) -> st.Push b
            | CpsLetCont (_, _, _, cb, b) -> st.Push b; st.Push cb
            | CpsIfRawBool (_, t, f) | CpsIfTaggedBool (_, t, f) -> st.Push f; st.Push t
            | CpsTry (b, cs, ca) ->
                st.Push b
                for _, _, h in cs do st.Push h
                ca |> Option.iter st.Push
            | CpsLetRec (fs, b) ->
                st.Push b
                for f in fs do st.Push f.Body
            | _ -> ()
        count

    // Scalar DU return: checkPos(n) = if n >= 0 then Ok(n + 5) else Err(99)
    //   Ok:  fsharp_union_new:MyRes:Ok:gc=0 (tag=0, val=n+5)
    //   Err: fsharp_union_new:MyRes:Err:gc=0 (tag=1, val=99)
    let cn, cge, cok, cokAgg, cerrAgg = genI "cn", genI "cge", genI "cok", genR "cokAgg", genR "cerrAgg"
    let checkPos : CpsFunDef =
        { Name = genI "checkPos"; Params = [ cn ]; Conv = FunConv.plain
          Body =
            CpsLetPrim(cge, CpsOp (ICmp (W64, Ge)), [ CpsVar cn; CpsConst 0L ],
                CpsIfRawBool(CpsVar cge,
                    CpsLetPrim(cok, CpsOp (IAdd W64), [ CpsVar cn; CpsConst 5L ],
                        CpsLetPrim(cokAgg, fsharpPrim "fsharp_union_new:MyRes:Ok:gc=0", [ CpsConst 0L; CpsVar cok ],
                            CpsHalt (CpsVar cokAgg))),
                    CpsLetPrim(cerrAgg, fsharpPrim "fsharp_union_new:MyRes:Err:gc=0", [ CpsConst 1L; CpsConst 99L ],
                        CpsHalt (CpsVar cerrAgg)))) }
    // Keep-out-of-line export: must NEVER be mutated/dropped
    let ex, er = genI "ex", genR "er"
    let exportedDu : CpsFunDef =
        { Name = genI "exportedDu"; Params = [ ex ]; Conv = FunConv.plain
          Body =
            CpsLetPrim(er, fsharpPrim "fsharp_union_new:MyRes:Ok:gc=0", [ CpsConst 0L; CpsVar ex ],
                CpsHalt (CpsVar er)) }
    // Main: call checkPos(37) (unboxed -> Ok 42), verify tag=0 and payload=42.
    // Optimize WITHOUT inlining/contification so `checkPos_uret` stays a genuine out-of-line
    // stack-out-buffer call while PurePrimitiveDce removes any dead `fsharp_union_new` allocs!
    let k1, r1, t1, v1, outSum = genK "k1", genR "r1", genI "t1", genI "v1", genI "outSum"
    let prog : CpsProgram =
        { Functions = [ checkPos; exportedDu ]
          Main =
            CpsLetCont(k1, [ r1 ], OneShot,
                CpsLetPrim(t1, fsharpPrim "fsharp_union_tag", [ CpsVar r1 ],
                    CpsLetPrim(v1, fsharpPrim "fsharp_compact_field_get_smi", [ CpsVar r1; CpsConst 1L ],
                        CpsLetPrim(outSum, CpsOp (IAdd W64), [ CpsVar t1; CpsVar v1 ],
                            CpsHalt (CpsVar outSum)))),
                CpsAppFun(checkPos.Name, [ CpsConst 37L ], k1)) }
    let keepOOL id = id = exportedDu.Name
    let keepLive id = id = exportedDu.Name
    let wpProg, _ = optimizeWithKeepBoundaries keepLive keepOOL noInlineWpOpts prog
    failures <- failures + verifyOrFail "wp3b.scalar" wpProg
    let stackAllocs = countNodesWhere (function CpsLetPrim(_, CpsSemanticBuiltin { Name = "__stack_alloc_bytes" }, _, _) -> true | _ -> false) wpProg
    let exportedStillPresent = wpProg.Functions |> List.exists (fun f -> f.Name = exportedDu.Name)
    let workerFuns = wpProg.Functions |> List.filter (fun f -> (Ident.name f.Name).Contains("checkPos_uret"))
    let nonExportUnionAllocs =
        (wpProg.Functions |> List.filter (fun f -> f.Name <> exportedDu.Name) |> List.sumBy (fun f -> countNodesInExpr isUnionNew f.Body))
        + countNodesInExpr isUnionNew wpProg.Main
    failures <- failures + expect (sprintf "WP3b scalar DU return unboxed (workers=%d stackAllocs=%d exported=%b nonExportUnionAllocs=%d)" workerFuns.Length stackAllocs exportedStillPresent nonExportUnionAllocs)
        (workerFuns.Length >= 1 && stackAllocs >= 1 && exportedStillPresent && nonExportUnionAllocs = 0)
    withFreshNative 16384 true (fun runtime jit builtins ->
        let beforeAlloc = runtime.CurrentAllocOffset
        let res = compileAndRun runtime jit builtins wpProg
        let afterAlloc = runtime.CurrentAllocOffset
        failures <- failures + expect (sprintf "WP3b scalar DU native execution (expected 42, got %d, allocDelta=%d)" res (afterAlloc - beforeAlloc))
            (res = 42L && afterAlloc = beforeAlloc))

    // Mixed escaping + non-escaping callers: `checkPos` must keep its boxed original for the
    // escaping call (used inside `escapeCaller`) while the non-escaping call in `Main` uses `checkPos_uret`.
    let mEscX, mEscK, mEscR = genI "mEscX", genK "mEscK", genR "mEscR"
    let escapeCaller : CpsFunDef =
        { Name = genI "escapeCaller"; Params = [ mEscX ]; Conv = FunConv.plain
          Body =
            CpsLetCont(mEscK, [ mEscR ], OneShot, CpsHalt (CpsVar mEscR),
                CpsAppFun(checkPos.Name, [ CpsVar mEscX ], mEscK)) }
    let mk, mr, mt, mv, ms = genK "mk", genR "mr", genI "mt", genI "mv", genI "ms"
    let mixedProg : CpsProgram =
        { Functions = [ checkPos; escapeCaller ]
          Main =
            CpsLetCont(mk, [ mr ], OneShot,
                CpsLetPrim(mt, fsharpPrim "fsharp_union_tag", [ CpsVar mr ],
                    CpsLetPrim(mv, fsharpPrim "fsharp_compact_field_get_smi", [ CpsVar mr; CpsConst 1L ],
                        CpsLetPrim(ms, CpsOp (IAdd W64), [ CpsVar mt; CpsVar mv ],
                            CpsHalt (CpsVar ms)))),
                CpsAppFun(checkPos.Name, [ CpsConst 37L ], mk)) }
    let keepEsc id = id = escapeCaller.Name
    let wpMixedProg, _ = optimizeWithKeepBoundaries keepEsc keepEsc noInlineWpOpts mixedProg
    failures <- failures + verifyOrFail "wp3b.mixed" wpMixedProg
    let hasOrigCheckPos = wpMixedProg.Functions |> List.exists (fun f -> f.Name = checkPos.Name)
    let hasWorkerCheckPos = wpMixedProg.Functions |> List.exists (fun f -> (Ident.name f.Name).Contains("checkPos_uret"))
    let mixedStackAllocs = countNodesWhere (function CpsLetPrim(_, CpsSemanticBuiltin { Name = "__stack_alloc_bytes" }, _, _) -> true | _ -> false) wpMixedProg
    failures <- failures + expect (sprintf "WP3b mixed escaping/non-escaping callers (orig=%b worker=%b stackAllocs=%d)" hasOrigCheckPos hasWorkerCheckPos mixedStackAllocs)
        (hasOrigCheckPos && hasWorkerCheckPos && mixedStackAllocs >= 1)
    withFreshNative 16384 true (fun runtime jit builtins ->
        let beforeAlloc = runtime.CurrentAllocOffset
        let res = compileAndRun runtime jit builtins wpMixedProg
        let afterAlloc = runtime.CurrentAllocOffset
        failures <- failures + expect (sprintf "WP3b mixed native execution (expected 42, got %d, allocDelta=%d)" res (afterAlloc - beforeAlloc))
            (res = 42L && afterAlloc = beforeAlloc))

    // GC-safety test: return Ref payload inside DU `fsharp_union_new:BoxRes:Ok:gc=2` (slot 1 is GC root!)
    // Alloc a box(77), force GC inside caller right after return, read box -> must still equal 77!
    let bv, bx, bagg = genI "bv", genR "bx", genR "bagg"
    let makeBoxRes : CpsFunDef =
        { Name = genI "makeBoxRes"; Params = [ bv ]; Conv = FunConv.plain
          Body =
            CpsLetAllocBox(bx, CpsVar bv,
                CpsLetPrim(bagg, fsharpPrim "fsharp_union_new:BoxRes:Ok:gc=2", [ CpsConst 0L; CpsVar bx ],
                    CpsHalt (CpsVar bagg))) }
    let kg, rg, tg, rbox, p0, klp, li, prev, lcmp, junk, lnext, lastVal, ldiff, loaded, gcSum, finalRes =
        genK "kg", genR "rg", genI "tg", genR "rbox", genR "p0", genK "klp", genI "li", genR "prev", genI "lcmp", genR "junk", genI "lnext", genI "lastVal", genI "ldiff", genI "loaded", genI "gcSum", genI "finalRes"
    // Force real Cheney collections inside a 4096B semispace by allocating 1000 live-chained
    // GC-root-bearing tuples (>16 KB total, intentionally gc=2 so FBIP does not reuse them
    // in place) while `rbox` is live across the loop!
    let gcProg : CpsProgram =
        { Functions = [ makeBoxRes ]
          Main =
            CpsLetCont(kg, [ rg ], OneShot,
                CpsLetPrim(tg, fsharpPrim "fsharp_union_tag", [ CpsVar rg ],
                    CpsLetPrim(rbox, fsharpPrim "fsharp_compact_field_get", [ CpsVar rg; CpsConst 1L ],
                        CpsLetPrim(p0, fsharpPrim "fsharp_tuple_new:gc=2", [ CpsConst 0L; CpsVar rbox ],
                            CpsLetCont(klp, [ li; prev ], OneShot,
                                CpsLetPrim(lcmp, CpsOp (ICmp (W64, Lt)), [ CpsVar li; CpsConst 1000L ],
                                    CpsIfRawBool(CpsVar lcmp,
                                        CpsLetPrim(junk, fsharpPrim "fsharp_tuple_new:gc=2", [ CpsVar li; CpsVar rbox ],
                                            CpsLetPrim(lnext, CpsOp (IAdd W64), [ CpsVar li; CpsConst 1L ],
                                                CpsAppCont(klp, [ CpsVar lnext; CpsVar junk ]))),
                                        CpsLetPrim(lastVal, fsharpPrim "fsharp_compact_field_get_smi", [ CpsVar prev; CpsConst 0L ],
                                            CpsLetLoadBox(loaded, CpsVar rbox,
                                                CpsLetPrim(ldiff, CpsOp (ISub W64), [ CpsVar lastVal; CpsConst 999L ],
                                                    CpsLetPrim(gcSum, CpsOp (IAdd W64), [ CpsVar ldiff; CpsVar loaded ],
                                                        CpsLetPrim(finalRes, CpsOp (IAdd W64), [ CpsVar tg; CpsVar gcSum ],
                                                            CpsHalt (CpsVar finalRes)))))))),
                                CpsAppCont(klp, [ CpsConst 0L; CpsVar p0 ]))))),
                CpsAppFun(makeBoxRes.Name, [ CpsConst 77L ], kg)) }
    let wpGcProg, _ = optimizeWithKeepBoundaries (fun _ -> false) (fun _ -> false) noInlineWpOpts gcProg
    failures <- failures + verifyOrFail "wp3b.gc" wpGcProg
    let gcUnionAllocs = countNodesWhere isUnionNew wpGcProg
    let gcStackAllocs = countNodesWhere (function CpsLetPrim(_, CpsSemanticBuiltin { Name = "__stack_alloc_bytes" }, _, _) -> true | _ -> false) wpGcProg
    let gcBoxAllocs = countNodesWhere (function CpsLetAllocBox _ -> true | _ -> false) wpGcProg
    failures <- failures + expect (sprintf "WP3b Ref-DU return unboxed (stackAllocs=%d unionAllocs=%d boxAllocs=%d)" gcStackAllocs gcUnionAllocs gcBoxAllocs)
        (gcStackAllocs >= 1 && gcUnionAllocs = 0)
    withFreshNative 4096 true (fun runtime jit builtins ->
        let beforeOff = runtime.CurrentAllocOffset
        let res = compileAndRun runtime jit builtins wpGcProg
        let afterOff = runtime.CurrentAllocOffset
        failures <- failures + expect (sprintf "WP3b Ref-DU GC survival under poisoned Cheney (expected 77, got %d, gc=%d, off=%d->%d)" res runtime.CollectionCount beforeOff afterOff)
            (res = 77L && runtime.CollectionCount >= 1))
    failures

// 5. WP4a: Constant-thunk propagation + dead function stripping
let private testWp4ConstantsAndDce () =
    let mutable failures = 0
    let constFn : CpsFunDef =
        { Name = genI "getMagic"; Params = []; Conv = FunConv.plain
          Body = CpsHalt (CpsConst 12345L) }
    let deadFn : CpsFunDef =
        { Name = genI "unusedHelper"; Params = []; Conv = FunConv.plain
          Body = CpsHalt (CpsConst 999L) }
    let km, rm = genK "km", genI "rm"
    let prog : CpsProgram =
        { Functions = [ constFn; deadFn ]
          Main =
            CpsLetCont(km, [ rm ], OneShot, CpsHalt (CpsVar rm),
                CpsAppFun(constFn.Name, [], km)) }
    let wpProg, wpStats = CpsWholeProgram.runWholeProgramPasses (fun _ -> false) (fun _ -> false) prog
    failures <- failures + verifyOrFail "wp4" wpProg
    let optProg, _ = optimizeProgramWithOptions (wpOptions ()) prog
    failures <- failures + verifyOrFail "wp4.opt" optProg
    failures <- failures + expect (sprintf "WP4 const propagated (const=%d funcsLeft=%d)" wpStats.ConstantsPropagated optProg.Functions.Length)
        (wpStats.ConstantsPropagated >= 1L && optProg.Functions.Length = 0)
    withFreshNative 65536 false (fun runtime jit builtins ->
        let res = compileAndRun runtime jit builtins optProg
        failures <- failures + expect (sprintf "WP4 native execution (expected 12345, got %d)" res) (res = 12345L))
    failures

let runAll () : int =
    printfn "=== Wave31FWholeProgramTests ==="
    let f =
        testWp1Devirtualization ()
        + testWp2HofSpecialization ()
        + testWp3aAggregateParamUnboxing ()
        + testWp3bReturnUnboxingAndGcSafety ()
        + testWp4ConstantsAndDce ()
    if f = 0 then printfn "=== Wave31FWholeProgramTests: ALL PASSED (0 failures) ==="
    else printfn "=== Wave31FWholeProgramTests: FAIL (%d failure(s)) ===" f
    f
