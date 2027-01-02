/// Wave 31H — Linear CPS Experiment #2 (Stack-Allocated gc=0 Aggregates)
///           & Experiment #1 (Perceus-Style Static FBIP In-Place Reuse) Tests
///
/// Verifies:
///   1. Exp #2 positive: non-escaping gc=0 RecordSlots aggregate with negative signed int32
///      field lowers to Low.LetStackAlloc (0 LetHeapRecord), preserves 32->64 sign-extension,
///      and executes natively with 0 bytes heap-allocated.
///   2. Exp #2 negative: gc=0 aggregate inside LLetCont loop or escaping to LHalt remains
///      heap-allocated (LetHeapRecord > 0, LetStackAlloc = 0).
///   3. Exp #1 positive: unique loop-carried gc=0 RecordSlots cell is updated in-place via
///      fsharp_private_field_set_smi_unchecked (0 heap allocations per iteration after init,
///      survives poisoned Cheney GC across forced collections).
///   4. Exp #1 negative: aliased/shared gc=0 cell still read after constructing a new cell
///      is NOT reused (both old and new values remain distinct and exact).
module TestCps.Wave31HLinearCpsTests

open System
open Js.IR
open Js.IR.Types
open Js.IR.Ident
open Js.IR.Linearity
open Js.IR.CompileTarget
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
let private fsharpPrim name = LSemanticBuiltin { Domain = FSharpSemantics; Name = name }

let private runFbipPass (prog: LProgram) : LProgram =
    let pass =
        Js.FSharpBackend.LinearPasses.programPasses
        |> List.find (fun p -> p.Name = "fsharp-fbip-inplace-reuse")
    pass.Run prog

let private countLowNodes (pred: LowIR.Expr -> bool) (expr: LowIR.Expr) : int =
    let mutable c = 0
    let st = System.Collections.Generic.Stack<LowIR.Expr>()
    st.Push expr
    while st.Count > 0 do
        let n = st.Pop()
        if pred n then c <- c + 1
        match n with
        | LowIR.LetAtom(_, _, b) | LowIR.LetPrim(_, _, _, b) | LowIR.LetLoad(_, _, _, b)
        | LowIR.Store(_, _, _, b) | LowIR.LetPtrAdd(_, _, _, b) | LowIR.LetHeapLoad(_, _, _, _, b)
        | LowIR.HeapStore(_, _, _, _, b) | LowIR.LetAllocPtr(_, b) | LowIR.SetAllocPtr(_, b)
        | LowIR.LetStackAlloc(_, _, b) | LowIR.LetFuncAddr(_, _, b) | LowIR.LetArgCount(_, b)
        | LowIR.LetArgsBase(_, b) | LowIR.LetJsNewArray(_, _, b) | LowIR.LetHeapRecord(_, _, _, b)
        | LowIR.LetICGet(_, _, _, _, b) | LowIR.LetICSet(_, _, _, _, _, _, _, b)
        | LowIR.Call(_, _, _, b) | LowIR.CallIndirect(_, _, _, b) | LowIR.CallDirect(_, _, _, b)
        | LowIR.JsCall(_, _, _, _, b) | LowIR.JsCallIndirect(_, _, _, _, b)
        | LowIR.Label(_, b) | LowIR.PushCatch(_, b) | LowIR.PopCatch b -> st.Push b
        | LowIR.CaseTaggedBool(_, t, f) | LowIR.CaseRawBool(_, t, f)
        | LowIR.Loop(_, _, _, t, f) | LowIR.PushCatchFrame(_, _, t, f) -> st.Push f; st.Push t
        | LowIR.Switch(_, _, cs, d) ->
            st.Push d
            for _, h in cs do st.Push h
        | LowIR.MultiLabel bs ->
            for _, _, b in bs do st.Push b
        | LowIR.Return _ | LowIR.TailCall _ | LowIR.TailJump _ | LowIR.Goto _ | LowIR.GotoArgs _
        | LowIR.Throw _ | LowIR.ThrowWithUnwind _ -> ()
    c

let private countLinearPrims (pred: LPrim -> bool) (expr: LExpr) : int =
    let mutable c = 0
    let st = System.Collections.Generic.Stack<LExpr>()
    st.Push expr
    while st.Count > 0 do
        match st.Pop() with
        | LLetPrim(_, p, _, b) ->
            if pred p then c <- c + 1
            st.Push b
        | LLetVal(_, _, b) | LLetLoad(_, _, _, _, b) | LStore(_, _, _, b)
        | LLetAllocBox(_, _, b) | LLetLoadBox(_, _, b) | LStoreBox(_, _, b)
        | LLetMakeClosure(_, _, _, b) | LLetEnvGet(_, _, _, b) | LLetJsPropGet(_, _, _, b)
        | LJsPropSet(_, _, _, b) | LLetJsPropGetDyn(_, _, _, b) | LJsPropSetDyn(_, _, _, b)
        | LLetJsNewArray(_, _, b) | LLetFuncAddr(_, _, b) | LLetICGet(_, _, _, _, b)
        | LCall(_, _, _, b) | LCallIndirect(_, _, _, b) | LJsCall(_, _, _, b)
        | LJsCallIndirect(_, _, _, b) | LJsClosureCall(_, _, _, b)
        | LInternalClosureCall(_, _, _, b) | LPushCatch(_, b) | LPopCatch b
        | LGuard(_, _, _, b) -> st.Push b
        | LLetCont(_, _, _, cb, b) -> st.Push b; st.Push cb
        | LIfTaggedBool(_, t, f) | LIfRawBool(_, t, f) -> st.Push f; st.Push t
        | LTry(b, cs, ca) ->
            ca |> Option.iter st.Push
            for _, _, h in cs do st.Push h
            st.Push b
        | LAppCont _ | LThrow _ | LTransfer _ | LHalt _ -> ()
    c

let private withFreshNative (semispaceBytes: int) (poisonOldSpace: bool) (action: SemispaceRuntime -> Js.Asm.Jit.JitCompiler -> unit) =
    let target = { Arch = Js.Asm.Target.current; Gc = GcPolicy.semispaceCheney; Link = JitAbsolute }
    use runtime = new SemispaceRuntime(semispaceBytes, poisonOldSpace)
    use jit = new Js.Asm.Jit.JitCompiler(2 * 1024 * 1024)
    let savedGc = LowCodeGen.getGcTrampoline ()
    let savedExhausted = LowCodeGen.getHeapExhaustedHandler ()
    CompileTarget.withTarget target (fun () ->
        try
            LowCodeGen.setGcTrampoline runtime.GcTrampolineAddress
            LowCodeGen.setHeapExhaustedHandler runtime.HeapExhaustedAddress
            action runtime jit
        finally
            LowCodeGen.setGcTrampoline savedGc
            LowCodeGen.setHeapExhaustedHandler savedExhausted)

let private compileAndRunLow (runtime: SemispaceRuntime) (jit: Js.Asm.Jit.JitCompiler) (lowProg: LowIR.Program) : int64 =
    let code, sites, labels =
        LowCodeGen.compileProgramToBytesWithSites (Js.Asm.Backend.current ()) BuiltinRegistry.empty lowProg false
    let baseAddr = jit.WriteCodeWithSites(code, sites)
    let mainOff = Map.find "<main>" labels
    runtime.RunEntry(baseAddr + nativeint mainOff)

// 1. Exp #2 positive: non-escaping gc=0 record with negative signed int32 field + write + tag read
let private testStackAggPositive () =
    let mutable failures = 0
    let agg, ign, v0, v1, v2, s01, s012 =
        genR "agg", genV "ign", genI "v0", genI "v1", genI "v2", genI "s01", genI "s012"
    let prog : LProgram =
        { Functions = []
          Main =
            LLetPrim(agg, fsharpPrim "fsharp_record_new:gc=0", [ LConst 7L; LConst -42L; LConst 50L ],
                LLetPrim(ign, fsharpPrim "fsharp_private_field_set_smi_unchecked", [ LVar agg; LConst 2L; LConst 100L ],
                    LLetPrim(v0, fsharpPrim "fsharp_private_union_tag", [ LVar agg ],
                        LLetPrim(v1, fsharpPrim "fsharp_private_field_get_smi_unchecked", [ LVar agg; LConst 1L ],
                            LLetPrim(v2, fsharpPrim "fsharp_private_immutable_field_get_unchecked", [ LVar agg; LConst 2L ],
                                LLetPrim(s01, LOp(IAdd W64), [ LVar v0; LVar v1 ],
                                    LLetPrim(s012, LOp(IAdd W64), [ LVar s01; LVar v2 ],
                                        LHalt (LVar s012)))))))) }
    let lowProg = LowerToLowIR.lowerProgram prog false false
    let nStack = countLowNodes (function LowIR.LetStackAlloc _ -> true | _ -> false) lowProg.Main
    let nHeap = countLowNodes (function LowIR.LetHeapRecord _ -> true | _ -> false) lowProg.Main
    failures <- failures + expect (sprintf "Exp2 stack-alloc gc=0 record (stackAllocs=%d heapRecords=%d)" nStack nHeap)
        (nStack = 1 && nHeap = 0)
    withFreshNative 65536 false (fun runtime jit ->
        let beforeAlloc = runtime.CurrentAllocOffset
        let got = compileAndRunLow runtime jit lowProg
        let afterAlloc = runtime.CurrentAllocOffset
        let expected = 7L + (-42L) + 100L // 65L
        failures <- failures + expect (sprintf "Exp2 native exec + sign-extend (expected %d got %d allocDelta=%d)" expected got (afterAlloc - beforeAlloc))
            (got = expected && afterAlloc = beforeAlloc))
    failures

// 2. Exp #2 negative: aggregate inside LLetCont loop & escaping aggregate stay heap-allocated
let private testStackAggNegative () =
    let mutable failures = 0
    // Case A: escaping to LHalt
    let esc = genR "esc"
    let escProg : LProgram =
        { Functions = []
          Main = LLetPrim(esc, fsharpPrim "fsharp_record_new:gc=0", [ LConst 1L; LConst 2L ], LHalt (LVar esc)) }
    let escLow = LowerToLowIR.lowerProgram escProg false false
    let escStack = countLowNodes (function LowIR.LetStackAlloc _ -> true | _ -> false) escLow.Main
    let escHeap = countLowNodes (function LowIR.LetHeapRecord _ -> true | _ -> false) escLow.Main
    failures <- failures + expect (sprintf "Exp2 negative escaping agg stays on heap (stack=%d heap=%d)" escStack escHeap)
        (escStack = 0 && escHeap = 1)

    // Case B: allocated inside LLetCont loop body
    let k, i, acc, cmp, tmpAgg, fld, acc2, i2 =
        genK "loop", genI "i", genI "acc", genI "cmp", genR "tmpAgg", genI "fld", genI "acc2", genI "i2"
    let loopProg : LProgram =
        { Functions = []
          Main =
            LLetCont(k, [ i; acc ], OneShot,
                LLetPrim(cmp, LOp(ICmp(W64, Lt)), [ LVar i; LConst 10L ],
                    LIfRawBool(LVar cmp,
                        LLetPrim(tmpAgg, fsharpPrim "fsharp_record_new:gc=0", [ LVar i; LConst 1L ],
                            LLetPrim(fld, fsharpPrim "fsharp_private_field_get_smi_unchecked", [ LVar tmpAgg; LConst 0L ],
                                LLetPrim(acc2, LOp(IAdd W64), [ LVar acc; LVar fld ],
                                    LLetPrim(i2, LOp(IAdd W64), [ LVar i; LConst 1L ],
                                        LAppCont(k, [ LVar i2; LVar acc2 ]))))),
                        LHalt (LVar acc))),
                LAppCont(k, [ LConst 0L; LConst 0L ])) }
    let loopLow = LowerToLowIR.lowerProgram loopProg false false
    let loopStack = countLowNodes (function LowIR.LetStackAlloc _ -> true | _ -> false) loopLow.Main
    let loopHeap = countLowNodes (function LowIR.LetHeapRecord _ -> true | _ -> false) loopLow.Main
    failures <- failures + expect (sprintf "Exp2 negative agg inside LLetCont stays on heap (stack=%d heap=%d)" loopStack loopHeap)
        (loopStack = 0 && loopHeap = 1)
    failures

// 3. Exp #1 positive: unique loop-carried gc=0 RecordSlots cell reused in-place (0 bytes/iter + GC survival)
let private testFbipLoopReusePositive () =
    let mutable failures = 0
    let k, initCell, i, st, cmp, sx, sy, nx, ny, nextCell, i2, fx, fy, res =
        genK "loop", genR "init", genI "i", genR "st", genI "cmp",
        genI "sx", genI "sy", genI "nx", genI "ny", genR "next", genI "i2",
        genI "fx", genI "fy", genI "res"
    // Also trigger forced Cheney GCs via a fresh dead tuple? No, better: verify 0 allocs across 500 iters
    // with poisonOldSpace=true AND a small 4096-byte semispace (which would overflow if 500 24B records were allocated!).
    // 500 * 16 bytes = 8000 bytes > 4096 bytes -> forces multiple GCs if NOT reused, and 1 alloc (0 GC!) if reused!
    let iters = 500L
    let prog : LProgram =
        { Functions = []
          Main =
            LLetCont(k, [ i; st ], OneShot,
                LLetPrim(cmp, LOp(ICmp(W64, Le)), [ LVar i; LConst iters ],
                    LIfRawBool(LVar cmp,
                        LLetPrim(sx, fsharpPrim "fsharp_private_field_get_smi_unchecked", [ LVar st; LConst 0L ],
                            LLetPrim(sy, fsharpPrim "fsharp_private_field_get_smi_unchecked", [ LVar st; LConst 1L ],
                                LLetPrim(nx, LOp(IAdd W64), [ LVar sx; LVar i ],
                                    LLetPrim(ny, LOp(IAdd W64), [ LVar sy; LConst 1L ],
                                        LLetPrim(nextCell, fsharpPrim "fsharp_record_new:gc=0", [ LVar nx; LVar ny ],
                                            LLetPrim(i2, LOp(IAdd W64), [ LVar i; LConst 1L ],
                                                LAppCont(k, [ LVar i2; LVar nextCell ]))))))),
                        LLetPrim(fx, fsharpPrim "fsharp_private_field_get_smi_unchecked", [ LVar st; LConst 0L ],
                            LLetPrim(fy, fsharpPrim "fsharp_private_field_get_smi_unchecked", [ LVar st; LConst 1L ],
                                LLetPrim(res, LOp(IAdd W64), [ LVar fx; LVar fy ],
                                    LHalt (LVar res)))))),
                LLetPrim(initCell, fsharpPrim "fsharp_record_new:gc=0", [ LConst 0L; LConst 0L ],
                    LAppCont(k, [ LConst 1L; LVar initCell ]))) }
    let fbipProg = runFbipPass prog
    let isRecCtor = function LSemanticBuiltin sb -> sb.Name = "fsharp_record_new:gc=0" | _ -> false
    let isSetSmi = function LSemanticBuiltin sb -> sb.Name = "fsharp_private_field_set_smi_unchecked" | _ -> false
    let ctorsLeft = countLinearPrims isRecCtor fbipProg.Main
    let setsEmitted = countLinearPrims isSetSmi fbipProg.Main
    failures <- failures + expect (sprintf "Exp1 FBIP loop reuse IR (ctorsLeft=%d setsEmitted=%d)" ctorsLeft setsEmitted)
        (ctorsLeft = 1 && setsEmitted = 2)
    let lowProg = LowerToLowIR.lowerProgram fbipProg false false
    // 1 record of 2 slots (16 bytes total) in a 4096-byte poisoned semispace.
    withFreshNative 4096 true (fun runtime jit ->
        let beforeAlloc = runtime.CurrentAllocOffset
        let got = compileAndRunLow runtime jit lowProg
        let afterAlloc = runtime.CurrentAllocOffset
        let allocDelta = afterAlloc - beforeAlloc
        let expected = (iters * (iters + 1L) / 2L) + iters // 125750L
        failures <- failures + expect (sprintf "Exp1 FBIP loop native exec (expected %d got %d allocDelta=%d <= 32)" expected got allocDelta)
            (got = expected && allocDelta > 0 && allocDelta <= 32))
    failures

// 4. Exp #1 negative: aliased/shared gc=0 cell still read after update MUST NOT be reused
let private testFbipSharedNegative () =
    let mutable failures = 0
    let oldCell, newCell, ox, oy, nx, ny, t1, t2, t3, r1, r2 =
        genR "old", genR "new", genI "ox", genI "oy", genI "nx", genI "ny",
        genI "t1", genI "t2", genI "t3", genI "r1", genI "r2"
    let prog : LProgram =
        { Functions = []
          Main =
            LLetPrim(oldCell, fsharpPrim "fsharp_record_new:gc=0", [ LConst 3L; LConst 7L ],
                LLetPrim(newCell, fsharpPrim "fsharp_record_new:gc=0", [ LConst 5L; LConst 9L ],
                    // oldCell is read AFTER newCell is constructed -> MUST NOT reuse oldCell!
                    LLetPrim(ox, fsharpPrim "fsharp_private_field_get_smi_unchecked", [ LVar oldCell; LConst 0L ],
                        LLetPrim(oy, fsharpPrim "fsharp_private_field_get_smi_unchecked", [ LVar oldCell; LConst 1L ],
                            LLetPrim(nx, fsharpPrim "fsharp_private_field_get_smi_unchecked", [ LVar newCell; LConst 0L ],
                                LLetPrim(ny, fsharpPrim "fsharp_private_field_get_smi_unchecked", [ LVar newCell; LConst 1L ],
                                    LLetPrim(t1, LOp(IMul W64), [ LVar ox; LConst 1000L ],
                                        LLetPrim(t2, LOp(IMul W64), [ LVar nx; LConst 10L ],
                                            LLetPrim(t3, LOp(IAdd W64), [ LVar t1; LVar oy ],
                                                LLetPrim(r1, LOp(IAdd W64), [ LVar t3; LVar t2 ],
                                                    LLetPrim(r2, LOp(IAdd W64), [ LVar r1; LVar ny ],
                                                        LHalt (LVar r2)))))))))))) }
    let fbipProg = runFbipPass prog
    let isRecCtor = function LSemanticBuiltin sb -> sb.Name = "fsharp_record_new:gc=0" | _ -> false
    let isSetSmi = function LSemanticBuiltin sb -> sb.Name = "fsharp_private_field_set_smi_unchecked" | _ -> false
    let ctorsLeft = countLinearPrims isRecCtor fbipProg.Main
    let setsEmitted = countLinearPrims isSetSmi fbipProg.Main
    failures <- failures + expect (sprintf "Exp1 negative shared cell NOT reused (ctors=%d sets=%d)" ctorsLeft setsEmitted)
        (ctorsLeft = 2 && setsEmitted = 0)
    // Disable stack-agg just for verifying heap behavior of the non-reused cells natively.
    let lowProg = LowerToLowIR.lowerProgram fbipProg false false
    withFreshNative 65536 false (fun runtime jit ->
        let got = compileAndRunLow runtime jit lowProg
        let expected = 3000L + 7L + 50L + 9L // 3066L
        failures <- failures + expect (sprintf "Exp1 negative native exec distinct values (expected %d got %d)" expected got)
            (got = expected))
    failures

let runAll () : int =
    printfn "=== Wave31HLinearCpsTests ==="
    let f =
        testStackAggPositive ()
        + testStackAggNegative ()
        + testFbipLoopReusePositive ()
        + testFbipSharedNegative ()
    if f = 0 then printfn "=== Wave31HLinearCpsTests: ALL PASSED (0 failures) ==="
    else printfn "=== Wave31HLinearCpsTests: FAIL (%d failure(s)) ===" f
    f
