/// Wave 31B — Symmetric Continuation Tiering Tests
///
/// Covers:
/// 1. `guardPassFailAndLazyBoxing`: pass fast path (0 hits, lazy 0 addr), fail path with
///    OnTransfer assumption disarm + Int/Float scalar boxing + lazy compile + cache reuse.
/// 2. `symmetricOsrUpDeoptDownReTierUp`: Tier-0 loop -> OSR-up (`liftLoopContinuation`) ->
///    guard fail -> lazy deopt residual -> re-tier-up -> exact result, PLUS 500-hop
///    O(1)-stack `CpsTransfer` `TailJump` ping-pong.
/// 3. `deepBetaInlineSingleFrameDeopt`: 3-deep `f -> g -> h` β-reduced via `inlineCalleeBeta`
///    (0 `CpsAppFun` remaining), single-frame residual deopt matching reference.
/// 4. `gcStressAcrossTierTransfer`: `SemispaceRuntime(16384, poisonOldSpace = true)`,
///    live `HeapNumber` + raw `Int` + raw `Float` in `liveArgs`, 3+ `ForceCollect()` across
///    transfer & float boxing, verifying object evacuation, packet root updates, and
///    `AllocPtr` sync/reload across the trampoline.
/// 5. `cpsPassesGuardFoldingAndElimination`: `sccpGvnPass` folds constant-true/false guards,
///    eliminates dominated duplicate guards, and performs lexical BCE inside guarded body.
module TestCps.TierTransferTests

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
open Js.IR.TierTransferCore
open Js.Runtime
open Js.Runtime.SemispaceRuntime
open Js.Runtime.TierTransferRuntime

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private EntryDelegate = delegate of nativeint -> int64

let private expect label condition =
    if condition then
        printfn "  PASS: %s" label
        0
    else
        printfn "  FAIL: %s" label
        1

let private genI name = Ident.genStated name ValueKind.Int
let private genV name = Ident.genStated name ValueKind.Value
let private genR name = Ident.genStated name ValueKind.Ref
let private genA name = Ident.genStated name ValueKind.RawAddr
let private genK name = Ident.gen name
let private runtimePrim name = CpsSemanticBuiltin { Domain = RuntimeSemantics; Name = name }

let private testOptOpts : OptimizeOptions =
    { AdminContinuations = true
      ForwardContinuations = true
      InlineSingleUseContinuations = true
      InlineSmallMultiUseContinuations = false
      PruneContinuationParams = true
      Cleanup = true
      FoldConstantBranches = true
      PurePrimitiveDce = true
      RemoveUnusedContinuations = true
      ContifyFunctions = true
      InlineFunctions = false
      DropDeadFunctions = false
      CommuteContinuations = false
      FoldConstructors = false
      GvnSccp = true
      Licm = true
      Lsr = true
      Dse = true
      Sink = false
      WholeProgram = false
      VerifyAfterEveryPass = true
      MaxIterations = 4
      MaxInlineNodes = 80L
      MaxMultiInlineNodes = 1L
      MaxMultiInlineTotalNodes = 16L
      MaxMultiInlineUses = 4 }

let private withFreshRuntime (semispaceBytes: int) (poisonOldSpace: bool) (action: SemispaceRuntime -> Js.Asm.Jit.JitCompiler -> BuiltinRegistry -> unit) =
    let target = { Arch = Js.Asm.Target.current; Gc = GcPolicy.semispaceCheney; Link = JitAbsolute }
    use runtime = new SemispaceRuntime(semispaceBytes, poisonOldSpace)
    use jit = new Js.Asm.Jit.JitCompiler(1024 * 1024)
    let builtins = BuiltinRegistry.empty
    let savedGc = LowCodeGen.getGcTrampoline ()
    let savedExhausted = LowCodeGen.getHeapExhaustedHandler ()
    let floatBoxer bits = boxFloat64InContext runtime.ContextAddress runtime.GcTrampolineAddress bits
    CompileTarget.withTarget target (fun () ->
        try
            LowCodeGen.setGcTrampoline runtime.GcTrampolineAddress
            LowCodeGen.setHeapExhaustedHandler runtime.HeapExhaustedAddress
            withJitResidualCompilerAndHeap jit builtins false testOptOpts (Some floatBoxer) (fun () -> runtime.HeapBase) (fun () ->
                action runtime jit builtins)
        finally
            LowCodeGen.setGcTrampoline savedGc
            LowCodeGen.setHeapExhaustedHandler savedExhausted)

let private compileAndRunCps (runtime: SemispaceRuntime) (jit: Js.Asm.Jit.JitCompiler) (builtins: BuiltinRegistry) (prog: CpsProgram) : int64 =
    let optProg, _ = optimizeProgramWithOptions testOptOpts prog
    let linProg = Linearity.linearizeProgram optProg
    let lowProg = LowerToLowIR.lowerProgram linProg false false
    let code, sites, labels =
        LowCodeGen.compileProgramToBytesWithSites (Js.Asm.Backend.current ()) builtins lowProg false
    let baseAddr = jit.WriteCodeWithSites(code, sites)
    let mainOff = Map.find "<main>" labels
    runtime.RunEntry(baseAddr + nativeint mainOff)

let private compileFunctionAddr (jit: Js.Asm.Jit.JitCompiler) (builtins: BuiltinRegistry) (funDef: CpsFunDef) : int64 =
    compileResidualInJit jit builtins false testOptOpts funDef

let private readFloatBitsFromRef (heapBase: int64) (taggedRef: int64) : int64 =
    let objAddr = heapBase + int64 (uint32 taggedRef)
    Marshal.ReadInt64(nativeint (objAddr + int64 JitConvention.HeapNumber.bitsSlot))

// ============================================================================
// Test 1: CpsGuard pass/fail + cold stub packing + Int/Float boxing + cache reuse
// ============================================================================

let private guardPassFailAndLazyBoxing () =
    clearSitesForTesting ()
    let mutable failures = 0
    withFreshRuntime 65536 false (fun runtime jit builtins ->
        let mutable compileCount = 0
        let mutable disarmed = false
        let xSlot = genI "xSlot"
        let fSlot = genI "fSlot"
        let resX = genV "resX"
        let resF = genV "resF"
        let unboxedX = genI "unboxedX"
        let hb = genA "hb"
        let fMask = genI "fMask"
        let fAbs = genA "fAbs"
        let fPayloadAddr = genA "fPayloadAddr"
        let fBits = genI "fBits"
        let sum = genI "sum"

        let siteId = allocSiteId ()
        let site : TransferSite =
            { SiteId = siteId
              Direction = DeoptDown
              Slots =
                [| { Name = xSlot; SourceKind = ValueKind.Int; TargetKind = ValueKind.Value; BoxMode = BoxJsInt }
                   { Name = fSlot; SourceKind = ValueKind.Int; TargetKind = ValueKind.Value; BoxMode = BoxFloat64 } |]
              ResidualBuilder = fun () ->
                // Unpack boxed SMI x and boxed HeapNumber f, unbox both, return (x * 10 + int(fBits = 3.5)).
                let body =
                    CpsLetPrim(unboxedX, CpsOp(IShr W64), [CpsVar resX; CpsConst 3L],
                        CpsLetPrim(hb, runtimePrim "HeapBase", [],
                            CpsLetPrim(fMask, CpsOp(IAnd W64), [CpsVar resF; CpsConst 0xFFFFFFFFL],
                                CpsLetPrim(fAbs, CpsOp(IAdd W64), [CpsVar hb; CpsVar fMask],
                                    CpsLetPrim(fPayloadAddr, CpsOp(IAdd W64), [CpsVar fAbs; CpsConst 4L],
                                        CpsLetLoad(fBits, W64, LoadKind.stated ValueKind.Int, CpsVar fPayloadAddr,
                                            CpsLetPrim(sum, CpsOp(IAdd W64), [CpsVar unboxedX; CpsVar fBits],
                                                CpsHalt(CpsVar sum))))))))
                makeResidualFunDef siteId ValueKind.Int [ (resX, ValueKind.Value); (resF, ValueKind.Value) ] body
              OnTransfer = Some (fun _ _ -> disarmed <- true)
              AdaptPacket = None
              CompileResidual = Some (fun fd ->
                compileCount <- compileCount + 1
                compileFunctionAddr jit builtins fd)
              FallbackSiteId = None
              CompiledAddr = 0L
              HitCount = 0L }
        registerSite site |> ignore

        let floatVal = BitConverter.DoubleToInt64Bits(3.5)
        let makeProg (flagVal: int64) (xVal: int64) : CpsProgram =
            let flag = genI "flag"
            let x = genI "x"
            let f = genI "f"
            let fast = genI "fast"
            { Functions = []
              Main =
                CpsLetVal(flag, CpsConst flagVal,
                    CpsLetVal(x, CpsConst xVal,
                        CpsLetVal(f, CpsConst floatVal,
                            CpsGuard(CpsVar flag, siteId, [CpsVar x; CpsVar f],
                                CpsLetPrim(fast, CpsOp(IAdd W64), [CpsVar x; CpsConst 100L],
                                    CpsHalt(CpsVar fast)))))) }

        // 1. Pass path: guard succeeds, never transfers, never compiles residual.
        let passRes = compileAndRunCps runtime jit builtins (makeProg 1L 42L)
        failures <- failures + expect "guard pass returns fast-path result 142" (passRes = 142L)
        failures <- failures + expect "guard pass leaves HitCount = 0 and CompiledAddr = 0" (site.HitCount = 0L && site.CompiledAddr = 0L && compileCount = 0 && not disarmed)

        // 2. First fail path: transfers, disarms, boxes Int + Float, lazily compiles residual.
        let failRes1 = compileAndRunCps runtime jit builtins (makeProg 0L 42L)
        let expected = 42L + floatVal
        failures <- failures + expect "guard fail #1 returns boxed-and-unboxed result" (failRes1 = expected)
        failures <- failures + expect "guard fail #1 disarms, HitCount=1, compileCount=1" (disarmed && site.HitCount = 1L && compileCount = 1 && site.CompiledAddr <> 0L)

        // 3. Second fail path: reuses cached CompiledAddr (compileCount stays 1).
        let failRes2 = compileAndRunCps runtime jit builtins (makeProg 0L 99L)
        failures <- failures + expect "guard fail #2 returns exact result 99+floatBits" (failRes2 = 99L + floatVal)
        failures <- failures + expect "guard fail #2 reuses cached residual (compileCount=1, HitCount=2)" (site.HitCount = 2L && compileCount = 1))
    failures

// ============================================================================
// Test 2: Symmetric OSR-up -> guard fail -> lazy deopt -> re-tier-up + 500-hop ping-pong
// ============================================================================

let private symmetricOsrUpDeoptDownReTierUp () =
    clearSitesForTesting ()
    let mutable failures = 0
    withFreshRuntime 65536 false (fun runtime jit builtins ->
        let mutable tier1Hit = false
        let mutable deoptHit = false
        let mutable tier2Hit = false

        let osrSite = allocSiteId ()
        let deoptSite = allocSiteId ()
        let retierSite = allocSiteId ()

        // Build source Tier-1 CPS containing a recursive OneShot loop `loop(i, acc)` with free var `limit`.
        // At i = 5, guard fails if `specialMode = 0` and deopts!
        let limitVar = genI "limit"
        let modeVar = genI "mode"
        let loopK = genK "loopK"
        let iP = genI "i"
        let accP = genI "acc"
        let cmp = genI "cmp"
        let isFive = genI "isFive"
        let guardOk = genI "guardOk"
        let nextI = genI "nextI"
        let nextAcc = genI "nextAcc"
        let bodySource =
            CpsLetCont(loopK, [iP; accP], OneShot,
                CpsLetPrim(cmp, CpsOp(ICmp(W64, Lt)), [CpsVar iP; CpsVar limitVar],
                    CpsIfRawBool(CpsVar cmp,
                        CpsLetPrim(isFive, CpsOp(ICmp(W64, Ne)), [CpsVar iP; CpsConst 5L],
                            CpsLetPrim(guardOk, CpsOp(IOr W64), [CpsVar isFive; CpsVar modeVar],
                                CpsGuard(CpsVar guardOk, deoptSite, [CpsVar iP; CpsVar accP; CpsVar limitVar],
                                    CpsLetPrim(nextI, CpsOp(IAdd W64), [CpsVar iP; CpsConst 1L],
                                        CpsLetPrim(nextAcc, CpsOp(IAdd W64), [CpsVar accP; CpsVar iP],
                                            CpsAppCont(loopK, [CpsVar nextI; CpsVar nextAcc])))))),
                        CpsHalt(CpsVar accP))),
                CpsAppCont(loopK, [CpsConst 0L; CpsConst 0L]))

        // Use liftLoopContinuation to lift `loopK` into a standalone 0-param OSR-in function!
        let liftedOpt = liftLoopContinuation loopK ValueKind.Int bodySource
        failures <- failures + expect "liftLoopContinuation finds loopK and computes free vars" liftedOpt.IsSome
        let liftedFn, liftedParams = liftedOpt.Value
        failures <- failures + expect "liftLoopContinuation includes loop params + free vars limit & mode" (
            List.contains iP liftedParams &&
            List.contains accP liftedParams &&
            List.contains limitVar liftedParams &&
            List.contains modeVar liftedParams)

        let slotOf (id: Ident) =
            { Name = id
              SourceKind = match id.Kind with ValueSome k -> k | ValueNone -> ValueKind.Int
              TargetKind = match id.Kind with ValueSome k -> k | ValueNone -> ValueKind.Int
              BoxMode = KeepRaw }

        // Tier-2 loop: resumes at (i, acc, limit), adds +1000 bonus to prove Tier-2 ran, finishes loop!
        let t2i = genI "t2i"
        let t2acc = genI "t2acc"
        let t2lim = genI "t2lim"
        let t2li = genI "t2li"
        let t2lacc = genI "t2lacc"
        let t2loop = genK "t2loop"
        let t2cmp = genI "t2cmp"
        let t2ni = genI "t2ni"
        let t2na = genI "t2na"
        let t2Bonus = genI "t2bonus"
        registerSite {
            SiteId = retierSite
            Direction = OsrUp
            Slots = [| slotOf t2i; slotOf t2acc; slotOf t2lim |]
            ResidualBuilder = fun () ->
                let body =
                    CpsLetCont(t2loop, [t2li; t2lacc], OneShot,
                        CpsLetPrim(t2cmp, CpsOp(ICmp(W64, Lt)), [CpsVar t2li; CpsVar t2lim],
                            CpsIfRawBool(CpsVar t2cmp,
                                CpsLetPrim(t2ni, CpsOp(IAdd W64), [CpsVar t2li; CpsConst 1L],
                                    CpsLetPrim(t2na, CpsOp(IAdd W64), [CpsVar t2lacc; CpsVar t2li],
                                        CpsAppCont(t2loop, [CpsVar t2ni; CpsVar t2na]))),
                                CpsLetPrim(t2Bonus, CpsOp(IAdd W64), [CpsVar t2lacc; CpsConst 1000L],
                                    CpsHalt(CpsVar t2Bonus)))),
                        CpsAppCont(t2loop, [CpsVar t2i; CpsVar t2acc]))
                makeResidualFunDef retierSite ValueKind.Int
                    [ (t2i, ValueKind.Int); (t2acc, ValueKind.Int); (t2lim, ValueKind.Int) ] body
            OnTransfer = Some (fun _ _ -> tier2Hit <- true)
            AdaptPacket = None
            CompileResidual = None
            FallbackSiteId = None
            CompiledAddr = 0L
            HitCount = 0L } |> ignore

        // Deopt residual: handles iteration i=5 cleanly (adds i to acc, increments i), then re-tiers-up to Tier-2!
        let di = genI "di"
        let dacc = genI "dacc"
        let dlim = genI "dlim"
        let dni = genI "dni"
        let dnacc = genI "dnacc"
        registerSite {
            SiteId = deoptSite
            Direction = DeoptDown
            Slots = [| slotOf di; slotOf dacc; slotOf dlim |]
            ResidualBuilder = fun () ->
                let body =
                    CpsLetPrim(dnacc, CpsOp(IAdd W64), [CpsVar dacc; CpsVar di],
                        CpsLetPrim(dni, CpsOp(IAdd W64), [CpsVar di; CpsConst 1L],
                            CpsTransfer(retierSite, [CpsVar dni; CpsVar dnacc; CpsVar dlim])))
                makeResidualFunDef deoptSite ValueKind.Int
                    [ (di, ValueKind.Int); (dacc, ValueKind.Int); (dlim, ValueKind.Int) ] body
            OnTransfer = Some (fun _ _ -> deoptHit <- true)
            AdaptPacket = None
            CompileResidual = None
            FallbackSiteId = None
            CompiledAddr = 0L
            HitCount = 0L } |> ignore

        // OSR-up site pointing at the lifted Tier-1 loop function.
        registerSite {
            SiteId = osrSite
            Direction = OsrUp
            Slots = liftedParams |> List.map slotOf |> List.toArray
            ResidualBuilder = fun () -> liftedFn
            OnTransfer = Some (fun _ _ -> tier1Hit <- true)
            AdaptPacket = None
            CompileResidual = None
            FallbackSiteId = None
            CompiledAddr = 0L
            HitCount = 0L } |> ignore

        // Tier-0 runs iterations 0, 1 (acc = 1), then OSR-ups at i = 2 with live state matching liftedParams!
        let valFor id =
            if id = iP then CpsConst 2L
            elif id = accP then CpsConst 1L
            elif id = limitVar then CpsConst 10L
            elif id = modeVar then CpsConst 0L
            else CpsConst 0L
        let tier0Prog : CpsProgram =
            { Functions = []
              Main = CpsTransfer(osrSite, liftedParams |> List.map valFor) }
        let res = compileAndRunCps runtime jit builtins tier0Prog
        // sum(0..9) = 45, plus Tier-2 bonus 1000 = 1045.
        failures <- failures + expect "full OSR-up -> deopt -> re-tier-up returns 1045" (res = 1045L)
        failures <- failures + expect "all three tier transfers fired" (tier1Hit && deoptHit && tier2Hit)

        // O(1) stack ping-pong: 500 alternating TailJumps between siteA and siteB!
        let pingSite = allocSiteId ()
        let pongSite = allocSiteId ()
        let pRem = genI "pRem"
        let pAcc = genI "pAcc"
        let pCmp = genI "pCmp"
        let pRem1 = genI "pRem1"
        let pAcc1 = genI "pAcc1"
        let qRem = genI "qRem"
        let qAcc = genI "qAcc"
        let qCmp = genI "qCmp"
        let qRem1 = genI "qRem1"
        let qAcc1 = genI "qAcc1"
        registerSite {
            SiteId = pingSite
            Direction = OsrUp
            Slots = [| slotOf pRem; slotOf pAcc |]
            ResidualBuilder = fun () ->
                let body =
                    CpsLetPrim(pCmp, CpsOp(ICmp(W64, Gt)), [CpsVar pRem; CpsConst 0L],
                        CpsIfRawBool(CpsVar pCmp,
                            CpsLetPrim(pRem1, CpsOp(ISub W64), [CpsVar pRem; CpsConst 1L],
                                CpsLetPrim(pAcc1, CpsOp(IAdd W64), [CpsVar pAcc; CpsConst 1L],
                                    CpsTransfer(pongSite, [CpsVar pRem1; CpsVar pAcc1]))),
                            CpsHalt(CpsVar pAcc)))
                makeResidualFunDef pingSite ValueKind.Int [ (pRem, ValueKind.Int); (pAcc, ValueKind.Int) ] body
            OnTransfer = None
            AdaptPacket = None
            CompileResidual = None
            FallbackSiteId = None
            CompiledAddr = 0L
            HitCount = 0L } |> ignore
        registerSite {
            SiteId = pongSite
            Direction = DeoptDown
            Slots = [| slotOf qRem; slotOf qAcc |]
            ResidualBuilder = fun () ->
                let body =
                    CpsLetPrim(qCmp, CpsOp(ICmp(W64, Gt)), [CpsVar qRem; CpsConst 0L],
                        CpsIfRawBool(CpsVar qCmp,
                            CpsLetPrim(qRem1, CpsOp(ISub W64), [CpsVar qRem; CpsConst 1L],
                                CpsLetPrim(qAcc1, CpsOp(IAdd W64), [CpsVar qAcc; CpsConst 2L],
                                    CpsTransfer(pingSite, [CpsVar qRem1; CpsVar qAcc1]))),
                            CpsHalt(CpsVar qAcc)))
                makeResidualFunDef pongSite ValueKind.Int [ (qRem, ValueKind.Int); (qAcc, ValueKind.Int) ] body
            OnTransfer = None
            AdaptPacket = None
            CompileResidual = None
            FallbackSiteId = None
            CompiledAddr = 0L
            HitCount = 0L } |> ignore
        let pingPongProg : CpsProgram =
            { Functions = []
              Main = CpsTransfer(pingSite, [CpsConst 500L; CpsConst 0L]) }
        let ppRes = compileAndRunCps runtime jit builtins pingPongProg
        // 250 hops by ping (+1) + 250 hops by pong (+2) = 750.
        failures <- failures + expect "500-hop TailJump ping-pong returns 750 in O(1) stack" (ppRes = 750L))
    failures

// ============================================================================
// Test 3: 3-deep β-reduction inlining with single-frame residual deopt
// ============================================================================

let private deepBetaInlineSingleFrameDeopt () =
    clearSitesForTesting ()
    let mutable failures = 0
    withFreshRuntime 65536 false (fun runtime jit builtins ->
        let deoptSite = allocSiteId ()
        // h(z, flag): guard flag; on pass return z * 3; on fail deopt with z -> residual returns z * 3 + 7.
        // g(y, flag): h(y + 2, flag) + 10.
        // f(x, flag): g(x * 2, flag) + 100.
        let hz = genI "hz"
        let hflag = genI "hflag"
        let hmul = genI "hmul"
        let hFn : CpsFunDef =
            { Name = genI "h"
              Params = [ hz; hflag ]
              Conv = FunConv.plain
              Body =
                CpsGuard(CpsVar hflag, deoptSite, [CpsVar hz],
                    CpsLetPrim(hmul, CpsOp(IMul W64), [CpsVar hz; CpsConst 3L],
                        CpsHalt(CpsVar hmul))) }

        let gy = genI "gy"
        let gflag = genI "gflag"
        let gy2 = genI "gy2"
        let kg = genK "kg"
        let gr = genI "gr"
        let gres = genI "gres"
        let gInlined =
            CpsLetPrim(gy2, CpsOp(IAdd W64), [CpsVar gy; CpsConst 2L],
                CpsLetCont(kg, [gr], OneShot,
                    CpsLetPrim(gres, CpsOp(IAdd W64), [CpsVar gr; CpsConst 10L],
                        CpsHalt(CpsVar gres)),
                    inlineCalleeBeta hFn [CpsVar gy2; CpsVar gflag] kg))
        let gFn : CpsFunDef =
            { Name = genI "g"
              Params = [ gy; gflag ]
              Conv = FunConv.plain
              Body = gInlined }

        let fx = genI "fx"
        let fflag = genI "fflag"
        let fx2 = genI "fx2"
        let kf = genK "kf"
        let fr = genI "fr"
        let fres = genI "fres"
        let fInlined =
            CpsLetPrim(fx2, CpsOp(IMul W64), [CpsVar fx; CpsConst 2L],
                CpsLetCont(kf, [fr], OneShot,
                    CpsLetPrim(fres, CpsOp(IAdd W64), [CpsVar fr; CpsConst 100L],
                        CpsHalt(CpsVar fres)),
                    inlineCalleeBeta gFn [CpsVar fx2; CpsVar fflag] kf))

        let hasAnyAppFun (e: CpsExpr) =
            let mutable found = false
            let st = System.Collections.Generic.Stack<CpsExpr>()
            st.Push e
            while not found && st.Count > 0 do
                match st.Pop() with
                | CpsAppFun _ -> found <- true
                | CpsLetVal(_, _, b) | CpsLetPrim(_, _, _, b) | CpsLetLoad(_, _, _, _, b)
                | CpsStore(_, _, _, b) | CpsGuard(_, _, _, b) | CpsPushCatch(_, b) | CpsPopCatch b -> st.Push b
                | CpsLetCont(_, _, _, cb, b) -> st.Push b; st.Push cb
                | CpsIfRawBool(_, t, f) | CpsIfTaggedBool(_, t, f) -> st.Push f; st.Push t
                | _ -> ()
            found
        failures <- failures + expect "3-deep beta-reduction leaves 0 CpsAppFun nodes" (not (hasAnyAppFun fInlined))

        // Single-frame deopt residual covering h -> k_g -> k_f directly: (z * 3 + 7) + 10 + 100
        let rz = genI "rz"
        let r1 = genI "r1"
        let r2 = genI "r2"
        let r3 = genI "r3"
        let r4 = genI "r4"
        registerSite {
            SiteId = deoptSite
            Direction = DeoptDown
            Slots = [| { Name = rz; SourceKind = ValueKind.Int; TargetKind = ValueKind.Int; BoxMode = KeepRaw } |]
            ResidualBuilder = fun () ->
                let body =
                    CpsLetPrim(r1, CpsOp(IMul W64), [CpsVar rz; CpsConst 3L],
                        CpsLetPrim(r2, CpsOp(IAdd W64), [CpsVar r1; CpsConst 7L],
                            CpsLetPrim(r3, CpsOp(IAdd W64), [CpsVar r2; CpsConst 10L],
                                CpsLetPrim(r4, CpsOp(IAdd W64), [CpsVar r3; CpsConst 100L],
                                    CpsHalt(CpsVar r4)))))
                makeResidualFunDef deoptSite ValueKind.Int [ (rz, ValueKind.Int) ] body
            OnTransfer = None
            AdaptPacket = None
            CompileResidual = None
            FallbackSiteId = None
            CompiledAddr = 0L
            HitCount = 0L } |> ignore

        let makeProg (xVal: int64) (flagVal: int64) : CpsProgram =
            { Functions = []
              Main =
                CpsLetVal(fx, CpsConst xVal,
                    CpsLetVal(fflag, CpsConst flagVal, fInlined)) }

        // x=5 => fx2=10 => gy2=12 => pass: 12*3 + 10 + 100 = 146; fail: 12*3 + 7 + 10 + 100 = 153
        let passRes = compileAndRunCps runtime jit builtins (makeProg 5L 1L)
        let failRes = compileAndRunCps runtime jit builtins (makeProg 5L 0L)
        failures <- failures + expect "3-deep beta pass path returns 146" (passRes = 146L)
        failures <- failures + expect "3-deep beta single-frame deopt returns 153" (failRes = 153L))
    failures

// ============================================================================
// Test 4: GC stress across tier transfer (poisoned semispace + 3 ForceCollect)
// ============================================================================

let private gcStressAcrossTierTransfer () =
    clearSitesForTesting ()
    let mutable failures = 0
    withFreshRuntime 16384 true (fun runtime jit builtins ->
        let origBits = BitConverter.DoubleToInt64Bits(12.25)
        let rawFloatBits = BitConverter.DoubleToInt64Bits(7.75)
        let liveObjRef = boxFloat64InContext runtime.ContextAddress runtime.GcTrampolineAddress origBits
        let objSlot = genV "objSlot"
        let intSlot = genI "intSlot"
        let fltSlot = genI "fltSlot"

        let rObj = genV "rObj"
        let rInt = genI "rInt"
        let rFlt = genV "rFlt"
        let hb = genA "hb"
        let m1 = genI "m1"
        let a1 = genA "a1"
        let p1 = genA "p1"
        let b1 = genI "b1"
        let m2 = genI "m2"
        let a2 = genA "a2"
        let p2 = genA "p2"
        let b2 = genI "b2"
        let ap = genA "ap"
        let newAp = genA "newAp"
        let hdr = genI "hdr"
        let pNew = genA "pNew"
        let dummy = genI "dummy"
        let s1 = genI "s1"
        let s2 = genI "s2"
        let gcSite = allocSiteId ()
        let mutable allocBeforeResidual = 0L
        let mutable allocAfterResidual = 0L

        registerSite {
            SiteId = gcSite
            Direction = DeoptDown
            Slots =
                [| { Name = objSlot; SourceKind = ValueKind.Value; TargetKind = ValueKind.Value; BoxMode = KeepRaw }
                   { Name = intSlot; SourceKind = ValueKind.Int; TargetKind = ValueKind.Int; BoxMode = KeepRaw }
                   { Name = fltSlot; SourceKind = ValueKind.Int; TargetKind = ValueKind.Value; BoxMode = BoxFloat64 } |]
            ResidualBuilder = fun () ->
                // Trigger a 3rd GC AFTER float boxing while both rObj and boxed rFlt sit in the active packet!
                runtime.ForceCollect()
                allocBeforeResidual <- runtime.CurrentAllocOffset
                // Read moved rObj bits + newly boxed rFlt bits, AND bump AllocPtr by 16 bytes for a new HeapNumber.
                let body =
                    CpsLetPrim(hb, runtimePrim "HeapBase", [],
                        CpsLetPrim(m1, CpsOp(IAnd W64), [CpsVar rObj; CpsConst 0xFFFFFFFFL],
                            CpsLetPrim(a1, CpsOp(IAdd W64), [CpsVar hb; CpsVar m1],
                                CpsLetPrim(p1, CpsOp(IAdd W64), [CpsVar a1; CpsConst 4L],
                                    CpsLetLoad(b1, W64, LoadKind.stated ValueKind.Int, CpsVar p1,
                                        CpsLetPrim(m2, CpsOp(IAnd W64), [CpsVar rFlt; CpsConst 0xFFFFFFFFL],
                                            CpsLetPrim(a2, CpsOp(IAdd W64), [CpsVar hb; CpsVar m2],
                                                CpsLetPrim(p2, CpsOp(IAdd W64), [CpsVar a2; CpsConst 4L],
                                                    CpsLetLoad(b2, W64, LoadKind.stated ValueKind.Int, CpsVar p2,
                                                        CpsLetPrim(ap, runtimePrim "AllocPtr", [],
                                                            CpsLetVal(hdr, CpsConst 0x4200L,
                                                                CpsStore(W32, CpsVar ap, CpsVar hdr,
                                                                    CpsLetPrim(pNew, CpsOp(IAdd W64), [CpsVar ap; CpsConst 4L],
                                                                        CpsStore(W64, CpsVar pNew, CpsConst 123456L,
                                                                            CpsLetPrim(newAp, CpsOp(IAdd W64), [CpsVar ap; CpsConst 16L],
                                                                                CpsLetPrim(dummy, runtimePrim "AllocPtrSet", [CpsVar newAp],
                                                                                    CpsLetPrim(s1, CpsOp(IXor W64), [CpsVar b1; CpsVar b2],
                                                                                        CpsLetPrim(s2, CpsOp(IAdd W64), [CpsVar s1; CpsVar rInt],
                                                                                            CpsHalt(CpsVar s2)))))))))))))))))))
                makeResidualFunDef gcSite ValueKind.Int
                    [ (rObj, ValueKind.Value); (rInt, ValueKind.Int); (rFlt, ValueKind.Value) ] body
            OnTransfer = Some (fun _ _ ->
                // Force TWO Cheney collections with 0xCC poisoning before float boxing!
                runtime.ForceCollect()
                runtime.ForceCollect())
            AdaptPacket = None
            CompileResidual = None
            FallbackSiteId = None
            CompiledAddr = 0L
            HitCount = 0L } |> ignore

        let vObj = genV "vObj"
        let vInt = genI "vInt"
        let vFlt = genI "vFlt"
        let prog : CpsProgram =
            { Functions = []
              Main =
                CpsLetVal(vObj, CpsConst liveObjRef,
                    CpsLetVal(vInt, CpsConst 31337L,
                        CpsLetVal(vFlt, CpsConst rawFloatBits,
                            CpsGuard(CpsConst 0L, gcSite, [CpsVar vObj; CpsVar vInt; CpsVar vFlt],
                                CpsHalt(CpsConst -1L))))) }

        let res = compileAndRunCps runtime jit builtins prog
        allocAfterResidual <- runtime.CurrentAllocOffset
        let expected = (origBits ^^^ rawFloatBits) + 31337L
        failures <- failures + expect "GC-stressed transfer returns exact checksum after 3 poisoned collections" (res = expected)
        failures <- failures + expect "at least 3 Cheney collections occurred during transfer" (runtime.CollectionCount >= 3)
        failures <- failures + expect "AllocPtr synced and advanced by residual nursery allocation" (allocAfterResidual >= allocBeforeResidual + 16L))
    failures

// ============================================================================
// Test 5: CpsPasses.sccpGvnPass guard folding, duplicate elimination & lexical BCE
// ============================================================================

let private cpsPassesGuardFoldingAndElimination () =
    let mutable failures = 0
    let countGuards (e: CpsExpr) =
        let mutable n = 0
        let st = System.Collections.Generic.Stack<CpsExpr>()
        st.Push e
        while st.Count > 0 do
            match st.Pop() with
            | CpsGuard(_, _, _, b) -> n <- n + 1; st.Push b
            | CpsLetVal(_, _, b) | CpsLetPrim(_, _, _, b) | CpsLetLoad(_, _, _, _, b)
            | CpsStore(_, _, _, b) | CpsPushCatch(_, b) | CpsPopCatch b -> st.Push b
            | CpsLetCont(_, _, _, cb, b) -> st.Push b; st.Push cb
            | CpsIfRawBool(_, t, f) | CpsIfTaggedBool(_, t, f) -> st.Push f; st.Push t
            | _ -> ()
        n
    let hasTransfer (e: CpsExpr) =
        let mutable found = false
        let st = System.Collections.Generic.Stack<CpsExpr>()
        st.Push e
        while not found && st.Count > 0 do
            match st.Pop() with
            | CpsTransfer _ -> found <- true
            | CpsGuard(_, _, _, b) | CpsLetVal(_, _, b) | CpsLetPrim(_, _, _, b)
            | CpsLetLoad(_, _, _, _, b) | CpsStore(_, _, _, b) | CpsPushCatch(_, b) | CpsPopCatch b -> st.Push b
            | CpsLetCont(_, _, _, cb, b) -> st.Push b; st.Push cb
            | CpsIfRawBool(_, t, f) | CpsIfTaggedBool(_, t, f) -> st.Push f; st.Push t
            | _ -> ()
        found

    // 5a. Constant-true guard eliminated; dominated duplicate guard eliminated; lexical BCE inside guarded body.
    let i = genI "i"
    let len = genI "len"
    let cGe0 = genI "cGe0"
    let cLt = genI "cLt"
    let cLtDup = genI "cLtDup"
    let cU = genI "cU"
    let progA : CpsProgram =
        { Functions = [
            { Name = genI "f"
              Params = [ i; len ]
              Conv = FunConv.plain
              Body =
                CpsGuard(CpsConst 1L, 1, [],
                    CpsLetPrim(cGe0, CpsOp(ICmp(W64, Ge)), [CpsVar i; CpsConst 0L],
                        CpsGuard(CpsVar cGe0, 2, [CpsVar i],
                            CpsLetPrim(cLt, CpsOp(ICmp(W64, Lt)), [CpsVar i; CpsVar len],
                                CpsGuard(CpsVar cLt, 3, [CpsVar i; CpsVar len],
                                    // Dominated duplicate guard: cLt is known 1L here!
                                    CpsLetPrim(cLtDup, CpsOp(ICmp(W64, Lt)), [CpsVar i; CpsVar len],
                                        CpsGuard(CpsVar cLtDup, 4, [CpsVar i; CpsVar len],
                                            // Lexical BCE: unsigned i < len follows from signed 0 <= i && i < len!
                                            CpsLetPrim(cU, CpsOp(ICmpU(W64, Lt)), [CpsVar i; CpsVar len],
                                                CpsHalt(CpsVar cU))))))))) } ]
          Main = CpsHalt(CpsConst 0L) }
    let optA, statsA = CpsPasses.sccpGvnPass progA
    let guardsLeft = countGuards optA.Functions.Head.Body
    failures <- failures + expect "sccpGvnPass folds const-true & dominated duplicate guards (2 left of 4)" (guardsLeft = 2)
    failures <- failures + expect "sccpGvnPass folds lexical BCE ICmpU inside CpsGuard body" (statsA.BceFolded >= 1L)

    // 5b. Constant-false guard folds directly to CpsTransfer.
    let progB : CpsProgram =
        { Functions = []
          Main = CpsGuard(CpsConst 0L, 99, [CpsConst 7L], CpsHalt(CpsConst 123L)) }
    let optB, _ = CpsPasses.sccpGvnPass progB
    failures <- failures + expect "sccpGvnPass folds CpsGuard(0) directly to CpsTransfer" (hasTransfer optB.Main && countGuards optB.Main = 0)
    failures

// ============================================================================
// Test 6: Caller preservation across INTERNAL tier-up AND tier-down
// ============================================================================

let private callerPreservationAcrossInternalTierUpDown () =
    clearSitesForTesting ()
    let mutable failures = 0
    withFreshRuntime 65536 false (fun runtime jit builtins ->
        let tierUpSite = allocSiteId ()
        let tierDownSite = allocSiteId ()
        let slotOf (id: Ident) =
            { Name = id
              SourceKind = match id.Kind with ValueSome k -> k | ValueNone -> ValueKind.Int
              TargetKind = match id.Kind with ValueSome k -> k | ValueNone -> ValueKind.Int
              BoxMode = KeepRaw }

        // tierDown residual: returns (x + 100) * 3 straight back to caller!
        let tdX = genI "tdX"
        let tdRes = genI "tdRes"
        let tdSite : TransferSite =
            { SiteId = tierDownSite
              Direction = DeoptDown
              Slots = [| slotOf tdX |]
              ResidualBuilder = fun () ->
                let body =
                    CpsLetPrim(tdRes, CpsOp(IMul W64), [CpsVar tdX; CpsConst 3L],
                        CpsHalt(CpsVar tdRes))
                makeResidualFunDef tierDownSite ValueKind.Int [ (tdX, ValueKind.Int) ] body
              OnTransfer = None
              AdaptPacket = None
              CompileResidual = None
              FallbackSiteId = None
              CompiledAddr = 0L
              HitCount = 0L }
        registerSite tdSite |> ignore

        // tierUp residual: computes x + 100, then fails guard(flag) -> internal TailJumpTrampolines to tierDown!
        let tuX = genI "tuX"
        let tuFlag = genI "tuFlag"
        let tuXp = genI "tuXp"
        let tuFast = genI "tuFast"
        let tuSite : TransferSite =
            { SiteId = tierUpSite
              Direction = OsrUp
              Slots = [| slotOf tuX; slotOf tuFlag |]
              ResidualBuilder = fun () ->
                let body =
                    CpsLetPrim(tuXp, CpsOp(IAdd W64), [CpsVar tuX; CpsConst 100L],
                        CpsGuard(CpsVar tuFlag, tierDownSite, [CpsVar tuXp],
                            CpsLetPrim(tuFast, CpsOp(IAdd W64), [CpsVar tuXp; CpsConst 1L],
                                CpsHalt(CpsVar tuFast))))
                makeResidualFunDef tierUpSite ValueKind.Int [ (tuX, ValueKind.Int); (tuFlag, ValueKind.Int) ] body
              OnTransfer = None
              AdaptPacket = None
              CompileResidual = None
              FallbackSiteId = None
              CompiledAddr = 0L
              HitCount = 0L }
        registerSite tuSite |> ignore

        // Internal worker(x, flag): immediately tiers UP (exercises internal TailJumpTrampolines, NOT <main>!).
        let wx = genI "wx"
        let wf = genI "wf"
        let workerFn : CpsFunDef =
            { Name = genI "worker"
              Params = [ wx; wf ]
              Conv = FunConv.plain
              Body = CpsTransfer(tierUpSite, [CpsVar wx; CpsVar wf]) }

        // Internal caller(a, b): holds t1 = a * 7 and t2 = b * 13 live across worker's tier-up & tier-down!
        let ca = genI "ca"
        let cb = genI "cb"
        let ct1 = genI "ct1"
        let ct2 = genI "ct2"
        let cs = genI "cs"
        let kAfter = genK "kAfter"
        let cr = genI "cr"
        let cs1 = genI "cs1"
        let cs2 = genI "cs2"
        let callerFn : CpsFunDef =
            { Name = genI "caller"
              Params = [ ca; cb ]
              Conv = FunConv.plain
              Body =
                CpsLetPrim(ct1, CpsOp(IMul W64), [CpsVar ca; CpsConst 7L],
                    CpsLetPrim(ct2, CpsOp(IMul W64), [CpsVar cb; CpsConst 13L],
                        CpsLetPrim(cs, CpsOp(IAdd W64), [CpsVar ca; CpsVar cb],
                            CpsLetCont(kAfter, [cr], OneShot,
                                CpsLetPrim(cs1, CpsOp(IAdd W64), [CpsVar cr; CpsVar ct1],
                                    CpsLetPrim(cs2, CpsOp(IAdd W64), [CpsVar cs1; CpsVar ct2],
                                        CpsHalt(CpsVar cs2))),
                                CpsAppFun(workerFn.Name, [CpsVar cs; CpsConst 0L], kAfter))))) }

        let kMain = genK "kMain"
        let mr = genI "mr"
        let prog : CpsProgram =
            { Functions = [ workerFn; callerFn ]
              Main =
                CpsLetCont(kMain, [mr], OneShot, CpsHalt(CpsVar mr),
                    CpsAppFun(callerFn.Name, [CpsConst 11L; CpsConst 17L], kMain)) }

        let res = compileAndRunCps runtime jit builtins prog
        // ((11 + 17 + 100) * 3) + (11 * 7) + (17 * 13) = 384 + 77 + 221 = 682
        failures <- failures + expect (sprintf "caller preserves t1,t2 across internal tier-up + tier-down (682, got %d)" res) (res = 682L)
        failures <- failures + expect "both internal tierUpSite and tierDownSite hit exactly once" (tuSite.HitCount = 1L && tdSite.HitCount = 1L))
    failures

// ============================================================================
// Test 7: Exception catch across tier-down (throw + non-throw paths)
// ============================================================================

let private exceptionCatchAcrossTierDown () =
    clearSitesForTesting ()
    let mutable failures = 0
    withFreshRuntime 65536 false (fun runtime jit builtins ->
        let throwSite = allocSiteId ()
        let okSite = allocSiteId ()
        let slotOf (id: Ident) =
            { Name = id
              SourceKind = match id.Kind with ValueSome k -> k | ValueNone -> ValueKind.Int
              TargetKind = match id.Kind with ValueSome k -> k | ValueNone -> ValueKind.Int
              BoxMode = KeepRaw }

        // throwSite residual: computes payload = x + 42 and throws tag 0.
        let tx = genI "tx"
        let tpay = genI "tpay"
        registerSite {
            SiteId = throwSite
            Direction = DeoptDown
            Slots = [| slotOf tx |]
            ResidualBuilder = fun () ->
                let body =
                    CpsLetPrim(tpay, CpsOp(IAdd W64), [CpsVar tx; CpsConst 42L],
                        CpsThrow(0, [CpsVar tpay]))
                makeResidualFunDef throwSite ValueKind.Int [ (tx, ValueKind.Int) ] body
            OnTransfer = None
            AdaptPacket = None
            CompileResidual = None
            FallbackSiteId = None
            CompiledAddr = 0L
            HitCount = 0L } |> ignore

        // okSite residual: returns x + 55 normally without throwing.
        let ox = genI "ox"
        let ores = genI "ores"
        registerSite {
            SiteId = okSite
            Direction = DeoptDown
            Slots = [| slotOf ox |]
            ResidualBuilder = fun () ->
                let body =
                    CpsLetPrim(ores, CpsOp(IAdd W64), [CpsVar ox; CpsConst 55L],
                        CpsHalt(CpsVar ores))
                makeResidualFunDef okSite ValueKind.Int [ (ox, ValueKind.Int) ] body
            OnTransfer = None
            AdaptPacket = None
            CompileResidual = None
            FallbackSiteId = None
            CompiledAddr = 0L
            HitCount = 0L } |> ignore

        let makeTryProg (siteId: int) (xVal: int64) : CpsProgram =
            let wx = genI "wx"
            let workerFn : CpsFunDef =
                { Name = genI "exnWorker"
                  Params = [ wx ]
                  Conv = FunConv.plain
                  Body = CpsGuard(CpsConst 0L, siteId, [CpsVar wx], CpsHalt(CpsConst -1L)) }
            let kOk = genK "kOk"
            let rOk = genI "rOk"
            let kHandler = genK "kHandler"
            let exn = genI "exn"
            let rCatch = genI "rCatch"
            { Functions = [ workerFn ]
              Main =
                CpsLetCont(kHandler, [], OneShot,
                    CpsLetPrim(exn, runtimePrim "load_exn_value", [],
                        CpsLetPrim(rCatch, CpsOp(IAdd W64), [CpsVar exn; CpsConst 1000L],
                            CpsHalt(CpsVar rCatch))),
                    CpsPushCatch(kHandler,
                        CpsLetCont(kOk, [rOk], OneShot,
                            CpsPopCatch(CpsHalt(CpsVar rOk)),
                            CpsAppFun(workerFn.Name, [CpsConst xVal], kOk)))) }

        let caughtRes = compileAndRunCps runtime jit builtins (makeTryProg throwSite 100L)
        // (100 + 42) + 1000 = 1142
        failures <- failures + expect "outer CpsTry catches exception thrown after tier-down (1142)" (caughtRes = 1142L)

        let normalRes = compileAndRunCps runtime jit builtins (makeTryProg okSite 100L)
        // 100 + 55 = 155
        failures <- failures + expect "non-throwing tier-down returns to k_ok and pops catch cleanly (155)" (normalRes = 155L))
    failures

// ============================================================================
// Test 8: Full symmetric representation adjustments (Box*/Unbox* + fallback + CPS prologue)
// ============================================================================

let private symmetricRepresentationAdjustments () =
    clearSitesForTesting ()
    let mutable failures = 0
    withFreshRuntime 65536 false (fun runtime jit builtins ->
        let slot (name: string) srcKind tgtKind mode =
            { Name = genI name; SourceKind = srcKind; TargetKind = tgtKind; BoxMode = mode }

        // 8a. BoxJsInt (in-range Smi & out-of-range HeapNumber overflow) + BoxBool
        let boxSite = allocSiteId ()
        let mutable observedBox = [| 0L; 0L; 0L; 0L |]
        registerSite {
            SiteId = boxSite
            Direction = DeoptDown
            Slots =
                [| slot "smiOk" ValueKind.Int ValueKind.Value BoxJsInt
                   slot "smiOvf" ValueKind.Int ValueKind.Value BoxJsInt
                   slot "bFalse" ValueKind.Int ValueKind.Value BoxBool
                   slot "bTrue" ValueKind.Int ValueKind.Value BoxBool |]
            ResidualBuilder = fun () ->
                let pkt = packetBufferAddress ()
                for i = 0 to 3 do
                    observedBox.[i] <- Marshal.ReadInt64(nativeint (pkt + int64 (i * 8)))
                makeResidualFunDef boxSite ValueKind.Int [] (CpsHalt(CpsConst 77L))
            OnTransfer = None
            AdaptPacket = None
            CompileResidual = None
            FallbackSiteId = None
            CompiledAddr = 0L
            HitCount = 0L } |> ignore

        let boxProg : CpsProgram =
            { Functions = []
              Main = CpsTransfer(boxSite, [CpsConst 42L; CpsConst 500_000_000L; CpsConst 0L; CpsConst 9L]) }
        let boxRes = compileAndRunCps runtime jit builtins boxProg
        let ovfFloat = BitConverter.Int64BitsToDouble(readFloatBitsFromRef runtime.HeapBase observedBox.[1])
        failures <- failures + expect "BoxJsInt in-range Smi encodes 42 as (42<<<3)|1" (boxRes = 77L && observedBox.[0] = ((42L <<< 3) ||| Tag.Smi))
        failures <- failures + expect "BoxJsInt >29-bit overflows cleanly to HeapNumber(500_000_000.0)" ((observedBox.[1] &&& Tag.Mask) = Tag.Heap && ovfFloat = 500_000_000.0)
        failures <- failures + expect "BoxBool encodes 0->Tag.False and non-zero->Tag.True" (observedBox.[2] = Tag.False && observedBox.[3] = Tag.True)

        // 8b. UnboxJsInt (Smi & exact HeapNumber), UnboxJsFloat64 (Smi & HeapNumber), UnboxJsBool (True & False)
        let unboxSite = allocSiteId ()
        let mutable observedUnbox = [| 0L; 0L; 0L; 0L; 0L; 0L |]
        let hnExact = boxFloat64InContext runtime.ContextAddress runtime.GcTrampolineAddress (BitConverter.DoubleToInt64Bits(123_456_789.0))
        let hnFrac = boxFloat64InContext runtime.ContextAddress runtime.GcTrampolineAddress (BitConverter.DoubleToInt64Bits(3.5))
        registerSite {
            SiteId = unboxSite
            Direction = OsrUp
            Slots =
                [| slot "iSmi" ValueKind.Value ValueKind.Int UnboxJsInt
                   slot "iHn" ValueKind.Value ValueKind.Int UnboxJsInt
                   slot "fSmi" ValueKind.Value ValueKind.Int UnboxJsFloat64
                   slot "fHn" ValueKind.Value ValueKind.Int UnboxJsFloat64
                   slot "bT" ValueKind.Value ValueKind.Int UnboxJsBool
                   slot "bF" ValueKind.Value ValueKind.Int UnboxJsBool |]
            ResidualBuilder = fun () ->
                let pkt = packetBufferAddress ()
                for i = 0 to 5 do
                    observedUnbox.[i] <- Marshal.ReadInt64(nativeint (pkt + int64 (i * 8)))
                makeResidualFunDef unboxSite ValueKind.Int [] (CpsHalt(CpsConst 88L))
            OnTransfer = None
            AdaptPacket = None
            CompileResidual = None
            FallbackSiteId = None
            CompiledAddr = 0L
            HitCount = 0L } |> ignore

        let unboxProg : CpsProgram =
            { Functions = []
              Main = CpsTransfer(unboxSite, [CpsConst ((42L <<< 3) ||| Tag.Smi); CpsConst hnExact; CpsConst ((7L <<< 3) ||| Tag.Smi); CpsConst hnFrac; CpsConst Tag.True; CpsConst Tag.False]) }
        let unboxRes = compileAndRunCps runtime jit builtins unboxProg
        failures <- failures + expect "UnboxJsInt handles both Smi(42) and exact HeapNumber(123456789.0)" (unboxRes = 88L && observedUnbox.[0] = 42L && observedUnbox.[1] = 123_456_789L)
        failures <- failures + expect "UnboxJsFloat64 handles both Smi(7->7.0) and HeapNumber(3.5)" (observedUnbox.[2] = BitConverter.DoubleToInt64Bits(7.0) && observedUnbox.[3] = BitConverter.DoubleToInt64Bits(3.5))
        failures <- failures + expect "UnboxJsBool handles Tag.True->1 and Tag.False->0" (observedUnbox.[4] = 1L && observedUnbox.[5] = 0L)

        // 8c. Two-phase validate-then-mutate: mismatch on slot 0 leaves slot 1 untouched & redirects to FallbackSiteId!
        let fbSite = allocSiteId ()
        let mismatchSite = allocSiteId ()
        let mutable fbSaw = [| 0L; 0L |]
        let mutable mismatchCompiled = false
        let fbRecord : TransferSite =
            { SiteId = fbSite
              Direction = DeoptDown
              Slots =
                [| slot "fb0" ValueKind.Value ValueKind.Value KeepRaw
                   slot "fb1" ValueKind.Value ValueKind.Value KeepRaw |]
              ResidualBuilder = fun () ->
                let pkt = packetBufferAddress ()
                fbSaw.[0] <- Marshal.ReadInt64(nativeint pkt)
                fbSaw.[1] <- Marshal.ReadInt64(nativeint (pkt + 8L))
                makeResidualFunDef fbSite ValueKind.Int [] (CpsHalt(CpsConst 321L))
              OnTransfer = None
              AdaptPacket = None
              CompileResidual = None
              FallbackSiteId = None
              CompiledAddr = 0L
              HitCount = 0L }
        registerSite fbRecord |> ignore
        registerSite {
            SiteId = mismatchSite
            Direction = OsrUp
            Slots =
                [| slot "m0" ValueKind.Value ValueKind.Int UnboxJsInt
                   slot "m1" ValueKind.Value ValueKind.Int UnboxJsInt |]
            ResidualBuilder = fun () ->
                mismatchCompiled <- true
                makeResidualFunDef mismatchSite ValueKind.Int [] (CpsHalt(CpsConst -1L))
            OnTransfer = None
            AdaptPacket = None
            CompileResidual = None
            FallbackSiteId = Some fbSite
            CompiledAddr = 0L
            HitCount = 0L } |> ignore

        let smi99 = (99L <<< 3) ||| Tag.Smi
        let mmProg : CpsProgram =
            { Functions = []
              Main = CpsTransfer(mismatchSite, [CpsConst hnFrac; CpsConst smi99]) }
        let mmRes = compileAndRunCps runtime jit builtins mmProg
        failures <- failures + expect "two-phase validation rejects HeapNumber(3.5) and redirects to FallbackSiteId (321)" (mmRes = 321L && not mismatchCompiled && fbRecord.HitCount = 1L)
        failures <- failures + expect "failed validation leaves ENTIRE packet untouched for fallback" (fbSaw.[0] = hnFrac && fbSaw.[1] = smi99)

        // 8d. Compiled syntactic CPS unbox-guard prologue (zero trampoline on hot Smi path!)
        let proFbId = allocSiteId ()
        let proFb : TransferSite =
            { SiteId = proFbId
              Direction = DeoptDown
              Slots = [| slot "pRaw" ValueKind.Value ValueKind.Value KeepRaw |]
              ResidualBuilder = fun () ->
                let pr = genV "pr"
                makeResidualFunDef proFbId ValueKind.Int [ (pr, ValueKind.Value) ] (CpsHalt(CpsConst 999L))
              OnTransfer = None
              AdaptPacket = None
              CompileResidual = None
              FallbackSiteId = None
              CompiledAddr = 0L
              HitCount = 0L }
        registerSite proFb |> ignore

        let makePrologueProg (vTagged: int64) : CpsProgram =
            let rawV = genV "rawV"
            let unbV = genI "unbV"
            let mulV = genI "mulV"
            let inner = CpsLetPrim(mulV, CpsOp(IMul W64), [CpsVar unbV; CpsConst 5L], CpsHalt(CpsVar mulV))
            { Functions = []
              Main =
                CpsLetVal(rawV, CpsConst vTagged,
                    prependSmiUnboxGuardPrologue proFbId [rawV] [ (rawV, unbV) ] inner) }

        let proPass = compileAndRunCps runtime jit builtins (makePrologueProg ((10L <<< 3) ||| Tag.Smi))
        failures <- failures + expect "prependSmiUnboxGuardPrologue takes fast path on Smi (10*5=50, 0 fallback hits)" (proPass = 50L && proFb.HitCount = 0L)
        let proFail = compileAndRunCps runtime jit builtins (makePrologueProg hnFrac)
        failures <- failures + expect "prependSmiUnboxGuardPrologue bails to fallback on non-Smi HeapNumber (999, 1 hit)" (proFail = 999L && proFb.HitCount = 1L))
    failures

let runAll () =
    printfn "=== TierTransferTests ==="
    let f1 = guardPassFailAndLazyBoxing ()
    let f2 = symmetricOsrUpDeoptDownReTierUp ()
    let f3 = deepBetaInlineSingleFrameDeopt ()
    let f4 = gcStressAcrossTierTransfer ()
    let f5 = cpsPassesGuardFoldingAndElimination ()
    let f6 = callerPreservationAcrossInternalTierUpDown ()
    let f7 = exceptionCatchAcrossTierDown ()
    let f8 = symmetricRepresentationAdjustments ()
    let total = f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8
    printfn "TierTransferTests: %s (%d failure(s))" (if total = 0 then "PASS" else "FAIL") total
    total
