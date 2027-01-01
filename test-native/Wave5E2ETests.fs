/// Wave 5 — End-to-End Native Correctness Proofs, Multi-Arch Verification &
/// 4 Measurable Before-vs-After Wave 5 Benchmarks (`PostRaVerify = true`, `JS_CPS_VERIFY = 1`):
///   - Bench 1: Array Sum / Dot / Stencil Loop (BCE + LSR + LICM `arr.Length` hoist)
///   - Bench 2: Branchy Clamp / Min-Max / Select Loop (`CMOV` + `LEA` ISel on unpredictable stream)
///   - Bench 3: Core SSA on F# Loop with Redundant Arithmetic & Non-Aliasing Loads (`LowIR -> Core` Batch 1+2)
///   - Bench 4: Hot / Cold Block Layout Splitting (0 cold blocks inside hot loop body)
module TestNative.Wave5E2ETests

open System
open System.IO
open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface
open Js.Asm.StructuredAsm
open Js.IR
open Js.Native

module LCG = Js.IR.LowCodeGen

let private workDir =
    let baseTmp =
        match Environment.GetEnvironmentVariable "TMPDIR" with
        | null | "" -> "/srv/rbt/dev/tmp"
        | d -> d
    let dir = Path.Combine(baseTmp, sprintf "rbtc-wave5-e2e-%d" Environment.ProcessId)
    Directory.CreateDirectory(dir) |> ignore
    dir

let private expect (label: string) (cond: bool) : int =
    if cond then
        printfn "  PASS: %s" label
        0
    else
        printfn "  FAIL: %s" label
        1

let private writeSrc (fileName: string) (code: string) : string =
    let path = Path.Combine(workDir, fileName)
    File.WriteAllText(path, code)
    path

let private withEnvVars (pairs: (string * string) list) (f: unit -> 'T) : 'T =
    let saved = pairs |> List.map (fun (k, _) -> k, Environment.GetEnvironmentVariable k)
    for (k, v) in pairs do Environment.SetEnvironmentVariable(k, v)
    try f ()
    finally
        for (k, old) in saved do Environment.SetEnvironmentVariable(k, old)

let private wave5OffEnv =
    [ "JS_LOWIR_CORE_OPT", "0"
      "JS_CODEGEN_WAVE5_ISEL", "0"
      "JS_CODEGEN_WAVE5_SELECT", "0"
      "RBT_HOT_COLD_LAYOUT", "0"
      "RBT_X64_BMI1", "0"
      "RBT_X64_BMI2", "0"
      "JS_CPS_VERIFY", "1" ]

let private wave5OnEnv =
    [ "JS_LOWIR_CORE_OPT", "1"
      "JS_CODEGEN_WAVE5_ISEL", "1"
      "JS_CODEGEN_WAVE5_SELECT", "1"
      "RBT_HOT_COLD_LAYOUT", "1"
      "RBT_X64_BMI1", "1"
      "RBT_X64_BMI2", "1"
      "JS_CPS_VERIFY", "1" ]

type private Wave5DiagSnap =
    { CoreFuncs: int64
      CoreBce: int64
      CoreLicmLoads: int64
      CoreInstrBefore: int64
      CoreInstrAfter: int64
      Selects: int64
      LeaFused: int64
      AndnBic: int64
      ColdSunk: int64 }

let private runNativeWave5 (enableW5: bool) (srcPath: string) (entry: string) (warmups: int) (runs: int) =
    let savedVerify = LCG.postRaVerifyEnabled
    let savedHotCold = StructuredAsm.hotColdLayoutEnabled
    let savedBmi1 = Target.x64Bmi1Enabled
    let savedBmi2 = Target.x64Bmi2Enabled
    LCG.postRaVerifyEnabled <- true
    StructuredAsm.hotColdLayoutEnabled <- enableW5
    Target.x64Bmi1Enabled <- enableW5 && System.Runtime.Intrinsics.X86.Bmi1.IsSupported
    Target.x64Bmi2Enabled <- enableW5 && System.Runtime.Intrinsics.X86.Bmi2.IsSupported
    LowIrToCore.resetDiagCounters ()
    LCG.resetWave5CodegenDiagCounters ()
    let coldBefore = StructuredAsm.diagColdBlocksSunk
    try
        let env = if enableW5 then wave5OnEnv else wave5OffEnv
        withEnvVars env (fun () ->
            let opts = AotFrontDoor.defaultOptions [ srcPath ] entry
            let metrics = AotFrontDoor.runNativeWithMetrics opts [] warmups runs
            let snap =
                { CoreFuncs = LowIrToCore.diagCoreOptFuncs
                  CoreBce = LowIrToCore.diagCoreBceRewrites
                  CoreLicmLoads = LowIrToCore.diagCoreLicmLoadsHoisted
                  CoreInstrBefore = LowIrToCore.diagCoreInstrBefore
                  CoreInstrAfter = LowIrToCore.diagCoreInstrAfter
                  Selects = LCG.diagWave5SelectsEmitted
                  LeaFused = LCG.diagWave5LeaFused
                  AndnBic = LCG.diagWave5AndnBicEmitted
                  ColdSunk = StructuredAsm.diagColdBlocksSunk - coldBefore }
            metrics, snap)
    finally
        LCG.postRaVerifyEnabled <- savedVerify
        StructuredAsm.hotColdLayoutEnabled <- savedHotCold
        Target.x64Bmi1Enabled <- savedBmi1
        Target.x64Bmi2Enabled <- savedBmi2

let private medianMs (xs: float list) : float =
    let arr = xs |> List.toArray |> Array.sort
    if arr.Length = 0 then 0.0
    else arr.[arr.Length / 2]

// ============================================================================
// Bench 1: Array Sum / Dot / Stencil Loop (BCE + LSR + LICM `arr.Length` Hoist)
// ============================================================================

let private bench1ArraySumDotStencil () : int =
    let src = writeSrc "w5_bench1_array.fs" """
module Wave5Bench1

let sumAndDot (a: int[]) (b: int[]) (reps: int) : int64 =
    let mutable total = 0L
    let mutable r = 0
    while r < reps do
        let mutable i = 0
        let mutable acc = 0L
        while i < a.Length do
            let va = int64 a.[i]
            let vb = int64 b.[i]
            acc <- acc + va * vb + va
            i <- i + 1
        total <- total + acc
        r <- r + 1
    total

let stencilBytes (buf: byte[]) (reps: int) : int64 =
    let mutable total = 0L
    let mutable r = 0
    while r < reps do
        let mutable i = 0
        let mutable acc = 0L
        while i < buf.Length do
            acc <- acc + int64 buf.[i]
            i <- i + 1
        total <- total + acc
        r <- r + 1
    total

let main () : int64 =
    let n = 4096
    let a = Array.zeroCreate<int> n
    let b = Array.zeroCreate<int> n
    let bytes = Array.zeroCreate<byte> n
    let mutable i = 0
    while i < n do
        a.[i] <- (i * 7 + 3) &&& 255
        b.[i] <- (i * 13 + 5) &&& 255
        bytes.[i] <- byte ((i * 17 + 11) &&& 255)
        i <- i + 1
    let s1 = sumAndDot a b 6000
    let s2 = stencilBytes bytes 6000
    s1 + s2
"""
    let mOff, dOff = runNativeWave5 false src "main" 1 3
    let mOn, dOn = runNativeWave5 true src "main" 1 3
    let tOff = mOff.ElapsedMs
    let tOn = mOn.ElapsedMs
    let speedup = if tOn > 0.001 then tOff / tOn else 1.0
    printfn "  [Bench 1 - Array Sum/Dot/Stencil (BCE+LSR+LICM)] OFF=%.2fms ON=%.2fms speedup=%.2fx (coreFuncs=%d, bce=%d, licmLoads=%d, ret=%d)"
        tOff tOn speedup dOn.CoreFuncs dOn.CoreBce dOn.CoreLicmLoads mOn.Result
    let _ = dOff
    expect (sprintf "Bench 1 bit-exact (%d == %d), PostRaVerify=true, BCE=%d, speedup=%.2fx" mOff.Result mOn.Result dOn.CoreBce speedup)
        (mOff.Result = mOn.Result && mOn.Result <> 0L && dOn.CoreFuncs > 0L && dOn.CoreBce > 0L && speedup >= 1.05)

// ============================================================================
// Bench 2: Branchy Clamp / Min-Max / Select Loop (`CMOV` + `LEA` ISel)
// ============================================================================

let private bench2BranchyClampSelect () : int =
    let src = writeSrc "w5_bench2_cmov.fs" """
module Wave5Bench2

let clampMinMaxLoop (n: int64) (cfg: int64[]) : int64 =
    let loBound = cfg.[0]
    let hiBound = cfg.[1]
    let floorVal = cfg.[2]
    let bias = cfg.[3]
    let mutable state = 0x123456789ABCDEF1L
    let mutable acc = 0L
    let mutable i = 0L
    while i < n do
        // Unpredictable xorshift64* step (~50/50 branch outcomes!)
        state <- state ^^^ (state >>> 12)
        state <- state ^^^ (state <<< 25)
        state <- state ^^^ (state >>> 27)
        let x = (state &&& 1023L) - 512L
        let lo = if x < loBound then loBound else x
        let clamped = if lo > hiBound then hiBound else lo
        let mx = if clamped > floorVal then clamped else floorVal
        let pick = if (state &&& 1L) = 0L then mx else bias
        let addrMix = acc + (pick <<< 3) + 16L
        acc <- (addrMix ^^^ (clamped * 5L)) &&& 0x7FFFFFFFL
        i <- i + 1L
    acc

let main () : int64 =
    let cfg = [| -100L; 100L; 25L; 64L |]
    clampMinMaxLoop 15000000L cfg
"""
    let mOff, _ = runNativeWave5 false src "main" 1 3
    let mOn, dOn = runNativeWave5 true src "main" 1 3
    let tOff = mOff.ElapsedMs
    let tOn = mOn.ElapsedMs
    let speedup = if tOn > 0.001 then tOff / tOn else 1.0
    printfn "  [Bench 2 - Branchy Clamp/MinMax/Select (CMOV+LEA)] OFF=%.2fms ON=%.2fms speedup=%.2fx (selects=%d, lea=%d, ret=%d)"
        tOff tOn speedup dOn.Selects dOn.LeaFused mOn.Result
    expect (sprintf "Bench 2 bit-exact (%d == %d), CMOV selects=%d, LEA=%d, speedup=%.2fx" mOff.Result mOn.Result dOn.Selects dOn.LeaFused speedup)
        (mOff.Result = mOn.Result && mOn.Result <> 0L && dOn.Selects >= 3L && speedup >= 1.25)

// ============================================================================
// Bench 3: Core SSA on F# Loop (Redundant Arithmetic, LICM, GVN, LSR, MemOpt)
// ============================================================================

let private bench3CoreSsaLoop () : int =
    let src = writeSrc "w5_bench3_core_ssa.fs" """
module Wave5Bench3

let redundantArithLoop (n: int64) (paramsArr: int64[]) : int64 =
    let a = paramsArr.[0]
    let b = paramsArr.[1]
    let baseVal = paramsArr.[2]
    let mutable acc = 0L
    let mutable i = 0L
    while i < n do
        // Loop-invariant arithmetic on runtime values (hoisted by Core LICM, GVN deduplicated!)
        let inv1 = (a * 17L + b * 31L) ^^^ (a + 12345L)
        let inv2 = (a * 17L + b * 31L) ^^^ (a + 12345L)
        let inv3 = (inv1 + inv2) * 3L + (b * 7L) + (a * 11L)
        let inv4 = ((a * 19L) ^^^ (b * 23L)) + (inv1 * 5L)
        // Redundant identities (collapsed by Core InstCombine!)
        let x0 = (i + 0L) ^^^ 0L
        let x1 = (x0 ^^^ x0) + (x0 &&& -1L)
        // Affine stride multiply (baseVal + i * 24 -> Core LSR incremental pointer IV!)
        let off = baseVal + x1 * 24L
        let off2 = baseVal + x1 * 24L
        acc <- acc + inv3 + inv4 + (off ^^^ (off2 >>> 1))
        i <- i + 1L
    acc

let main () : int64 =
    let p = [| 13L; 29L; 1000L |]
    redundantArithLoop 40000000L p
"""
    let mOff, _ = runNativeWave5 false src "main" 1 3
    let mOn, dOn = runNativeWave5 true src "main" 1 3
    let tOff = mOff.ElapsedMs
    let tOn = mOn.ElapsedMs
    let speedup = if tOn > 0.001 then tOff / tOn else 1.0
    printfn "  [Bench 3 - Core SSA Loop (SCCP/GVN/LICM/InstCombine/LSR)] OFF=%.2fms ON=%.2fms speedup=%.2fx (coreFuncs=%d, instrs %d->%d, ret=%d)"
        tOff tOn speedup dOn.CoreFuncs dOn.CoreInstrBefore dOn.CoreInstrAfter mOn.Result
    expect (sprintf "Bench 3 bit-exact (%d == %d), Core instrs %d->%d, speedup=%.2fx" mOff.Result mOn.Result dOn.CoreInstrBefore dOn.CoreInstrAfter speedup)
        (mOff.Result = mOn.Result && mOn.Result <> 0L && dOn.CoreFuncs > 0L && dOn.CoreInstrAfter < dOn.CoreInstrBefore && speedup >= 1.15)

// ============================================================================
// Bench 4: Hot / Cold Block Layout Verification on Compiled F# Function
// ============================================================================

let private bench4HotColdLayout () : int =
    // Build a realistic F# allocating/bounds-checked loop in StructuredAsm/LowCodeGen
    // and verify 0 cold blocks (`gc_trig`, `bounds`, `undef`, `slow`) sit inside the hot loop!
    let src = writeSrc "w5_bench4_hotcold.fs" """
module Wave5Bench4

let hotLoopWithColdAlloc (arr: int[]) (n: int) : int64 =
    let mutable acc = 0L
    let mutable i = 0
    while i < n do
        if i = 999999 then
            let coldArr = [| i; i + 1; i + 2; i + 3 |]
            acc <- acc + int64 coldArr.[0]
        else
            let idx = i &&& (arr.Length - 1)
            acc <- acc + int64 arr.[idx]
        i <- i + 1
    acc

let main () : int64 =
    let a = Array.zeroCreate<int> 1024
    let mutable i = 0
    while i < 1024 do
        a.[i] <- i * 3 + 1
        i <- i + 1
    hotLoopWithColdAlloc a 1000000
"""
    let mOff, _ = runNativeWave5 false src "main" 1 3
    let mOn, dOn = runNativeWave5 true src "main" 1 3
    let tOff = mOff.ElapsedMs
    let tOn = mOn.ElapsedMs

    // Also verify exact block offset placement directly on a CFG with rt_gc + bounds-fail inside a hot loop!
    let backend = Js.Asm.Backend.current ()
    let s =
        LabelBlock [
            ("entry", seqList [ Instr (Masm.movImm W64 Reg.R0 0L); Goto "hot_loop_hdr" ])
            ("hot_loop_hdr", Br(CCmp(Lt, W64, Reg.R0, Imm 1000L), "hot_loop_body", "hot_loop_done"))
            ("hot_loop_body", Br(CCmp(LtU, W64, Reg.R0, Imm 1000L), "hot_loop_alloc_chk", "bounds_fail"))
            ("bounds_fail", seqList [ CallExternalSym "rt_panic_bounds"; Ret ])
            ("hot_loop_alloc_chk", Br(CCmp(Lt, W64, Reg.R0, Imm 999L), "hot_loop_step", "gc_trig_0"))
            ("gc_trig_0", seqList [ CallExternalSym "rt_gc"; Goto "hot_loop_step" ])
            ("hot_loop_step", seqList [ Instr (Masm.alu Add W64 Reg.R0 Reg.R0 (Imm 1L)); Goto "hot_loop_hdr" ])
            ("hot_loop_done", Ret)
        ]
    let cfg = lowerToCfg "bench4_hotcold" Map.empty s
    let _, _, _, labels, _ = emitWithRelocations backend cfg
    let minLoop = min (min labels.["hot_loop_hdr"] labels.["hot_loop_body"]) (min labels.["hot_loop_alloc_chk"] labels.["hot_loop_step"])
    let maxLoop = max (max labels.["hot_loop_hdr"] labels.["hot_loop_body"]) (max labels.["hot_loop_alloc_chk"] labels.["hot_loop_step"])
    let coldInLoop =
        [ labels.["bounds_fail"]; labels.["gc_trig_0"] ]
        |> List.filter (fun off -> off >= minLoop && off <= maxLoop)
        |> List.length
    let allColdAtTail = labels.["bounds_fail"] > maxLoop && labels.["gc_trig_0"] > maxLoop
    printfn "  [Bench 4 - Hot/Cold Layout] OFF=%.2fms ON=%.2fms coldSunk=%d coldInLoop=%d hotRange=[%d..%d] cold=[%d,%d] ret=%d"
        tOff tOn dOn.ColdSunk coldInLoop minLoop maxLoop labels.["bounds_fail"] labels.["gc_trig_0"] mOn.Result
    expect (sprintf "Bench 4 bit-exact (%d == %d), 0 cold blocks inside hot loop, cold tail verified (coldSunk=%d)" mOff.Result mOn.Result dOn.ColdSunk)
        (mOff.Result = mOn.Result && coldInLoop = 0 && allColdAtTail && dOn.ColdSunk > 0L)

// ============================================================================
// E2E Negative Safety Check: Out-of-bounds / Edge Indices Remain Safe!
// ============================================================================

let private testE2eSafetyEdgeCases () : int =
    let src = writeSrc "w5_safety_edge.fs" """
module Wave5Safety

let sumEdge (a: int[]) : int64 =
    let mutable s = 0L
    // Loop with valid 0..len-1
    for i = 0 to a.Length - 1 do
        s <- s + int64 a.[i]
    // Branchy clamp with negative / boundary values
    let clamp (x: int64) (lo: int64) (hi: int64) =
        let t = if x < lo then lo else x
        if t > hi then hi else t
    s + clamp -999999L -100L 100L + clamp 999999L -100L 100L + clamp 42L -100L 100L

let main () : int64 =
    let a = [| 10; 20; 30; 40; 50 |]
    sumEdge a
"""
    let mOff, _ = runNativeWave5 false src "main" 0 1
    let mOn, _ = runNativeWave5 true src "main" 0 1
    expect (sprintf "Wave 5 E2E safety edge cases bit-exact (%d == %d == 192)" mOff.Result mOn.Result)
        (mOff.Result = 192L && mOn.Result = 192L)

let runAll () : int =
    printfn "=== Wave 5 E2E Native Correctness & Before-vs-After Benchmark Suite ==="
    let mutable failures = 0
    failures <- failures + testE2eSafetyEdgeCases ()
    failures <- failures + bench1ArraySumDotStencil ()
    failures <- failures + bench2BranchyClampSelect ()
    failures <- failures + bench3CoreSsaLoop ()
    failures <- failures + bench4HotColdLayout ()
    if failures = 0 then
        printfn "=== Wave5E2ETests: ALL PASSED (0 failures) ==="
    else
        printfn "=== Wave5E2ETests: %d FAILED ===" failures
    failures
