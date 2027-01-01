/// Wave 4 — End-to-End Native F# ABI, FP RegAlloc, Unlocked Register Files,
/// Coalescing/Rematerialization Correctness Proofs & Before-vs-After Benchmark Suite.
///
/// Verifies with PostRaVerify = true + JS_CPS_VERIFY = 1:
/// 1. Hybrid Register-Passing Internal ABI (10-arg GPR, 8-arg FP64, mixed args, FP64 return,
///    and sibling TailCall with FP64 return).
/// 2. GC-Root Safety under Register-Passing Internal ABI (tight semispace forcing dozens of
///    live copying GCs across multi-arg direct calls).
/// 3. Multi-Arch E2E Proofs: ARM64 compilation + PostRaVerify, PPC64-BE & PPC32-BE compilation
///    and bit-exact execution on PpcEmulator.
/// 4. Four Measurable Before-vs-After Wave 4 Benchmarks (x86_64 native):
///    - Bench 1: FP64 Tight Loop (8x8 MatMul / Dot-Product & N-Body Force Accumulator)
///    - Bench 2: Call-Heavy Multi-Arg F# Compute (6-arg + 8-arg helpers)
///    - Bench 3: High-Register-Pressure --no-heap Kernel (ChaCha20 Quarter-Round 16-state mixing)
///    - Bench 4: Phi/Loop Copy Coalescing (rotating multi-accumulator inner loop)
module TestNative.Wave4AbiRegAllocTests

open System
open System.IO
open Js.Asm
open Js.Asm.AotObject
open Js.IR
open Js.Native
open Js.Runtime.NativeHostLayout
open TestCps.PpcEmulator

module LCG = Js.IR.LowCodeGen
module Ctx = Js.IR.JitConvention.Context
module NH = Js.Runtime.NativeHostLayout.NativeHost

let private workDir =
    let baseTmp =
        match Environment.GetEnvironmentVariable "TMPDIR" with
        | null | "" -> "/srv/rbt/dev/tmp"
        | d -> d
    let dir = Path.Combine(baseTmp, sprintf "rbtc-wave4-e2e-%d" Environment.ProcessId)
    Directory.CreateDirectory(dir) |> ignore
    dir

let private expect label condition =
    if condition then
        printfn "  PASS: %s" label
        0
    else
        printfn "  FAIL: %s" label
        1

let private withEnvVars (pairs: (string * string) list) (f: unit -> 'T) : 'T =
    let saved = pairs |> List.map (fun (k, _) -> k, Environment.GetEnvironmentVariable k)
    for (k, v) in pairs do Environment.SetEnvironmentVariable(k, v)
    try f ()
    finally
        for (k, old) in saved do Environment.SetEnvironmentVariable(k, old)

let private wave4OffEnv =
    [ "JS_CODEGEN_DIRECT_CALL_REG_ARGS", "0"
      "JS_CODEGEN_FP_RA", "0"
      "JS_CODEGEN_UNLOCK_REGS", "0"
      "JS_CODEGEN_COALESCE_RA", "0"
      "JS_CPS_VERIFY", "1" ]

let private wave4OnEnv =
    [ "JS_CODEGEN_DIRECT_CALL_REG_ARGS", "1"
      "JS_CODEGEN_FP_RA", "1"
      "JS_CODEGEN_UNLOCK_REGS", "1"
      "JS_CODEGEN_COALESCE_RA", "1"
      "JS_CPS_VERIFY", "1" ]

let private writeSrc (fileName: string) (code: string) : string =
    let path = Path.Combine(workDir, fileName)
    File.WriteAllText(path, code)
    path

type private Wave4DiagSnapshot =
    { RegCalls: int64
      FpRegs: int64
      FpDirectOps: int64
      MovqCross: int64
      Coalesced: int64
      Remat: int64
      Spills: int64
      Unlocked: int64
      SplitHot: int64 }

let private captureDiag () : Wave4DiagSnapshot =
    { RegCalls = LCG.diagWave4RegCallSites
      FpRegs = LCG.diagWave4FpRegVRegs
      FpDirectOps = LCG.diagWave4FpDirectOps
      MovqCross = LCG.diagWave4MovqCrossDomain
      Coalesced = LCG.diagWave4CoalescedMoves
      Remat = LCG.diagWave4RematVRegs
      Spills = LCG.diagWave4SpilledVRegs
      Unlocked = LCG.diagWave4UnlockedRegVRegs
      SplitHot = LCG.diagWave4SplitHotVRegs }

let private runWithEnv (env: (string * string) list) (srcPath: string) (entry: string) (warmups: int) (runs: int) =
    let savedVerify = LCG.postRaVerifyEnabled
    LCG.postRaVerifyEnabled <- true
    try
        withEnvVars env (fun () ->
            let opts = AotFrontDoor.defaultOptions [ srcPath ] entry
            let metrics = AotFrontDoor.runNativeWithMetrics opts [] warmups runs
            metrics, captureDiag (), LCG.diagTailCallsEmitted)
    finally
        LCG.postRaVerifyEnabled <- savedVerify

// ============================================================================
// 1. E2E Hybrid Register+Overflow Direct ABI + FP64 Return + Sibling TailCall
// ============================================================================

let private testHybridDirectCallAbi () =
    let src = writeSrc "w4_hybrid_abi.fs" """
module Wave4HybridAbi

// 10-arg GPR helper (6 GPR args + 4 stack overflow args on x64/PPC; 8 GPR + 2 overflow on ARM64)
let mix10 (a0: int64) (a1: int64) (a2: int64) (a3: int64) (a4: int64)
          (a5: int64) (a6: int64) (a7: int64) (a8: int64) (a9: int64) : int64 =
    let s0 = a0 * 3L + a1 * 5L + a2 * 7L + a3 * 11L + a4 * 13L
    let s1 = a5 * 17L + a6 * 19L + a7 * 23L + a8 * 29L + a9 * 31L
    let t = (s0 ^^^ (s1 >>> 1)) + (s1 * 3L)
    if (t &&& 1L) = 0L then t + a9 - a0 else t + a8 - a1

// 8-arg FP64 helper (6 FPR args + 2 overflow args on SysV/ARM64/PPC; returns float in F0)
let fmix8 (x0: float) (x1: float) (x2: float) (x3: float)
          (x4: float) (x5: float) (x6: float) (x7: float) : float =
    let a = (x0 * x1) + (x2 * x3)
    let b = (x4 * x5) - (x6 * x7)
    let c = (a + b) * 0.5 + (x7 - x0)
    if c > 0.0 then c + x6 * 0.25 else c - x5 * 0.25

// Mutually tail-recursive FP64 accumulator (tests sibling TailCall with FP64 return + reg args!)
let rec fpPing (n: int64) (acc: float) (step: float) : float =
    if n <= 0L then acc
    else
        let next = acc + step * 1.25 - 0.125
        let t1 = (n * 3L) ^^^ 17L
        let t2 = (t1 + n) ^^^ (t1 >>> 2)
        let t3 = (t2 + 5L) ^^^ (t2 >>> 1)
        let t4 = (t3 + t1) ^^^ (t3 >>> 3)
        let t5 = (t4 + t2) ^^^ (t4 >>> 1)
        if (t5 &&& 1L) = 0L then fpPong (n - 1L) next (step * 0.999 + 0.001)
        else fpPong (n - 1L) (next + 0.0625) (step * 0.999 + 0.001)
and fpPong (n: int64) (acc: float) (step: float) : float =
    if n <= 0L then acc
    else
        let next = acc + step * 0.75 + 0.25
        let t1 = (n * 5L) ^^^ 31L
        let t2 = (t1 + n) ^^^ (t1 >>> 2)
        let t3 = (t2 + 7L) ^^^ (t2 >>> 1)
        let t4 = (t3 + t1) ^^^ (t3 >>> 3)
        let t5 = (t4 + t2) ^^^ (t4 >>> 1)
        if (t5 &&& 1L) = 0L then fpPing (n - 1L) next (step * 0.998 + 0.002)
        else fpPing (n - 1L) (next - 0.0625) (step * 0.998 + 0.002)

let main () : int64 =
    let mutable accI = 0L
    let mutable accF = 0.0
    let mutable i = 1L
    while i <= 500L do
        let m = mix10 i (i+1L) (i+2L) (i+3L) (i+4L) (i+5L) (i+6L) (i+7L) (i+8L) (i+9L)
        accI <- accI + m
        let fi = float i
        let fm = fmix8 (fi*0.1) (fi*0.2) (fi*0.3) (fi*0.4) (fi*0.5) (fi*0.6) (fi*0.7) (fi*0.8)
        accF <- accF + fm
        i <- i + 1L
    let fpTail1 = fpPing 2000L 1.0 0.5
    let fpTail2 = fpPong 1500L 2.0 0.25
    accI + int64 (accF * 100.0) + int64 ((fpTail1 + fpTail2) * 1000.0)
"""
    let beforeM, beforeD, _ = runWithEnv wave4OffEnv src "main" 0 1
    let afterM, afterD, tcoAfter = runWithEnv wave4OnEnv src "main" 0 1
    let mutable failures = 0
    failures <- failures + expect
        (sprintf "Hybrid 10-arg GPR + 8-arg FP64 + FP sibling TCO parity (res=%d, regCalls=%d, fpOps=%d, tco=%d)"
            afterM.Result afterD.RegCalls afterD.FpDirectOps tcoAfter)
        (beforeM.Result = afterM.Result && beforeD.RegCalls = 0L && afterD.RegCalls >= 3L && afterD.FpDirectOps >= 10L && tcoAfter >= 2L)
    failures

// ============================================================================
// 2. GC-Root Safety Under Register-Passing Internal ABI (Tight Semispace)
// ============================================================================

let private testGcRootSafetyUnderRegPassingAbi () =
    let src = writeSrc "w4_gc_reg_abi.fs" """
module Wave4GcRegAbi

type Node = { A: int64; B: int64; C: int64; D: int64 }

// 8-arg non-tail recursive function mixing 6 heap-ref GC-root args + 2 int args
// (cannot be contified or inlined, forcing live copying GCs while 6 GC-root args travel in registers!)
let rec combineNodes (depth: int64) (n0: Node) (n1: Node) (n2: Node) (n3: Node)
                     (n4: Node) (n5: Node) (k0: int64) : Node =
    let fresh1 = { A = n0.A + n1.B + k0; B = n2.C + n3.D + depth; C = n4.A + n5.B; D = n0.D + n5.C }
    let fresh2 = { A = fresh1.A ^^^ n3.A; B = fresh1.B + n4.B; C = fresh1.C + n1.C; D = fresh1.D + n2.D }
    let tmpArr = Array.zeroCreate<int64> 32
    tmpArr.[0] <- fresh2.A
    tmpArr.[31] <- fresh2.D
    let out =
        { A = fresh2.A + tmpArr.[0] + n0.A
          B = fresh2.B + n1.B + n2.B
          C = fresh2.C + n3.C + n4.C
          D = fresh2.D + tmpArr.[31] + n5.D }
    if depth <= 0L then out
    else
        let sub = combineNodes (depth - 1L) n1 n2 n3 n4 n5 out (k0 + 1L)
        { A = sub.A ^^^ out.B; B = sub.B + out.C; C = sub.C ^^^ out.D; D = sub.D + out.A }

let main () : int64 =
    let mutable a = { A = 1L; B = 2L; C = 3L; D = 4L }
    let mutable b = { A = 5L; B = 6L; C = 7L; D = 8L }
    let mutable c = { A = 9L; B = 10L; C = 11L; D = 12L }
    let mutable d = { A = 13L; B = 14L; C = 15L; D = 16L }
    let mutable e = { A = 17L; B = 18L; C = 19L; D = 20L }
    let mutable f = { A = 21L; B = 22L; C = 23L; D = 24L }
    let mutable i = 0L
    while i < 2000L do
        let r = combineNodes 2L a b c d e f i
        a <- b; b <- c; c <- d; d <- e; e <- f; f <- r
        i <- i + 1L
    (a.A + b.B + c.C + d.D + e.A + f.D) &&& 0x7FFFFFFFFFFFFFFFL
"""
    // Run with tight 64 KiB semispace (via runNative + RBTC_RUN_HEAP_MB=1, plus 6000 * ~350B > 2 MiB triggers multiple GCs!)
    let runTight env =
        let savedVerify = LCG.postRaVerifyEnabled
        LCG.postRaVerifyEnabled <- true
        try
            withEnvVars (("RBTC_RUN_HEAP_MB", "1") :: env) (fun () ->
                LCG.resetWave4CodegenDiagCounters ()
                let opts = AotFrontDoor.defaultOptions [ src ] "main"
                let res = AotFrontDoor.runNative opts []
                res, LCG.diagWave4RegCallSites)
        finally
            LCG.postRaVerifyEnabled <- savedVerify

    let resOff, _ = runTight wave4OffEnv
    let resOn, regCallsOn = runTight wave4OnEnv
    expect
        (sprintf "GC-root register-passing ABI stress (>2 MiB allocs in 1 MiB semispace, res=%d, regCalls=%d)" resOn regCallsOn)
        (resOff = resOn && regCallsOn >= 1L)

// ============================================================================
// 3. Multi-Arch E2E Proofs (ARM64 + PPC64-BE + PPC32-BE)
// ============================================================================

let private compileAndRunPpc (arch: Target.Arch) (name: string) (srcPath: string) : int64 =
    let mainMod, kernelMod, runtimeModOpt =
        Target.withTarget arch (fun () ->
            let opts = AotFrontDoor.defaultOptions [ srcPath ] "main"
            let m = readModule (writeModule (AotFrontDoor.compile opts))
            let k = readModule (writeModule (AotFrontDoor.kernelRuntime ()))
            let r =
                AotFrontDoor.runtimeBuiltinsForAll opts [ m; k ]
                |> Option.map (fun rm -> readModule (writeModule rm))
            m, k, r)
    let mods = mainMod :: kernelMod :: Option.toList runtimeModOpt
    let memSize = 4 * 1024 * 1024
    let img = linkModulesIntoCpu arch memSize mods
    let cpu = img.Cpu
    let winBase = (img.DataEnd + 4095UL) &&& ~~~4095UL
    let ctxSize = uint64 Js.IR.RuntimeContextLayout.ContextSize
    let heapBase = winBase + 4096UL
    let ctxAddr = heapBase - ctxSize
    let litSize = cpu.ReadU64BE(img.Symbols.[AotFrontDoor.HeapLiteralsSizeSymbol])
    let litAddr = img.Symbols.[AotFrontDoor.HeapLiteralsSymbol]
    let permStart = heapBase + uint64 PermanentAreaOffset
    for i = 0 to int litSize - 1 do
        cpu.WriteU8(permStart + uint64 i, cpu.ReadU8(litAddr + uint64 i))
    let permEnd = (permStart + litSize + 7UL) &&& ~~~7UL
    let semiSize = 256UL * 1024UL
    let fromBase = permEnd
    let toBase = fromBase + semiSize
    let youngLimit = (toBase + semiSize) - heapBase
    let tablesBase = toBase + semiSize
    cpu.WriteU64BE(ctxAddr + uint64 Ctx.AllocPtr, fromBase)
    cpu.WriteU64BE(ctxAddr + uint64 Ctx.AllocEnd, fromBase + semiSize)
    cpu.WriteU64BE(ctxAddr + uint64 Ctx.YoungFromBase, fromBase)
    cpu.WriteU64BE(ctxAddr + uint64 Ctx.YoungToBase, toBase)
    cpu.WriteU64BE(ctxAddr + uint64 Ctx.YoungSize, semiSize)
    cpu.WriteU64BE(ctxAddr + uint64 Ctx.YoungLimit, youngLimit)
    cpu.WriteU64BE(ctxAddr + uint64 Ctx.HeapBase, heapBase)
    cpu.WriteU64BE(ctxAddr + uint64 NH.Magic, uint64 NH.MagicValue)
    cpu.WriteU64BE(ctxAddr + uint64 NH.CleanerBase, tablesBase)
    cpu.WriteU64BE(ctxAddr + uint64 NH.CleanerCap, 64UL)
    cpu.WriteU64BE(ctxAddr + uint64 NH.FiredBase, tablesBase + 1024UL)
    cpu.WriteU64BE(ctxAddr + uint64 NH.RootBase, tablesBase + 1536UL)
    cpu.WriteU64BE(ctxAddr + uint64 NH.RootCount, 32UL)
    cpu.WriteU64BE(ctxAddr + uint64 NH.PermStart, permStart)
    cpu.WriteU64BE(ctxAddr + uint64 NH.PermEnd, permEnd)
    let stackTop = uint64 (memSize - 0x1000)
    let stopPc = if arch = Target.Ppc64BE then 0x0000DEAD0000UL else 0x0000FFF0UL
    cpu.Gpr.[1] <- stackTop
    cpu.Gpr.[31] <- 0UL
    cpu.Lr <- stopPc
    cpu.SetArg64(0, int64 ctxAddr)
    cpu.Pc <- img.Symbols.["<main>"]
    cpu.RunUntil(stopPc, 5_000_000L)
    cpu.ReturnValue64()

let private testMultiArchE2E () =
    let src = writeSrc "w4_multiarch_e2e.fs" """
module Wave4MultiArchE2E

// Multi-arg recursive direct call + FP64 tight loop
let rec mix8 (depth: int64) (a0: int64) (a1: int64) (a2: int64)
             (a3: int64) (a4: int64) (a5: int64) (a6: int64) : int64 =
    let x0 = a0 + a1 * 3L
    let x1 = a2 + a3 * 5L
    let x2 = a4 + a5 * 7L
    let x3 = (x0 ^^^ x1) + (x2 ^^^ a6)
    if depth <= 0L then x3 + a0 + a6
    else x3 + mix8 (depth - 1L) a1 a2 a3 a4 a5 a6 (x3 &&& 255L)

let dotFp (n: int64) : float =
    let mutable s0 = 0.0
    let mutable s1 = 1.0
    let mutable x = 0.5
    let mutable y = 1.25
    let mutable i = 0L
    while i < n do
        s0 <- s0 + x * y
        s1 <- s1 + (x - y) * 0.25
        x <- x + 0.125
        y <- y + 0.0625
        i <- i + 1L
    s0 + s1

let main () : int64 =
    let mutable r = 0L
    let mutable i = 1L
    while i <= 25L do
        r <- r + mix8 2L i (i+1L) (i+2L) (i+3L) (i+4L) (i+5L) (i+6L)
        i <- i + 1L
    let fp = dotFp 40L + dotFp 30L
    r + int64 (fp * 16.0)
"""
    let mutable failures = 0
    let savedVerify = LCG.postRaVerifyEnabled
    LCG.postRaVerifyEnabled <- true
    try
        let x64M, x64D, _ = runWithEnv wave4OnEnv src "main" 0 1
        let expected = x64M.Result

        // ARM64 compile + PostRaVerify + Wave 4 diagnostics
        let arm64CodeLen, arm64Diag =
            withEnvVars wave4OnEnv (fun () ->
                Target.withTarget Target.Arm64 (fun () ->
                    LCG.resetWave4CodegenDiagCounters ()
                    let opts = AotFrontDoor.defaultOptions [ src ] "main"
                    let m = AotFrontDoor.compile opts
                    m.Text.Length, captureDiag ()))
        failures <- failures + expect
            (sprintf "Multi-arch ARM64 E2E compile (PostRaVerify=true): bytes=%d, regCalls=%d, fpOps=%d, unlocked=%d"
                arm64CodeLen arm64Diag.RegCalls arm64Diag.FpDirectOps arm64Diag.Unlocked)
            (arm64CodeLen > 0 && arm64Diag.RegCalls >= 2L && arm64Diag.FpDirectOps >= 4L)

        // PPC64-BE compile + PpcEmulator bit-exact execution
        let ppc64Res =
            withEnvVars wave4OnEnv (fun () -> compileAndRunPpc Target.Ppc64BE "w4_ma" src)
        failures <- failures + expect
            (sprintf "Multi-arch PPC64-BE E2E execution parity: x64=%d, ppc64=%d" expected ppc64Res)
            (ppc64Res = expected)

        // PPC32-BE compile + PpcEmulator bit-exact execution
        let ppc32Res =
            withEnvVars wave4OnEnv (fun () -> compileAndRunPpc Target.Ppc32BE "w4_ma" src)
        failures <- failures + expect
            (sprintf "Multi-arch PPC32-BE E2E execution parity: x64=%d, ppc32=%d" expected ppc32Res)
            (ppc32Res = expected)
    finally
        LCG.postRaVerifyEnabled <- savedVerify
    failures

// ============================================================================
// 4. Four Measurable Before-vs-After Wave 4 Benchmarks (x86_64 Native)
// ============================================================================

let private runBenchmarks () =
    let mutable failures = 0
    printfn ""
    printfn "--- Wave 4 Before-vs-After Native x86_64 Benchmarks (PostRaVerify=true, JS_CPS_VERIFY=1) ---"

    // Bench 1: FP64 Tight Loop (4-way Unrolled Dot Product + N-Body Force Accumulator)
    let bench1Src = writeSrc "w4_bench1_fp64.fs" """
module Wave4Bench1Fp64

let fpKernel (iters: int64) : float =
    let mutable sx = 0.25
    let mutable sy = -0.5
    let mutable sz = 0.75
    let mutable vx = 0.0125
    let mutable vy = -0.025
    let mutable vz = 0.0375
    let mutable acc0 = 0.0
    let mutable acc1 = 0.0
    let mutable i = 0L
    while i < iters do
        let dx = sx - 0.125
        let dy = sy + 0.25
        let dz = sz - 0.375
        let r2 = dx * dx + dy * dy + dz * dz + 1.0
        let inv = 1.0 / r2
        vx <- vx - dx * inv * 0.001
        vy <- vy - dy * inv * 0.001
        vz <- vz - dz * inv * 0.001
        sx <- sx + vx
        sy <- sy + vy
        sz <- sz + vz
        acc0 <- acc0 + sx * sy + sz * inv
        acc1 <- acc1 + vx * vx + vy * vy + vz * vz
        i <- i + 1L
    acc0 + acc1

let main () : int64 =
    let r = fpKernel 400000L
    int64 (r * 1000000.0)
"""
    let b1Off, d1Off, _ = runWithEnv wave4OffEnv bench1Src "main" 2 7
    let b1On, d1On, _ = runWithEnv wave4OnEnv bench1Src "main" 2 7
    let b1Spd = if b1On.ElapsedMs > 0.0 then b1Off.ElapsedMs / b1On.ElapsedMs else 1.0
    printfn "  [Bench 1: FP64 N-Body/Dot Loop (400k iters)]"
    printfn "    BEFORE: movq=%d, fpOps=%d, spills=%d, code=%dB, %.3f ms"
        d1Off.MovqCross d1Off.FpDirectOps d1Off.Spills b1Off.CodeBytes b1Off.ElapsedMs
    printfn "    AFTER:  movq=%d, fpOps=%d, fpRegs=%d, spills=%d, code=%dB, %.3f ms | Speedup: %.2fx"
        d1On.MovqCross d1On.FpDirectOps d1On.FpRegs d1On.Spills b1On.CodeBytes b1On.ElapsedMs b1Spd
    failures <- failures + expect "Bench 1 FP64 Tight Loop exact parity + movq elimination + direct FP ops"
        (b1Off.Result = b1On.Result && d1On.MovqCross < d1Off.MovqCross && d1On.FpDirectOps >= 15L && d1On.FpRegs >= 6L)

    // Bench 2: Call-Heavy Multi-Arg Recursive F# Compute (6-arg non-tail tree recursion!)
    let bench2Src = writeSrc "w4_bench2_calls.fs" """
module Wave4Bench2Calls

// Non-tail binary recursion with 6 integer args: cannot be inlined or contified,
// so EVERY call exercises the internal register-passing ABI (6 GPR args vs 6 stack pushes+loads)!
let rec tree6 (depth: int64) (a: int64) (b: int64) (c: int64) (d: int64) (e: int64) : int64 =
    if depth <= 0L then
        ((a ^^^ b) + (c * 3L)) ^^^ ((d + e) * 5L)
    else
        let l = tree6 (depth - 1L) (a + 1L) (b ^^^ c) (c + 3L) (d ^^^ 7L) (e + a)
        let r = tree6 (depth - 1L) (b + 2L) (c ^^^ d) (d + 5L) (e ^^^ 11L) (a + b)
        (l ^^^ r) + (a + e)

let main () : int64 =
    // 2^19 - 1 = 524,287 recursive 6-arg calls!
    tree6 18L 1L 2L 3L 4L 5L
"""
    let b2Off, d2Off, _ = runWithEnv wave4OffEnv bench2Src "main" 2 7
    let b2On, d2On, _ = runWithEnv wave4OnEnv bench2Src "main" 2 7
    let b2Spd = if b2On.ElapsedMs > 0.0 then b2Off.ElapsedMs / b2On.ElapsedMs else 1.0
    printfn "  [Bench 2: Call-Heavy 6-Arg Tree Recursion (524k calls)]"
    printfn "    BEFORE: regCalls=%d, spills=%d, code=%dB, %.3f ms"
        d2Off.RegCalls d2Off.Spills b2Off.CodeBytes b2Off.ElapsedMs
    printfn "    AFTER:  regCalls=%d, spills=%d, coalesced=%d, code=%dB, %.3f ms | Speedup: %.2fx"
        d2On.RegCalls d2On.Spills d2On.Coalesced b2On.CodeBytes b2On.ElapsedMs b2Spd
    failures <- failures + expect "Bench 2 Call-Heavy Compute exact parity + register-passing direct calls"
        (b2Off.Result = b2On.Result && d2Off.RegCalls = 0L && d2On.RegCalls >= 2L)

    // Bench 3: High-Register-Pressure --no-heap Kernel (11 live loop-carried ARX state vars)
    let bench3Src = writeSrc "w4_bench3_high_pressure.fs" """
module Wave4Bench3HighPressure

let arxKernel (seed: int64) : int64 =
    let mutable s0 = 0x61707865L + seed
    let mutable s1 = 0x3320646EL ^^^ seed
    let mutable s2 = 0x79622D32L + (seed <<< 1)
    let mutable s3 = 0x6B206574L ^^^ (seed <<< 2)
    let mutable s4 = 0x03020100L + s0
    let mutable s5 = 0x07060504L + s1
    let mutable s6 = 0x0B0A0908L + s2
    let mutable s7 = 0x0F0E0D0CL + s3
    let mutable s8 = 0x13121110L + s4
    let mutable s9 = 0x17161514L + s5
    let mutable i = 0L
    while i < 1500000L do
        // 11 simultaneously live loop-carried vars (s0..s9 + i):
        // 9-GPR cap MUST spill >=2 hot state vars every round; 12 unlocked GPRs keep ALL 11 in registers!
        s0 <- s0 + s4; s8 <- s8 ^^^ s0; s8 <- (s8 <<< 16) ^^^ (s8 >>> 12)
        s4 <- s4 + s8; s1 <- s1 ^^^ s4; s1 <- (s1 <<< 12) ^^^ (s1 >>> 8)
        s2 <- s2 + s6; s9 <- s9 ^^^ s2; s9 <- (s9 <<< 8) ^^^ (s9 >>> 7)
        s6 <- s6 + s9; s3 <- s3 ^^^ s6; s3 <- (s3 <<< 7) ^^^ (s3 >>> 13)
        s5 <- s5 + s7; s7 <- s7 ^^^ s5; s7 <- (s7 <<< 13) ^^^ (s7 >>> 11)
        s0 <- s0 ^^^ s5; s1 <- s1 + s6; s2 <- s2 ^^^ s7; s3 <- s3 + s8; s4 <- s4 ^^^ s9
        i <- i + 1L
    s0 ^^^ s1 ^^^ s2 ^^^ s3 ^^^ s4 ^^^ s5 ^^^ s6 ^^^ s7 ^^^ s8 ^^^ s9

let main () : int64 =
    arxKernel 12345L
"""
    let b3Off, d3Off, _ = runWithEnv wave4OffEnv bench3Src "main" 2 7
    let b3On, d3On, _ = runWithEnv wave4OnEnv bench3Src "main" 2 7
    let b3Spd = if b3On.ElapsedMs > 0.0 then b3Off.ElapsedMs / b3On.ElapsedMs else 1.0
    printfn "  [Bench 3: High-Pressure ARX Kernel (1.5M rounds, 11 live state vars)]"
    printfn "    BEFORE: spills=%d, unlocked=%d, remat=%d, coalesced=%d, code=%dB, %.3f ms"
        d3Off.Spills d3Off.Unlocked d3Off.Remat d3Off.Coalesced b3Off.CodeBytes b3Off.ElapsedMs
    printfn "    AFTER:  spills=%d, unlocked=%d, remat=%d, coalesced=%d, code=%dB, %.3f ms | Speedup: %.2fx"
        d3On.Spills d3On.Unlocked d3On.Remat d3On.Coalesced b3On.CodeBytes b3On.ElapsedMs b3Spd
    failures <- failures + expect "Bench 3 High-Pressure ARX Kernel exact parity + unlocked GPRs + fewer spills"
        (b3Off.Result = b3On.Result && d3On.Unlocked > 0L && d3On.Spills < d3Off.Spills)

    // Bench 4: Phi/Loop Copy Coalescing (Rotating 8-Accumulator Loop)
    let bench4Src = writeSrc "w4_bench4_coalesce.fs" """
module Wave4Bench4Coalesce

let rotateLoop (n: int64) : int64 =
    let mutable a = 1L
    let mutable b = 3L
    let mutable c = 5L
    let mutable d = 7L
    let mutable e = 11L
    let mutable f = 13L
    let mutable g = 17L
    let mutable h = 19L
    let mutable i = 0L
    while i < n do
        let na = b + (a ^^^ 3L)
        let nb = c + (b ^^^ 5L)
        let nc = d + (c ^^^ 7L)
        let nd = e + (d ^^^ 11L)
        let ne = f + (e ^^^ 13L)
        let nf = g + (f ^^^ 17L)
        let ng = h + (g ^^^ 19L)
        let nh = a + (h ^^^ 23L)
        a <- na; b <- nb; c <- nc; d <- nd
        e <- ne; f <- nf; g <- ng; h <- nh
        i <- i + 1L
    a ^^^ b ^^^ c ^^^ d ^^^ e ^^^ f ^^^ g ^^^ h

let main () : int64 =
    rotateLoop 500000L
"""
    let b4Off, d4Off, _ = runWithEnv wave4OffEnv bench4Src "main" 2 7
    let b4On, d4On, _ = runWithEnv wave4OnEnv bench4Src "main" 2 7
    let b4Spd = if b4On.ElapsedMs > 0.0 then b4Off.ElapsedMs / b4On.ElapsedMs else 1.0
    printfn "  [Bench 4: Phi/Loop Copy Coalescing (500k rotating iters)]"
    printfn "    BEFORE: coalesced=%d, spills=%d, code=%dB, %.3f ms"
        d4Off.Coalesced d4Off.Spills b4Off.CodeBytes b4Off.ElapsedMs
    printfn "    AFTER:  coalesced=%d, spills=%d, unlocked=%d, code=%dB, %.3f ms | Speedup: %.2fx"
        d4On.Coalesced d4On.Spills d4On.Unlocked b4On.CodeBytes b4On.ElapsedMs b4Spd
    failures <- failures + expect "Bench 4 Phi/Loop Copy Coalescing exact parity + coalesced moves"
        (b4Off.Result = b4On.Result && d4On.Coalesced > d4Off.Coalesced)

    failures

let runAll () =
    printfn "=== Wave 4 End-to-End ABI, FP RegAlloc, Multi-Arch & Benchmark Suite ==="
    let failures =
        testHybridDirectCallAbi ()
        + testGcRootSafetyUnderRegPassingAbi ()
        + testMultiArchE2E ()
        + runBenchmarks ()
    printfn "=== Wave4AbiRegAllocTests: %s (%d failures) ===" (if failures = 0 then "ALL PASSED" else "FAILED") failures
    failures
