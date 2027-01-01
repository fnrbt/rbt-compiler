/// Wave 3 — End-to-End Native F# Tests & Before-vs-After Benchmark Suite
///
/// Compiles real F# source programs end-to-end through FCS -> TypedLower -> Pipeline ->
/// CpsOptimize (JS_CPS_VERIFY=1) -> Linearity -> FSharpLinearPasses -> LowerToLowIR ->
/// LowIROptimize -> LowCodeGen (PostRaVerify=true) -> native x86_64 machine code!
///
/// Tests & Benchmarks:
/// 1. Deep Mutual Tail-Call Optimization: 1,000,000 mutual calls (even/odd + 3-way FSM) in O(1) stack.
/// 2. Dense 32-case, 64-case, DU-tag, and sparse F# `match` switch lowering + execution parity.
/// 3. Before-vs-After Wave 3 Benchmark Suite measuring exact SemispaceRuntime heap bytes allocated
///    and execution time across 4 functional F# workloads:
///    - Recursive Option/Result pipeline
///    - Tuple accumulator helper loop
///    - Mutual tail-recursive FSM
///    - 32-way bytecode interpreter switch
module TestNative.Wave3E2ETests

open System
open System.IO
open Js.IR
open Js.Native

module LCG = Js.IR.LowCodeGen

let private workDir =
    let baseTmp =
        match Environment.GetEnvironmentVariable "TMPDIR" with
        | null | "" -> "/srv/rbt/dev/tmp"
        | d -> d
    let dir = Path.Combine(baseTmp, sprintf "rbtc-wave3-e2e-%d" Environment.ProcessId)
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

let private wave3OffEnv =
    [ "JS_CPS_OPT_CONTIFY", "0"
      "JS_CPS_OPT_INLINE_FUNS", "0"
      "JS_CPS_OPT_COMMUTE", "0"
      "JS_CPS_OPT_FOLD_CTORS", "0"
      "JS_LINEAR_WORKER_WRAPPER", "0"
      "JS_LINEAR_FSHARP_AGG", "0"
      "JS_LOWIR_SIBLING_TCO", "0"
      "JS_LOWIR_SWITCH", "0"
      "JS_CPS_VERIFY", "1" ]

let private wave3OnEnv =
    [ "JS_CPS_OPT_CONTIFY", "1"
      "JS_CPS_OPT_INLINE_FUNS", "1"
      "JS_CPS_OPT_COMMUTE", "1"
      "JS_CPS_OPT_FOLD_CTORS", "1"
      "JS_LINEAR_WORKER_WRAPPER", "1"
      "JS_LINEAR_FSHARP_AGG", "1"
      "JS_LOWIR_SIBLING_TCO", "1"
      "JS_LOWIR_SWITCH", "1"
      "JS_CPS_VERIFY", "1" ]

let private writeSrc (fileName: string) (code: string) : string =
    let path = Path.Combine(workDir, fileName)
    File.WriteAllText(path, code)
    path

let private runWithEnv (env: (string * string) list) (srcPath: string) (entry: string) (warmups: int) (runs: int) =
    let savedVerify = LCG.postRaVerifyEnabled
    LCG.postRaVerifyEnabled <- true
    try
        withEnvVars env (fun () ->
            LCG.resetWave3CodegenDiagCounters ()
            let opts = AotFrontDoor.defaultOptions [ srcPath ] entry
            let metrics = AotFrontDoor.runNativeWithMetrics opts [] warmups runs
            metrics, LCG.diagTailCallsEmitted, LCG.diagSwitchJumpTablesEmitted, LCG.diagSwitchDecisionTreesEmitted)
    finally
        LCG.postRaVerifyEnabled <- savedVerify

// ============================================================================
// 1. E2E Deep Mutual Tail-Call Optimization (1,000,000 calls, O(1) stack)
// ============================================================================

let private testE2EMutualTcoOneMillion () =
    let src = writeSrc "w3_mutual_tco.fs" """
module Wave3MutualTco

// Non-trivial mutually recursive even/odd + 3-way FSM with multiple call sites
// so both mutual pairs remain distinct functions lowered via sibling JMP tail calls!
let rec isEven (n: int64) (tag: int64) : int64 =
    if n = 0L then 1L + (tag &&& 0L)
    else
        let t1 = (tag ^^^ n) + 1L
        let t2 = (t1 * 3L) ^^^ (t1 >>> 2)
        let t3 = (t2 + n) ^^^ (t2 >>> 3)
        let t4 = (t3 + 7L) ^^^ (t3 >>> 1)
        let t5 = (t4 + t1) ^^^ (t4 >>> 4)
        let t6 = (t5 + t2) ^^^ (t5 >>> 2)
        let t7 = (t6 + t3) ^^^ (t6 >>> 3)
        if (t7 &&& 1L) = 0L then isOdd (n - 1L) t7
        else isOdd (n - 1L) (t7 ^^^ 2L)
and isOdd (n: int64) (tag: int64) : int64 =
    if n = 0L then 0L + (tag &&& 0L)
    else
        let t1 = (tag ^^^ n) + 3L
        let t2 = (t1 * 5L) ^^^ (t1 >>> 2)
        let t3 = (t2 + n) ^^^ (t2 >>> 3)
        let t4 = (t3 + 11L) ^^^ (t3 >>> 1)
        let t5 = (t4 + t1) ^^^ (t4 >>> 4)
        let t6 = (t5 + t2) ^^^ (t5 >>> 2)
        let t7 = (t6 + t3) ^^^ (t6 >>> 3)
        if (t7 &&& 1L) = 0L then isEven (n - 1L) t7
        else isEven (n - 1L) (t7 ^^^ 2L)

let rec fsm0 (n: int64) (acc: int64) : int64 =
    if n <= 0L then acc
    else
        let a1 = acc + 3L
        let x1 = (n ^^^ a1) + 1L
        let x2 = (x1 * 3L) ^^^ (x1 >>> 2)
        let x3 = (x2 + x1) ^^^ (x2 >>> 3)
        let x4 = (x3 + n) ^^^ (x3 >>> 1)
        if (x4 &&& 1L) = 0L then fsm1 (n - 1L) a1
        else fsm1 (n - 1L) (a1 + (x4 &&& 0L))
and fsm1 (n: int64) (acc: int64) : int64 =
    if n <= 0L then acc
    else
        let a1 = acc + 5L
        let x1 = (n ^^^ a1) + 2L
        let x2 = (x1 * 5L) ^^^ (x1 >>> 2)
        let x3 = (x2 + x1) ^^^ (x2 >>> 3)
        let x4 = (x3 + n) ^^^ (x3 >>> 1)
        if (x4 &&& 1L) = 0L then fsm2 (n - 1L) a1
        else fsm2 (n - 1L) (a1 + (x4 &&& 0L))
and fsm2 (n: int64) (acc: int64) : int64 =
    if n <= 0L then acc
    else
        let a1 = acc + 7L
        let x1 = (n ^^^ a1) + 3L
        let x2 = (x1 * 7L) ^^^ (x1 >>> 2)
        let x3 = (x2 + x1) ^^^ (x2 >>> 3)
        let x4 = (x3 + n) ^^^ (x3 >>> 1)
        if (x4 &&& 1L) = 0L then fsm0 (n - 1L) a1
        else fsm0 (n - 1L) (a1 + (x4 &&& 0L))

let main () : int64 =
    let e1 = isEven 1000000L 1L
    let e2 = isEven 999999L 2L
    let o1 = isOdd 1000000L 3L
    let o2 = isOdd 999999L 4L
    // 999_999 transitions = 333_333 full cycles of (3 + 5 + 7 = 15) = 4_999_995
    let f = fsm0 999999L 0L
    e1 * 100000000L + e2 * 10000000L + o1 * 1000000L + o2 * 100000L + f
"""
    let m, tcoCount, _, _ = runWithEnv wave3OnEnv src "main" 0 1
    let expected = 100000000L + 100000L + 4999995L
    expect (sprintf "E2E F# 1,000,000 mutual tail calls (even/odd + 3-way FSM) O(1) stack (tco=%d, heap=%dB, %.2fms)" tcoCount m.HeapBytesAllocated m.ElapsedMs)
        (m.Result = expected && tcoCount >= 5L && m.HeapBytesAllocated = 0L)

// ============================================================================
// 2. E2E Dense 64-Case, DU-Tag, and Sparse F# Match Switches
// ============================================================================

let private testE2ESwitchVariants () =
    let sb = System.Text.StringBuilder(8192)
    sb.Append("module Wave3Switches\n\n") |> ignore
    sb.Append("type OpKind = K0 | K1 | K2 | K3 | K4 | K5 | K6 | K7\n\n") |> ignore
    sb.Append("let dense64 (x: int64) : int64 =\n    match x with\n") |> ignore
    for i = 0 to 63 do
        sb.Append(sprintf "    | %dL -> %dL\n" i (i * 17 + 3)) |> ignore
    sb.Append("    | _ -> -1L\n\n") |> ignore

    sb.Append("let sparse16 (x: int64) : int64 =\n    match x with\n") |> ignore
    for i = 0 to 15 do
        sb.Append(sprintf "    | %dL -> %dL\n" (i * 1000 + 7) (i * 31 + 11)) |> ignore
    sb.Append("    | _ -> -7L\n\n") |> ignore

    let duAndMain = """
let evalDu (k: OpKind) (v: int64) : int64 =
    match k with
    | K0 -> v + 1L
    | K1 -> v + 2L
    | K2 -> v + 4L
    | K3 -> v + 8L
    | K4 -> v + 16L
    | K5 -> v + 32L
    | K6 -> v + 64L
    | K7 -> v + 128L

let main () : int64 =
    let mutable sum = 0L
    let mutable i = -2L
    while i < 66L do
        sum <- sum + dense64 i
        i <- i + 1L
    let mutable j = 0L
    while j < 18L do
        sum <- sum + sparse16 (j * 1000L + 7L)
        sum <- sum + sparse16 (j * 1000L + 8L)
        j <- j + 1L
    sum <- sum + evalDu K0 10L + evalDu K1 10L + evalDu K2 10L + evalDu K3 10L
               + evalDu K4 10L + evalDu K5 10L + evalDu K6 10L + evalDu K7 10L
    sum
"""
    sb.Append(duAndMain) |> ignore

    let src = writeSrc "w3_switches.fs" (sb.ToString())
    let m, _, jtCount, dtCount = runWithEnv wave3OnEnv src "main" 0 1

    let expectedDense = [ -2L .. 65L ] |> List.sumBy (fun x -> if x >= 0L && x < 64L then x * 17L + 3L else -1L)
    let expectedSparse =
        [ 0L .. 17L ]
        |> List.sumBy (fun j ->
            let hit = if j < 16L then j * 31L + 11L else -7L
            hit + (-7L))
    let expectedDu = 8L * 10L + 255L
    let expected = expectedDense + expectedSparse + expectedDu

    expect (sprintf "E2E F# dense 64-case + DU-tag jump tables & sparse 16-case decision tree (jt=%d, dt=%d)" jtCount dtCount)
        (m.Result = expected && jtCount >= 1L && dtCount >= 1L)

// ============================================================================
// 3. Before-vs-After Wave 3 Functional Benchmark Suite
// ============================================================================

let private runBenchmarks () =
    printfn "\n  --- Wave 3 Before-vs-After Native Functional Benchmarks ---"
    let mutable failures = 0

    // Benchmark 1: Recursive Option/Result pipeline (100,000 iterations)
    let benchOptSrc = writeSrc "w3_bench_option.fs" """
module Wave3BenchOption

let classify (x: int64) : int64 option =
    if (x &&& 3L) = 0L then None
    else Some (x * 3L + 1L)

let main () : int64 =
    let rec loop (i: int64) (acc: int64) : int64 =
        if i <= 0L then acc
        else
            let next =
                match classify i with
                | Some v -> acc + v
                | None -> acc + 1L
            loop (i - 1L) next
    loop 100000L 0L
"""
    let expectedOpt =
        let mutable acc = 0L
        for i0 = 100000 downto 1 do
            let i = int64 i0
            if (i &&& 3L) = 0L then acc <- acc + 1L else acc <- acc + (i * 3L + 1L)
        acc
    let optBefore, _, _, _ = runWithEnv wave3OffEnv benchOptSrc "main" 1 5
    let optAfter, _, _, _ = runWithEnv wave3OnEnv benchOptSrc "main" 1 5
    let optSpeedup = if optAfter.ElapsedMs > 0.0 then optBefore.ElapsedMs / optAfter.ElapsedMs else 1.0
    printfn "  [Bench 1: Option/LocalRec Pipeline (100k)] BEFORE: %d B (%d GCs), %.3f ms | AFTER: %d B (%d GCs), %.3f ms | Speedup: %.2fx"
        optBefore.HeapBytesAllocated optBefore.GcCollections optBefore.ElapsedMs
        optAfter.HeapBytesAllocated optAfter.GcCollections optAfter.ElapsedMs optSpeedup
    failures <- failures + expect "Bench 1 Option/LocalRec exact parity + 0 heap bytes after Wave 3 (collapsed from >1 MiB)"
        (optBefore.Result = expectedOpt && optAfter.Result = expectedOpt
         && optBefore.HeapBytesAllocated > 1000000L
         && optAfter.HeapBytesAllocated = 0L)

    // Benchmark 2: Recursive Tuple/Record Accumulator Loop (Worker/Wrapper + Contification + Ctor Fusion)
    // A recursive helper threading a fresh heap pair/record across 100,000 steps cannot be trivially
    // inlined by pre-Wave-3 LowIROptimize — BEFORE allocates >2 MiB on the heap, while Wave 3
    // Worker/Wrapper unboxing + Contification collapses it to 0 heap bytes!
    let benchTupSrc = writeSrc "w3_bench_tuple.fs" """
module Wave3BenchTuple

type PairState = { A: int64; B: int64 }

let rec accumLoop (n: int64) (st: PairState) : int64 =
    if n <= 0L then st.A + st.B
    else
        let nextA = st.A + (n * 3L) + (st.B &&& 63L)
        let nextB = (st.B ^^^ nextA) + 7L
        accumLoop (n - 1L) { A = nextA; B = nextB }

let main () : int64 =
    let r1 = accumLoop 100000L { A = 1L; B = 2L }
    let r2 = accumLoop 100000L { A = 5L; B = 9L }
    r1 + r2
"""
    let expectedTup =
        let runOne a0 b0 =
            let mutable a = a0
            let mutable b = b0
            for n0 = 100000 downto 1 do
                let n = int64 n0
                let nextA = a + (n * 3L) + (b &&& 63L)
                let nextB = (b ^^^ nextA) + 7L
                a <- nextA
                b <- nextB
            a + b
        runOne 1L 2L + runOne 5L 9L
    let tupBefore, _, _, _ = runWithEnv wave3OffEnv benchTupSrc "main" 1 5
    let tupAfter, _, _, _ = runWithEnv wave3OnEnv benchTupSrc "main" 1 5
    let tupSpeedup = if tupAfter.ElapsedMs > 0.0 then tupBefore.ElapsedMs / tupAfter.ElapsedMs else 1.0
    printfn "  [Bench 2: Record/Tuple Accum Loop (200k)]  BEFORE: %d B (%d GCs), %.3f ms | AFTER: %d B (%d GCs), %.3f ms | Speedup: %.2fx"
        tupBefore.HeapBytesAllocated tupBefore.GcCollections tupBefore.ElapsedMs
        tupAfter.HeapBytesAllocated tupAfter.GcCollections tupAfter.ElapsedMs tupSpeedup
    failures <- failures + expect "Bench 2 Record/Tuple accumulator loop exact parity + 0 heap bytes after Wave 3"
        (tupBefore.Result = expectedTup && tupAfter.Result = expectedTup
         && tupBefore.HeapBytesAllocated > 1000000L
         && tupAfter.HeapBytesAllocated = 0L)

    // Benchmark 3: Mutual Tail-Recursive FSM (200 x 3,000 = 600,000 sibling tail calls)
    let benchFsmSrc = writeSrc "w3_bench_fsm.fs" """
module Wave3BenchFsm

let rec s0 (n: int64) (acc: int64) : int64 =
    if n <= 0L then acc
    else
        let a1 = acc + (n &&& 7L) + 1L
        let t1 = (n ^^^ a1) + 3L
        let t2 = (t1 * 5L) ^^^ (t1 >>> 2)
        let t3 = (t2 + n) ^^^ (t2 >>> 3)
        let t4 = (t3 + t1) ^^^ (t3 >>> 1)
        if (t4 &&& 1L) = 0L then s1 (n - 1L) (a1 + (t4 &&& 3L))
        else s1 (n - 1L) (a1 + (t4 &&& 7L))
and s1 (n: int64) (acc: int64) : int64 =
    if n <= 0L then acc
    else
        let a1 = acc + (n &&& 15L) + 2L
        let t1 = (n ^^^ a1) + 5L
        let t2 = (t1 * 7L) ^^^ (t1 >>> 2)
        let t3 = (t2 + n) ^^^ (t2 >>> 3)
        let t4 = (t3 + t1) ^^^ (t3 >>> 1)
        if (t4 &&& 1L) = 0L then s2 (n - 1L) (a1 + (t4 &&& 3L))
        else s2 (n - 1L) (a1 + (t4 &&& 7L))
and s2 (n: int64) (acc: int64) : int64 =
    if n <= 0L then acc
    else
        let a1 = acc + (n &&& 31L) + 3L
        let t1 = (n ^^^ a1) + 7L
        let t2 = (t1 * 3L) ^^^ (t1 >>> 2)
        let t3 = (t2 + n) ^^^ (t2 >>> 3)
        let t4 = (t3 + t1) ^^^ (t3 >>> 1)
        if (t4 &&& 1L) = 0L then s0 (n - 1L) (a1 + (t4 &&& 3L))
        else s0 (n - 1L) (a1 + (t4 &&& 7L))

let main () : int64 =
    let mutable total = 0L
    let mutable rep = 0L
    while rep < 200L do
        total <- total + s0 3000L rep
        rep <- rep + 1L
    total
"""
    let fsmBefore, tcoBefore, _, _ = runWithEnv wave3OffEnv benchFsmSrc "main" 1 5
    let fsmAfter, tcoAfter, _, _ = runWithEnv wave3OnEnv benchFsmSrc "main" 1 5
    let fsmSpeedup = if fsmAfter.ElapsedMs > 0.0 then fsmBefore.ElapsedMs / fsmAfter.ElapsedMs else 1.0
    printfn "  [Bench 3: Mutual FSM (200x3k=600k calls)]  BEFORE: tco=%d, %.3f ms | AFTER: tco=%d, %.3f ms | Speedup: %.2fx"
        tcoBefore fsmBefore.ElapsedMs tcoAfter fsmAfter.ElapsedMs fsmSpeedup
    failures <- failures + expect "Bench 3 Mutual FSM exact parity + sibling TCO emitted"
        (fsmBefore.Result = fsmAfter.Result && tcoBefore = 0L && tcoAfter >= 3L && fsmAfter.HeapBytesAllocated = 0L)

    // Benchmark 4: 32-Way Bytecode Interpreter Switch (500,000 dispatch iterations)
    let sbSw = System.Text.StringBuilder(8192)
    sbSw.Append("module Wave3BenchSwitch\n\n") |> ignore
    sbSw.Append("let dispatch (op: int64) (acc: int64) : int64 =\n    match op with\n") |> ignore
    for i = 0 to 31 do
        let expr =
            match i % 4 with
            | 0 -> sprintf "acc + %dL" (i + 3)
            | 1 -> sprintf "acc ^^^ %dL" (i * 13 + 7)
            | 2 -> sprintf "acc + %dL" (i * 5 + 1)
            | _ -> sprintf "acc - %dL" (i + 1)
        sbSw.Append(sprintf "    | %dL -> %s\n" i expr) |> ignore
    let swTail = """    | _ -> acc

let main () : int64 =
    let mutable acc = 1234567L
    let mutable i = 0L
    while i < 500000L do
        let op = (i * 7L + (acc &&& 31L)) &&& 31L
        acc <- dispatch op acc
        i <- i + 1L
    acc
"""
    sbSw.Append(swTail) |> ignore
    let benchSwSrc = writeSrc "w3_bench_switch.fs" (sbSw.ToString())
    let swBefore, _, jtBefore, _ = runWithEnv wave3OffEnv benchSwSrc "main" 1 5
    let swAfter, _, jtAfter, _ = runWithEnv wave3OnEnv benchSwSrc "main" 1 5
    let swSpeedup = if swAfter.ElapsedMs > 0.0 then swBefore.ElapsedMs / swAfter.ElapsedMs else 1.0
    printfn "  [Bench 4: 32-Way Interpreter (500k ops)]   BEFORE: jt=%d, %.3f ms | AFTER: jt=%d, %.3f ms | Speedup: %.2fx"
        jtBefore swBefore.ElapsedMs jtAfter swAfter.ElapsedMs swSpeedup
    failures <- failures + expect "Bench 4 32-Way Bytecode Interpreter exact parity + O(1) jump table emitted"
        (swBefore.Result = swAfter.Result && jtBefore = 0L && jtAfter >= 1L && swAfter.HeapBytesAllocated = 0L)

    failures

let runAll () =
    printfn "=== Wave 3 End-to-End Native F# Tests & Benchmarks ==="
    let failures =
        testE2EMutualTcoOneMillion ()
        + testE2ESwitchVariants ()
        + runBenchmarks ()
    printfn "=== Wave3E2ETests: %s (%d failures) ===" (if failures = 0 then "ALL PASSED" else "FAILED") failures
    failures
