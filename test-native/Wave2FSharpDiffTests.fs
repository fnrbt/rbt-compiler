module TestNative.Wave2FSharpDiffTests

// =============================================================================
// Wave 2: .NET 10 JIT vs rbtc Native x86_64 Pure-F# Differential Fuzzer
// =============================================================================
// Compiles 200+ randomized + 5 systems-critical pure-F# kernels with BOTH:
//   1. .NET 10 JIT (`dotnet run` oracle), AND
//   2. `rbtc` native x86_64:
//      - `--no-heap` mode (`SharedLibrary.compile ... noHeap=true` -> .so -> P/Invoke)
//      - GC-enabled mode (`AotFrontDoor.runNative` -> SemispaceRuntime JIT)
//      with `LowCodeGen.postRaVerifyEnabled = true`!
// Asserts 100% bit-exact int64 parity between .NET 10 and rbtc native!
// =============================================================================

open System
open System.Diagnostics
open System.IO
open System.Runtime.InteropServices
open System.Text
open Js.IR
open Js.Native

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private SysVFn1 = delegate of int64 -> int64

let private workDir =
    let baseTmp =
        match Environment.GetEnvironmentVariable "TMPDIR" with
        | null | "" -> "/srv/rbt/dev/tmp"
        | d -> d
    let dir = Path.Combine(baseTmp, sprintf "rbtc-wave2-fsdiff-%d" Environment.ProcessId)
    Directory.CreateDirectory(dir) |> ignore
    dir

let private runProc (exe: string) (args: string) (cwd: string) : int * string * string =
    let psi = ProcessStartInfo(exe, args)
    psi.WorkingDirectory <- cwd
    psi.RedirectStandardOutput <- true
    psi.RedirectStandardError <- true
    psi.UseShellExecute <- false
    use p = Process.Start(psi)
    let stdout = p.StandardOutput.ReadToEnd()
    let stderr = p.StandardError.ReadToEnd()
    p.WaitForExit()
    p.ExitCode, stdout, stderr

type private Rng(seed0: uint64) =
    let mutable state = seed0
    member _.NextU64() : uint64 =
        state <- state + 0x9E3779B97F4A7C15UL
        let mutable z = state
        z <- (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9UL
        z <- (z ^^^ (z >>> 27)) * 0x94D049BB133111EBUL
        z ^^^ (z >>> 31)
    member this.NextInt(n: int) : int = if n <= 1 then 0 else int (this.NextU64() % uint64 n)
    member this.NextRange(lo: int, hi: int) : int = lo + this.NextInt(hi - lo + 1)

// =============================================================================
// 1. 5 Systems-Critical RBT-OS & rbt-nv-cuda Pure-F# Kernels
//    (100% pure, allocation-free so they run in BOTH --no-heap AND GC modes!)
// =============================================================================

let private systemsCriticalKernelsSource = """
let inline sysMix64 (h: uint64) (x: uint64) : uint64 =
    h ^^^ (x + 0x9E3779B97F4A7C15UL + (h <<< 6) + (h >>> 2))

let inline rotr32 (x: uint32) (n: int) : uint32 =
    (x >>> n) ||| (x <<< (32 - n))

// 1. BLAKE2s-256 Compression Function (RFC 7693, 10 rounds, scalar no-alloc)
let sys_blake2s_compress (seed: int64) : int64 =
    let mutable h0 = 0x6A09E667u ^^^ 0x01010020u
    let mutable h1 = 0xBB67AE85u
    let mutable h2 = 0x3C6EF372u
    let mutable h3 = 0xA54FF53Au
    let mutable h4 = 0x510E527Fu
    let mutable h5 = 0x9B05688Cu
    let mutable h6 = 0x1F83D9ABu
    let mutable h7 = 0x5BE0CD19u
    // Synthesize deterministic 16-word message block from seed (pure top-level/stateless helper, zero captures!)
    let s = uint32 seed
    let m0 = s ^^^ 0x61626300u
    let m1 = s * 2654435761u + 1u
    let m2 = rotr32 (m1 ^^^ 0xDEADBEEFu) 7
    let m3 = m2 + m0 * 3u
    let m4 = m3 ^^^ 0x12345678u
    let m5 = m4 + 0x9E3779B9u
    let m6 = rotr32 (m5 ^^^ m1) 13
    let m7 = m6 + m2
    let m8 = m7 ^^^ 0xCAFEBABEu
    let m9 = m8 * 1664525u + 1013904223u
    let m10 = m9 ^^^ m3
    let m11 = rotr32 (m10 + m4) 5
    let m12 = m11 ^^^ 0x0F0E0D0Cu
    let m13 = m12 + m5
    let m14 = m13 ^^^ m6
    let m15 = m14 + m7

    let mutable v0 = h0
    let mutable v1 = h1
    let mutable v2 = h2
    let mutable v3 = h3
    let mutable v4 = h4
    let mutable v5 = h5
    let mutable v6 = h6
    let mutable v7 = h7
    let mutable v8 = 0x6A09E667u
    let mutable v9 = 0xBB67AE85u
    let mutable v10 = 0x3C6EF372u
    let mutable v11 = 0xA54FF53Au
    let mutable v12 = 0x510E527Fu ^^^ 64u
    let mutable v13 = 0x9B05688Cu
    let mutable v14 = 0x1F83D9ABu ^^^ 0xFFFFFFFFu
    let mutable v15 = 0x5BE0CD19u

    let mutable r = 0
    while r < 10 do
        let r0 = if (r &&& 1) = 0 then m0 else m8
        let r1 = if (r &&& 1) = 0 then m1 else m9
        let r2 = if (r &&& 1) = 0 then m2 else m10
        let r3 = if (r &&& 1) = 0 then m3 else m11
        let r4 = if (r &&& 1) = 0 then m4 else m12
        let r5 = if (r &&& 1) = 0 then m5 else m13
        let r6 = if (r &&& 1) = 0 then m6 else m14
        let r7 = if (r &&& 1) = 0 then m7 else m15
        let r8 = if (r &&& 2) = 0 then m8 else m0
        let r9 = if (r &&& 2) = 0 then m9 else m1
        let r10 = if (r &&& 2) = 0 then m10 else m2
        let r11 = if (r &&& 2) = 0 then m11 else m3
        let r12 = if (r &&& 2) = 0 then m12 else m4
        let r13 = if (r &&& 2) = 0 then m13 else m5
        let r14 = if (r &&& 2) = 0 then m14 else m6
        let r15 = if (r &&& 2) = 0 then m15 else m7
        // G(0, 4, 8, 12)
        v0 <- v0 + v4 + r0; v12 <- rotr32 (v12 ^^^ v0) 16
        v8 <- v8 + v12; v4 <- rotr32 (v4 ^^^ v8) 12
        v0 <- v0 + v4 + r1; v12 <- rotr32 (v12 ^^^ v0) 8
        v8 <- v8 + v12; v4 <- rotr32 (v4 ^^^ v8) 7
        // G(1, 5, 9, 13)
        v1 <- v1 + v5 + r2; v13 <- rotr32 (v13 ^^^ v1) 16
        v9 <- v9 + v13; v5 <- rotr32 (v5 ^^^ v9) 12
        v1 <- v1 + v5 + r3; v13 <- rotr32 (v13 ^^^ v1) 8
        v9 <- v9 + v13; v5 <- rotr32 (v5 ^^^ v9) 7
        // G(2, 6, 10, 14)
        v2 <- v2 + v6 + r4; v14 <- rotr32 (v14 ^^^ v2) 16
        v10 <- v10 + v14; v6 <- rotr32 (v6 ^^^ v10) 12
        v2 <- v2 + v6 + r5; v14 <- rotr32 (v14 ^^^ v2) 8
        v10 <- v10 + v14; v6 <- rotr32 (v6 ^^^ v10) 7
        // G(3, 7, 11, 15)
        v3 <- v3 + v7 + r6; v15 <- rotr32 (v15 ^^^ v3) 16
        v11 <- v11 + v15; v7 <- rotr32 (v7 ^^^ v11) 12
        v3 <- v3 + v7 + r7; v15 <- rotr32 (v15 ^^^ v3) 8
        v11 <- v11 + v15; v7 <- rotr32 (v7 ^^^ v11) 7
        // Diagonal G(0, 5, 10, 15)
        v0 <- v0 + v5 + r8; v15 <- rotr32 (v15 ^^^ v0) 16
        v10 <- v10 + v15; v5 <- rotr32 (v5 ^^^ v10) 12
        v0 <- v0 + v5 + r9; v15 <- rotr32 (v15 ^^^ v0) 8
        v10 <- v10 + v15; v5 <- rotr32 (v5 ^^^ v10) 7
        // Diagonal G(1, 6, 11, 12)
        v1 <- v1 + v6 + r10; v12 <- rotr32 (v12 ^^^ v1) 16
        v11 <- v11 + v12; v6 <- rotr32 (v6 ^^^ v11) 12
        v1 <- v1 + v6 + r11; v12 <- rotr32 (v12 ^^^ v1) 8
        v11 <- v11 + v12; v6 <- rotr32 (v6 ^^^ v11) 7
        // Diagonal G(2, 7, 8, 13)
        v2 <- v2 + v7 + r12; v13 <- rotr32 (v13 ^^^ v2) 16
        v8 <- v8 + v13; v7 <- rotr32 (v7 ^^^ v8) 12
        v2 <- v2 + v7 + r13; v13 <- rotr32 (v13 ^^^ v2) 8
        v8 <- v8 + v13; v7 <- rotr32 (v7 ^^^ v8) 7
        // Diagonal G(3, 4, 9, 14)
        v3 <- v3 + v4 + r14; v14 <- rotr32 (v14 ^^^ v3) 16
        v9 <- v9 + v14; v4 <- rotr32 (v4 ^^^ v9) 12
        v3 <- v3 + v4 + r15; v14 <- rotr32 (v14 ^^^ v3) 8
        v9 <- v9 + v14; v4 <- rotr32 (v4 ^^^ v9) 7
        r <- r + 1

    h0 <- h0 ^^^ v0 ^^^ v8;  h1 <- h1 ^^^ v1 ^^^ v9
    h2 <- h2 ^^^ v2 ^^^ v10; h3 <- h3 ^^^ v3 ^^^ v11
    h4 <- h4 ^^^ v4 ^^^ v12; h5 <- h5 ^^^ v5 ^^^ v13
    h6 <- h6 ^^^ v6 ^^^ v14; h7 <- h7 ^^^ v7 ^^^ v15
    let lo = (uint64 h0) ||| ((uint64 h1) <<< 32)
    let hi = (uint64 h2) ||| ((uint64 h3) <<< 32)
    let x2 = (uint64 h4) ||| ((uint64 h5) <<< 32)
    let x3 = (uint64 h6) ||| ((uint64 h7) <<< 32)
    int64 (sysMix64 (sysMix64 (sysMix64 lo hi) x2) x3)

// 2. MemBudget Reservation / Burst Accounting (rbt-nv-cuda / RBT-OS style)
let sys_mem_budget (seed: int64) : int64 =
    let softLimit = 64L * 1024L * 1024L
    let hardLimit = 80L * 1024L * 1024L
    let mutable used = 0L
    let mutable peak = 0L
    let mutable burstUsed = 0L
    let mutable granted = 0L
    let mutable denied = 0L
    let mutable st = uint64 seed ^^^ 0x55AA55AA12345678UL
    let mutable step = 0
    while step < 256 do
        st <- st * 6364136223846793005UL + 1442695040888963407UL
        let op = int ((st >>> 60) &&& 3UL)
        let req = int64 (((st >>> 16) &&& 0x3FFFFFUL) + 4096UL)
        if op <= 1 then
            // Normal reserve (up to softLimit)
            if used + req <= softLimit then
                used <- used + req
                granted <- granted + 1L
                if used > peak then peak <- used
            else
                denied <- denied + 1L
        elif op = 2 then
            // Burst reserve (up to hardLimit)
            if used + req <= hardLimit then
                used <- used + req
                if used > softLimit then burstUsed <- burstUsed + (used - softLimit)
                granted <- granted + 1L
                if used > peak then peak <- used
            else
                denied <- denied + 1L
        else
            // Release
            let rel = if req > used then used else req
            used <- used - rel
        step <- step + 1
    int64 (sysMix64 (sysMix64 (sysMix64 (uint64 used) (uint64 peak)) (uint64 burstUsed)) ((uint64 granted <<< 32) ||| uint64 denied))

// 3. Circular Ring-Buffer Wraparound across uint32 boundary (0xFFFFFFE0u -> 0x00000020u)
let sys_ring_buffer_wrap (seed: int64) : int64 =
    let cap = 64u
    let mask = cap - 1u
    let mutable head = 0xFFFFFFE8u + (uint32 seed &&& 7u)
    let mutable tail = head
    let mutable acc = 0xCBF29CE484222325UL
    let mutable st = uint64 seed ^^^ 0x9E3779B97F4A7C15UL
    let mutable round = 0
    while round < 300 do
        st <- st * 6364136223846793005UL + 1UL
        let batchPush = uint32 ((st >>> 32) &&& 15UL) + 1u
        let batchPop = uint32 ((st >>> 40) &&& 15UL)
        let avail = cap - (tail - head)
        let doPush = if batchPush < avail then batchPush else avail
        let mutable i = 0u
        while i < doPush do
            let slot = (tail + i) &&& mask
            acc <- sysMix64 acc ((uint64 slot <<< 32) ||| uint64 (tail + i))
            i <- i + 1u
        tail <- tail + doPush
        let occ = tail - head
        let doPop = if batchPop < occ then batchPop else occ
        let mutable j = 0u
        while j < doPop do
            let slot = (head + j) &&& mask
            acc <- sysMix64 acc ((uint64 slot <<< 16) ^^^ uint64 (head + j))
            j <- j + 1u
        head <- head + doPop
        round <- round + 1
    int64 (sysMix64 acc ((uint64 head <<< 32) ||| uint64 tail))

// 4. x86_64 4-Level Page-Table PTE Bitpacking & Virtual Address Index Extraction
let sys_pte_bitpack (seed: int64) : int64 =
    let PRESENT = 1UL
    let RW      = 1UL <<< 1
    let USER    = 1UL <<< 2
    let PWT     = 1UL <<< 3
    let PCD     = 1UL <<< 4
    let ACCESSED = 1UL <<< 5
    let DIRTY   = 1UL <<< 6
    let NX      = 1UL <<< 63
    let ADDR_MASK = 0x000FFFFFFFFFF000UL
    let mutable h = 0x14650FB0739D0383UL
    let mutable st = uint64 seed ^^^ 0xA5A5A5A55A5A5A5AUL
    let mutable i = 0
    while i < 128 do
        st <- st * 2862933555777941757UL + 3037000493UL
        let vaddr = st &&& 0x0000FFFFFFFFFFFFUL
        let pml4 = (vaddr >>> 39) &&& 0x1FFUL
        let pdpt = (vaddr >>> 30) &&& 0x1FFUL
        let pd   = (vaddr >>> 21) &&& 0x1FFUL
        let pt   = (vaddr >>> 12) &&& 0x1FFUL
        let off  = vaddr &&& 0xFFFUL
        let rebuilt = (pml4 <<< 39) ||| (pdpt <<< 30) ||| (pd <<< 21) ||| (pt <<< 12) ||| off
        let paddr = (st <<< 12) &&& ADDR_MASK
        let mutable flags = PRESENT
        if (st &&& 1UL) <> 0UL then flags <- flags ||| RW
        if (st &&& 2UL) <> 0UL then flags <- flags ||| USER
        if (st &&& 4UL) <> 0UL then flags <- flags ||| PWT
        if (st &&& 8UL) <> 0UL then flags <- flags ||| PCD
        if (st &&& 16UL) <> 0UL then flags <- flags ||| ACCESSED
        if (st &&& 32UL) <> 0UL then flags <- flags ||| DIRTY
        if (st &&& 64UL) <> 0UL then flags <- flags ||| NX
        let pte = paddr ||| flags
        let unpackedAddr = pte &&& ADDR_MASK
        let unpackedNx = (pte >>> 63) &&& 1UL
        let matchFlag = if rebuilt = vaddr && unpackedAddr = paddr then 1UL else 0UL
        h <- sysMix64 h (pte ^^^ (unpackedNx <<< 48) ^^^ (matchFlag <<< 60) ^^^ (pml4 + pdpt + pd + pt))
        i <- i + 1
    int64 h

// 5. Capability Handle Packing & Monotonic Rights Attenuation
let sys_capability_flags (seed: int64) : int64 =
    let packCap (objId: uint64) (gen: uint64) (rights: uint64) (badge: uint64) : uint64 =
        ((objId &&& 0xFFFFFUL) <<< 44)
        ||| ((gen &&& 0xFFFUL) <<< 32)
        ||| ((rights &&& 0xFFFFUL) <<< 16)
        ||| (badge &&& 0xFFFFUL)
    let attenuate (cap: uint64) (mask: uint64) (newBadge: uint64) : uint64 =
        let objId = (cap >>> 44) &&& 0xFFFFFUL
        let gen = (cap >>> 32) &&& 0xFFFUL
        let oldRights = (cap >>> 16) &&& 0xFFFFUL
        let curBadge = cap &&& 0xFFFFUL
        let effBadge = if curBadge = 0UL then newBadge else curBadge
        packCap objId gen (oldRights &&& mask) effBadge
    let hasRights (cap: uint64) (req: uint64) : bool =
        let r = (cap >>> 16) &&& 0xFFFFUL
        (r &&& req) = req

    let mutable h = 0x517CC1B727220A95UL
    let mutable st = uint64 seed ^^^ 0xF0E1D2C3B4A59687UL
    let mutable i = 0
    while i < 128 do
        st <- st * 6364136223846793005UL + 1442695040888963407UL
        let c0 = packCap (st >>> 44) (st >>> 32) (st >>> 16) (if (i &&& 3) = 0 then 0UL else st)
        let c1 = attenuate c0 (0x0F0FUL ||| (st &&& 0xF0F0UL)) (uint64 (i * 13 + 7))
        let c2 = attenuate c1 0x00FFUL 0xBEEFUL
        let ok1 = if hasRights c0 ((c1 >>> 16) &&& 0xFFFFUL) then 1UL else 0UL
        let ok2 = if hasRights c1 ((c2 >>> 16) &&& 0xFFFFUL) then 1UL else 0UL
        h <- sysMix64 h (c2 ^^^ (ok1 <<< 1) ^^^ (ok2 <<< 2) ^^^ c1)
        i <- i + 1
    int64 h
"""

// =============================================================================
// 2. Pure-F# Randomized Kernel Generators (--no-heap & GC-enabled)
// =============================================================================

let private sharedHelpersSource = """
let inline mix64 (h: uint64) (x: uint64) : uint64 =
    h ^^^ (x + 0x9E3779B97F4A7C15UL + (h <<< 6) + (h >>> 2))

let inline rotl64 (x: uint64) (r: int) : uint64 =
    let s = r &&& 63
    if s = 0 then x else (x <<< s) ||| (x >>> (64 - s))

let inline safeDivI64 (a: int64) (b: int64) : int64 =
    if b = 0L then a ^^^ 0x5A5A5A5A5A5A5A5AL
    elif a = -9223372036854775808L && b = -1L then a
    else a / b

let inline safeRemI64 (a: int64) (b: int64) : int64 =
    if b = 0L then a ^^^ 0x3C3C3C3C3C3C3C3CL
    elif a = -9223372036854775808L && b = -1L then 0L
    else a % b

let inline safeDivI32 (a: int) (b: int) : int =
    if b = 0 then a ^^^ 0x5A5A5A5A
    elif a = -2147483648 && b = -1 then a
    else a / b

let inline safeRemI32 (a: int) (b: int) : int =
    if b = 0 then a ^^^ 0x3C3C3C3C
    elif a = -2147483648 && b = -1 then 0
    else a % b

let inline safeF64 (u: uint64) : float =
    let v = int64 (u &&& 0xFFFFFUL) - 524288L
    float v * 0.0078125

let inline clampF64 (x: float) : float =
    if x > 1e9 || x < -1e9 then x * 1e-6 else x

let inline f64Bits (x: float) : uint64 =
    uint64 (System.BitConverter.DoubleToInt64Bits x)
"""

/// Generate a pure-F# --no-heap kernel (heavy scalar GP+FP register pressure,
/// tail recursion, binary recursion, multi-width int/int64/uint64/uint32/byte/float,
/// bitwise ops, structs, zero heap allocations).
let private genNoHeapKernel (idx: int) : string * int64 =
    let rng = Rng(0xA1B2C3D4E5F60718UL ^^^ (uint64 (idx + 1) * 0x9E3779B97F4A7C15UL))
    let sb = StringBuilder(2048)
    let app (s: string) = sb.Append(s) |> ignore
    let appf fmt = Printf.kprintf (fun s -> sb.Append(s) |> ignore) fmt

    let c1 = rng.NextU64()
    let c2 = rng.NextU64()
    let c3 = rng.NextRange(1, 31)
    let c4 = rng.NextRange(3, 19)
    let tailDepth = rng.NextRange(6, 14)
    let recDepth = rng.NextRange(3, 5)
    let loopIters = rng.NextRange(8, 20)

    let divC1 = int64 (rng.NextRange(3, 29))
    let divC2 = rng.NextRange(3, 29)
    let divC3 = rng.NextRange(5, 31)
    let divC4 = int64 (rng.NextRange(7, 59))
    appf "let rec nh_tail_%d (n: int) (a: uint64) (b: uint64) (c: int64) (d: float) : uint64 =\n" idx
    appf "    if n <= 0 then mix64 (a ^^^ b) (uint64 c ^^^ f64Bits d)\n"
    appf "    else\n"
    appf "        let na = rotl64 (a + b) %d ^^^ 0x%016XUL\n" c3 c1
    appf "        let nb = if (a &&& 1UL) = 0UL then (b ^^^ (a >>> 3)) + %dUL else (b - a) ^^^ (uint64 n * 17UL)\n" c4
    appf "        let nc = (c + int64 (na &&& 0xFFFFUL)) / %dL + (c %% %dL)\n" divC1 divC4
    appf "        let nd = clampF64 (d * 1.125 + float (n - 5) * 0.25 - float (int (nb &&& 255UL)) * 0.0625)\n"
    appf "        nh_tail_%d (n - 1) na nb nc nd\n\n" idx

    appf "let rec nh_rec_%d (depth: int) (x: uint64) (y: uint64) : uint64 =\n" idx
    appf "    if depth <= 0 then x ^^^ rotl64 y %d\n" (rng.NextRange(1, 61))
    appf "    else\n"
    appf "        let a = nh_rec_%d (depth - 1) (x + (y >>> 2)) (y ^^^ (x <<< 1))\n" idx
    appf "        if (a &&& 3UL) = 0UL && depth > 1 then\n"
    appf "            let b = nh_rec_%d (depth - 2) (a ^^^ 0x%08XUL) (x + 13UL)\n" idx (uint32 c2)
    appf "            mix64 a b\n"
    appf "        else mix64 a (y + uint64 depth * 0x10001UL)\n\n"

    appf "let nh_k_%d (seed: int64) : int64 =\n" idx
    appf "    let u0 = uint64 seed ^^^ 0x%016XUL\n" (rng.NextU64())
    // 10 live GP + 4 live FP64 variables across loops and calls!
    for r = 0 to 9 do
        appf "    let mutable g%d = mix64 (u0 + %dUL) 0x%016XUL\n" r r (rng.NextU64())
    for f = 0 to 3 do
        appf "    let mutable f%d = safeF64 (g%d ^^^ 0x%08XUL)\n" f f (uint32 (rng.NextU64()))
    app "    let mutable b8 : byte = byte (g0 &&& 0xFFUL)\n"
    app "    let mutable u32 : uint32 = uint32 (g1 &&& 0xFFFFFFFFUL)\n"
    app "    let mutable i32 : int = int (g2 &&& 0xFFFFFFFFUL)\n"
    appf "    let mutable step = 0\n"
    appf "    while step < %d do\n" loopIters
    for s = 0 to 4 do
        let d = rng.NextInt 10
        let a = rng.NextInt 10
        let b = rng.NextInt 10
        let fa = rng.NextInt 4
        let fb = rng.NextInt 4
        match rng.NextInt 5 with
        | 0 ->
            appf "        g%d <- mix64 g%d (rotl64 (g%d + g%d) %d)\n" d d a b (rng.NextRange(1, 63))
        | 1 ->
            appf "        let q_%d = (i32 + int b8 + int (g%d &&& 255UL)) / %d\n" s a divC2
            appf "        let r_%d = (int (u32 &&& 0x7FFFFFFFu)) %% %d\n" s divC3
            appf "        i32 <- i32 + q_%d - r_%d\n" s s
            appf "        u32 <- (u32 <<< %d) ||| (u32 >>> %d) ^^^ uint32 i32\n" (rng.NextRange(1, 15)) (32 - rng.NextRange(1, 15))
            appf "        b8 <- byte ((int b8 + (i32 &&& 63)) &&& 255)\n"
            appf "        g%d <- g%d ^^^ (uint64 u32 <<< 11) ^^^ uint64 (int64 i32)\n" d d
        | 2 ->
            appf "        let denom_%d = if f%d >= -0.25 && f%d <= 0.25 then (if f%d >= 0.0 then f%d + 1.5 else f%d - 1.5) else f%d\n" s fb fb fb fb fb fb
            appf "        f%d <- clampF64 ((f%d * 1.25 - f%d * 0.5) / denom_%d + float (int (g%d &&& 127UL)) * 0.125)\n" fa fa fb s a
            appf "        g%d <- mix64 g%d (f64Bits f%d)\n" d d fa
        | 3 ->
            appf "        let cmp_%d = (if g%d < g%d then 1UL else 0UL) + (if int64 g%d <= int64 g%d then 2UL else 0UL) + (if f%d > f%d then 4UL else 0UL)\n"
                s a b b a fa fb
            appf "        g%d <- mix64 g%d (cmp_%d * 0x9E37UL + (if (g%d &&& 1UL) <> 0UL then g%d else g%d ^^^ 0x55AAUL))\n" d d s a a b
        | _ ->
            appf "        g%d <- mix64 g%d (uint64 ((int64 g%d) %% %dL) ^^^ (g%d >>> %d))\n" d d a divC4 b (rng.NextRange(1, 31))
    app "        step <- step + 1\n"
    appf "    let tRes = nh_tail_%d %d g0 g1 (int64 g2) f0\n" idx tailDepth
    appf "    let rRes = nh_rec_%d %d g3 g4\n" idx recDepth
    app "    let mutable h = 0xCBF29CE484222325UL\n"
    for r = 0 to 9 do appf "    h <- mix64 h g%d\n" r
    for f = 0 to 3 do appf "    h <- mix64 h (f64Bits f%d)\n" f
    app "    h <- mix64 h (uint64 b8 ^^^ (uint64 u32 <<< 8) ^^^ uint64 (int64 i32))\n"
    app "    h <- mix64 (mix64 h tRes) rRes\n"
    app "    int64 h\n\n"

    sb.ToString(), int64 (rng.NextU64())

/// Shared GC-enabled algebraic types (DUs, Records, Structs) used by randomized GC kernels.
let private gcSharedTypesSource = """
type GcExpr =
    | GConst of int64
    | GAdd of GcExpr * GcExpr
    | GMul of GcExpr * GcExpr
    | GSub of GcExpr * GcExpr
    | GIfPos of GcExpr * GcExpr * GcExpr

let rec evalGcExpr (e: GcExpr) : int64 =
    match e with
    | GConst v -> v
    | GAdd (a, b) -> evalGcExpr a + evalGcExpr b
    | GMul (a, b) -> evalGcExpr a * evalGcExpr b
    | GSub (a, b) -> evalGcExpr a - evalGcExpr b
    | GIfPos (c, t, f) -> if evalGcExpr c > 0L then evalGcExpr t else evalGcExpr f

type GcRec = { mutable Acc: uint64; Bias: int64; mutable FVal: float }

[<Struct>]
type GcPair = { mutable Lo: int64; mutable Hi: uint64 }

let applyTwice (f: int64 -> int64) (x: int64) : int64 = f (f x)
"""

/// Generate a pure-F# GC-enabled kernel (closures, DUs, records, structs, arrays,
/// Spans, recursion, tail calls, bit manipulation, high register pressure, GC allocation).
let private genGcKernel (idx: int) : string * int64 =
    let rng = Rng(0x5F3759DF12345678UL ^^^ (uint64 (idx + 1) * 0xBF58476D1CE4E5B9UL))
    let sb = StringBuilder(2048)
    let app (s: string) = sb.Append(s) |> ignore
    let appf fmt = Printf.kprintf (fun s -> sb.Append(s) |> ignore) fmt

    let arrLen = rng.NextRange(12, 32)
    let spanOff = rng.NextRange(1, 4)
    let spanLen = rng.NextRange(4, min 10 (arrLen - spanOff))
    let cBias = int64 (rng.NextRange(-500, 500))
    let cMul = int64 (rng.NextRange(3, 37))
    let cShift = rng.NextRange(1, 29)
    let allocRounds = rng.NextRange(4, 12)

    appf "let gc_k_%d (seed: int64) : int64 =\n" idx
    appf "    let mutable s0 = uint64 seed ^^^ 0x%016XUL\n" (rng.NextU64())
    appf "    let mutable s1 = mix64 s0 0x%016XUL\n" (rng.NextU64())
    appf "    let mutable s2 = mix64 s1 0x%016XUL\n" (rng.NextU64())
    appf "    let mutable s3 = mix64 s2 0x%016XUL\n" (rng.NextU64())
    appf "    let mutable s4 = mix64 s3 0x%016XUL\n" (rng.NextU64())
    appf "    let mutable s5 = mix64 s4 0x%016XUL\n" (rng.NextU64())
    app "    let mutable d0 = safeF64 s0\n"
    app "    let mutable d1 = safeF64 s1\n"

    // 1. Closures capturing mutable & immutable locals + higher-order function
    appf "    let mutable cap = int64 (s0 &&& 0xFFFFUL) + %dL\n" cBias
    appf "    let bump (x: int64) : int64 =\n"
    appf "        cap <- cap + (x &&& 255L) - 64L\n"
    appf "        x * %dL + cap\n" cMul
    app "    let cRes = applyTwice bump (int64 (s1 &&& 0x7FFFUL))\n"

    // 2. Discriminated Union expression tree evaluation
    appf "    let tree =\n"
    appf "        GIfPos(\n"
    appf "            GSub(GConst (int64 (s2 &&& 1023UL)), GConst %dL),\n" (rng.NextRange(100, 900))
    appf "            GAdd(GMul(GConst (int64 (s0 &&& 63UL)), GConst %dL), GConst cRes),\n" cMul
    appf "            GSub(GMul(GConst (int64 (s1 &&& 63UL)), GConst %dL), GConst cap))\n" (cMul + 2L)
    app "    let duRes = evalGcExpr tree\n"

    // 3. Mutable record + Struct array + byte array + Span<byte> slice mutation
    appf "    let recVal = { Acc = s3; Bias = %dL; FVal = d0 }\n" cBias
    appf "    let pairs = Array.zeroCreate<GcPair> %d\n" 8
    app "    for i = 0 to 7 do\n"
    appf "        pairs.[i] <- { Lo = int64 (s0 + uint64 i * %dUL); Hi = rotl64 (s1 ^^^ uint64 i) %d }\n" (uint64 (cMul + 1L)) cShift
    appf "    let bytes : byte[] = Array.zeroCreate %d\n" arrLen
    appf "    for i = 0 to %d do bytes.[i] <- byte ((int (s2 >>> (i &&& 31)) + i * %d) &&& 255)\n" (arrLen - 1) (int cMul)
    appf "    let sp = System.Span<byte>(bytes, %d, %d)\n" spanOff spanLen
    appf "    for i = 0 to sp.Length - 1 do sp.[i] <- byte ((int sp.[i] ^^^ (i * 19 + %d)) &&& 255)\n" (rng.NextRange(1, 127))
    app "    let ro = System.ReadOnlySpan<byte>(bytes)\n"
    app "    let mutable byteHash = 0x14650FB0739D0383UL\n"
    app "    for i = 0 to ro.Length - 1 do byteHash <- mix64 byteHash (uint64 ro.[i] + uint64 i * 17UL)\n"

    // 4. int64[] & float[] arrays + allocation loop stressing moving GC with live roots
    appf "    let arr64 : int64[] = Array.zeroCreate %d\n" arrLen
    appf "    let arrF : float[] = Array.zeroCreate %d\n" 8
    app "    for i = 0 to 7 do arrF.[i] <- clampF64 (d0 * float (i + 1) - d1 * 0.5)\n"
    appf "    for r = 0 to %d do\n" (allocRounds - 1)
    app "        let tmp : int[] = Array.zeroCreate 64\n"
    app "        tmp.[r &&& 63] <- r * 13 + int (s4 &&& 255UL)\n"
    app "        let idx = r % arr64.Length\n"
    app "        arr64.[idx] <- int64 tmp.[r &&& 63] + duRes + pairs.[r &&& 7].Lo\n"
    app "        recVal.Acc <- mix64 recVal.Acc (uint64 arr64.[idx] ^^^ pairs.[r &&& 7].Hi)\n"
    app "        recVal.FVal <- clampF64 (recVal.FVal + arrF.[r &&& 7] * 0.25)\n"
    app "        s5 <- mix64 s5 (uint64 (safeDivI64 arr64.[idx] (int64 ((r &&& 7) + 1))))\n"

    // 5. Final bit-exact checksum across all live values, structs, records, arrays, FP64 bits!
    app "    let mutable h = 0xCBF29CE484222325UL\n"
    app "    h <- mix64 h s0; h <- mix64 h s1; h <- mix64 h s2; h <- mix64 h s3; h <- mix64 h s4; h <- mix64 h s5\n"
    app "    h <- mix64 h (uint64 cRes); h <- mix64 h (uint64 duRes); h <- mix64 h (uint64 cap)\n"
    app "    h <- mix64 h recVal.Acc; h <- mix64 h (f64Bits recVal.FVal); h <- mix64 h byteHash\n"
    app "    for i = 0 to 7 do h <- mix64 (mix64 h (uint64 pairs.[i].Lo)) pairs.[i].Hi\n"
    app "    for i = 0 to arr64.Length - 1 do h <- mix64 h (uint64 arr64.[i])\n"
    app "    for i = 0 to 7 do h <- mix64 h (f64Bits arrF.[i])\n"
    app "    int64 h\n\n"

    sb.ToString(), int64 (rng.NextU64())

// =============================================================================
// 3. .NET 10 JIT Oracle Execution (Single Compiled Console App for All Kernels)
// =============================================================================

let private runDotnet10Oracle
    (sysSpecs: (string * int64)[])
    (nhKernels: (string * string * int64)[])
    (gcKernels: (string * string * int64)[]) : Map<string, int64> =
    let oracleDir = Path.Combine(workDir, "dotnet10-oracle")
    Directory.CreateDirectory(oracleDir) |> ignore
    let fsprojPath = Path.Combine(oracleDir, "Oracle.fsproj")
    let progPath = Path.Combine(oracleDir, "Program.fs")

    let fsprojXml =
        "<Project Sdk=\"Microsoft.NET.Sdk\">\n"
        + "  <PropertyGroup>\n"
        + "    <OutputType>Exe</OutputType>\n"
        + "    <TargetFramework>net10.0</TargetFramework>\n"
        + "  </PropertyGroup>\n"
        + "  <ItemGroup>\n"
        + "    <Compile Include=\"Program.fs\" />\n"
        + "  </ItemGroup>\n"
        + "</Project>\n"
    File.WriteAllText(fsprojPath, fsprojXml)

    let sb = StringBuilder(65536)
    sb.Append("module Oracle\n\n") |> ignore
    sb.Append(sharedHelpersSource) |> ignore
    sb.Append(systemsCriticalKernelsSource) |> ignore
    sb.Append(gcSharedTypesSource) |> ignore
    for (_, code, _) in nhKernels do sb.Append(code) |> ignore
    for (_, code, _) in gcKernels do sb.Append(code) |> ignore
    sb.Append("[<EntryPoint>]\nlet main _ =\n") |> ignore
    for (name, arg) in sysSpecs do
        sb.Append(sprintf "    printfn \"%s=%%d\" (%s %dL)\n" name name arg) |> ignore
    for (name, _, arg) in nhKernels do
        sb.Append(sprintf "    printfn \"%s=%%d\" (%s %dL)\n" name name arg) |> ignore
    for (name, _, arg) in gcKernels do
        sb.Append(sprintf "    printfn \"%s=%%d\" (%s %dL)\n" name name arg) |> ignore
    sb.Append("    0\n") |> ignore
    File.WriteAllText(progPath, sb.ToString())

    let c1, _, e1 = runProc "dotnet" "restore --source /home/rbt-dev/.nuget/packages" oracleDir
    if c1 <> 0 then failwithf ".NET 10 oracle restore failed:\n%s" e1
    let c2, out2, e2 = runProc "dotnet" "run --no-restore" oracleDir
    if c2 <> 0 then failwithf ".NET 10 oracle run failed:\n%s\n%s" out2 e2

    let mutable map = Map.empty
    for line in out2.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries) do
        let eq = line.IndexOf('=')
        if eq > 0 then
            let k = line.Substring(0, eq)
            let v = Int64.Parse(line.Substring(eq + 1))
            map <- Map.add k v map
    map

// =============================================================================
// 4. rbtc Native Execution: --no-heap Shared Library + GC-Enabled AotFrontDoor
// =============================================================================

let private runNoHeapNativeChecks
    (sysSpecs: (string * int64)[])
    (nhKernels: (string * string * int64)[])
    (expected: Map<string, int64>) : int * int =
    let srcPath = Path.Combine(workDir, "noheap_all.fs")
    let soPath = Path.Combine(workDir, "libnoheap_all.so")

    let sb = StringBuilder(65536)
    sb.Append("module Wave2NoHeap\n\n") |> ignore
    sb.Append("type NativeExportAttribute(name: string, abi: string) =\n    inherit System.Attribute()\n\n") |> ignore
    sb.Append(sharedHelpersSource) |> ignore
    sb.Append(systemsCriticalKernelsSource) |> ignore
    for (_, code, _) in nhKernels do sb.Append(code) |> ignore
    for (name, _) in sysSpecs do
        sb.Append(sprintf "[<NativeExport(\"exp_%s\", \"sysv\")>]\nlet exp_%s (x: int64) : int64 = %s x\n" name name name) |> ignore
    for (name, _, _) in nhKernels do
        sb.Append(sprintf "[<NativeExport(\"exp_%s\", \"sysv\")>]\nlet exp_%s (x: int64) : int64 = %s x\n" name name name) |> ignore
    File.WriteAllText(srcPath, sb.ToString())

    let opts = AotFrontDoor.defaultOptions [ srcPath ] ""
    let exports = SharedLibrary.compile opts false true "sysv" [] false soPath
    if exports.Length <> sysSpecs.Length + nhKernels.Length then
        failwithf "Expected %d --no-heap exports, got %d" (sysSpecs.Length + nhKernels.Length) exports.Length

    let handle = NativeLibrary.Load(soPath)
    let mutable passed = 0
    let mutable failed = 0
    try
        let checkOne (name: string) (arg: int64) =
            let ptr = NativeLibrary.GetExport(handle, "exp_" + name)
            let fn = Marshal.GetDelegateForFunctionPointer<SysVFn1>(ptr)
            let got = fn.Invoke(arg)
            let exp = expected.[name]
            if got = exp then
                passed <- passed + 1
            else
                failed <- failed + 1
                printfn "  FAIL [--no-heap] %s(%d): .NET10=%d (0x%016X), rbtc=%d (0x%016X)" name arg exp exp got got
        for (name, arg) in sysSpecs do checkOne name arg
        for (name, _, arg) in nhKernels do checkOne name arg
    finally
        NativeLibrary.Free(handle)
    passed, failed

let private runGcNativeChecks
    (sysSpecs: (string * int64)[])
    (gcKernels: (string * string * int64)[])
    (expected: Map<string, int64>) : int * int =
    let mutable passed = 0
    let mutable failed = 0

    // 1. Run the 5 systems-critical kernels in GC-enabled SemispaceRuntime JIT too
    let sysPath = Path.Combine(workDir, "gc_sys.fs")
    let sbSys = StringBuilder(8192)
    sbSys.Append("module Wave2GcSys\n\n") |> ignore
    sbSys.Append(sharedHelpersSource) |> ignore
    sbSys.Append(systemsCriticalKernelsSource) |> ignore
    sbSys.Append("let main () : int64 =\n") |> ignore
    for i = 0 to sysSpecs.Length - 1 do
        let name, arg = sysSpecs.[i]
        let exp = expected.[name]
        let kw = if i = 0 then "if" else "elif"
        sbSys.Append(sprintf "    %s %s %dL <> %dL then %dL\n" kw name arg exp (int64 (i + 1))) |> ignore
    sbSys.Append("    else 0L\n") |> ignore
    File.WriteAllText(sysPath, sbSys.ToString())
    let sysRc = AotFrontDoor.runNative (AotFrontDoor.defaultOptions [ sysPath ] "main") []
    if sysRc = 0L then
        passed <- passed + sysSpecs.Length
    else
        let idx = int sysRc - 1
        let name, arg = sysSpecs.[idx]
        failed <- failed + 1
        printfn "  FAIL [GC-JIT] systems kernel %s(%d) mismatched .NET 10!" name arg

    // 2. Run randomized GC kernels in batches of 15 per module (fast FCS + full LowCodeGen + PostRaVerify!)
    let batchSize = 15
    let mutable offset = 0
    let mutable batchIdx = 0
    while offset < gcKernels.Length do
        let len = min batchSize (gcKernels.Length - offset)
        let batchPath = Path.Combine(workDir, sprintf "gc_batch_%02d.fs" batchIdx)
        let sb = StringBuilder(32768)
        sb.Append(sprintf "module Wave2GcBatch%d\n\n" batchIdx) |> ignore
        sb.Append(sharedHelpersSource) |> ignore
        sb.Append(gcSharedTypesSource) |> ignore
        for k = 0 to len - 1 do
            let _, code, _ = gcKernels.[offset + k]
            sb.Append(code) |> ignore
        sb.Append("let main () : int64 =\n") |> ignore
        for k = 0 to len - 1 do
            let name, _, arg = gcKernels.[offset + k]
            let exp = expected.[name]
            let kw = if k = 0 then "if" else "elif"
            sb.Append(sprintf "    %s %s %dL <> %dL then %dL\n" kw name arg exp (int64 (k + 1))) |> ignore
        sb.Append("    else 0L\n") |> ignore
        File.WriteAllText(batchPath, sb.ToString())

        let rc = AotFrontDoor.runNative (AotFrontDoor.defaultOptions [ batchPath ] "main") []
        if rc = 0L then
            passed <- passed + len
        else
            // Pinpoint the exact failing kernel(s) individually
            for k = 0 to len - 1 do
                let name, code, arg = gcKernels.[offset + k]
                let exp = expected.[name]
                let isoPath = Path.Combine(workDir, sprintf "gc_iso_%s.fs" name)
                let isoSrc =
                    sprintf "module Iso_%s\n\n%s\n%s\n%s\nlet main () : int64 = %s %dL\n"
                        name sharedHelpersSource gcSharedTypesSource code name arg
                File.WriteAllText(isoPath, isoSrc)
                let got = AotFrontDoor.runNative (AotFrontDoor.defaultOptions [ isoPath ] "main") []
                if got = exp then passed <- passed + 1
                else
                    failed <- failed + 1
                    printfn "  FAIL [GC-JIT] %s(%d): .NET10=%d (0x%016X), rbtc=%d (0x%016X) (src: %s)"
                        name arg exp exp got got isoPath

        offset <- offset + len
        batchIdx <- batchIdx + 1

    passed, failed

let runAll () : int =
    let totalRand =
        match Environment.GetEnvironmentVariable "RBT_FS_FUZZ_COUNT" with
        | null | "" -> 200
        | s ->
            match Int32.TryParse s with
            | true, n when n >= 10 -> n
            | _ -> 200

    let nhCount = max 10 (totalRand / 4)      // default: 50 --no-heap randomized kernels
    let gcCount = totalRand - nhCount          // default: 150 GC-enabled randomized kernels
    printfn "\n=== Wave 2: .NET 10 vs rbtc Native F# Differential Fuzzer (%d kernels: 5 systems + %d --no-heap + %d GC, PostRaVerify=%b) ==="
        (5 + totalRand) nhCount gcCount LowCodeGen.postRaVerifyEnabled

    if not LowCodeGen.postRaVerifyEnabled then
        failwith "Wave2FSharpDiffTests requires LowCodeGen.postRaVerifyEnabled = true!"

    let sw = Stopwatch.StartNew()
    let sysSpecs =
        [| "sys_blake2s_compress", 0x123456789ABCDEF0L
           "sys_mem_budget", 0x7777AAAA11112222L
           "sys_ring_buffer_wrap", 0x42424242L
           "sys_pte_bitpack", 0xDEADBEEFCAFEBABEL
           "sys_capability_flags", 0x0123456789ABCDEFL |]

    let nhKernels =
        Array.init nhCount (fun i ->
            let code, arg = genNoHeapKernel i
            sprintf "nh_k_%d" i, code, arg)

    let gcKernels =
        Array.init gcCount (fun i ->
            let code, arg = genGcKernel i
            sprintf "gc_k_%d" i, code, arg)

    let expected = runDotnet10Oracle sysSpecs nhKernels gcKernels
    let nhPass, nhFail = runNoHeapNativeChecks sysSpecs nhKernels expected
    let gcPass, gcFail = runGcNativeChecks sysSpecs gcKernels expected

    let totalFail = nhFail + gcFail
    if totalFail = 0 then
        printfn "  [OK] .NET 10 vs rbtc F# Differential: --no-heap %d/%d PASSED, GC-enabled %d/%d PASSED (PostRaVerify ON, 0 failures, %.1fs)"
            nhPass (sysSpecs.Length + nhKernels.Length)
            gcPass (sysSpecs.Length + gcKernels.Length)
            sw.Elapsed.TotalSeconds
        try Directory.Delete(workDir, true) with _ -> ()
    else
        printfn "  FAILED: .NET 10 vs rbtc F# Differential: --no-heap %d/%d, GC-enabled %d/%d, %d FAILED (%.1fs)"
            nhPass (sysSpecs.Length + nhKernels.Length)
            gcPass (sysSpecs.Length + gcKernels.Length)
            totalFail sw.Elapsed.TotalSeconds
    totalFail
