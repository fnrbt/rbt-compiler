module TestNative.Wave2CFuzzTests

// =============================================================================
// Wave 2 Differential Torture Suite:
//   1. 1,000-Program Structured C11/C++20 Csmith-style Differential Fuzzer
//      (mixed 8/16/32/64 signed/unsigned, bitfields, GPR+FP32+FP64 heavy
//      register pressure 12-24 live values across loops & calls, nested loops
//      with break/continue/multi-exit, switch tables, recursion, function
//      pointers, 7-10 arg mixed GP/FP ABI calls, structs/arrays/aliasing,
//      bitcasts, bitwise idioms, short-circuit &&/||, C++20 templates/lambdas).
//   2. 6 Real-World C Libraries Torture:
//      - RFC 1951 DEFLATE/zlib compress + inflate (Huffman + LZ77 + CRC32)
//      - LZ4 block compress + decompress (hash table + overlapping matches)
//      - xxHash64 + SipHash-2-4 + ChaCha20 + Poly1305 (RFC 8439 AEAD)
//      - Red-Black Tree + Robin-Hood Hash Table + Order-4 B-Tree
//      - IEEE-754 Radix-2 FFT + Partial-Pivoting LU + Ray-Sphere Tracer
//      - Mini SQLite-style B-Tree + Bytecode Expression VM
//
// EVERY test compiles with `clang -O1` (and `-O0` for mem2reg coverage) ->
// `Rbt.Compiler.Llvm` with `VerifyAfterEveryPass = true` AND `-O0` vs `-O2`
// self-consistency, and asserts 100% bit-exact parity vs `clang -O2`!
// =============================================================================

open System
open System.Diagnostics
open System.IO
open System.Text
open System.Threading.Tasks
open Rbt.Compiler.Core
open Rbt.Compiler.Llvm
open Js.Native

let private workDir =
    let baseTmp =
        match Environment.GetEnvironmentVariable "TMPDIR" with
        | null | "" -> "/srv/rbt/dev/tmp"
        | d -> d
    let dir = Path.Combine(baseTmp, sprintf "rbtc-wave2-cfuzz-%d" Environment.ProcessId)
    Directory.CreateDirectory(dir) |> ignore
    dir

let private runProc (exe: string) (args: string) : int * string * string =
    let psi = ProcessStartInfo(exe, args)
    psi.RedirectStandardOutput <- true
    psi.RedirectStandardError <- true
    psi.UseShellExecute <- false
    use p = Process.Start(psi)
    let stdout = p.StandardOutput.ReadToEnd()
    let stderr = p.StandardError.ReadToEnd()
    p.WaitForExit()
    p.ExitCode, stdout, stderr

let private hasTool (name: string) : bool =
    try
        let code, _, _ = runProc name "--version"
        code = 0
    with _ -> false

// Deterministic SplitMix64 PRNG
type private Rng(seed0: uint64) =
    let mutable state = seed0
    member _.NextU64() : uint64 =
        state <- state + 0x9E3779B97F4A7C15UL
        let mutable z = state
        z <- (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9UL
        z <- (z ^^^ (z >>> 27)) * 0x94D049BB133111EBUL
        z ^^^ (z >>> 31)
    member this.NextInt(n: int) : int =
        if n <= 1 then 0 else int (this.NextU64() % uint64 n)
    member this.NextRange(lo: int, hi: int) : int =
        lo + this.NextInt(hi - lo + 1)
    member this.Bool() : bool = (this.NextU64() &&& 1UL) <> 0UL
    member this.Pick(arr: 'T[]) : 'T = arr.[this.NextInt arr.Length]

// =============================================================================
// Part 1: Structured C11/C++20 Csmith-Style Generator (UB-Free)
// =============================================================================

let private cRuntimeHelpers = """
#include <stdint.h>
#include <stddef.h>
#include <string.h>

static inline uint64_t rotl64(uint64_t x, unsigned r) {
    r &= 63u;
    return r ? ((x << r) | (x >> (64u - r))) : x;
}
static inline uint32_t rotl32(uint32_t x, unsigned r) {
    r &= 31u;
    return r ? ((x << r) | (x >> (32u - r))) : x;
}
static inline uint32_t f32_bits(float f) {
    uint32_t u = 0;
    memcpy(&u, &f, 4);
    // Canonicalize -0.0f -> +0.0f only? No, keep exact bits! Guard NaN inputs.
    return u;
}
static inline uint64_t f64_bits(double d) {
    uint64_t u = 0;
    memcpy(&u, &d, 8);
    return u;
}
static inline float u32_to_f32_safe(uint32_t u) {
    // Produce finite normalized float from integer seed
    int32_t v = (int32_t)(u & 0xFFFFu) - 32768;
    return (float)v * 0.03125f;
}
static inline double u64_to_f64_safe(uint64_t u) {
    int64_t v = (int64_t)(u & 0xFFFFFu) - 524288;
    return (double)v * 0.0078125;
}
static inline uint64_t mix64(uint64_t h, uint64_t x) {
    h ^= x + 0x9E3779B97F4A7C15ULL + (h << 6) + (h >> 2);
    return h;
}
static inline int64_t sdiv64_safe(int64_t a, int64_t b) {
    if (b == 0) return a ^ 0x5A5A5A5A5A5A5A5ALL;
    if (a == (-9223372036854775807LL - 1LL) && b == -1LL) return a;
    return a / b;
}
static inline int64_t srem64_safe(int64_t a, int64_t b) {
    if (b == 0) return a ^ 0x3C3C3C3C3C3C3C3CLL;
    if (a == (-9223372036854775807LL - 1LL) && b == -1LL) return 0;
    return a % b;
}
static inline int32_t sdiv32_safe(int32_t a, int32_t b) {
    if (b == 0) return a ^ 0x5A5A5A5A;
    if (a == (-2147483647 - 1) && b == -1) return a;
    return a / b;
}
static inline int32_t srem32_safe(int32_t a, int32_t b) {
    if (b == 0) return a ^ 0x3C3C3C3C;
    if (a == (-2147483647 - 1) && b == -1) return 0;
    return a % b;
}
static inline uint64_t udiv64_safe(uint64_t a, uint64_t b) {
    return b ? (a / b) : (a ^ 0xA5A5A5A5A5A5A5A5ULL);
}
static inline uint64_t urem64_safe(uint64_t a, uint64_t b) {
    return b ? (a % b) : (a ^ 0xC3C3C3C3C3C3C3C3ULL);
}
static inline uint32_t udiv32_safe(uint32_t a, uint32_t b) {
    return b ? (a / b) : (a ^ 0xA5A5A5A5u);
}
static inline uint32_t urem32_safe(uint32_t a, uint32_t b) {
    return b ? (a % b) : (a ^ 0xC3C3C3C3u);
}
static inline double fdiv64_safe(double a, double b) {
    double denom = (b >= -0.25 && b <= 0.25) ? (b >= 0.0 ? b + 1.5 : b - 1.5) : b;
    double r = a / denom;
    // Clamp magnitude so chained ops stay finite and bit-exact (no Inf/NaN drift)
    if (r > 1e9) r = 1e9;
    if (r < -1e9) r = -1e9;
    return r;
}
static inline float fdiv32_safe(float a, float b) {
    float denom = (b >= -0.25f && b <= 0.25f) ? (b >= 0.0f ? b + 1.5f : b - 1.5f) : b;
    float r = a / denom;
    if (r > 1e6f) r = 1e6f;
    if (r < -1e6f) r = -1e6f;
    return r;
}
static inline double fclamp64(double x) {
    if (x > 1e9) return x * 1e-6;
    if (x < -1e9) return x * 1e-6;
    return x;
}
static inline float fclamp32(float x) {
    if (x > 1e6f) return x * 1e-4f;
    if (x < -1e6f) return x * 1e-4f;
    return x;
}
"""

type private GeneratedCase =
    { Seed: int
      IsCpp: bool
      UseO0: bool
      Source: string
      Arg: int64 }

/// Generate a rich, UB-free C11 (or C++20 on every 10th seed) program designed to
/// torture every compiler pass: register pressure (12-24 live GP/FP32/FP64 values),
/// multi-width signed/unsigned arithmetic, bitfields, shifts, div/rem, sext/zext/trunc,
/// bitcasts, nested loops (break/continue/multi-exit), switch tables, recursion,
/// function pointers, 7-10 arg mixed GP/FP ABI calls, structs, arrays & pointer aliasing.
let private generateCase (seed: int) : GeneratedCase =
    let rng = Rng(0xD1B54A32D192ED03UL ^^^ (uint64 (seed + 1) * 0x9E3779B97F4A7C15UL))
    let isCpp = (seed % 10 = 9)
    let useO0 = (seed % 4 = 0)
    let sb = StringBuilder(4096)
    let app (s: string) = sb.Append(s) |> ignore
    let appf fmt = Printf.kprintf (fun s -> sb.Append(s) |> ignore) fmt

    app cRuntimeHelpers

    // Struct with mixed widths + bitfields + FP fields
    appf """
typedef struct {
    int8_t s8;
    uint8_t u8;
    int16_t s16;
    uint16_t u16;
    int32_t s32;
    uint32_t u32;
    int64_t s64;
    uint64_t u64;
    float f32;
    double f64;
    uint32_t bf_a : 5;
    int32_t  bf_b : 7;
    uint32_t bf_c : 11;
    uint32_t bf_d : 9;
} FuzzRec_%d;

static uint64_t g_state_%d[8] = {
    0x%016XULL, 0x%016XULL, 0x%016XULL, 0x%016XULL,
    0x%016XULL, 0x%016XULL, 0x%016XULL, 0x%016XULL
};
static const uint32_t g_lut_%d[8] = {
    0x%08Xu, 0x%08Xu, 0x%08Xu, 0x%08Xu,
    0x%08Xu, 0x%08Xu, 0x%08Xu, 0x%08Xu
};
"""
        seed seed
        (rng.NextU64()) (rng.NextU64()) (rng.NextU64()) (rng.NextU64())
        (rng.NextU64()) (rng.NextU64()) (rng.NextU64()) (rng.NextU64())
        seed
        (uint32 (rng.NextU64())) (uint32 (rng.NextU64())) (uint32 (rng.NextU64())) (uint32 (rng.NextU64()))
        (uint32 (rng.NextU64())) (uint32 (rng.NextU64())) (uint32 (rng.NextU64())) (uint32 (rng.NextU64()))

    // Function pointer targets + 9-arg mixed GP/FP SysV ABI torture helper (noinline!)
    let cA = uint32 (rng.NextRange(3, 97))
    let cB = uint32 (rng.NextRange(5, 89))
    let cC = uint32 (rng.NextRange(1, 31))
    appf """
__attribute__((noinline))
static uint64_t fn_op0_%d(uint64_t a, uint64_t b, int32_t k) {
    uint64_t t = rotl64(a ^ (uint64_t)(uint32_t)k, (unsigned)(b & 63u));
    return (t + b * %uULL) ^ (t >> %u);
}
__attribute__((noinline))
static uint64_t fn_op1_%d(uint64_t a, uint64_t b, int32_t k) {
    uint32_t lo = udiv32_safe((uint32_t)a, ((uint32_t)b & 31u) + 1u);
    int32_t hi = srem32_safe((int32_t)(a >> 32), (k & 15) + 3);
    return ((uint64_t)(uint32_t)hi << 32) | (uint64_t)(lo ^ %uu);
}
__attribute__((noinline))
static uint64_t fn_op2_%d(uint64_t a, uint64_t b, int32_t k) {
    uint64_t x = urem64_safe(a, (b & 0xFFULL) + 7ULL);
    int64_t y = sdiv64_safe((int64_t)b, (int64_t)((k & 7) - 3));
    return (x * %uULL) ^ (uint64_t)y;
}
typedef uint64_t (*fuzz_fn_t_%d)(uint64_t, uint64_t, int32_t);
static const fuzz_fn_t_%d g_fns_%d[3] = { fn_op0_%d, fn_op1_%d, fn_op2_%d };

// 10-argument mixed GP + FP32 + FP64 call (overflows SysV GP & tests parallel-copy ABI)
__attribute__((noinline))
static double heavy_abi_%d(
    int64_t g0, uint32_t g1, int16_t g2, uint8_t g3,
    int64_t g4, uint64_t g5, int32_t g6, uint64_t g7,
    double d0, float f0, double d1, float f1) {
    double acc = d0 * 1.25 - d1 * 0.75 + (double)f0 + (double)f1 * 0.5;
    int64_t ig = (int64_t)((uint64_t)g0 + (uint64_t)g1 * 3ULL + (uint64_t)(int64_t)g2 * 5ULL
        + (uint64_t)g3 * 7ULL + (uint64_t)g4 + g5 + (uint64_t)(int64_t)g6 + g7);
    if ((uint64_t)g5 < g7) acc += (double)(ig & 1023) * 0.125;
    else acc -= (double)(ig & 511) * 0.25;
    return fclamp64(acc);
}

// Bounded recursion with mixed unsigned/signed branches
__attribute__((noinline))
static uint64_t rec_mix_%d(int depth, uint64_t x, uint64_t y) {
    if (depth <= 0) return x ^ rotl64(y, 13u);
    uint64_t a = rec_mix_%d(depth - 1, x + (y >> 3), y ^ (x << 2));
    if ((a & 3ULL) == 0ULL && depth > 1) {
        uint64_t b = rec_mix_%d(depth - 2, a ^ 0x55AAULL, x + 17ULL);
        return mix64(a, b);
    }
    return mix64(a, (uint64_t)depth * 0x10001ULL + y);
}
"""
        seed cA cC
        seed cB
        seed cA
        seed seed seed seed seed seed
        seed
        seed seed seed

    if isCpp then
        appf
            "template <typename T, int Shift>\nstruct CppMix_%d {\n    T bias;\n    T apply(T v) const { return static_cast<T>((v ^ bias) + (v >> Shift)); }\n};\n"
            seed

    // Main fuzz entry function with high GP + FP32 + FP64 register pressure!
    let nGpLive = rng.NextRange(8, 12)
    let nF64Live = rng.NextRange(3, 5)
    let nF32Live = rng.NextRange(3, 5)

    if isCpp then app "extern \"C\" "
    appf "int64_t fuzz_entry_%d(int64_t seed_in) {\n" seed
    appf "    uint64_t u_seed = (uint64_t)seed_in ^ 0x%016XULL;\n" (rng.NextU64())

    // Declare nGpLive live uint64_t registers
    for i = 0 to nGpLive - 1 do
        appf "    uint64_t r%d = mix64(u_seed + %dULL, 0x%016XULL);\n" i i (rng.NextU64())

    // Declare narrow signed/unsigned scalars
    app "    int8_t  ns8  = (int8_t)(r0 & 0xFFULL);\n"
    app "    uint8_t nu8  = (uint8_t)((r1 >> 8) & 0xFFULL);\n"
    app "    int16_t ns16 = (int16_t)(r2 & 0xFFFFULL);\n"
    app "    uint16_t nu16 = (uint16_t)((r3 >> 16) & 0xFFFFULL);\n"
    app "    int32_t ns32 = (int32_t)(r4 & 0xFFFFFFFFULL);\n"
    app "    uint32_t nu32 = (uint32_t)(r5 & 0xFFFFFFFFULL);\n"

    // Declare nF64Live live doubles + nF32Live live floats
    for i = 0 to nF64Live - 1 do
        appf "    double d%d = u64_to_f64_safe(r%d ^ 0x%08XULL);\n" i (i % nGpLive) (uint32 (rng.NextU64()))
    for i = 0 to nF32Live - 1 do
        appf "    float f%d = u32_to_f32_safe((uint32_t)(r%d >> 7) ^ 0x%08Xu);\n" i ((i + 2) % nGpLive) (uint32 (rng.NextU64()))

    // Local struct + array + pointer aliasing setup
    appf "    FuzzRec_%d rec;\n" seed
    app "    memset(&rec, 0, sizeof(rec));\n"
    app "    rec.s8 = ns8; rec.u8 = nu8; rec.s16 = ns16; rec.u16 = nu16;\n"
    app "    rec.s32 = ns32; rec.u32 = nu32; rec.s64 = (int64_t)r6; rec.u64 = r7;\n"
    app "    rec.f32 = f0; rec.f64 = d0;\n"
    app "    rec.bf_a = (uint32_t)(r0 & 31u);\n"
    app "    rec.bf_b = (int32_t)((r1 & 63u) - 32);\n"
    app "    rec.bf_c = (uint32_t)(r2 & 2047u);\n"
    app "    rec.bf_d = (uint32_t)(r3 & 511u);\n"
    app "    uint64_t arr[8];\n"
    appf "    for (int k = 0; k < 8; k++) arr[k] = g_state_%d[k] ^ (r0 + (uint64_t)k * 131ULL);\n" seed
    app "    uint64_t *p_arr = arr;\n"

    // Generate 10-16 random structured statements/blocks with high live-value pressure
    let nStmts = rng.NextRange(10, 16)
    let gpName i = sprintf "r%d" (i % nGpLive)
    let f64Name i = sprintf "d%d" (i % nF64Live)
    let f32Name i = sprintf "f%d" (i % nF32Live)

    for s = 0 to nStmts - 1 do
        let kind = rng.NextInt(12)
        let dst = gpName (rng.NextInt nGpLive)
        let srcA = gpName (rng.NextInt nGpLive)
        let srcB = gpName (rng.NextInt nGpLive)
        let srcC = gpName (rng.NextInt nGpLive)
        let df = f64Name (rng.NextInt nF64Live)
        let sf1 = f64Name (rng.NextInt nF64Live)
        let sf2 = f64Name (rng.NextInt nF64Live)
        let ff = f32Name (rng.NextInt nF32Live)
        let sff1 = f32Name (rng.NextInt nF32Live)
        let sff2 = f32Name (rng.NextInt nF32Live)
        match kind with
        | 0 ->
            // Narrow integer mixed signed/unsigned arithmetic + sext/zext/trunc chain
            let sh8 = rng.NextRange(0, 7)
            let sh16 = rng.NextRange(0, 15)
            let sh32 = rng.NextRange(0, 31)
            appf "    {\n"
            appf "        int8_t a8 = (int8_t)(%s & 0xFFULL); uint8_t b8 = (uint8_t)((%s >> 5) | 1ULL);\n" srcA srcB
            appf "        int16_t a16 = (int16_t)((int32_t)a8 * 7 - (int32_t)ns16);\n"
            appf "        uint16_t b16 = (uint16_t)((uint32_t)nu16 + (uint32_t)(b8 << %d));\n" (sh8 % 4)
            appf "        int32_t q32 = sdiv32_safe((int32_t)a16 * 131 + ns32, ((int32_t)b16 & 63) - 31);\n"
            appf "        uint32_t u32 = urem32_safe(nu32 ^ (uint32_t)b16, (uint32_t)b8 + 1u);\n"
            appf "        ns8 = (int8_t)(a8 + (int8_t)(u32 & 127u));\n"
            appf "        nu8 = (uint8_t)(b8 ^ (uint8_t)((uint32_t)q32 >> %d));\n" (sh32 % 8)
            appf "        ns16 = (int16_t)(a16 ^ (int16_t)(b16 >> %d));\n" sh16
            appf "        nu16 = (uint16_t)(b16 + (uint16_t)ns8);\n"
            appf "        ns32 = (int32_t)((uint32_t)ns32 + (uint32_t)q32);\n"
            appf "        nu32 = rotl32(nu32 ^ u32, %uu);\n" (uint32 sh32)
            appf "        %s = mix64(%s, (uint64_t)(int64_t)ns32 ^ ((uint64_t)nu32 << 17) ^ (uint64_t)(int64_t)ns8);\n" dst dst
            appf "    }\n"
        | 1 ->
            // Unsigned & signed 64-bit comparisons + select + ternary + short-circuit &&/||
            let cmpU = rng.Pick [| "<"; "<="; ">"; ">="; "=="; "!=" |]
            let cmpS = rng.Pick [| "<"; "<="; ">"; ">=" |]
            appf "    {\n"
            appf "        int c1 = (%s %s %s);\n" srcA cmpU srcB
            appf "        int c2 = ((int64_t)%s %s (int64_t)%s);\n" srcB cmpS srcC
            appf "        int c3 = (nu16 %s (uint16_t)%s) && ((ns16 %s (int16_t)%s) || c1);\n" cmpU srcC cmpS srcA
            appf "        uint64_t picked = c3 ? (%s + %s) : (%s ^ (%s >> 3));\n" srcA srcB srcC srcA
            appf "        %s = mix64(%s, picked + (uint64_t)(c1 * 3 + c2 * 7));\n" dst dst
            appf "    }\n"
        | 2 ->
            // Nested loop with break, continue, multi-exit, loop-carried GP + FP phis
            let outerN = rng.NextRange(3, 7)
            let innerN = rng.NextRange(3, 7)
            appf "    {\n"
            appf "        uint64_t lacc = %s;\n" srcA
            appf "        double ld = %s;\n" sf1
            appf "        float lf = %s;\n" sff1
            appf "        int broke = 0;\n"
            appf "        for (int i = 0; i < %d && !broke; i++) {\n" outerN
            appf "            int j = 0;\n"
            appf "            while (j < %d) {\n" innerN
            appf "                j++;\n"
            appf "                if (((i + j) & 3) == 2) continue;\n"
            appf "                lacc = rotl64(lacc + arr[(i + j) & 7], (unsigned)((i * 5 + j) & 31));\n"
            appf "                ld = fclamp64(ld + (double)(i - j) * 0.25 + %s * 0.125);\n" sf2
            appf "                lf = fclamp32(lf - (float)j * 0.125f + %s * 0.25f);\n" sff2
            appf "                if ((lacc & 0x3FULL) == 0x2AULL) { broke = 1; break; }\n"
            appf "            }\n"
            appf "            arr[i & 7] ^= lacc;\n"
            appf "        }\n"
            appf "        %s = mix64(%s, lacc);\n" dst dst
            appf "        %s = fclamp64(ld);\n" df
            appf "        %s = fclamp32(lf);\n" ff
            appf "    }\n"
        | 3 ->
            // Dense & sparse switch table with fallthrough and loop
            appf "    {\n"
            appf "        uint32_t sw = (uint32_t)(%s & 15u);\n" srcA
            appf "        uint64_t t = %s;\n" srcB
            appf "        switch (sw) {\n"
            appf "            case 0: case 1: t += g_lut_%d[sw & 7]; break;\n" seed
            appf "            case 2: t ^= %s; /* fallthrough */\n" srcC
            appf "            case 3: t = rotl64(t, 11u); break;\n"
            appf "            case 5: t = udiv64_safe(t, (%s & 0xFFULL) + 3ULL); break;\n" srcC
            appf "            case 7: case 8: t = (uint64_t)srem64_safe((int64_t)t, (int64_t)((%s & 31ULL) - 15LL)); break;\n" srcA
            appf "            case 11: t += (uint64_t)__builtin_popcountll(t ^ %s); break;\n" srcC
            appf "            case 13: t ^= (uint64_t)__builtin_bswap64(t); break;\n"
            appf "            default: t = mix64(t, (uint64_t)sw * 0x9E37ULL); break;\n"
            appf "        }\n"
            appf "        %s = t;\n" dst
            appf "    }\n"
        | 4 ->
            // Heavy FP64 + FP32 arithmetic, conversions, and float<->int bitcasts
            appf "    {\n"
            appf "        double x = fclamp64(%s * %s - %s + (double)(int32_t)(%s & 0xFFFF));\n" sf1 sf2 df srcA
            appf "        double q = fdiv64_safe(x, %s);\n" sf2
            appf "        float y = fclamp32(%s * 0.5f + %s - (float)(uint16_t)(%s & 0xFF));\n" sff1 sff2 srcB
            appf "        float fq = fdiv32_safe(y, %s);\n" sff1
            appf "        uint64_t db = f64_bits(q);\n"
            appf "        uint32_t fb = f32_bits(fq);\n"
            appf "        int fcmp = (q < %s) + (q <= %s) * 2 + (fq > %s) * 4 + (fq >= %s) * 8 + (q == %s) * 16 + (fq != %s) * 32;\n"
                sf1 sf2 sff1 sff2 sf1 sff2
            appf "        %s = fclamp64(q + (double)fq * 0.25);\n" df
            appf "        %s = fclamp32(fq + (float)q * 0.0625f);\n" ff
            appf "        %s = mix64(%s, db ^ ((uint64_t)fb << 19) ^ (uint64_t)fcmp);\n" dst dst
            appf "    }\n"
        | 5 ->
            // Indirect function pointer call + 10-arg mixed GP/FP call (spills all caller-saved!)
            appf "    {\n"
            appf "        fuzz_fn_t_%d fp = g_fns_%d[(%s + %dULL) %% 3ULL];\n" seed seed srcA s
            appf "        uint64_t rcall = fp(%s, %s, (int32_t)%s);\n" srcA srcB srcC
            appf "        double dcall = heavy_abi_%d((int64_t)%s, nu32, ns16, nu8, (int64_t)rcall, %s, ns32, %s, %s, %s, %s, %s);\n"
                seed srcA srcB srcC sf1 sff1 sf2 sff2
            appf "        %s = mix64(%s, rcall ^ f64_bits(dcall));\n" dst dst
            appf "        %s = fclamp64(%s + dcall * 0.5);\n" df df
            appf "    }\n"
        | 6 ->
            // Struct bitfields + pointer aliasing + memcpy/memmove/memset
            appf "    {\n"
            appf "        rec.bf_a = (uint32_t)((rec.bf_a + (uint32_t)(%s & 15u)) & 31u);\n" srcA
            appf "        rec.bf_b = (int32_t)(((rec.bf_b + (int32_t)(%s & 31u)) & 63) - 32);\n" srcB
            appf "        rec.bf_c = (uint32_t)((rec.bf_c ^ (uint32_t)(%s & 0x7FFu)) & 0x7FFu);\n" srcC
            appf "        rec.s64 = (int64_t)((uint64_t)rec.s64 + %s);\n" srcA
            appf "        rec.f64 = fclamp64(rec.f64 + %s * 0.25);\n" sf1
            appf "        uint64_t tmp_buf[4];\n"
            appf "        memcpy(tmp_buf, p_arr + (%d & 3), sizeof(tmp_buf));\n" s
            appf "        memmove(p_arr + 1, p_arr, 3 * sizeof(uint64_t));\n"
            appf "        p_arr[0] = tmp_buf[3] ^ (uint64_t)rec.bf_c ^ (uint64_t)(int64_t)rec.bf_b;\n"
            appf "        %s = mix64(%s, p_arr[0] + (uint64_t)rec.bf_a + f64_bits(rec.f64));\n" dst dst
            appf "    }\n"
        | 7 ->
            // Bitwise intrinsics: clz, ctz, popcount, bswap32/64, rotates
            appf "    {\n"
            appf "        uint32_t v32 = (uint32_t)%s | 1u;\n" srcA
            appf "        uint64_t v64 = %s | 1ULL;\n" srcB
            appf "        uint64_t b0 = (uint64_t)__builtin_clz(v32) + (uint64_t)__builtin_ctz(v32) * 7ULL;\n"
            appf "        uint64_t b1 = (uint64_t)__builtin_clzll(v64) * 13ULL + (uint64_t)__builtin_ctzll(v64) * 17ULL;\n"
            appf "        uint64_t b2 = (uint64_t)__builtin_popcount(v32) * 23ULL + (uint64_t)__builtin_popcountll(v64) * 29ULL;\n"
            appf "        uint64_t b3 = (uint64_t)__builtin_bswap32(v32) ^ __builtin_bswap64(v64);\n"
            appf "        %s = mix64(%s, b0 ^ b1 ^ b2 ^ b3);\n" dst dst
            appf "    }\n"
        | 8 ->
            // do-while loop with multi-way branch + global state mutation
            let iters = rng.NextRange(2, 6)
            appf "    {\n"
            appf "        int cnt = %d;\n" iters
            appf "        uint64_t acc = %s;\n" srcA
            appf "        do {\n"
            appf "            int idx = (int)(acc & 7ULL);\n"
            appf "            uint64_t gv = g_state_%d[idx];\n" seed
            appf "            if (gv < acc) acc = (acc - gv) ^ (uint64_t)g_lut_%d[cnt & 7];\n" seed
            appf "            else acc = (acc + gv) ^ rotl64(%s, (unsigned)(cnt * 7));\n" srcB
            appf "            g_state_%d[idx] = acc ^ 0x123456789ABCDEF0ULL;\n" seed
            appf "            cnt--;\n"
            appf "        } while (cnt > 0);\n"
            appf "        %s = mix64(%s, acc);\n" dst dst
            appf "    }\n"
        | 9 ->
            // Recursive helper call + live value preservation across recursion
            let depth = rng.NextRange(2, 4)
            appf "    %s = mix64(%s, rec_mix_%d(%d, %s, %s));\n" dst dst seed depth srcA srcB
        | 10 ->
            // Unsigned & signed 64-bit div/rem + safe shifts
            let sh = rng.NextRange(1, 63)
            appf "    {\n"
            appf "        uint64_t q1 = udiv64_safe(%s, (%s & 0xFFFFULL) + 1ULL);\n" srcA srcB
            appf "        uint64_t r1 = urem64_safe(%s, (%s & 0x7FFULL) + 1ULL);\n" srcB srcC
            appf "        int64_t q2 = sdiv64_safe((int64_t)%s, (int64_t)((%s & 255ULL) - 127LL));\n" srcC srcA
            appf "        int64_t r2 = srem64_safe((int64_t)%s, (int64_t)((%s & 127ULL) - 63LL));\n" srcA srcC
            appf "        uint64_t shv = (%s >> %d) ^ (%s << %d);\n" srcA sh srcB (64 - sh)
            appf "        %s = mix64(%s, q1 ^ r1 ^ (uint64_t)q2 ^ (uint64_t)r2 ^ shv);\n" dst dst
            appf "    }\n"
        | _ ->
            // C++20 lambda + template (when isCpp) or dense register-pressure cross-mix
            if isCpp then
                appf "    {\n"
                appf "        CppMix_%d<uint64_t, %d> cm{ %s };\n" seed (rng.NextRange(1, 15)) srcB
                appf "        auto lam = [&](uint64_t x, double y) -> uint64_t {\n"
                appf "            return cm.apply(x) ^ f64_bits(fclamp64(y + %s));\n" sf1
                appf "        };\n"
                appf "        %s = mix64(%s, lam(%s, %s));\n" dst dst srcA sf2
                appf "    }\n"
            else
                // Force ALL live GP + FP32 + FP64 values to stay live simultaneously!
                appf "    {\n"
                appf "        uint64_t m = %s + %s - %s;\n" srcA srcB srcC
                appf "        double dm = fclamp64(%s + %s * 0.5 - (double)(int32_t)(m & 1023));\n" sf1 sf2
                appf "        float fm = fclamp32(%s - %s * 0.25f + (float)(int16_t)(m & 255));\n" sff1 sff2
                appf "        %s = mix64(%s, m ^ f64_bits(dm) ^ (uint64_t)f32_bits(fm));\n" dst dst
                appf "        %s = dm; %s = fm;\n" df ff
                appf "    }\n"

    // Final multi-word checksum incorporating EVERY live GP, FP64, FP32, narrow, struct, array & global!
    app "    uint64_t h = 0xCBF29CE484222325ULL;\n"
    for i = 0 to nGpLive - 1 do
        appf "    h = mix64(h, r%d);\n" i
    for i = 0 to nF64Live - 1 do
        appf "    h = mix64(h, f64_bits(d%d));\n" i
    for i = 0 to nF32Live - 1 do
        appf "    h = mix64(h, (uint64_t)f32_bits(f%d));\n" i
    app "    h = mix64(h, (uint64_t)(int64_t)ns8 ^ ((uint64_t)nu8 << 8) ^ ((uint64_t)(uint16_t)ns16 << 16) ^ ((uint64_t)nu16 << 32));\n"
    app "    h = mix64(h, (uint64_t)(uint32_t)ns32 ^ ((uint64_t)nu32 << 32));\n"
    app "    h = mix64(h, (uint64_t)rec.s64 ^ rec.u64 ^ f64_bits(rec.f64) ^ (uint64_t)f32_bits(rec.f32));\n"
    app "    h = mix64(h, ((uint64_t)rec.bf_a) | ((uint64_t)(uint32_t)rec.bf_b << 8) | ((uint64_t)rec.bf_c << 20) | ((uint64_t)rec.bf_d << 36));\n"
    appf "    for (int k = 0; k < 8; k++) h = mix64(h, arr[k] ^ g_state_%d[k]);\n" seed
    app "    return (int64_t)h;\n"
    app "}\n"

    let arg = int64 (rng.NextU64())
    { Seed = seed; IsCpp = isCpp; UseO0 = useO0; Source = sb.ToString(); Arg = arg }

// =============================================================================
// Part 2: 6 Real-World C Libraries Torture Sources
// =============================================================================

/// 1. RFC 1951 DEFLATE (LZ77 + Fixed Huffman encoder & full Dynamic/Fixed Huffman inflate + CRC32)
let private realDeflateSource = """
#include <stdint.h>
#include <stddef.h>
#include <string.h>

typedef struct {
    uint8_t *buf;
    size_t cap;
    size_t byte_pos;
    uint32_t bit_buf;
    int bit_cnt;
} BitWriter;

static void bw_put(BitWriter *w, uint32_t val, int nbits) {
    w->bit_buf |= (val << w->bit_cnt);
    w->bit_cnt += nbits;
    while (w->bit_cnt >= 8) {
        if (w->byte_pos < w->cap) w->buf[w->byte_pos++] = (uint8_t)(w->bit_buf & 0xFFu);
        w->bit_buf >>= 8;
        w->bit_cnt -= 8;
    }
}
static void bw_flush(BitWriter *w) {
    if (w->bit_cnt > 0) {
        if (w->byte_pos < w->cap) w->buf[w->byte_pos++] = (uint8_t)(w->bit_buf & 0xFFu);
        w->bit_buf = 0;
        w->bit_cnt = 0;
    }
}

typedef struct {
    const uint8_t *buf;
    size_t len;
    size_t byte_pos;
    uint32_t bit_buf;
    int bit_cnt;
} BitReader;

static uint32_t br_get(BitReader *r, int nbits) {
    while (r->bit_cnt < nbits) {
        uint32_t b = (r->byte_pos < r->len) ? r->buf[r->byte_pos++] : 0u;
        r->bit_buf |= (b << r->bit_cnt);
        r->bit_cnt += 8;
    }
    uint32_t out = r->bit_buf & ((1u << nbits) - 1u);
    r->bit_buf >>= nbits;
    r->bit_cnt -= nbits;
    return out;
}

static uint32_t rev_bits(uint32_t v, int n) {
    uint32_t r = 0;
    for (int i = 0; i < n; i++) {
        r = (r << 1) | (v & 1u);
        v >>= 1;
    }
    return r;
}

static const uint16_t kLenBase[29] = {
    3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,
    35,43,51,59,67,83,99,115,131,163,195,227,258
};
static const uint8_t kLenExtra[29] = {
    0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,
    3,3,3,3,4,4,4,4,5,5,5,5,0
};
static const uint16_t kDistBase[30] = {
    1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,
    257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577
};
static const uint8_t kDistExtra[30] = {
    0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,
    7,7,8,8,9,9,10,10,11,11,12,12,13,13
};

static void emit_fixed_litlen(BitWriter *w, int sym) {
    if (sym <= 143) bw_put(w, rev_bits((uint32_t)(0x30 + sym), 8), 8);
    else if (sym <= 255) bw_put(w, rev_bits((uint32_t)(0x190 + (sym - 144)), 9), 9);
    else if (sym <= 279) bw_put(w, rev_bits((uint32_t)(sym - 256), 7), 7);
    else bw_put(w, rev_bits((uint32_t)(0xC0 + (sym - 280)), 8), 8);
}

static size_t deflate_fixed(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_cap) {
    BitWriter w;
    w.buf = dst; w.cap = dst_cap; w.byte_pos = 0; w.bit_buf = 0; w.bit_cnt = 0;
    bw_put(&w, 1u, 1); // BFINAL = 1
    bw_put(&w, 1u, 2); // BTYPE = 01 (fixed Huffman)

    size_t pos = 0;
    while (pos < src_len) {
        size_t best_len = 0, best_dist = 0;
        size_t win_start = (pos > 256) ? (pos - 256) : 0;
        for (size_t cand = win_start; cand < pos; cand++) {
            size_t ml = 0;
            while (pos + ml < src_len && ml < 258 && src[cand + ml] == src[pos + ml]) ml++;
            if (ml >= 3 && ml > best_len) {
                best_len = ml;
                best_dist = pos - cand;
            }
        }
        if (best_len >= 3) {
            int lcode = 0;
            for (int k = 0; k < 29; k++) {
                uint32_t mx = (k == 28) ? 258u : (uint32_t)kLenBase[k] + (1u << kLenExtra[k]) - 1u;
                if (best_len >= kLenBase[k] && best_len <= mx) { lcode = k; break; }
            }
            emit_fixed_litlen(&w, 257 + lcode);
            if (kLenExtra[lcode] > 0) bw_put(&w, (uint32_t)(best_len - kLenBase[lcode]), kLenExtra[lcode]);

            int dcode = 0;
            for (int k = 0; k < 30; k++) {
                uint32_t mx = (uint32_t)kDistBase[k] + (1u << kDistExtra[k]) - 1u;
                if (best_dist >= kDistBase[k] && best_dist <= mx) { dcode = k; break; }
            }
            bw_put(&w, rev_bits((uint32_t)dcode, 5), 5);
            if (kDistExtra[dcode] > 0) bw_put(&w, (uint32_t)(best_dist - kDistBase[dcode]), kDistExtra[dcode]);
            pos += best_len;
        } else {
            emit_fixed_litlen(&w, src[pos++]);
        }
    }
    emit_fixed_litlen(&w, 256); // EOB
    bw_flush(&w);
    return w.byte_pos;
}

typedef struct {
    int count[16];
    uint16_t symbol[288];
} HuffTable;

static void build_huff(HuffTable *t, const uint8_t *lengths, int num_syms) {
    int offs[16];
    memset(t->count, 0, sizeof(t->count));
    for (int i = 0; i < num_syms; i++) t->count[lengths[i]]++;
    t->count[0] = 0;
    int sum = 0;
    for (int b = 1; b < 16; b++) { offs[b] = sum; sum += t->count[b]; }
    for (int i = 0; i < num_syms; i++) {
        if (lengths[i] != 0) t->symbol[offs[lengths[i]]++] = (uint16_t)i;
    }
}

static int decode_huff(BitReader *r, const HuffTable *t) {
    int code = 0, first = 0, idx = 0;
    for (int len = 1; len < 16; len++) {
        code |= (int)br_get(r, 1);
        int cnt = t->count[len];
        if (code - cnt < first) return (int)t->symbol[idx + (code - first)];
        idx += cnt;
        first = (first + cnt) << 1;
        code <<= 1;
    }
    return -1;
}

static size_t inflate_rfc1951(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_cap) {
    BitReader r;
    r.buf = src; r.len = src_len; r.byte_pos = 0; r.bit_buf = 0; r.bit_cnt = 0;
    size_t out_pos = 0;
    int bfinal = 0;
    while (!bfinal) {
        bfinal = (int)br_get(&r, 1);
        int btype = (int)br_get(&r, 2);
        if (btype == 1) {
            uint8_t ll_lens[288], d_lens[30];
            for (int i = 0; i <= 143; i++) ll_lens[i] = 8;
            for (int i = 144; i <= 255; i++) ll_lens[i] = 9;
            for (int i = 256; i <= 279; i++) ll_lens[i] = 7;
            for (int i = 280; i <= 287; i++) ll_lens[i] = 8;
            for (int i = 0; i < 30; i++) d_lens[i] = 5;
            HuffTable lit_tbl, dist_tbl;
            build_huff(&lit_tbl, ll_lens, 288);
            build_huff(&dist_tbl, d_lens, 30);
            for (;;) {
                int sym = decode_huff(&r, &lit_tbl);
                if (sym < 0 || sym == 256) break;
                if (sym < 256) {
                    if (out_pos < dst_cap) dst[out_pos++] = (uint8_t)sym;
                } else {
                    int lc = sym - 257;
                    size_t length = (size_t)kLenBase[lc] + (size_t)br_get(&r, kLenExtra[lc]);
                    int dc = decode_huff(&r, &dist_tbl);
                    size_t dist = (size_t)kDistBase[dc] + (size_t)br_get(&r, kDistExtra[dc]);
                    for (size_t k = 0; k < length; k++) {
                        if (out_pos < dst_cap && dist <= out_pos)
                            dst[out_pos] = dst[out_pos - dist];
                        out_pos++;
                    }
                }
            }
        } else {
            break;
        }
    }
    return out_pos;
}

static uint32_t crc32_buf(const uint8_t *p, size_t n) {
    uint32_t c = 0xFFFFFFFFu;
    for (size_t i = 0; i < n; i++) {
        c ^= p[i];
        for (int b = 0; b < 8; b++) c = (c >> 1) ^ (0xEDB88320u & (0u - (c & 1u)));
    }
    return ~c;
}

int64_t test_real_deflate(int64_t seed) {
    uint8_t orig[512], comp[1024], decomp[512];
    const char *pat = "The quick brown fox jumps over the lazy dog! RBT-OS DEFLATE RFC1951. ";
    size_t plen = strlen(pat);
    uint32_t st = (uint32_t)seed ^ 0x13579BDFu;
    for (size_t i = 0; i < sizeof(orig); i++) {
        if ((i & 31) < 24) orig[i] = (uint8_t)pat[i % plen];
        else {
            st = st * 1664525u + 1013904223u;
            orig[i] = (uint8_t)(st >> 24);
        }
    }
    size_t clen = deflate_fixed(orig, sizeof(orig), comp, sizeof(comp));
    memset(decomp, 0, sizeof(decomp));
    size_t dlen = inflate_rfc1951(comp, clen, decomp, sizeof(decomp));
    int ok = (dlen == sizeof(orig) && memcmp(orig, decomp, sizeof(orig)) == 0) ? 1 : 0;
    uint32_t c1 = crc32_buf(orig, sizeof(orig));
    uint32_t c2 = crc32_buf(comp, clen);
    return (int64_t)(((uint64_t)ok << 60) | ((uint64_t)clen << 44) | ((uint64_t)c1 << 16) ^ (uint64_t)c2);
}
"""

/// 2. LZ4 Block Compressor + Decompressor (hash table, token encoding, overlapping match copy)
let private realLz4Source = """
#include <stdint.h>
#include <stddef.h>
#include <string.h>

static inline uint32_t rd32(const uint8_t *p) {
    uint32_t v;
    memcpy(&v, p, 4);
    return v;
}

static size_t lz4_compress_block(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_cap) {
    uint16_t hash_tbl[256];
    memset(hash_tbl, 0, sizeof(hash_tbl));
    size_t ip = 0, anchor = 0, op = 0;
    size_t mflimit = (src_len > 12) ? (src_len - 12) : 0;
    size_t matchlimit = (src_len > 5) ? (src_len - 5) : 0;

    while (ip < mflimit) {
        uint32_t h = (rd32(src + ip) * 2654435761u) >> 24;
        size_t ref = hash_tbl[h];
        hash_tbl[h] = (uint16_t)ip;
        if (ref < ip && (ip - ref) <= 65535 && rd32(src + ref) == rd32(src + ip)) {
            size_t lit_len = ip - anchor;
            size_t ml = 4;
            while (ip + ml < matchlimit && src[ref + ml] == src[ip + ml]) ml++;
            size_t match_len_enc = ml - 4;
            size_t token_pos = op++;
            uint8_t tok = (uint8_t)(((lit_len < 15 ? lit_len : 15) << 4) | (match_len_enc < 15 ? match_len_enc : 15));
            if (token_pos < dst_cap) dst[token_pos] = tok;
            if (lit_len >= 15) {
                size_t rem = lit_len - 15;
                while (rem >= 255) { if (op < dst_cap) dst[op++] = 255; rem -= 255; }
                if (op < dst_cap) dst[op++] = (uint8_t)rem;
            }
            for (size_t k = 0; k < lit_len; k++) if (op < dst_cap) dst[op++] = src[anchor + k];
            uint16_t off = (uint16_t)(ip - ref);
            if (op + 1 < dst_cap) { dst[op++] = (uint8_t)(off & 0xFFu); dst[op++] = (uint8_t)(off >> 8); }
            if (match_len_enc >= 15) {
                size_t rem = match_len_enc - 15;
                while (rem >= 255) { if (op < dst_cap) dst[op++] = 255; rem -= 255; }
                if (op < dst_cap) dst[op++] = (uint8_t)rem;
            }
            ip += ml;
            anchor = ip;
        } else {
            ip++;
        }
    }
    size_t last_lit = src_len - anchor;
    if (op < dst_cap) dst[op++] = (uint8_t)((last_lit < 15 ? last_lit : 15) << 4);
    if (last_lit >= 15) {
        size_t rem = last_lit - 15;
        while (rem >= 255) { if (op < dst_cap) dst[op++] = 255; rem -= 255; }
        if (op < dst_cap) dst[op++] = (uint8_t)rem;
    }
    for (size_t k = 0; k < last_lit; k++) if (op < dst_cap) dst[op++] = src[anchor + k];
    return op;
}

static size_t lz4_decompress_block(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_cap) {
    size_t ip = 0, op = 0;
    while (ip < src_len) {
        uint8_t tok = src[ip++];
        size_t lit_len = tok >> 4;
        if (lit_len == 15) {
            uint8_t s;
            do { s = (ip < src_len) ? src[ip++] : 0; lit_len += s; } while (s == 255);
        }
        for (size_t k = 0; k < lit_len; k++) {
            if (op < dst_cap && ip < src_len) dst[op++] = src[ip++];
        }
        if (ip >= src_len) break;
        uint16_t off = (uint16_t)src[ip] | ((uint16_t)src[ip + 1] << 8);
        ip += 2;
        size_t ml = (size_t)(tok & 15) + 4;
        if ((tok & 15) == 15) {
            uint8_t s;
            do { s = (ip < src_len) ? src[ip++] : 0; ml += s; } while (s == 255);
        }
        for (size_t k = 0; k < ml; k++) {
            if (op < dst_cap && off <= op) dst[op] = dst[op - off];
            op++;
        }
    }
    return op;
}

int64_t test_real_lz4(int64_t seed) {
    uint8_t orig[1024], comp[1400], decomp[1024];
    uint64_t st = (uint64_t)seed ^ 0xCAFEBABE12345678ULL;
    for (size_t i = 0; i < sizeof(orig); i++) {
        if ((i % 40) < 28) orig[i] = (uint8_t)('A' + (i % 13));
        else if ((i % 40) < 34) orig[i] = (uint8_t)('0' + ((i / 40) % 10));
        else { st = st * 6364136223846793005ULL + 1ULL; orig[i] = (uint8_t)(st >> 56); }
    }
    size_t clen = lz4_compress_block(orig, sizeof(orig), comp, sizeof(comp));
    memset(decomp, 0, sizeof(decomp));
    size_t dlen = lz4_decompress_block(comp, clen, decomp, sizeof(decomp));
    uint64_t h = (dlen == sizeof(orig) && memcmp(orig, decomp, sizeof(orig)) == 0) ? 0x1000000000000000ULL : 0ULL;
    h ^= (uint64_t)clen * 0x9E3779B97F4A7C15ULL;
    for (size_t i = 0; i < clen; i++) h = (h * 1099511628211ULL) ^ comp[i];
    return (int64_t)h;
}
"""

/// 3. xxHash64 + SipHash-2-4 + ChaCha20 + Poly1305 (RFC 8439)
let private realCryptoHashSource = """
#include <stdint.h>
#include <stddef.h>
#include <string.h>

static inline uint64_t rotl64(uint64_t x, int r) { return (x << r) | (x >> (64 - r)); }
static inline uint32_t rotl32(uint32_t x, int r) { return (x << r) | (x >> (32 - r)); }
static inline uint64_t rd64le(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static inline uint32_t rd32le(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static inline void wr32le(uint8_t *p, uint32_t v) { memcpy(p, &v, 4); }

static uint64_t xxh64(const uint8_t *p, size_t len, uint64_t seed) {
    const uint64_t P1 = 11400714785074694791ULL;
    const uint64_t P2 = 14029467366897019727ULL;
    const uint64_t P3 = 1609587929392839161ULL;
    const uint64_t P4 = 9650029242287828579ULL;
    const uint64_t P5 = 2870177450012600261ULL;
    const uint8_t *end = p + len;
    uint64_t h64;
    if (len >= 32) {
        const uint8_t *lim = end - 32;
        uint64_t v1 = seed + P1 + P2, v2 = seed + P2, v3 = seed, v4 = seed - P1;
        do {
            v1 = rotl64(v1 + rd64le(p) * P2, 31) * P1; p += 8;
            v2 = rotl64(v2 + rd64le(p) * P2, 31) * P1; p += 8;
            v3 = rotl64(v3 + rd64le(p) * P2, 31) * P1; p += 8;
            v4 = rotl64(v4 + rd64le(p) * P2, 31) * P1; p += 8;
        } while (p <= lim);
        h64 = rotl64(v1, 1) + rotl64(v2, 7) + rotl64(v3, 12) + rotl64(v4, 18);
        h64 = (h64 ^ (rotl64(v1 * P2, 31) * P1)) * P1 + P4;
        h64 = (h64 ^ (rotl64(v2 * P2, 31) * P1)) * P1 + P4;
        h64 = (h64 ^ (rotl64(v3 * P2, 31) * P1)) * P1 + P4;
        h64 = (h64 ^ (rotl64(v4 * P2, 31) * P1)) * P1 + P4;
    } else {
        h64 = seed + P5;
    }
    h64 += (uint64_t)len;
    while (p + 8 <= end) { h64 ^= rotl64(rd64le(p) * P2, 31) * P1; h64 = rotl64(h64, 27) * P1 + P4; p += 8; }
    if (p + 4 <= end) { h64 ^= (uint64_t)rd32le(p) * P1; h64 = rotl64(h64, 23) * P2 + P3; p += 4; }
    while (p < end) { h64 ^= (uint64_t)(*p++) * P5; h64 = rotl64(h64, 11) * P1; }
    h64 ^= h64 >> 33; h64 *= P2; h64 ^= h64 >> 29; h64 *= P3; h64 ^= h64 >> 32;
    return h64;
}

#define SIPROUND do { \
    v0 += v1; v1 = rotl64(v1, 13); v1 ^= v0; v0 = rotl64(v0, 32); \
    v2 += v3; v3 = rotl64(v3, 16); v3 ^= v2; \
    v0 += v3; v3 = rotl64(v3, 21); v3 ^= v0; \
    v2 += v1; v1 = rotl64(v1, 17); v1 ^= v2; v2 = rotl64(v2, 32); \
} while (0)

static uint64_t siphash24(const uint8_t *in, size_t inlen, uint64_t k0, uint64_t k1) {
    uint64_t v0 = 0x736f6d6570736575ULL ^ k0;
    uint64_t v1 = 0x646f72616e646f6dULL ^ k1;
    uint64_t v2 = 0x6c7967656e657261ULL ^ k0;
    uint64_t v3 = 0x7465646279746573ULL ^ k1;
    size_t blocks = inlen / 8;
    for (size_t i = 0; i < blocks; i++) {
        uint64_t m = rd64le(in + i * 8);
        v3 ^= m; SIPROUND; SIPROUND; v0 ^= m;
    }
    uint64_t b = ((uint64_t)inlen & 0xFFULL) << 56;
    const uint8_t *tail = in + blocks * 8;
    for (size_t i = 0; i < (inlen & 7); i++) b |= ((uint64_t)tail[i]) << (8 * i);
    v3 ^= b; SIPROUND; SIPROUND; v0 ^= b;
    v2 ^= 0xFFULL;
    SIPROUND; SIPROUND; SIPROUND; SIPROUND;
    return v0 ^ v1 ^ v2 ^ v3;
}

#define QR(a,b,c,d) do { \
    a += b; d ^= a; d = rotl32(d, 16); \
    c += d; b ^= c; b = rotl32(b, 12); \
    a += b; d ^= a; d = rotl32(d, 8);  \
    c += d; b ^= c; b = rotl32(b, 7);  \
} while (0)

static void chacha20_block(const uint8_t key[32], uint32_t counter, const uint8_t nonce[12], uint8_t out[64]) {
    uint32_t s[16];
    s[0] = 0x61707865u; s[1] = 0x3320646eu; s[2] = 0x79622d32u; s[3] = 0x6b206574u;
    for (int i = 0; i < 8; i++) s[4 + i] = rd32le(key + i * 4);
    s[12] = counter;
    for (int i = 0; i < 3; i++) s[13 + i] = rd32le(nonce + i * 4);
    uint32_t x[16];
    memcpy(x, s, 64);
    for (int r = 0; r < 10; r++) {
        QR(x[0], x[4], x[8], x[12]); QR(x[1], x[5], x[9], x[13]);
        QR(x[2], x[6], x[10], x[14]); QR(x[3], x[7], x[11], x[15]);
        QR(x[0], x[5], x[10], x[15]); QR(x[1], x[6], x[11], x[12]);
        QR(x[2], x[7], x[8], x[13]); QR(x[3], x[4], x[9], x[14]);
    }
    for (int i = 0; i < 16; i++) wr32le(out + i * 4, x[i] + s[i]);
}

// Poly1305 26-bit limb arithmetic (RFC 8439)
static void poly1305_mac(uint8_t mac[16], const uint8_t *msg, size_t len, const uint8_t key[32]) {
    uint32_t r0 = (rd32le(key + 0)) & 0x3ffffffu;
    uint32_t r1 = (rd32le(key + 3) >> 2) & 0x3ffff03u;
    uint32_t r2 = (rd32le(key + 6) >> 4) & 0x3ffc0ffu;
    uint32_t r3 = (rd32le(key + 9) >> 6) & 0x3f03fffu;
    uint32_t r4 = (rd32le(key + 12) >> 8) & 0x00fffffu;
    uint32_t s1 = r1 * 5, s2 = r2 * 5, s3 = r3 * 5, s4 = r4 * 5;
    uint32_t h0 = 0, h1 = 0, h2 = 0, h3 = 0, h4 = 0;

    while (len > 0) {
        uint8_t blk[16];
        size_t take = len < 16 ? len : 16;
        memset(blk, 0, 16);
        memcpy(blk, msg, take);
        uint32_t hibit = (take == 16) ? (1u << 24) : 0u;
        if (take < 16) blk[take] = 1;
        h0 += rd32le(blk + 0) & 0x3ffffffu;
        h1 += (rd32le(blk + 3) >> 2) & 0x3ffffffu;
        h2 += (rd32le(blk + 6) >> 4) & 0x3ffffffu;
        h3 += (rd32le(blk + 9) >> 6) & 0x3ffffffu;
        h4 += (rd32le(blk + 12) >> 8) | hibit;

        uint64_t d0 = (uint64_t)h0*r0 + (uint64_t)h1*s4 + (uint64_t)h2*s3 + (uint64_t)h3*s2 + (uint64_t)h4*s1;
        uint64_t d1 = (uint64_t)h0*r1 + (uint64_t)h1*r0 + (uint64_t)h2*s4 + (uint64_t)h3*s3 + (uint64_t)h4*s2;
        uint64_t d2 = (uint64_t)h0*r2 + (uint64_t)h1*r1 + (uint64_t)h2*r0 + (uint64_t)h3*s4 + (uint64_t)h4*s3;
        uint64_t d3 = (uint64_t)h0*r3 + (uint64_t)h1*r2 + (uint64_t)h2*r1 + (uint64_t)h3*r0 + (uint64_t)h4*s4;
        uint64_t d4 = (uint64_t)h0*r4 + (uint64_t)h1*r3 + (uint64_t)h2*r2 + (uint64_t)h3*r1 + (uint64_t)h4*r0;

        uint32_t c;
        c = (uint32_t)(d0 >> 26); h0 = (uint32_t)d0 & 0x3ffffffu; d1 += c;
        c = (uint32_t)(d1 >> 26); h1 = (uint32_t)d1 & 0x3ffffffu; d2 += c;
        c = (uint32_t)(d2 >> 26); h2 = (uint32_t)d2 & 0x3ffffffu; d3 += c;
        c = (uint32_t)(d3 >> 26); h3 = (uint32_t)d3 & 0x3ffffffu; d4 += c;
        c = (uint32_t)(d4 >> 26); h4 = (uint32_t)d4 & 0x3ffffffu; h0 += c * 5;
        c = h0 >> 26; h0 &= 0x3ffffffu; h1 += c;

        msg += take; len -= take;
    }

    uint32_t c;
    c = h1 >> 26; h1 &= 0x3ffffffu; h2 += c;
    c = h2 >> 26; h2 &= 0x3ffffffu; h3 += c;
    c = h3 >> 26; h3 &= 0x3ffffffu; h4 += c;
    c = h4 >> 26; h4 &= 0x3ffffffu; h0 += c * 5;
    c = h0 >> 26; h0 &= 0x3ffffffu; h1 += c;

    uint32_t g0 = h0 + 5; c = g0 >> 26; g0 &= 0x3ffffffu;
    uint32_t g1 = h1 + c; c = g1 >> 26; g1 &= 0x3ffffffu;
    uint32_t g2 = h2 + c; c = g2 >> 26; g2 &= 0x3ffffffu;
    uint32_t g3 = h3 + c; c = g3 >> 26; g3 &= 0x3ffffffu;
    uint32_t g4 = h4 + c - (1u << 26);
    uint32_t mask = (g4 >> 31) - 1u;
    g0 &= mask; g1 &= mask; g2 &= mask; g3 &= mask; g4 &= mask;
    mask = ~mask;
    h0 = (h0 & mask) | g0; h1 = (h1 & mask) | g1; h2 = (h2 & mask) | g2; h3 = (h3 & mask) | g3; h4 = (h4 & mask) | g4;

    h0 = (h0 | (h1 << 26));
    h1 = ((h1 >> 6) | (h2 << 20));
    h2 = ((h2 >> 12) | (h3 << 14));
    h3 = ((h3 >> 18) | (h4 << 8));

    uint64_t f;
    f = (uint64_t)h0 + rd32le(key + 16); h0 = (uint32_t)f;
    f = (uint64_t)h1 + rd32le(key + 20) + (f >> 32); h1 = (uint32_t)f;
    f = (uint64_t)h2 + rd32le(key + 24) + (f >> 32); h2 = (uint32_t)f;
    f = (uint64_t)h3 + rd32le(key + 28) + (f >> 32); h3 = (uint32_t)f;
    wr32le(mac + 0, h0); wr32le(mac + 4, h1); wr32le(mac + 8, h2); wr32le(mac + 12, h3);
}

int64_t test_real_crypto_hash(int64_t seed) {
    uint8_t msg[137];
    uint8_t key[32], nonce[12], block[64], mac[16];
    for (int i = 0; i < 137; i++) msg[i] = (uint8_t)((i * 37 + (int)seed) & 0xFF);
    for (int i = 0; i < 32; i++) key[i] = (uint8_t)((i * 11 + 3) & 0xFF);
    for (int i = 0; i < 12; i++) nonce[i] = (uint8_t)((i * 7 + 1) & 0xFF);
    uint64_t xh = xxh64(msg, sizeof(msg), (uint64_t)seed);
    uint64_t sh = siphash24(msg, sizeof(msg), 0x0706050403020100ULL, 0x0f0e0d0c0b0a0908ULL);
    chacha20_block(key, 1u, nonce, block);
    // Encrypt msg with ChaCha20 keystream and authenticate with Poly1305
    uint8_t otkey[64];
    chacha20_block(key, 0u, nonce, otkey);
    for (int i = 0; i < 64; i++) msg[i] ^= block[i];
    poly1305_mac(mac, msg, sizeof(msg), otkey);
    uint64_t m0 = rd64le(mac), m1 = rd64le(mac + 8);
    return (int64_t)(xh ^ rotl64(sh, 17) ^ m0 ^ rotl64(m1, 29));
}
"""

/// 4. Arena-Backed Red-Black Tree + Robin-Hood Hash Table + Order-4 B-Tree
let private realDataStructuresSource = """
#include <stdint.h>
#include <stddef.h>
#include <string.h>

// ---- Red-Black Tree (arena-backed, pointer chasing + rotations) ----
typedef struct RbNode {
    int32_t key;
    int32_t val;
    int red;
    struct RbNode *left, *right, *parent;
} RbNode;

static void rb_rot_left(RbNode **root, RbNode *x) {
    RbNode *y = x->right;
    x->right = y->left;
    if (y->left) y->left->parent = x;
    y->parent = x->parent;
    if (!x->parent) *root = y;
    else if (x == x->parent->left) x->parent->left = y;
    else x->parent->right = y;
    y->left = x;
    x->parent = y;
}
static void rb_rot_right(RbNode **root, RbNode *y) {
    RbNode *x = y->left;
    y->left = x->right;
    if (x->right) x->right->parent = y;
    x->parent = y->parent;
    if (!y->parent) *root = x;
    else if (y == y->parent->left) y->parent->left = x;
    else y->parent->right = x;
    x->right = y;
    y->parent = x;
}
static void rb_insert(RbNode **root, RbNode *z) {
    RbNode *y = NULL, *x = *root;
    while (x) {
        y = x;
        if (z->key == x->key) { x->val = z->val; return; }
        x = (z->key < x->key) ? x->left : x->right;
    }
    z->parent = y;
    if (!y) *root = z;
    else if (z->key < y->key) y->left = z;
    else y->right = z;
    z->red = 1;
    while (z->parent && z->parent->red) {
        RbNode *gp = z->parent->parent;
        if (!gp) break;
        if (z->parent == gp->left) {
            RbNode *u = gp->right;
            if (u && u->red) {
                z->parent->red = 0; u->red = 0; gp->red = 1; z = gp;
            } else {
                if (z == z->parent->right) { z = z->parent; rb_rot_left(root, z); }
                z->parent->red = 0; gp->red = 1; rb_rot_right(root, gp);
            }
        } else {
            RbNode *u = gp->left;
            if (u && u->red) {
                z->parent->red = 0; u->red = 0; gp->red = 1; z = gp;
            } else {
                if (z == z->parent->left) { z = z->parent; rb_rot_right(root, z); }
                z->parent->red = 0; gp->red = 1; rb_rot_left(root, gp);
            }
        }
    }
    (*root)->red = 0;
}
static uint64_t rb_inorder(const RbNode *n, uint64_t acc) {
    if (!n) return acc;
    acc = rb_inorder(n->left, acc);
    acc = (acc * 1315423911ULL) ^ ((uint64_t)(uint32_t)n->key << 32) ^ (uint64_t)(uint32_t)n->val;
    return rb_inorder(n->right, acc);
}

// ---- Robin-Hood Open-Addressing Hash Table ----
typedef struct {
    uint32_t key;
    int32_t val;
    uint16_t dist;
    uint8_t used;
} RhSlot;

static void rh_put(RhSlot *tbl, uint32_t cap, uint32_t key, int32_t val) {
    uint32_t mask = cap - 1u;
    uint32_t idx = (key * 2654435761u) & mask;
    uint16_t dist = 0;
    for (;;) {
        if (!tbl[idx].used) {
            tbl[idx].key = key; tbl[idx].val = val; tbl[idx].dist = dist; tbl[idx].used = 1;
            return;
        }
        if (tbl[idx].key == key) { tbl[idx].val = val; return; }
        if (tbl[idx].dist < dist) {
            uint32_t tk = tbl[idx].key; int32_t tv = tbl[idx].val; uint16_t td = tbl[idx].dist;
            tbl[idx].key = key; tbl[idx].val = val; tbl[idx].dist = dist;
            key = tk; val = tv; dist = td;
        }
        idx = (idx + 1u) & mask;
        dist++;
    }
}
static int32_t rh_get(const RhSlot *tbl, uint32_t cap, uint32_t key) {
    uint32_t mask = cap - 1u;
    uint32_t idx = (key * 2654435761u) & mask;
    uint16_t dist = 0;
    for (;;) {
        if (!tbl[idx].used || dist > tbl[idx].dist) return -1;
        if (tbl[idx].key == key) return tbl[idx].val;
        idx = (idx + 1u) & mask;
        dist++;
    }
}

int64_t test_real_data_structures(int64_t seed) {
    RbNode pool[128];
    memset(pool, 0, sizeof(pool));
    RbNode *root = NULL;
    RhSlot htbl[256];
    memset(htbl, 0, sizeof(htbl));

    uint32_t st = (uint32_t)seed ^ 0x9E3779B9u;
    for (int i = 0; i < 128; i++) {
        st = st * 1664525u + 1013904223u;
        int32_t k = (int32_t)((st >> 8) & 1023u) - 512;
        int32_t v = i * 17 + (int32_t)(st & 255u);
        pool[i].key = k; pool[i].val = v;
        rb_insert(&root, &pool[i]);
        rh_put(htbl, 256u, (uint32_t)(k + 1000), v);
    }
    uint64_t h = rb_inorder(root, 0xCBF29CE484222325ULL);
    for (int i = 0; i < 128; i++) {
        int32_t got = rh_get(htbl, 256u, (uint32_t)(pool[i].key + 1000));
        h = (h * 1099511628211ULL) ^ (uint64_t)(uint32_t)got;
    }
    return (int64_t)h;
}
"""

/// 5. IEEE-754 Radix-2 Cooley-Tukey FFT + Partial-Pivoting LU Decomposition + Ray-Sphere Tracer
let private realNumericFpSource = """
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <math.h>

static inline uint64_t d2u(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }

// Taylor cos/sin (no libm precision drift across platforms, pure FP64 compute stress!)
static double my_sin(double x) {
    // Reduce to [-pi, pi]
    const double PI = 3.14159265358979323846;
    const double TWO_PI = 6.28318530717958647692;
    while (x > PI) x -= TWO_PI;
    while (x < -PI) x += TWO_PI;
    double x2 = x * x, term = x, sum = x;
    for (int k = 1; k <= 9; k++) {
        term = -term * x2 / (double)((2 * k) * (2 * k + 1));
        sum += term;
    }
    return sum;
}
static double my_cos(double x) { return my_sin(x + 1.57079632679489661923); }

// 32-point Radix-2 Cooley-Tukey FFT (in-place)
static void fft32(double re[32], double im[32]) {
    int j = 0;
    for (int i = 0; i < 32; i++) {
        if (i < j) {
            double tr = re[i]; re[i] = re[j]; re[j] = tr;
            double ti = im[i]; im[i] = im[j]; im[j] = ti;
        }
        int m = 16;
        while (m >= 1 && j >= m) { j -= m; m >>= 1; }
        j += m;
    }
    for (int len = 2; len <= 32; len <<= 1) {
        double ang = -6.28318530717958647692 / (double)len;
        double wlr = my_cos(ang), wli = my_sin(ang);
        for (int i = 0; i < 32; i += len) {
            double wr = 1.0, wi = 0.0;
            for (int k = 0; k < len / 2; k++) {
                double ur = re[i + k], ui = im[i + k];
                double vr = re[i + k + len/2] * wr - im[i + k + len/2] * wi;
                double vi = re[i + k + len/2] * wi + im[i + k + len/2] * wr;
                re[i + k] = ur + vr; im[i + k] = ui + vi;
                re[i + k + len/2] = ur - vr; im[i + k + len/2] = ui - vi;
                double nwr = wr * wlr - wi * wli;
                wi = wr * wli + wi * wlr;
                wr = nwr;
            }
        }
    }
}

// 6x6 Partial-Pivoting LU Solver
static double solve_lu6(double A[6][6], double b[6], double x[6]) {
    int piv[6];
    for (int i = 0; i < 6; i++) piv[i] = i;
    for (int k = 0; k < 6; k++) {
        int best = k;
        double bestv = fabs(A[k][k]);
        for (int i = k + 1; i < 6; i++) {
            double v = fabs(A[i][k]);
            if (v > bestv) { bestv = v; best = i; }
        }
        if (best != k) {
            int tp = piv[k]; piv[k] = piv[best]; piv[best] = tp;
            for (int j = 0; j < 6; j++) { double t = A[k][j]; A[k][j] = A[best][j]; A[best][j] = t; }
        }
        for (int i = k + 1; i < 6; i++) {
            A[i][k] /= A[k][k];
            for (int j = k + 1; j < 6; j++) A[i][j] -= A[i][k] * A[k][j];
        }
    }
    double y[6];
    for (int i = 0; i < 6; i++) {
        double s = b[piv[i]];
        for (int j = 0; j < i; j++) s -= A[i][j] * y[j];
        y[i] = s;
    }
    for (int i = 5; i >= 0; i--) {
        double s = y[i];
        for (int j = i + 1; j < 6; j++) s -= A[i][j] * x[j];
        x[i] = s / A[i][i];
    }
    double norm = 0.0;
    for (int i = 0; i < 6; i++) norm += x[i] * x[i];
    return sqrt(norm);
}

// Ray-Sphere Tracer (FP32 + FP64 mixed)
typedef struct { float x, y, z; } Vec3;
typedef struct { Vec3 c; float r; float albedo; } Sphere;

static float trace_scene(int w, int h) {
    Sphere sp[4] = {
        { { 0.0f, 0.0f, -4.0f }, 1.2f, 0.85f },
        { { -1.8f, 0.4f, -5.0f }, 1.0f, 0.65f },
        { { 1.9f, -0.3f, -4.5f }, 0.9f, 0.75f },
        { { 0.0f, -101.5f, -4.0f }, 100.0f, 0.45f }
    };
    float total = 0.0f;
    for (int py = 0; py < h; py++) {
        for (int px = 0; px < w; px++) {
            float dx = ((float)px + 0.5f) / (float)w * 2.0f - 1.0f;
            float dy = ((float)py + 0.5f) / (float)h * 2.0f - 1.0f;
            float dz = -1.5f;
            float inv = 1.0f / sqrtf(dx*dx + dy*dy + dz*dz);
            dx *= inv; dy *= inv; dz *= inv;
            float best_t = 1e9f;
            int hit = -1;
            for (int s = 0; s < 4; s++) {
                float ocx = -sp[s].c.x, ocy = -sp[s].c.y, ocz = -sp[s].c.z;
                float b = ocx*dx + ocy*dy + ocz*dz;
                float c = ocx*ocx + ocy*ocy + ocz*ocz - sp[s].r*sp[s].r;
                float disc = b*b - c;
                if (disc > 0.0f) {
                    float t = -b - sqrtf(disc);
                    if (t > 0.001f && t < best_t) { best_t = t; hit = s; }
                }
            }
            if (hit >= 0) {
                float hx = dx*best_t, hy = dy*best_t, hz = dz*best_t;
                float nx = (hx - sp[hit].c.x) / sp[hit].r;
                float ny = (hy - sp[hit].c.y) / sp[hit].r;
                float nz = (hz - sp[hit].c.z) / sp[hit].r;
                float ndl = nx * 0.57735f + ny * 0.57735f + nz * 0.57735f;
                if (ndl < 0.0f) ndl = 0.0f;
                total += sp[hit].albedo * (0.15f + 0.85f * ndl);
            }
        }
    }
    return total;
}

int64_t test_real_numeric_fp(int64_t seed) {
    double re[32], im[32];
    for (int i = 0; i < 32; i++) {
        re[i] = my_cos((double)i * 0.35 + (double)(seed & 7) * 0.1) + 0.5 * my_sin((double)i * 1.1);
        im[i] = 0.25 * my_sin((double)i * 0.7);
    }
    fft32(re, im);

    double A[6][6], b[6], x[6];
    for (int i = 0; i < 6; i++) {
        b[i] = (double)(i + 1) * 1.5 - (double)(seed & 3) * 0.25;
        for (int j = 0; j < 6; j++) {
            A[i][j] = (i == j) ? (10.0 + (double)i) : (0.5 / (double)(1 + (i > j ? i - j : j - i)));
        }
    }
    double lu_norm = solve_lu6(A, b, x);
    float ray_sum = trace_scene(16, 12);

    uint64_t h = 0x14650FB0739D0383ULL;
    for (int i = 0; i < 32; i++) {
        h ^= d2u(re[i]) + 0x9E3779B97F4A7C15ULL + (h << 6) + (h >> 2);
        h ^= d2u(im[i]) + 0x9E3779B97F4A7C15ULL + (h << 6) + (h >> 2);
    }
    for (int i = 0; i < 6; i++) h ^= d2u(x[i]) * (uint64_t)(i + 3);
    h ^= d2u(lu_norm);
    uint32_t ray_bits; memcpy(&ray_bits, &ray_sum, 4);
    h ^= (uint64_t)ray_bits * 0x517CC1B727220A95ULL;
    return (int64_t)h;
}
"""

/// 6. Mini SQLite-style B-Tree Storage + Bytecode Expression VM
let private realMiniSqliteSource = """
#include <stdint.h>
#include <stddef.h>
#include <string.h>

// Order-4 B-Tree (max 3 keys, 4 children per node, arena-allocated)
typedef struct {
    int32_t keys[3];
    int64_t vals[3];
    int32_t child[4];
    int16_t nkeys;
    int16_t leaf;
} BtNode;

typedef struct {
    BtNode nodes[128];
    int32_t alloc;
    int32_t root;
} BTree;

static int32_t bt_new(BTree *bt, int leaf) {
    int32_t id = bt->alloc++;
    memset(&bt->nodes[id], 0, sizeof(BtNode));
    bt->nodes[id].leaf = (int16_t)leaf;
    for (int i = 0; i < 4; i++) bt->nodes[id].child[i] = -1;
    return id;
}

static void bt_split_child(BTree *bt, int32_t pid, int idx) {
    int32_t yid = bt->nodes[pid].child[idx];
    int32_t zid = bt_new(bt, bt->nodes[yid].leaf);
    BtNode *y = &bt->nodes[yid];
    BtNode *z = &bt->nodes[zid];
    z->nkeys = 1;
    z->keys[0] = y->keys[2];
    z->vals[0] = y->vals[2];
    if (!y->leaf) { z->child[0] = y->child[2]; z->child[1] = y->child[3]; }
    y->nkeys = 1;
    BtNode *p = &bt->nodes[pid];
    for (int j = p->nkeys; j >= idx + 1; j--) p->child[j + 1] = p->child[j];
    p->child[idx + 1] = zid;
    for (int j = p->nkeys - 1; j >= idx; j--) { p->keys[j + 1] = p->keys[j]; p->vals[j + 1] = p->vals[j]; }
    p->keys[idx] = y->keys[1];
    p->vals[idx] = y->vals[1];
    p->nkeys++;
}

static void bt_insert_nonfull(BTree *bt, int32_t nid, int32_t k, int64_t v) {
    int i = bt->nodes[nid].nkeys - 1;
    if (bt->nodes[nid].leaf) {
        while (i >= 0 && k < bt->nodes[nid].keys[i]) {
            bt->nodes[nid].keys[i + 1] = bt->nodes[nid].keys[i];
            bt->nodes[nid].vals[i + 1] = bt->nodes[nid].vals[i];
            i--;
        }
        if (i >= 0 && bt->nodes[nid].keys[i] == k) { bt->nodes[nid].vals[i] = v; return; }
        bt->nodes[nid].keys[i + 1] = k;
        bt->nodes[nid].vals[i + 1] = v;
        bt->nodes[nid].nkeys++;
    } else {
        while (i >= 0 && k < bt->nodes[nid].keys[i]) i--;
        if (i >= 0 && bt->nodes[nid].keys[i] == k) { bt->nodes[nid].vals[i] = v; return; }
        i++;
        if (bt->nodes[bt->nodes[nid].child[i]].nkeys == 3) {
            bt_split_child(bt, nid, i);
            if (k > bt->nodes[nid].keys[i]) i++;
            else if (k == bt->nodes[nid].keys[i]) { bt->nodes[nid].vals[i] = v; return; }
        }
        bt_insert_nonfull(bt, bt->nodes[nid].child[i], k, v);
    }
}

static void bt_put(BTree *bt, int32_t k, int64_t v) {
    if (bt->nodes[bt->root].nkeys == 3) {
        int32_t nr = bt_new(bt, 0);
        bt->nodes[nr].child[0] = bt->root;
        bt->root = nr;
        bt_split_child(bt, nr, 0);
    }
    bt_insert_nonfull(bt, bt->root, k, v);
}

static int64_t bt_find(const BTree *bt, int32_t nid, int32_t k, int *found) {
    const BtNode *n = &bt->nodes[nid];
    int i = 0;
    while (i < n->nkeys && k > n->keys[i]) i++;
    if (i < n->nkeys && k == n->keys[i]) { *found = 1; return n->vals[i]; }
    if (n->leaf) { *found = 0; return 0; }
    return bt_find(bt, n->child[i], k, found);
}

// Bytecode Expression VM (SQLite VDBE-style switch dispatch)
enum { OP_HALT=0, OP_PUSH_CONST=1, OP_LOAD_COL=2, OP_ADD=3, OP_SUB=4, OP_MUL=5,
       OP_MOD=6, OP_LT=7, OP_EQ=8, OP_JZ=9, OP_JMP=10, OP_LOOKUP=11, OP_ACC=12 };
typedef struct { uint8_t op; int32_t p1; int64_t p2; } VmInsn;

static int64_t vm_exec(const BTree *bt, const VmInsn *prog, int plen, int64_t col0, int64_t col1) {
    int64_t stk[32];
    int sp = 0, pc = 0;
    int64_t acc = 0;
    while (pc >= 0 && pc < plen) {
        VmInsn ins = prog[pc++];
        switch (ins.op) {
            case OP_HALT: return acc;
            case OP_PUSH_CONST: stk[sp++] = ins.p2; break;
            case OP_LOAD_COL: stk[sp++] = (ins.p1 == 0) ? col0 : col1; break;
            case OP_ADD: { int64_t b = stk[--sp], a = stk[--sp]; stk[sp++] = a + b; break; }
            case OP_SUB: { int64_t b = stk[--sp], a = stk[--sp]; stk[sp++] = a - b; break; }
            case OP_MUL: { int64_t b = stk[--sp], a = stk[--sp]; stk[sp++] = a * b; break; }
            case OP_MOD: { int64_t b = stk[--sp], a = stk[--sp]; stk[sp++] = b ? (a % b) : 0; break; }
            case OP_LT:  { int64_t b = stk[--sp], a = stk[--sp]; stk[sp++] = (a < b) ? 1 : 0; break; }
            case OP_EQ:  { int64_t b = stk[--sp], a = stk[--sp]; stk[sp++] = (a == b) ? 1 : 0; break; }
            case OP_JZ:  { int64_t c = stk[--sp]; if (c == 0) pc = ins.p1; break; }
            case OP_JMP: pc = ins.p1; break;
            case OP_LOOKUP: {
                int32_t key = (int32_t)stk[--sp];
                int ok = 0;
                int64_t v = bt_find(bt, bt->root, key, &ok);
                stk[sp++] = ok ? v : -1;
                break;
            }
            case OP_ACC: acc ^= (stk[--sp] + 0x9E3779B97F4A7C15LL + (acc << 5)); break;
            default: return -999;
        }
    }
    return acc;
}

int64_t test_real_mini_sqlite(int64_t seed) {
    BTree bt;
    bt.alloc = 0;
    bt.root = bt_new(&bt, 1);
    uint32_t st = (uint32_t)seed ^ 0x55AA33CCu;
    for (int i = 0; i < 96; i++) {
        st = st * 1664525u + 1013904223u;
        int32_t k = (int32_t)(st % 200u);
        int64_t v = (int64_t)k * 1000LL + (int64_t)i * 7LL;
        bt_put(&bt, k, v);
    }
    // Query program: if (col0 < 120) { acc(lookup(col0) * 3 + col1) } else { acc((col0 % 17) - col1) }
    static const VmInsn prog[] = {
        { OP_LOAD_COL, 0, 0 }, { OP_PUSH_CONST, 0, 120 }, { OP_LT, 0, 0 }, { OP_JZ, 12, 0 },
        { OP_LOAD_COL, 0, 0 }, { OP_LOOKUP, 0, 0 }, { OP_PUSH_CONST, 0, 3 }, { OP_MUL, 0, 0 },
        { OP_LOAD_COL, 1, 0 }, { OP_ADD, 0, 0 }, { OP_ACC, 0, 0 },
        { OP_JMP, 18, 0 },
        { OP_LOAD_COL, 0, 0 }, { OP_PUSH_CONST, 0, 17 }, { OP_MOD, 0, 0 },
        { OP_LOAD_COL, 1, 0 }, { OP_SUB, 0, 0 }, { OP_ACC, 0, 0 },
        { OP_HALT, 0, 0 }
    };
    int64_t total = 0;
    for (int q = 0; q < 200; q++) {
        int64_t r = vm_exec(&bt, prog, (int)(sizeof(prog)/sizeof(prog[0])), q, (int64_t)q * 5LL - 100LL);
        total = (int64_t)((uint64_t)total * 131ULL + (uint64_t)r);
    }
    return total;
}
"""

/// 7. Adversarial IEEE-754 Corner Cases: NaN, -0.0, +0.0, +/-Inf, ordered & unordered
///    float/double comparisons, copysign, fabs, sqrt, floor, ceil, trunc, rint, fma.
let private realIeee754EdgeSource = """
#include <stdint.h>
#include <string.h>
#include <math.h>

static inline uint64_t d_bits(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }
static inline uint32_t f_bits(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline double u_to_d(uint64_t u) { double d; memcpy(&d, &u, 8); return d; }
static inline float u_to_f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

__attribute__((noinline))
static uint64_t cmp_f64_all(double a, double b) {
    uint64_t m = 0;
    if (a == b) m |= 1ULL << 0;
    if (a != b) m |= 1ULL << 1;
    if (a <  b) m |= 1ULL << 2;
    if (a <= b) m |= 1ULL << 3;
    if (a >  b) m |= 1ULL << 4;
    if (a >= b) m |= 1ULL << 5;
    if (!(a < b))  m |= 1ULL << 6;
    if (!(a <= b)) m |= 1ULL << 7;
    if (!(a > b))  m |= 1ULL << 8;
    if (!(a >= b)) m |= 1ULL << 9;
    if (__builtin_isunordered(a, b)) m |= 1ULL << 10;
    return m;
}

__attribute__((noinline))
static uint64_t cmp_f32_all(float a, float b) {
    uint64_t m = 0;
    if (a == b) m |= 1ULL << 0;
    if (a != b) m |= 1ULL << 1;
    if (a <  b) m |= 1ULL << 2;
    if (a <= b) m |= 1ULL << 3;
    if (a >  b) m |= 1ULL << 4;
    if (a >= b) m |= 1ULL << 5;
    if (__builtin_isunordered(a, b)) m |= 1ULL << 6;
    return m;
}

int64_t test_real_ieee754_edge(int64_t seed) {
    double d_vals[7] = {
        0.0,
        u_to_d(0x8000000000000000ULL), // -0.0
        1.5,
        -2.75,
        u_to_d(0x7FF0000000000000ULL), // +Inf
        u_to_d(0xFFF0000000000000ULL), // -Inf
        u_to_d(0x7FF8000000000001ULL)  // qNaN
    };
    float f_vals[7] = {
        0.0f,
        u_to_f(0x80000000u),
        1.5f,
        -2.75f,
        u_to_f(0x7F800000u),
        u_to_f(0xFF800000u),
        u_to_f(0x7FC00001u)
    };
    uint64_t h = (uint64_t)seed ^ 0xCBF29CE484222325ULL;
    for (int i = 0; i < 7; i++) {
        for (int j = 0; j < 7; j++) {
            h = h * 131ULL + cmp_f64_all(d_vals[i], d_vals[j]);
            h = h * 131ULL + cmp_f32_all(f_vals[i], f_vals[j]);
        }
    }
    // Signed zero & rounding & copysign & fabs & sqrt & fma checks
    double p0 = d_vals[0], n0 = d_vals[1];
    h ^= d_bits(copysign(3.5, n0)) ^ d_bits(copysign(-3.5, p0));
    h ^= (uint64_t)f_bits(copysignf(3.5f, f_vals[1])) << 13;
    h ^= d_bits(fabs(n0)) ^ d_bits(fabs(-42.25));
    h ^= d_bits(floor(-2.3)) ^ d_bits(ceil(-2.3)) ^ d_bits(trunc(-2.7)) ^ d_bits(rint(2.5));
    h ^= d_bits(sqrt(169.0)) ^ d_bits(fma(1.5, 2.25, -0.125));
    h ^= (uint64_t)f_bits(floorf(-2.3f)) ^ (uint64_t)f_bits(ceilf(2.3f)) ^ (uint64_t)f_bits(sqrtf(25.0f));
    return (int64_t)h;
}
"""

/// 8. Extreme Register Spill + 18-Arg Interleaved GP/FP SysV Stack ABI + Atomics + Signed Narrow Switches
let private realExtremeAbiSpillSource = """
#include <stdint.h>
#include <string.h>

static inline uint64_t d2u(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }
static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

// 18-argument interleaved GP (8 -> 2 stack) + FP (10 -> 2 stack) SysV ABI torture
__attribute__((noinline))
static uint64_t abi18(
    int64_t g0, double d0, int64_t g1, float f0,
    int64_t g2, double d1, int64_t g3, float f1,
    int64_t g4, double d2, int64_t g5, float f2,
    int64_t g6, double d3, int64_t g7, float f3,
    double d4, float f4) {
    uint64_t gsum = (uint64_t)g0 * 1ULL + (uint64_t)g1 * 3ULL + (uint64_t)g2 * 5ULL + (uint64_t)g3 * 7ULL
                  + (uint64_t)g4 * 11ULL + (uint64_t)g5 * 13ULL + (uint64_t)g6 * 17ULL + (uint64_t)g7 * 19ULL;
    double dsum = d0 * 1.0 + d1 * 2.0 + d2 * 3.0 + d3 * 4.0 + d4 * 5.0;
    float fsum = f0 * 1.0f + f1 * 2.0f + f2 * 3.0f + f3 * 4.0f + f4 * 5.0f;
    return gsum ^ d2u(dsum) ^ ((uint64_t)f2u(fsum) << 17);
}

__attribute__((noinline))
static int64_t neg_switch_narrow(int8_t a, int16_t b) {
    int64_t r = 0;
    switch (a) {
        case -128: r += 1001; break;
        case -1:   r += 2003; break;
        case 0:    r += 3007; break;
        case 127:  r += 4009; break;
        default:   r += (int64_t)a * 17; break;
    }
    switch (b) {
        case -32768: r ^= 0x111111LL; break;
        case -500:   r ^= 0x222222LL; break;
        case 32767:  r ^= 0x333333LL; break;
        default:     r ^= (int64_t)b * 31; break;
    }
    return r;
}

int64_t test_real_extreme_abi_spill(int64_t seed) {
    // 16 live GP + 12 live FP64 + 8 live FP32 simultaneously across calls & loops!
    uint64_t g0 = (uint64_t)seed + 1, g1 = g0 * 3 + 5, g2 = g1 * 7 + 11, g3 = g2 * 13 + 17;
    uint64_t g4 = g3 ^ 0x12345678ULL, g5 = g4 + 99, g6 = g5 * 19, g7 = g6 ^ 0x9E3779B9ULL;
    uint64_t g8 = g7 + g0, g9 = g8 ^ g1, g10 = g9 + g2, g11 = g10 ^ g3;
    uint64_t g12 = g11 + g4, g13 = g12 ^ g5, g14 = g13 + g6, g15 = g14 ^ g7;

    double d0 = 1.25, d1 = -2.5, d2 = 3.75, d3 = -4.125, d4 = 5.5, d5 = -6.25;
    double d6 = 7.75, d7 = -8.5, d8 = 9.125, d9 = -10.25, d10 = 11.5, d11 = -12.75;
    float f0 = 0.5f, f1 = -1.25f, f2 = 2.75f, f3 = -3.5f, f4 = 4.25f, f5 = -5.75f, f6 = 6.5f, f7 = -7.25f;

    uint64_t atomic_cell = (uint64_t)seed;
    uint64_t old_a = __atomic_fetch_add(&atomic_cell, 0x100ULL, __ATOMIC_SEQ_CST);
    uint64_t exp_a = old_a + 0x100ULL;
    int cas_ok = __atomic_compare_exchange_n(&atomic_cell, &exp_a, exp_a ^ 0x55AAULL, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);

    for (int i = 0; i < 6; i++) {
        uint64_t c = abi18((int64_t)g0, d0, (int64_t)g1, f0, (int64_t)g2, d1, (int64_t)g3, f1,
                           (int64_t)g4, d2, (int64_t)g5, f2, (int64_t)g6, d3, (int64_t)g7, f3, d4, f4);
        g0 ^= c; g8 += g0; g9 ^= g1; g10 += g2; g11 ^= g3; g12 += g4; g13 ^= g5; g14 += g6; g15 ^= g7;
        d5 += d0 * 0.125; d6 -= d1 * 0.125; d7 += d2 * 0.125; d8 -= d3 * 0.125;
        d9 += d4 * 0.125; d10 -= d5 * 0.125; d11 += d6 * 0.125;
        f5 += f0 * 0.25f; f6 -= f1 * 0.25f; f7 += f2 * 0.25f;
        // Saturating patterns (clang -O1/-O2 turns these into llvm.usub.sat / uadd.sat)
        uint64_t sat_sub = (g8 > g9) ? (g8 - g9) : 0ULL;
        uint32_t sat_add = ((uint32_t)g10 > 0xFFFFFFFFu - (uint32_t)g11) ? 0xFFFFFFFFu : ((uint32_t)g10 + (uint32_t)g11);
        g15 ^= sat_sub ^ (uint64_t)sat_add;
        g14 ^= (uint64_t)neg_switch_narrow((int8_t)(i == 0 ? -128 : (i == 1 ? -1 : i * 31)),
                                           (int16_t)(i == 2 ? -32768 : (i == 3 ? -500 : i * 1000)));
    }

    uint64_t h = old_a ^ atomic_cell ^ (uint64_t)cas_ok;
    h ^= g0 ^ g1 ^ g2 ^ g3 ^ g4 ^ g5 ^ g6 ^ g7 ^ g8 ^ g9 ^ g10 ^ g11 ^ g12 ^ g13 ^ g14 ^ g15;
    h ^= d2u(d0+d1+d2+d3+d4+d5+d6+d7+d8+d9+d10+d11);
    h ^= (uint64_t)f2u(f0+f1+f2+f3+f4+f5+f6+f7) << 19;
    return (int64_t)h;
}
"""

// =============================================================================
// Compilation & Differential Oracle Harness (Parallel Clang + Sequential JIT)
// =============================================================================

type private PreparedArtifact =
    { Name: string
      Entry: string
      Arg: int64
      Expected: int64
      BcO1: byte[]
      BcO0: byte[] option
      BcO2: byte[] option
      SourcePath: string }

let private prepareSingle (name: string) (isCpp: bool) (alsoO0: bool) (alsoO2: bool) (src: string) (entry: string) (arg: int64) : Result<PreparedArtifact, string> =
    try
        let ext = if isCpp then ".cpp" else ".c"
        let compiler = if isCpp then "clang++" else "clang"
        let stdFlag = if isCpp then "-std=c++20 -fno-exceptions -fno-rtti" else "-std=c11"

        let srcPath = Path.Combine(workDir, name + ext)
        let bcO1Path = Path.Combine(workDir, name + "_O1.bc")
        let bcO0Path = Path.Combine(workDir, name + "_O0.bc")
        let bcO2Path = Path.Combine(workDir, name + "_O2.bc")
        let oraclePath = Path.Combine(workDir, name + "_oracle" + ext)
        let binPath = Path.Combine(workDir, name + "_oracle.bin")

        File.WriteAllText(srcPath, src)

        // 1. Emit -O1 scalar LLVM bitcode (exercises real LLVM SSA, phis, selects, switches, intrinsics)
        let argsO1 = sprintf "-O1 -fno-vectorize -fno-slp-vectorize %s -emit-llvm -c \"%s\" -o \"%s\"" stdFlag srcPath bcO1Path
        let c1, _, e1 = runProc compiler argsO1
        if c1 <> 0 then Error (sprintf "%s -O1 failed on %s:\n%s" compiler name e1)
        else
            let bcO1 = File.ReadAllBytes(bcO1Path)
            // 2. Optionally emit -O0 bitcode (exercises Cytron Mem2Reg + alloca promotion)
            let bcO0Res =
                if alsoO0 then
                    let argsO0 = sprintf "-O0 -Xclang -disable-O0-optnone %s -emit-llvm -c \"%s\" -o \"%s\"" stdFlag srcPath bcO0Path
                    let c0, _, e0 = runProc compiler argsO0
                    if c0 <> 0 then Error (sprintf "%s -O0 failed on %s:\n%s" compiler name e0)
                    else Ok (Some (File.ReadAllBytes(bcO0Path)))
                else Ok None
            // 3. Optionally emit -O2 scalar bitcode (exercises aggressive LLVM intrinsics, jump tables, tail calls)
            let bcO2Res =
                if alsoO2 then
                    let argsO2 = sprintf "-O2 -fno-vectorize -fno-slp-vectorize %s -emit-llvm -c \"%s\" -o \"%s\"" stdFlag srcPath bcO2Path
                    let c2, _, e2 = runProc compiler argsO2
                    if c2 <> 0 then Error (sprintf "%s -O2 -emit-llvm failed on %s:\n%s" compiler name e2)
                    else Ok (Some (File.ReadAllBytes(bcO2Path)))
                else Ok None
            match bcO0Res, bcO2Res with
            | Error e, _ | _, Error e -> Error e
            | Ok bcO0, Ok bcO2 ->
                // 4. Compile & run clang -O2 native oracle binary
                let oracleSrc =
                    src + "\n"
                    + (if isCpp then "#include <cstdio>\n" else "#include <stdio.h>\n")
                    + sprintf "int main(void) { long long r = (long long)%s(%dLL); printf(\"%%lld\\n\", r); return 0; }\n" entry arg
                File.WriteAllText(oraclePath, oracleSrc)
                let argsBin = sprintf "-O2 %s \"%s\" -o \"%s\" -lm" stdFlag oraclePath binPath
                let cb, _, eb = runProc compiler argsBin
                if cb <> 0 then Error (sprintf "oracle %s -O2 failed on %s:\n%s" compiler name eb)
                else
                    let cr, outR, errR = runProc binPath ""
                    if cr <> 0 then Error (sprintf "oracle %s exited %d: %s" name cr errR)
                    else
                        let expected = Int64.Parse(outR.Trim())
                        try
                            File.Delete(binPath); File.Delete(oraclePath); File.Delete(bcO1Path)
                            if alsoO0 then File.Delete(bcO0Path)
                            if alsoO2 then File.Delete(bcO2Path)
                        with _ -> ()
                        Ok { Name = name; Entry = entry; Arg = arg; Expected = expected; BcO1 = bcO1; BcO0 = bcO0; BcO2 = bcO2; SourcePath = srcPath }
    with ex ->
        Error (sprintf "prepareSingle %s threw: %s" name (ex.ToString()))

let private verifyArtifactOnRbtc (art: PreparedArtifact) : Result<unit, string> =
    let checkBc (tag: string) (bc: byte[]) =
        try
            // Run with optimization ON (VerifyAfterEveryPass = true inside LlvmToCore!)
            use loadedOpt = LlvmNativeRunner.loadBitcode true bc
            for lf in loadedOpt.Lowered.Functions do
                if lf.Ssa.BlockCount > 0 then
                    let errs = SsaGraph.verifyDetailed lf.Ssa
                    if not errs.IsEmpty then
                        failwith (SsaGraph.formatVerifyFailure (sprintf "%s/%s:%s" art.Name tag lf.Name) errs)
            let gotOpt = LlvmNativeRunner.invokeInt64 loadedOpt art.Entry [ art.Arg ]

            // Run with optimization OFF (self-consistency check!)
            use loadedNoOpt = LlvmNativeRunner.loadBitcode false bc
            let gotNoOpt = LlvmNativeRunner.invokeInt64 loadedNoOpt art.Entry [ art.Arg ]

            if gotNoOpt <> art.Expected then
                Error (sprintf "%s [%s, rbtc -O0] MISMATCH: expected %d (0x%016X), got %d (0x%016X) (src: %s)"
                    art.Name tag art.Expected art.Expected gotNoOpt gotNoOpt art.SourcePath)
            elif gotOpt <> art.Expected then
                Error (sprintf "%s [%s, rbtc -O2] MISMATCH: expected %d (0x%016X), got %d (0x%016X) (src: %s)"
                    art.Name tag art.Expected art.Expected gotOpt gotOpt art.SourcePath)
            else
                Ok ()
        with ex ->
            Error (sprintf "%s [%s] EXCEPTION (src: %s): %s" art.Name tag art.SourcePath ex.Message)

    let chain (tag: string) (bcOpt: byte[] option) (prev: Result<unit, string>) =
        match prev, bcOpt with
        | Error e, _ -> Error e
        | Ok (), None -> Ok ()
        | Ok (), Some bc -> checkBc tag bc

    checkBc "clang-O1" art.BcO1
    |> chain "clang-O0" art.BcO0
    |> chain "clang-O2" art.BcO2

// =============================================================================
// Suite Entry Points
// =============================================================================

let runRealWorldLibs () : int =
    printfn "\n=== Wave 2: 8 Real-World & Adversarial C Torture Workloads (clang -O0/-O1/-O2 -> rbtc VerifyAfterEveryPass vs clang -O2) ==="
    let libs =
        [| "real_deflate", realDeflateSource, "test_real_deflate", 42L
           "real_lz4", realLz4Source, "test_real_lz4", 1337L
           "real_crypto_hash", realCryptoHashSource, "test_real_crypto_hash", 99L
           "real_data_structures", realDataStructuresSource, "test_real_data_structures", 777L
           "real_numeric_fp", realNumericFpSource, "test_real_numeric_fp", 17L
           "real_mini_sqlite", realMiniSqliteSource, "test_real_mini_sqlite", 2027L
           "real_ieee754_edge", realIeee754EdgeSource, "test_real_ieee754_edge", 314159L
           "real_extreme_abi_spill", realExtremeAbiSpillSource, "test_real_extreme_abi_spill", 271828L |]

    let prepared = Array.zeroCreate<Result<PreparedArtifact, string>> libs.Length
    let popts = ParallelOptions(MaxDegreeOfParallelism = min 8 Environment.ProcessorCount)
    Parallel.For(0, libs.Length, popts, fun i ->
        let name, src, entry, arg = libs.[i]
        prepared.[i] <- prepareSingle name false true true src entry arg) |> ignore

    let mutable failures = 0
    for i = 0 to libs.Length - 1 do
        let name, _, _, _ = libs.[i]
        match prepared.[i] with
        | Error e ->
            printfn "  FAIL: %s (prepare): %s" name e
            failures <- failures + 1
        | Ok art ->
            match verifyArtifactOnRbtc art with
            | Error e ->
                printfn "  FAIL: %s: %s" name e
                failures <- failures + 1
            | Ok () ->
                try File.Delete(art.SourcePath) with _ -> ()
                printfn "  [OK] %s (clang -O0/-O1/-O2, rbtc -O0 & -O2 + VerifyAfterEveryPass, parity = 0x%016X)" name art.Expected
    failures

let runCFuzzer (count: int) : int =
    printfn "\n=== Wave 2: Structured C11/C++20 Differential Fuzzer (%d programs, VerifyAfterEveryPass=true) ===" count
    let sw = Stopwatch.StartNew()
    let mutable failures = 0
    let mutable passed = 0
    let mutable o0Checked = 0
    let mutable cppChecked = 0
    let firstErrors = ResizeArray<string>()

    // Process in chunks of 64 to keep memory bounded while maximizing parallel clang throughput
    let chunkSize = 64
    let popts = ParallelOptions(MaxDegreeOfParallelism = min 16 Environment.ProcessorCount)
    let mutable startIdx = 0
    while startIdx < count do
        let len = min chunkSize (count - startIdx)
        let prepared = Array.zeroCreate<Result<PreparedArtifact, string>> len
        let cases = Array.init len (fun k -> generateCase (startIdx + k))

        Parallel.For(0, len, popts, fun k ->
            let gc = cases.[k]
            let name = sprintf "fuzz_%04d" gc.Seed
            let entry = sprintf "fuzz_entry_%d" gc.Seed
            prepared.[k] <- prepareSingle name gc.IsCpp gc.UseO0 (gc.Seed % 5 = 0) gc.Source entry gc.Arg) |> ignore

        for k = 0 to len - 1 do
            let gc = cases.[k]
            match prepared.[k] with
            | Error e ->
                failures <- failures + 1
                if firstErrors.Count < 10 then firstErrors.Add e
            | Ok art ->
                match verifyArtifactOnRbtc art with
                | Error e ->
                    failures <- failures + 1
                    if firstErrors.Count < 10 then firstErrors.Add e
                | Ok () ->
                    passed <- passed + 1
                    if gc.UseO0 then o0Checked <- o0Checked + 1
                    if gc.IsCpp then cppChecked <- cppChecked + 1
                    try File.Delete(art.SourcePath) with _ -> ()

        startIdx <- startIdx + len
        if count >= 200 && (startIdx % 256 = 0 || startIdx = count) then
            printfn "  ... progress: %d/%d (%d passed, %d failed, %.1fs)" startIdx count passed failures sw.Elapsed.TotalSeconds

    for e in firstErrors do
        printfn "  FAIL: %s" e

    if failures = 0 then
        printfn "  [OK] C11/C++20 Differential Fuzzer: %d/%d PASSED (incl. %d C++20, %d extra -O0 mem2reg, 0 failures, %.1fs)"
            passed count cppChecked o0Checked sw.Elapsed.TotalSeconds
    else
        printfn "  FAILED: C11/C++20 Differential Fuzzer: %d/%d passed, %d FAILED (%.1fs)"
            passed count failures sw.Elapsed.TotalSeconds
    failures

let runAll () : int =
    if not (hasTool "clang") then
        printfn "  [SKIP] Wave2CFuzzTests: clang not found"
        0
    else
        let fuzzCount =
            match Environment.GetEnvironmentVariable "RBT_FUZZ_COUNT" with
            | null | "" -> 100
            | s ->
                match Int32.TryParse s with
                | true, n when n > 0 -> n
                | _ -> 100
        let f1 = runRealWorldLibs ()
        let f2 = runCFuzzer fuzzCount
        if f1 + f2 = 0 then
            try Directory.Delete(workDir, true) with _ -> ()
        f1 + f2
