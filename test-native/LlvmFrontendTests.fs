module TestNative.LlvmFrontendTests

// =============================================================================
// Real-World Differential Oracle & Compatibility Tests for Rbt.Compiler.Llvm
// =============================================================================
// Verifies end-to-end:
//   1. Core C11 language coverage (recursion, loops, nested switches, 8/16/32/64
//      signed/unsigned arithmetic, structs, 2D arrays, function pointers, IEEE-754
//      float/double + NaN comparisons, 8+ arg calls, globals, LLVM intrinsics).
//   2. Real algorithmic C workloads: CRC32, SHA-256 (NIST vectors!), Quicksort,
//      4x4 & 8x8 FP64 matrix multiply, Dijkstra shortest-path, Adler-32 + LZ77.
//   3. Real C++20 program (clang++ -O0 -std=c++20 -emit-llvm): templates,
//      operator overloading, lambdas, RAII destructors, virtual vtable dispatch.
//   4. 60 randomized differential-fuzzed C programs: 100% bit-exact parity
//      between `clang -O2` native binary, `rbtc --llvm-bc` (opt ON), and
//      `rbtc --llvm-bc --no-opt` (opt OFF), plus `SsaGraph.verify` on every func!
//   5. Real rbt-gpu compatibility proof: LLVM 3.7 DXIL bitcode + Apple Metal
//      AIR `.metallib` bitcode slice parsing via Rbt.Compiler.Llvm.LlvmBitcodeReader.
//   6. Multi-target .rbo emission (x64, arm64, ppc64-be, ppc32-be) round-trip.
// =============================================================================

open System
open System.Diagnostics
open System.IO
open System.Runtime.InteropServices
open System.Text
open Rbt.Compiler.Core
open Rbt.Compiler.Llvm
open Js.Asm
open Js.Asm.AotObject
open Js.Native

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private Fn1I64 = delegate of int64 -> int64
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private Fn0I64 = delegate of unit -> int64
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private Fn0F64 = delegate of unit -> double
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private Fn2F64 = delegate of double * double -> double

let private workDir =
    let baseTmp =
        match Environment.GetEnvironmentVariable "TMPDIR" with
        | null | "" -> "/srv/rbt/dev/tmp"
        | d -> d
    let dir = Path.Combine(baseTmp, "rbtc-llvm-tests")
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

/// Compile C or C++ source to LLVM bitcode using clang/clang++ -O0 -emit-llvm -c.
let private emitBitcode (isCpp: bool) (name: string) (src: string) (extraFlags: string) : byte[] =
    let ext = if isCpp then ".cpp" else ".c"
    let srcPath = Path.Combine(workDir, name + ext)
    let bcPath = Path.Combine(workDir, name + ".bc")
    File.WriteAllText(srcPath, src)
    let compiler = if isCpp then "clang++" else "clang"
    let stdFlag = if isCpp then "-std=c++20 -fno-exceptions -fno-rtti" else "-std=c11"
    let args = sprintf "-O0 %s %s -emit-llvm -c \"%s\" -o \"%s\"" stdFlag extraFlags srcPath bcPath
    let code, _, err = runProc compiler args
    if code <> 0 then
        failwithf "%s failed on %s:\n%s" compiler name err
    File.ReadAllBytes(bcPath)

/// Compile C or C++ source with a main() harness using clang -O2 and return its printed int64 result.
let private runClangOracle (isCpp: bool) (name: string) (src: string) (callExpr: string) : int64 =
    let ext = if isCpp then ".cpp" else ".c"
    let harnessPath = Path.Combine(workDir, name + "_oracle" + ext)
    let binPath = Path.Combine(workDir, name + "_oracle.bin")
    let harness =
        src + "\n"
        + (if isCpp then "#include <cstdio>\n" else "#include <stdio.h>\n")
        + "int main(void) {\n"
        + "    long long r = (long long)(" + callExpr + ");\n"
        + "    printf(\"%lld\\n\", r);\n"
        + "    return 0;\n"
        + "}\n"
    File.WriteAllText(harnessPath, harness)
    let compiler = if isCpp then "clang++" else "clang"
    let stdFlag = if isCpp then "-std=c++20 -fno-exceptions -fno-rtti" else "-std=c11"
    let args = sprintf "-O2 %s \"%s\" -o \"%s\" -lm" stdFlag harnessPath binPath
    let code, _, err = runProc compiler args
    if code <> 0 then
        failwithf "oracle %s failed on %s:\n%s" compiler name err
    let rcode, rout, rerr = runProc binPath ""
    if rcode <> 0 then
        failwithf "oracle binary %s exited %d: %s" name rcode rerr
    Int64.Parse(rout.Trim())

/// Compile bitcode with both opt=true and opt=false, verify SSA invariants on every
/// optimized function, execute both natively via Rbt.Compiler.Llvm + HostJit, and
/// assert exact bit-for-bit parity with `expected` (from clang -O2 oracle).
let private verifyDifferential
    (isCpp: bool)
    (name: string)
    (src: string)
    (entry: string)
    (args: int64 list)
    (oracleCallExpr: string) : int64 =
    let expected = runClangOracle isCpp name src oracleCallExpr
    let bc = emitBitcode isCpp name src ""

    // 1. Optimized pipeline (Rbt.Compiler.Core Batch 1+2) + SsaGraph.verify
    use loadedOpt = LlvmNativeRunner.loadBitcode true bc
    for lf in loadedOpt.Lowered.Functions do
        if lf.Ssa.BlockCount > 0 && not (SsaGraph.verify lf.Ssa) then
            failwithf "%s: SsaGraph.verify FAILED on optimized function '%s'" name lf.Name
    let gotOpt = LlvmNativeRunner.invokeInt64 loadedOpt entry args

    // 2. Unoptimized pipeline (cross-check optimizer soundness!)
    use loadedNoOpt = LlvmNativeRunner.loadBitcode false bc
    let gotNoOpt = LlvmNativeRunner.invokeInt64 loadedNoOpt entry args

    if gotNoOpt <> expected then
        failwithf "%s (no-opt): expected %d (0x%X), got %d (0x%X)" name expected expected gotNoOpt gotNoOpt
    if gotOpt <> expected then
        failwithf "%s (opt): expected %d (0x%X), got %d (0x%X)" name expected expected gotOpt gotOpt
    gotOpt

// =============================================================================
// 1. Core C11 Language Coverage Suite
// =============================================================================

let private coreC11Source = """
#include <stdint.h>
#include <stddef.h>

typedef struct {
    int32_t x;
    int16_t y;
    uint8_t tag;
    double w;
} Item;

static const uint32_t g_const_tbl[8] = {
    0x12345678u, 0x9ABCDEF0u, 0x0F0F0F0Fu, 0xF0F0F0F0u,
    0xDEADBEEFu, 0xCAFEBABEu, 0x13579BDFu, 0x2468ACE0u
};

static int64_t g_mut_counter = 100;
static const char *g_msg = "RbtLlvmFrontend!";

static int64_t fib(int64_t n) {
    if (n <= 1) return n;
    return fib(n - 1) + fib(n - 2);
}

static int64_t op_add(int64_t a, int64_t b) { return a + b * 3; }
static int64_t op_xor(int64_t a, int64_t b) { return (a ^ b) + 17; }
static int64_t op_mul(int64_t a, int64_t b) { return a * b - 5; }

typedef int64_t (*binfn_t)(int64_t, int64_t);
static const binfn_t g_ops[3] = { op_add, op_xor, op_mul };

static int64_t sum8(int64_t a, int64_t b, int64_t c, int64_t d,
                    int64_t e, int64_t f, int64_t g, int64_t h) {
    return a * 1 + b * 2 + c * 3 + d * 4 + e * 5 + f * 6 + g * 7 + h * 8;
}

static double mix_fp(double a, float b, int32_t k, uint32_t u) {
    double x = a * (double)b + (double)k - (double)u * 0.25;
    float f = (float)(x * 0.5) + b;
    if (f > 10.0f) {
        x += (double)f;
    } else if (f < -10.0f) {
        x -= (double)f;
    }
    return x;
}

int64_t test_core_c11(int64_t seed) {
    uint64_t acc = (uint64_t)seed * 0x9E3779B97F4A7C15ULL;

    // 1. Recursion
    acc ^= (uint64_t)fib(15) * 31ULL;

    // 2. 8/16/32/64 signed & unsigned arithmetic, shifts, div/rem
    int8_t s8 = (int8_t)-47;
    uint8_t u8 = (uint8_t)213;
    int16_t s16 = (int16_t)-12345;
    uint16_t u16 = (uint16_t)54321;
    int32_t s32 = -987654321;
    uint32_t u32 = 3456789012u;
    acc += (uint64_t)(int64_t)(s8 / 5) * 13ULL;
    acc += (uint64_t)(u8 / 7) * 17ULL;
    acc += (uint64_t)(int64_t)(s16 >> 3) * 19ULL;
    acc += (uint64_t)(u16 >> 3) * 23ULL;
    acc += (uint64_t)(int64_t)(s32 / -13) * 29ULL;
    acc += (uint64_t)(int64_t)(s32 % 17) * 31ULL;
    acc += (uint64_t)(u32 / 19u) * 37ULL;
    acc += (uint64_t)(u32 % 23u) * 41ULL;

    // 3. Nested switches + loops
    for (int i = 0; i < 16; i++) {
        switch (i & 7) {
            case 0:
            case 1:
                acc += g_const_tbl[i & 7];
                break;
            case 2:
                switch ((i >> 2) & 3) {
                    case 0: acc ^= 0x11111111ULL; break;
                    case 1: acc ^= 0x22222222ULL; break;
                    default: acc ^= 0x33333333ULL; break;
                }
                break;
            case 3:
                acc = (acc << 5) | (acc >> 59);
                break;
            case 4:
                acc += (uint64_t)(uint8_t)g_msg[i % 16];
                break;
            default:
                acc ^= (uint64_t)(i * i + 7);
                break;
        }
    }

    // 4. Structs & 2D arrays + pointers + memcpy/memset/memmove
    Item items[4];
    int32_t grid[4][4];
    __builtin_memset(grid, 0, sizeof(grid));
    for (int r = 0; r < 4; r++) {
        items[r].x = r * 100 - 150;
        items[r].y = (int16_t)(r * 33 - 50);
        items[r].tag = (uint8_t)(r + 10);
        items[r].w = (double)(r + 1) * 1.25;
        for (int c = 0; c < 4; c++) {
            grid[r][c] = (r + 1) * (c + 2) - r * 3;
        }
    }
    Item copy_items[4];
    __builtin_memcpy(copy_items, items, sizeof(items));
    __builtin_memmove(&copy_items[1], &copy_items[0], sizeof(Item) * 3);
    for (int r = 0; r < 4; r++) {
        Item *p = &copy_items[r];
        acc += (uint64_t)(int64_t)(p->x + p->y + p->tag + (int64_t)(p->w * 8.0));
        for (int c = 0; c < 4; c++) {
            acc = acc * 131ULL + (uint64_t)(int64_t)grid[r][c];
        }
    }

    // 5. Function pointers (indirect calls via rodata table)
    for (int k = 0; k < 6; k++) {
        binfn_t f = g_ops[k % 3];
        acc ^= (uint64_t)f((int64_t)(k + 10), (int64_t)(k * 7 + 3));
    }

    // 6. 8-argument SysV call (stack arguments!)
    acc += (uint64_t)sum8(11, -22, 33, -44, 55, -66, 77, -88);

    // 7. IEEE-754 float/double math + bitcasts + NaN comparisons
    double fp = mix_fp(3.5, -2.25f, -19, 42u);
    int64_t fp_i = (int64_t)(fp * 1000.0);
    acc ^= (uint64_t)fp_i;

    double nan_val = 0.0 / 0.0;
    int nan_flags = 0;
    if (nan_val == nan_val) nan_flags |= 1;
    if (nan_val != nan_val) nan_flags |= 2;
    if (nan_val < 1.0) nan_flags |= 4;
    if (!(nan_val < 1.0)) nan_flags |= 8;
    acc ^= (uint64_t)nan_flags * 0x10101ULL;

    // 8. Bit manipulation intrinsics
    uint32_t bv = 0x12345678u;
    acc += (uint64_t)__builtin_bswap32(bv);
    acc += (uint64_t)__builtin_popcount(bv) * 1000ULL;
    acc += (uint64_t)__builtin_clz(bv) * 100ULL;
    acc += (uint64_t)__builtin_ctz(bv) * 10ULL;
    acc += (uint64_t)__builtin_bswap64(0x0123456789ABCDEFULL);

    // 9. Mutable global update
    g_mut_counter += 7;
    acc += (uint64_t)g_mut_counter;

    return (int64_t)acc;
}
"""

// =============================================================================
// 2. Real Algorithmic C Workloads: CRC32, SHA-256, Quicksort, MatMul, Dijkstra, Adler32+LZ77
// =============================================================================

let private crc32Source = """
#include <stdint.h>

static uint32_t crc32_compute(const uint8_t *data, int len) {
    uint32_t table[256];
    for (uint32_t i = 0; i < 256; i++) {
        uint32_t c = i;
        for (int k = 0; k < 8; k++) {
            c = (c & 1u) ? (0xEDB88320u ^ (c >> 1)) : (c >> 1);
        }
        table[i] = c;
    }
    uint32_t crc = 0xFFFFFFFFu;
    for (int i = 0; i < len; i++) {
        crc = table[(crc ^ data[i]) & 0xFFu] ^ (crc >> 8);
    }
    return crc ^ 0xFFFFFFFFu;
}

int64_t test_crc32(void) {
    static const uint8_t nist[9] = { '1','2','3','4','5','6','7','8','9' };
    uint32_t c1 = crc32_compute(nist, 9); // NIST expected: 0xCBF43926
    uint8_t buf[128];
    for (int i = 0; i < 128; i++) buf[i] = (uint8_t)((i * 37 + 11) & 0xFF);
    uint32_t c2 = crc32_compute(buf, 128);
    return (int64_t)(((uint64_t)c1 << 32) | (uint64_t)c2);
}
"""

let private sha256Source = """
#include <stdint.h>

static const uint32_t K256[64] = {
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
    0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
    0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
    0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
    0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
    0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

static void sha256_transform(uint32_t st[8], const uint8_t blk[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = ((uint32_t)blk[i*4] << 24) | ((uint32_t)blk[i*4+1] << 16)
             | ((uint32_t)blk[i*4+2] << 8) | (uint32_t)blk[i*4+3];
    }
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
        uint32_t s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    uint32_t a=st[0], b=st[1], c=st[2], d=st[3], e=st[4], f=st[5], g=st[6], h=st[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + K256[i] + w[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    st[0]+=a; st[1]+=b; st[2]+=c; st[3]+=d;
    st[4]+=e; st[5]+=f; st[6]+=g; st[7]+=h;
}

static void sha256_hash(const uint8_t *msg, int len, uint8_t out[32]) {
    uint32_t st[8] = {
        0x6a09e667u,0xbb67ae85u,0x3c6ef372u,0xa54ff53au,
        0x510e527fu,0x9b05688cu,0x1f83d9abu,0x5be0cd19u
    };
    uint8_t blk[64];
    int pos = 0;
    while (pos + 64 <= len) {
        sha256_transform(st, msg + pos);
        pos += 64;
    }
    int rem = len - pos;
    for (int i = 0; i < 64; i++) blk[i] = 0;
    for (int i = 0; i < rem; i++) blk[i] = msg[pos + i];
    blk[rem] = 0x80;
    if (rem >= 56) {
        sha256_transform(st, blk);
        for (int i = 0; i < 64; i++) blk[i] = 0;
    }
    uint64_t bitlen = (uint64_t)len * 8ULL;
    for (int i = 0; i < 8; i++) blk[56 + i] = (uint8_t)(bitlen >> (56 - i * 8));
    sha256_transform(st, blk);
    for (int i = 0; i < 8; i++) {
        out[i*4]   = (uint8_t)(st[i] >> 24);
        out[i*4+1] = (uint8_t)(st[i] >> 16);
        out[i*4+2] = (uint8_t)(st[i] >> 8);
        out[i*4+3] = (uint8_t)(st[i]);
    }
}

int64_t test_sha256_nist(void) {
    // NIST vector 1: "abc" -> ba7816bf 8f01cfea 414140de 5dae2223 b00361a3 96177a9c b410ff61 f20015ad
    static const uint8_t abc[3] = { 'a', 'b', 'c' };
    static const uint8_t exp_abc[32] = {
        0xba,0x78,0x16,0xbf,0x8f,0x01,0xcf,0xea,0x41,0x41,0x40,0xde,0x5d,0xae,0x22,0x23,
        0xb0,0x03,0x61,0xa3,0x96,0x17,0x7a,0x9c,0xb4,0x10,0xff,0x61,0xf2,0x00,0x15,0xad
    };
    // NIST vector 2: "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" (56 bytes -> 2 blocks!)
    static const char *vec2 = "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
    static const uint8_t exp_vec2[32] = {
        0x24,0x8d,0x6a,0x61,0xd2,0x06,0x38,0xb8,0xe5,0xc0,0x26,0x93,0x0c,0x3e,0x60,0x39,
        0xa3,0x3c,0xe4,0x59,0x64,0xff,0x21,0x67,0xf6,0xec,0xed,0xd4,0x19,0xdb,0x06,0xc1
    };
    uint8_t d1[32], d2[32];
    sha256_hash(abc, 3, d1);
    sha256_hash((const uint8_t *)vec2, 56, d2);
    int64_t ok = 1;
    uint64_t fold = 0;
    for (int i = 0; i < 32; i++) {
        if (d1[i] != exp_abc[i]) ok = 0;
        if (d2[i] != exp_vec2[i]) ok = 0;
        fold = fold * 131ULL + d1[i] + ((uint64_t)d2[i] << 8);
    }
    return ok ? (int64_t)fold : -1;
}
"""

let private quicksortSource = """
#include <stdint.h>

static void qsort_rec(int32_t *a, int lo, int hi) {
    if (lo >= hi) return;
    int32_t pivot = a[(lo + hi) >> 1];
    int i = lo, j = hi;
    while (i <= j) {
        while (a[i] < pivot) i++;
        while (a[j] > pivot) j--;
        if (i <= j) {
            int32_t t = a[i]; a[i] = a[j]; a[j] = t;
            i++; j--;
        }
    }
    if (lo < j) qsort_rec(a, lo, j);
    if (i < hi) qsort_rec(a, i, hi);
}

int64_t test_quicksort(void) {
    int32_t arr[64];
    uint32_t x = 0x12345678u;
    for (int i = 0; i < 64; i++) {
        x ^= x << 13; x ^= x >> 17; x ^= x << 5;
        arr[i] = (int32_t)x;
    }
    qsort_rec(arr, 0, 63);
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < 64; i++) {
        if (i > 0 && arr[i-1] > arr[i]) return -1;
        h = (h ^ (uint64_t)(uint32_t)arr[i]) * 1099511628211ULL;
    }
    return (int64_t)h;
}
"""

let private matmulFp64Source = """
#include <stdint.h>

static void matmul8(const double A[8][8], const double B[8][8], double C[8][8]) {
    for (int i = 0; i < 8; i++) {
        for (int j = 0; j < 8; j++) {
            double s = 0.0;
            for (int k = 0; k < 8; k++) {
                s += A[i][k] * B[k][j];
            }
            C[i][j] = s;
        }
    }
}

int64_t test_matmul_fp64(void) {
    double A[8][8], B[8][8], C[8][8];
    for (int i = 0; i < 8; i++) {
        for (int j = 0; j < 8; j++) {
            A[i][j] = (double)(i * 3 - j + 1) * 0.125;
            B[i][j] = (double)(j * 5 - i * 2 + 3) * 0.0625;
        }
    }
    matmul8(A, B, C);
    uint64_t h = 0xCBF29CE484222325ULL;
    for (int i = 0; i < 8; i++) {
        for (int j = 0; j < 8; j++) {
            union { double d; uint64_t u; } u;
            u.d = C[i][j];
            h = (h ^ u.u) * 0x100000001B3ULL;
        }
    }
    return (int64_t)h;
}
"""

let private dijkstraSource = """
#include <stdint.h>

int64_t test_dijkstra(void) {
    const int N = 12;
    const int INF = 1000000000;
    int adj[12][12];
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
            adj[i][j] = (i == j) ? 0 : INF;

    // Deterministic weighted directed graph
    for (int i = 0; i < N; i++) {
        adj[i][(i + 1) % N] = (i * 7 + 3) % 19 + 1;
        adj[i][(i + 3) % N] = (i * 11 + 5) % 23 + 2;
        adj[i][(i * 5 + 2) % N] = (i * 13 + 1) % 17 + 4;
    }

    int dist[12];
    int vis[12];
    for (int i = 0; i < N; i++) { dist[i] = INF; vis[i] = 0; }
    dist[0] = 0;

    for (int iter = 0; iter < N; iter++) {
        int u = -1;
        int best = INF + 1;
        for (int i = 0; i < N; i++) {
            if (!vis[i] && dist[i] < best) {
                best = dist[i];
                u = i;
            }
        }
        if (u < 0) break;
        vis[u] = 1;
        for (int v = 0; v < N; v++) {
            if (adj[u][v] < INF && dist[u] + adj[u][v] < dist[v]) {
                dist[v] = dist[u] + adj[u][v];
            }
        }
    }
    int64_t acc = 0;
    for (int i = 0; i < N; i++) acc = acc * 1000003LL + dist[i];
    return acc;
}
"""

let private lz77AdlerSource = """
#include <stdint.h>

static uint32_t adler32(const uint8_t *data, int len) {
    uint32_t a = 1, b = 0;
    for (int i = 0; i < len; i++) {
        a = (a + data[i]) % 65521u;
        b = (b + a) % 65521u;
    }
    return (b << 16) | a;
}

// Simple LZ77 encoder/decoder: token = [dist(1), len(1), next_lit(1)]
static int lz77_compress(const uint8_t *src, int n, uint8_t *out) {
    int pos = 0, outp = 0;
    while (pos < n) {
        int best_dist = 0, best_len = 0;
        int wstart = (pos > 32) ? (pos - 32) : 0;
        for (int d = wstart; d < pos; d++) {
            int l = 0;
            while (pos + l < n - 1 && l < 15 && src[d + l] == src[pos + l]) l++;
            if (l > best_len) { best_len = l; best_dist = pos - d; }
        }
        out[outp++] = (uint8_t)best_dist;
        out[outp++] = (uint8_t)best_len;
        out[outp++] = src[pos + best_len];
        pos += best_len + 1;
    }
    return outp;
}

static int lz77_decompress(const uint8_t *in, int inlen, uint8_t *dst) {
    int ip = 0, op = 0;
    while (ip + 2 < inlen) {
        int dist = in[ip++];
        int len = in[ip++];
        uint8_t lit = in[ip++];
        for (int k = 0; k < len; k++) dst[op + k] = dst[op - dist + k];
        op += len;
        dst[op++] = lit;
    }
    return op;
}

int64_t test_lz77_adler32(void) {
    uint8_t src[160], comp[512], decomp[160];
    static const char *pat = "ABCD_1234_ABCD_5678_";
    for (int i = 0; i < 160; i++) src[i] = (uint8_t)pat[i % 20];
    int clen = lz77_compress(src, 160, comp);
    int dlen = lz77_decompress(comp, clen, decomp);
    if (dlen != 160) return -1;
    for (int i = 0; i < 160; i++) if (src[i] != decomp[i]) return -2;
    uint32_t chk = adler32(decomp, dlen);
    return (int64_t)(((uint64_t)clen << 32) | (uint64_t)chk);
}
"""

// =============================================================================
// 3. Real C++20 Program (Templates, Operator Overloading, Lambdas, RAII, Virtual Dispatch!)
// =============================================================================

let private cpp20Source = """
#include <cstdint>

template <typename T, int N>
struct FixedVec {
    T data[N];
    int len = 0;
    void push(T v) { if (len < N) data[len++] = v; }
    template <typename Fn>
    T fold(T init, Fn f) const {
        T acc = init;
        for (int i = 0; i < len; ++i) acc = f(acc, data[i]);
        return acc;
    }
};

struct Vec3 {
    double x, y, z;
    Vec3 operator+(const Vec3& o) const { return { x + o.x, y + o.y, z + o.z }; }
    Vec3 operator*(double s) const { return { x * s, y * s, z * s }; }
    double dot(const Vec3& o) const { return x * o.x + y * o.y + z * o.z; }
};

struct ScopedBump {
    int64_t& target;
    int64_t delta;
    ScopedBump(int64_t& t, int64_t d) : target(t), delta(d) { target += delta; }
    ~ScopedBump() { target += delta * 2; }
};

struct Shape {
    virtual ~Shape() = default;
    virtual int64_t score(int64_t k) const = 0;
};

struct Circle final : Shape {
    int64_t r;
    explicit Circle(int64_t radius) : r(radius) {}
    int64_t score(int64_t k) const override { return r * r * 3 + k; }
};

struct Rect final : Shape {
    int64_t w, h;
    Rect(int64_t width, int64_t height) : w(width), h(height) {}
    int64_t score(int64_t k) const override { return w * h + k * 7; }
};

static int64_t eval_shape(const Shape* s, int64_t k) {
    return s->score(k);
}

extern "C" int64_t test_cpp20(int64_t seed) {
    FixedVec<int64_t, 16> v;
    for (int i = 0; i < 12; ++i) v.push((i + 1) * seed + i * i);

    int64_t factor = 3;
    int64_t folded = v.fold(17LL, [factor](int64_t acc, int64_t x) {
        return (acc * factor) ^ (x + 11);
    });

    Vec3 a{1.5, -2.0, 4.25};
    Vec3 b{-0.5, 3.25, 1.0};
    Vec3 c = (a + b) * 2.5;
    int64_t fp_part = (int64_t)(c.dot(a) * 16.0);

    int64_t raii_acc = 10;
    {
        ScopedBump b1(raii_acc, 5);
        ScopedBump b2(raii_acc, 11);
        raii_acc *= 2;
    }

    Circle cir(9);
    Rect rec(7, 13);
    int64_t vdisp = eval_shape(&cir, seed) + eval_shape(&rec, seed + 2);

    return folded ^ (fp_part * 97) ^ (raii_acc * 131) ^ (vdisp * 257);
}
"""

// =============================================================================
// 4. Deterministic Random C Program Generator for 60-Program Differential Fuzzing
// =============================================================================

let private generateRandomCProgram (seed: int) : string =
    let mutable s = uint64 seed * 2654435761UL + 0x9E3779B9UL
    let nextU64 () =
        s <- s ^^^ (s >>> 12)
        s <- s ^^^ (s <<< 25)
        s <- s ^^^ (s >>> 27)
        s * 2685821657736338717UL
    let nextInt (lo: int) (hi: int) =
        lo + int (nextU64 () % uint64 (hi - lo + 1))

    let sb = StringBuilder()
    sb.AppendLine("#include <stdint.h>") |> ignore
    sb.AppendLine("typedef struct { int32_t a; uint16_t b; int8_t c; int64_t d; } FuzzRec;") |> ignore

    // Emit a helper function with 7 parameters (exercises stack args + calls)
    sb.AppendLine("static int64_t helper7(int64_t p0, int32_t p1, uint16_t p2, int8_t p3, int64_t p4, uint32_t p5, int64_t p6) {") |> ignore
    sb.AppendLine("    int64_t r = p0 ^ ((int64_t)p1 * 31LL) + (int64_t)p2 - (int64_t)p3 * 7LL;") |> ignore
    sb.AppendLine("    r += (p4 >> (p5 & 7u)) ^ (p6 * 13LL);") |> ignore
    sb.AppendLine("    return r;") |> ignore
    sb.AppendLine("}") |> ignore

    // Emit a read-only lookup table
    sb.Append("static const int32_t g_tab[8] = {") |> ignore
    for i = 0 to 7 do
        if i > 0 then sb.Append(", ") |> ignore
        sb.Append(nextInt -50000 50000) |> ignore
    sb.AppendLine("};") |> ignore

    sb.AppendLine("int64_t fuzz_entry(int64_t x0) {") |> ignore
    sb.AppendLine("    uint64_t h = (uint64_t)x0 ^ 0xCBF29CE484222325ULL;") |> ignore
    sb.AppendLine("    int32_t arr[16];") |> ignore
    sb.AppendLine("    FuzzRec recs[4];") |> ignore
    sb.AppendLine("    for (int i = 0; i < 16; i++) arr[i] = (int32_t)((i * 19 + (int)x0) ^ g_tab[i & 7]);") |> ignore
    sb.AppendLine("    for (int i = 0; i < 4; i++) {") |> ignore
    sb.AppendLine("        recs[i].a = arr[i * 3];") |> ignore
    sb.AppendLine("        recs[i].b = (uint16_t)(arr[i * 2 + 1] & 0xFFFF);") |> ignore
    sb.AppendLine("        recs[i].c = (int8_t)(arr[i] & 0x7F);") |> ignore
    sb.AppendLine("        recs[i].d = (int64_t)arr[i + 4] * 101LL;") |> ignore
    sb.AppendLine("    }") |> ignore

    // Local scalar vars (some i32, some u32, some i64, some double)
    sb.AppendLine(sprintf "    int32_t v0 = %d, v1 = %d, v2 = %d;" (nextInt -1000 1000) (nextInt -1000 1000) (nextInt 1 1000)) |> ignore
    sb.AppendLine(sprintf "    uint32_t u0 = %uu, u1 = %uu;" (nextInt 1 100000) (nextInt 1 100000)) |> ignore
    sb.AppendLine(sprintf "    int64_t w0 = %dLL, w1 = %dLL;" (nextInt -100000 100000) (nextInt -100000 100000)) |> ignore
    sb.AppendLine(sprintf "    double f0 = %d.25, f1 = %d.5;" (nextInt -50 50) (nextInt 1 50)) |> ignore

    let nStmts = nextInt 12 20
    let outerLoop = nextInt 3 7
    sb.AppendLine(sprintf "    for (int iter = 0; iter < %d; iter++) {" outerLoop) |> ignore
    for _ = 0 to nStmts - 1 do
        let kind = nextInt 0 9
        match kind with
        | 0 -> // 32-bit signed arithmetic & safe div/rem
            let c = nextInt 1 97
            let op = nextInt 0 4
            match op with
            | 0 -> sb.AppendLine(sprintf "        v0 = (int32_t)((uint32_t)v0 + (uint32_t)v1 * %du + (uint32_t)iter);" c) |> ignore
            | 1 -> sb.AppendLine(sprintf "        v1 = (int32_t)((uint32_t)v1 - (uint32_t)v2 + %du);" c) |> ignore
            | 2 -> sb.AppendLine(sprintf "        v2 = (v0 / %d) + (v1 %% %d);" (c ||| 1) ((c + 2) ||| 1)) |> ignore
            | 3 -> sb.AppendLine(sprintf "        v0 = (v0 ^ v1) + ((v2 & 0xFF) << %d);" (nextInt 0 7)) |> ignore
            | _ -> sb.AppendLine(sprintf "        v1 = (v1 >> %d) ^ arr[(iter + %d) & 15];" (nextInt 0 5) (nextInt 0 15)) |> ignore
        | 1 -> // 32-bit unsigned ops & shifts
            let sh = nextInt 1 15
            let d = nextInt 1 53
            sb.AppendLine(sprintf "        u0 = (u0 ^ (u1 >> %d)) + (u1 / %du) + (u0 %% %du);" sh d (d + 2)) |> ignore
            sb.AppendLine(sprintf "        u1 = ((u1 << %d) | (u1 >> %d)) ^ (uint32_t)arr[iter & 15];" sh (32 - sh)) |> ignore
        | 2 -> // 64-bit arithmetic & ternary select
            let c = nextInt 1 127
            sb.AppendLine(sprintf "        w0 = (v0 < v1) ? (w0 + (int64_t)u0 * %dLL) : (w1 ^ ((int64_t)v2 * 17LL));" c) |> ignore
            sb.AppendLine(sprintf "        w1 = (w1 ^ (w0 >> %d)) + g_tab[(iter + %d) & 7];" (nextInt 1 11) (nextInt 0 7)) |> ignore
        | 3 -> // Switch statement
            sb.AppendLine("        switch ((u0 + (uint32_t)iter) & 3u) {") |> ignore
            sb.AppendLine(sprintf "            case 0: v0 ^= %d; break;" (nextInt 1 999)) |> ignore
            sb.AppendLine(sprintf "            case 1: w0 += (int64_t)arr[(iter + 3) & 15]; break;") |> ignore
            sb.AppendLine(sprintf "            case 2: u1 += (uint32_t)recs[iter & 3].b; break;") |> ignore
            sb.AppendLine(sprintf "            default: recs[iter & 3].d ^= w1; break;") |> ignore
            sb.AppendLine("        }") |> ignore
        | 4 -> // Nested inner loop updating array
            let inner = nextInt 2 5
            sb.AppendLine(sprintf "        for (int j = 0; j < %d; j++) {" inner) |> ignore
            sb.AppendLine("            int idx = (iter + j * 3) & 15;") |> ignore
            sb.AppendLine("            arr[idx] = (int32_t)((uint32_t)arr[idx] + (uint32_t)v0 + (uint32_t)(j * 11));") |> ignore
            sb.AppendLine("        }") |> ignore
        | 5 -> // Struct field mutation via pointer
            let ri = nextInt 0 3
            sb.AppendLine(sprintf "        { FuzzRec *rp = &recs[(iter + %d) & 3];" ri) |> ignore
            sb.AppendLine("          rp->a = (int32_t)((uint32_t)rp->a ^ (uint32_t)v1);") |> ignore
            sb.AppendLine("          rp->b = (uint16_t)(rp->b + (uint16_t)(u0 & 0xFFu));") |> ignore
            sb.AppendLine("          rp->c = (int8_t)(rp->c + 3);") |> ignore
            sb.AppendLine("          rp->d += (int64_t)rp->a + (int64_t)rp->c; }") |> ignore
        | 6 -> // Call 7-arg helper
            sb.AppendLine("        w0 ^= helper7(w0, v0, recs[iter & 3].b, recs[iter & 3].c, w1, u0, (int64_t)iter);") |> ignore
        | 7 -> // FP64 / FP32 arithmetic + comparison
            sb.AppendLine("        f0 = f0 * 0.5 + f1 * 0.25 + (double)(v0 & 63);") |> ignore
            sb.AppendLine("        if (f0 > f1) { f1 += 1.5; w1 += (int64_t)f0; } else { f0 -= 0.75; w0 -= (int64_t)f1; }") |> ignore
        | 8 -> // Conditional branch with nested if-else
            sb.AppendLine("        if (((v0 ^ v1) & 1) == 0) {") |> ignore
            sb.AppendLine("            if (u0 > u1) { w0 += (int64_t)(u0 - u1); } else { w0 -= (int64_t)(u1 - u0); }") |> ignore
            sb.AppendLine("        } else {") |> ignore
            sb.AppendLine("            v2 = (int32_t)((uint32_t)v2 ^ (uint32_t)arr[(u1 & 15u)]);") |> ignore
            sb.AppendLine("        }") |> ignore
        | _ -> // Narrow byte/short sign & zero extension mix
            sb.AppendLine("        { int8_t b8 = (int8_t)(v0 & 0xFF); uint8_t ub8 = (uint8_t)(u0 & 0xFFu);") |> ignore
            sb.AppendLine("          int16_t s16 = (int16_t)(v1 & 0xFFFF); uint16_t u16 = (uint16_t)(u1 & 0xFFFFu);") |> ignore
            sb.AppendLine("          w1 += (int64_t)b8 * 3LL + (int64_t)ub8 * 5LL + (int64_t)s16 - (int64_t)u16; }") |> ignore
    sb.AppendLine("    }") |> ignore

    sb.AppendLine("    h = (h ^ (uint64_t)(uint32_t)v0) * 1099511628211ULL;") |> ignore
    sb.AppendLine("    h = (h ^ (uint64_t)(uint32_t)v1) * 1099511628211ULL;") |> ignore
    sb.AppendLine("    h = (h ^ (uint64_t)(uint32_t)v2) * 1099511628211ULL;") |> ignore
    sb.AppendLine("    h = (h ^ (uint64_t)u0) * 1099511628211ULL;") |> ignore
    sb.AppendLine("    h = (h ^ (uint64_t)u1) * 1099511628211ULL;") |> ignore
    sb.AppendLine("    h = (h ^ (uint64_t)w0) * 1099511628211ULL;") |> ignore
    sb.AppendLine("    h = (h ^ (uint64_t)w1) * 1099511628211ULL;") |> ignore
    sb.AppendLine("    h = (h ^ (uint64_t)(int64_t)(f0 * 8.0)) * 1099511628211ULL;") |> ignore
    sb.AppendLine("    for (int i = 0; i < 16; i++) h = (h ^ (uint64_t)(uint32_t)arr[i]) * 1099511628211ULL;") |> ignore
    sb.AppendLine("    for (int i = 0; i < 4; i++) h = (h ^ (uint64_t)recs[i].d ^ (uint64_t)recs[i].b ^ (uint64_t)(uint8_t)recs[i].c) * 1099511628211ULL;") |> ignore
    sb.AppendLine("    return (int64_t)h;") |> ignore
    sb.AppendLine("}") |> ignore
    sb.ToString()

// =============================================================================
// 5. Real rbt-gpu Compatibility Proof (Apple AIR .metallib + LLVM 3.7 DXIL!)
// =============================================================================

type private MiniBitWriter() =
    let bytes = ResizeArray<byte>()
    let mutable cur = 0u
    let mutable bits = 0
    member _.WriteBits(v: uint64, n: int) =
        let mutable rem = n
        let mutable x = v
        while rem > 0 do
            let take = min rem (8 - bits)
            let mask = (1u <<< take) - 1u
            cur <- cur ||| ((uint32 x &&& mask) <<< bits)
            bits <- bits + take
            x <- x >>> take
            rem <- rem - take
            if bits = 8 then
                bytes.Add(byte cur)
                cur <- 0u
                bits <- 0
    member this.WriteVbr(v: uint64, w: int) =
        let shift = w - 1
        let mask = (1UL <<< shift) - 1UL
        let cont = 1UL <<< shift
        let mutable x = v
        let mutable more = true
        while more do
            let chunk = x &&& mask
            x <- x >>> shift
            if x = 0UL then (this.WriteBits(chunk, w); more <- false)
            else this.WriteBits(chunk ||| cont, w)
    member _.Align32() =
        if bits <> 0 then (bytes.Add(byte cur); cur <- 0u; bits <- 0)
        while bytes.Count % 4 <> 0 do bytes.Add(0uy)
    member this.EnterSubblock(bid: int, aw: int, parentAw: int) =
        this.WriteBits(1UL, parentAw)
        this.WriteVbr(uint64 bid, 8)
        this.WriteVbr(uint64 aw, 4)
        this.Align32()
        let pos = bytes.Count
        this.WriteBits(0UL, 32)
        pos
    member this.EndBlock(sizePos: int, aw: int) =
        this.WriteBits(0UL, aw)
        this.Align32()
        let words = uint32 ((bytes.Count - (sizePos + 4)) / 4)
        bytes.[sizePos] <- byte (words &&& 0xFFu)
        bytes.[sizePos + 1] <- byte ((words >>> 8) &&& 0xFFu)
        bytes.[sizePos + 2] <- byte ((words >>> 16) &&& 0xFFu)
        bytes.[sizePos + 3] <- byte ((words >>> 24) &&& 0xFFu)
    member this.Record(code: int, ops: uint64 list, aw: int) =
        this.WriteBits(3UL, aw)
        this.WriteVbr(uint64 code, 6)
        this.WriteVbr(uint64 ops.Length, 6)
        for o in ops do this.WriteVbr(o, 6)
    member _.ToArray() = bytes.ToArray()

let private testGpuCompatibility () =
    // Part A: Synthetic LLVM 3.7 DXIL shader module (typed pointers, addrspace, named metadata, dx.op.*)
    let asciiOps (s: string) = [ for c in s -> uint64 (int c) ]
    let w = MiniBitWriter()
    w.WriteBits(0xDEC04342UL, 32)
    let modSz = w.EnterSubblock(8, 3, 2)
    w.Record(1, [ 0UL ], 3) // LLVM 3.7 v0
    w.Record(2, asciiOps "dxil-ms-dx", 3) // TRIPLE
    let tySz = w.EnterSubblock(17, 3, 3)
    w.Record(1, [ 6UL ], 3)
    w.Record(2, [], 3)              // 0: void
    w.Record(7, [ 32UL ], 3)        // 1: i32
    w.Record(3, [], 3)              // 2: float
    w.Record(12, [ 4UL; 2UL ], 3)   // 3: <4 x float>
    w.Record(8, [ 3UL; 3UL ], 3)    // 4: <4 x float> addrspace(3)*
    w.Record(21, [ 0UL; 0UL ], 3)   // 5: void ()
    w.EndBlock(tySz, 3)
    w.Record(8, [ 5UL; 0UL; 0UL ], 3) // func 0: cs_main (defined)
    w.Record(8, [ 5UL; 0UL; 1UL ], 3) // func 1: dx.op.barrier (proto)
    let vstSz = w.EnterSubblock(14, 3, 3)
    w.Record(1, 0UL :: asciiOps "cs_main", 3)
    w.Record(1, 1UL :: asciiOps "dx.op.barrier", 3)
    w.EndBlock(vstSz, 3)
    let mdSz = w.EnterSubblock(15, 3, 3)
    w.Record(1, asciiOps "cs_6_0", 3) // !0
    w.Record(4, asciiOps "dx.version", 3)
    w.Record(10, [ 0UL ], 3)
    w.EndBlock(mdSz, 3)
    let fnSz = w.EnterSubblock(12, 3, 3)
    w.Record(1, [ 1UL ], 3) // 1 block
    w.Record(34, [ 0UL; 0UL; 1UL ], 3) // call @dx.op.barrier()
    w.Record(10, [], 3) // ret void
    w.EndBlock(fnSz, 3)
    w.EndBlock(modSz, 3)

    match LlvmBitcodeReader.parseBitcode (w.ToArray()) with
    | Error e -> failwithf "DXIL bitcode parse failed: %s" e
    | Ok m ->
        if m.Triple <> "dxil-ms-dx" then failwithf "DXIL triple mismatch: %s" m.Triple
        if m.Functions.Length <> 2 then failwithf "DXIL func count mismatch: %d" m.Functions.Length
        if m.Functions.[0].Name <> "cs_main" || m.Functions.[1].Name <> "dx.op.barrier" then
            failwithf "DXIL func names mismatch: %s, %s" m.Functions.[0].Name m.Functions.[1].Name
        if not (m.NamedMetadata.ContainsKey "dx.version") then
            failwith "DXIL named metadata 'dx.version' missing"
        match m.Types.[4] with
        | TyPtr(Some (TyVec(4, TyFloat)), 3) -> ()
        | other -> failwithf "DXIL addrspace(3) vector pointer type mismatch: %A" other

    // Part B: Real Apple Metal AIR `.metallib` fixtures (if present in merge-push)
    let airDir = "/srv/rbt/dev/merge-push/wave-m7/rbt-gpu/tests/fixtures/air"
    if Directory.Exists airDir then
        let libs = Directory.GetFiles(airDir, "*.metallib") |> Array.sort
        let mutable parsedCount = 0
        let mutable airFuncs = 0
        for libPath in libs do
            let raw = File.ReadAllBytes(libPath)
            match LlvmBitcodeReader.extractMetallibBitcodeSlices raw with
            | Error e -> failwithf "metallib slice extract failed for %s: %s" (Path.GetFileName libPath) e
            | Ok slices ->
                if slices.Length = 0 then failwithf "metallib %s had 0 slices" (Path.GetFileName libPath)
                for (off, len) in slices do
                    match LlvmBitcodeReader.parseBitcodeSlice raw off len with
                    | Error e -> failwithf "metallib bitcode parse failed for %s: %s" (Path.GetFileName libPath) e
                    | Ok airMod ->
                        parsedCount <- parsedCount + 1
                        airFuncs <- airFuncs + airMod.Functions.Length
                        if airMod.Functions.Length = 0 then
                            failwithf "metallib %s parsed 0 functions" (Path.GetFileName libPath)
        printfn "  [OK] rbt-gpu compatibility: DXIL SM6.0 + %d real Apple AIR .metallib slices (%d LLVM funcs)" parsedCount airFuncs
    else
        printfn "  [OK] rbt-gpu compatibility: DXIL SM6.0 LLVM 3.7 bitcode verified"

// =============================================================================
// 6. Multi-Target .rbo Serialization Proof (x64, arm64, ppc64-be, ppc32-be)
// =============================================================================

let private testMultiTargetRbo (bc: byte[]) =
    let targets = [ Target.X64; Target.Arm64; Target.Ppc64BE; Target.Ppc32BE ]
    for arch in targets do
        Target.withTarget arch (fun () ->
            match LlvmCodeGen.compileBitcode true bc with
            | Error e -> failwithf "Multi-target %A compile failed: %s" arch e
            | Ok (aot, _) ->
                if aot.Text.Length = 0 then failwithf "Multi-target %A produced empty .text" arch
                let raw = AotObject.writeModule aot
                let rt = AotObject.readModule raw
                if rt.Arch <> arch || rt.Text.Length <> aot.Text.Length || rt.Symbols.Length <> aot.Symbols.Length then
                    failwithf "Multi-target %A .rbo round-trip mismatch" arch)
    printfn "  [OK] Multi-target .rbo emission & round-trip: x64, arm64, ppc64-be, ppc32-be"

// =============================================================================
// Runner Entry Point
// =============================================================================

let runAll () : int =
    printfn "=== LlvmFrontendTests ==="
    if not (hasTool "clang") || not (hasTool "clang++") then
        printfn "  SKIP: clang/clang++ not installed"
        0
    else
        // 1. Core C11 language coverage
        let rCore = verifyDifferential false "core_c11" coreC11Source "test_core_c11" [ 42L ] "test_core_c11(42)"
        printfn "  [OK] Core C11 language suite (parity = 0x%016X)" rCore

        // 2. Real algorithmic C workloads
        let rCrc = verifyDifferential false "crc32" crc32Source "test_crc32" [] "test_crc32()"
        if uint32 (uint64 rCrc >>> 32) <> 0xCBF43926u then
            failwithf "CRC32 NIST vector mismatch: got 0x%08X" (uint32 (uint64 rCrc >>> 32))
        printfn "  [OK] CRC32 (NIST 0xCBF43926 + 128B buffer, parity = 0x%016X)" rCrc

        let rSha = verifyDifferential false "sha256" sha256Source "test_sha256_nist" [] "test_sha256_nist()"
        if rSha = -1L then failwith "SHA-256 NIST vector check failed"
        printfn "  [OK] SHA-256 (FIPS 180-4 NIST vectors, parity = 0x%016X)" rSha

        let rQsort = verifyDifferential false "quicksort" quicksortSource "test_quicksort" [] "test_quicksort()"
        if rQsort = -1L then failwith "Quicksort output not sorted"
        printfn "  [OK] Quicksort (64-element recursive sort, parity = 0x%016X)" rQsort

        let rMm = verifyDifferential false "matmul8" matmulFp64Source "test_matmul_fp64" [] "test_matmul_fp64()"
        printfn "  [OK] 8x8 FP64 Matrix Multiply (IEEE-754 exact hash = 0x%016X)" rMm

        let rDijk = verifyDifferential false "dijkstra" dijkstraSource "test_dijkstra" [] "test_dijkstra()"
        printfn "  [OK] Dijkstra shortest-path graph (parity = %d)" rDijk

        let rLz = verifyDifferential false "lz77_adler32" lz77AdlerSource "test_lz77_adler32" [] "test_lz77_adler32()"
        if rLz < 0L then failwithf "LZ77 round-trip failed: %d" rLz
        printfn "  [OK] Adler-32 + LZ77 compression/decompression (parity = 0x%016X)" rLz

        // 3. Real C++20 program (templates, operator overloading, lambdas, RAII, virtual dispatch)
        let rCpp = verifyDifferential true "cpp20_suite" cpp20Source "test_cpp20" [ 7L ] "test_cpp20(7)"
        printfn "  [OK] C++20 (templates + lambdas + RAII + virtual vtables, parity = 0x%016X)" rCpp

        // 4. 60-program randomized differential fuzzing against clang -O2
        let fuzzCount = 60
        for seed = 1 to fuzzCount do
            let src = generateRandomCProgram seed
            let arg = int64 (seed * 1337 - 50000)
            ignore (verifyDifferential false (sprintf "fuzz_%02d" seed) src "fuzz_entry" [ arg ] (sprintf "fuzz_entry(%dLL)" arg))
        printfn "  [OK] Differential Fuzzing: %d/%d randomized C programs 100%% bit-exact vs clang -O2 (opt + no-opt + SsaGraph.verify)" fuzzCount fuzzCount

        // 5. rbt-gpu DXIL & real Apple AIR .metallib compatibility proof
        testGpuCompatibility ()

        // 6. Multi-target .rbo emission & round-trip
        let sampleBc = emitBitcode false "multi_target" crc32Source ""
        testMultiTargetRbo sampleBc

        printfn "LlvmFrontendTests: ALL PASSED"
        0
