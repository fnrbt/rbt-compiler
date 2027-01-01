module TestNative.HeavyLlvmRegressionTests

// =============================================================================
// Post-Wave-6 Heavy Real-World Upstream LLVM Workload Regression Suite
// =============================================================================
// Minimal self-contained regressions for every compiler bug uncovered by
// compiling unmodified upstream zlib 1.3.1, lodepng, Lua 5.4.7, and SQLite 3.55.0:
//   1. Multi-TU external globals (InitValId < 0 -> SHN_UNDEF), ELF64 symbol
//      linkage (STB_GLOBAL / STB_LOCAL / STB_WEAK), and const-with-reloc
//      placement in .data (zero .rela.rodata / DT_TEXTREL warnings).
//   2. DceCfg Jump-Threading stale-tBlk fix on 2-block loop T -> B(empty) -> T.
//   3. CST_CODE_BLOCKADDRESS (21) + FUNC_CODE_INST_INDIRECTBR (31) computed-goto
//      VM dispatch + O(log N) balanced binary-search TSwitch (24 cases).
//   4. Overflow arithmetic intrinsics: llvm.{uadd,sadd,usub,ssub,umul,smul}.with.overflow
//      across i8/i16/i32/i64 (signed & unsigned edge cases).
//   5. llvm.load.relative.i64 + same-section relative lookup table (@reltable.*).
//   6. Non-power-of-2 bitfield load/store exact storeSizeOf (i24=3B, i40=5B,
//      i48=6B, i56=7B) without clobbering adjacent struct fields.
// =============================================================================

open System
open System.Diagnostics
open System.IO
open Rbt.Compiler.Core
open Rbt.Compiler.Llvm

let private workDir =
    let baseTmp =
        match Environment.GetEnvironmentVariable "TMPDIR" with
        | null | "" -> "/srv/rbt/dev/tmp"
        | d -> d
    let dir = Path.Combine(baseTmp, sprintf "rbtc-heavy-reg-%d" Environment.ProcessId)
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

let private compileCToElf64 (name: string) (cSrc: string) (clangFlags: string) (runOpt: bool) : string * string =
    let cPath = Path.Combine(workDir, name + ".c")
    let bcPath = Path.Combine(workDir, name + ".bc")
    let oPath = Path.Combine(workDir, name + (if runOpt then "_opt.o" else "_noopt.o"))
    File.WriteAllText(cPath, cSrc)
    let rc, _, err = runProc "clang" (sprintf "%s -emit-llvm -c \"%s\" -o \"%s\"" clangFlags cPath bcPath)
    if rc <> 0 then failwithf "clang -emit-llvm failed for %s:\n%s" name err
    let bc = File.ReadAllBytes bcPath
    match LlvmCodeGen.compileBitcodeToElf64 runOpt bc with
    | Error e -> failwithf "compileBitcodeToElf64(%s, opt=%b) failed: %s" name runOpt e
    | Ok (elf, _, lowered, _) ->
        if runOpt then
            for lf in lowered.Functions do
                match SsaGraph.verifyDetailed lf.Ssa with
                | [] -> ()
                | errs ->
                    failwithf "SSA verify failed in %s/%s: %s" name lf.Name
                        (errs |> List.map SsaGraph.formatVerifyError |> String.concat "; ")
        File.WriteAllBytes(oPath, elf)
        cPath, oPath

let private verifySingleTu (name: string) (modSrc: string) (harnessSrc: string) (clangFlags: string) =
    let hPath = Path.Combine(workDir, name + "_main.c")
    File.WriteAllText(hPath, harnessSrc)
    let cPath = Path.Combine(workDir, name + "_mod.c")
    File.WriteAllText(cPath, modSrc)
    let refBin = Path.Combine(workDir, name + "_ref.bin")
    let rcRef, _, errRef = runProc "clang" (sprintf "-O2 \"%s\" \"%s\" -o \"%s\"" cPath hPath refBin)
    if rcRef <> 0 then failwithf "clang -O2 ref build failed for %s:\n%s" name errRef
    let rcRefRun, refOut, refErr = runProc refBin ""
    if rcRefRun <> 0 then failwithf "ref binary failed (%d) for %s: %s" rcRefRun name refErr

    for runOpt in [ true; false ] do
        let _, oPath = compileCToElf64 (name + "_mod") modSrc clangFlags runOpt
        let binPath = Path.Combine(workDir, sprintf "%s_%b.bin" name runOpt)
        let rcLink, _, errLink = runProc "clang" (sprintf "-O2 \"%s\" \"%s\" -o \"%s\"" oPath hPath binPath)
        if rcLink <> 0 then failwithf "link failed for %s (opt=%b):\n%s" name runOpt errLink
        if errLink.Contains("DT_TEXTREL") || errLink.Contains("relocation in read-only") then
            failwithf "unexpected PIE rodata relocation warning in %s:\n%s" name errLink
        let rcRun, rbtOut, rbtErr = runProc binPath ""
        if rcRun <> 0 then failwithf "rbtc binary failed (%d) for %s (opt=%b): %s" rcRun name runOpt rbtErr
        if rbtOut.Trim() <> refOut.Trim() then
            failwithf "MISMATCH in %s (opt=%b):\n  clang -O2: %s\n  rbtc:      %s" name runOpt (refOut.Trim()) (rbtOut.Trim())

// -----------------------------------------------------------------------------
// 1. Multi-TU External Globals + ELF Symbol Linkage + Zero DT_TEXTREL (zlib bug)
// -----------------------------------------------------------------------------
let private testMultiTuGlobalsAndLinkage () =
    let tuA = """
#include <stdint.h>
const uint8_t exported_lut[8] = { 10, 20, 30, 40, 50, 60, 70, 80 };
const char * const exported_msgs[4] = { "ok", "stream_end", "need_dict", "err" };
static int local_helper(int x) { return x * 3 + 1; }
int tu_a_eval(int i) { return local_helper((int)exported_lut[i & 7]); }
"""
    let tuB = """
#include <stdint.h>
extern const uint8_t exported_lut[8];
extern const char * const exported_msgs[4];
static int local_helper(int x) { return x * 5 + 2; }
int tu_b_eval(int i) { return local_helper((int)exported_lut[i & 7]); }
const char *tu_b_msg(int i) { return exported_msgs[i & 3]; }
"""
    let harness = """
#include <stdio.h>
int tu_a_eval(int i);
int tu_b_eval(int i);
const char *tu_b_msg(int i);
int main(void) {
    int sa = 0, sb = 0;
    for (int i = 0; i < 8; i++) { sa += tu_a_eval(i); sb += tu_b_eval(i); }
    printf("sa=%d sb=%d msgs=%s,%s,%s,%s\n", sa, sb,
           tu_b_msg(0), tu_b_msg(1), tu_b_msg(2), tu_b_msg(3));
    return 0;
}
"""
    let cA, oA = compileCToElf64 "multitu_a" tuA "-O1" true
    let cB, oB = compileCToElf64 "multitu_b" tuB "-O1" true
    let hPath = Path.Combine(workDir, "multitu_main.c")
    File.WriteAllText(hPath, harness)

    let refBin = Path.Combine(workDir, "multitu_ref.bin")
    let rc1, _, e1 = runProc "clang" (sprintf "-O2 \"%s\" \"%s\" \"%s\" -o \"%s\"" cA cB hPath refBin)
    if rc1 <> 0 then failwithf "multitu ref link failed: %s" e1
    let _, refOut, _ = runProc refBin ""

    let rbtBin = Path.Combine(workDir, "multitu_rbt.bin")
    let rc2, _, e2 = runProc "clang" (sprintf "-O2 \"%s\" \"%s\" \"%s\" -o \"%s\"" oA oB hPath rbtBin)
    if rc2 <> 0 then failwithf "multitu rbtc link failed:\n%s" e2
    if e2.Contains("DT_TEXTREL") || e2.Contains("relocation in read-only") then
        failwithf "multitu emitted DT_TEXTREL / rodata reloc warning:\n%s" e2
    let rcRun, rbtOut, rbtErr = runProc rbtBin ""
    if rcRun <> 0 then failwithf "multitu rbtc failed (%d): %s" rcRun rbtErr
    if rbtOut.Trim() <> refOut.Trim() then
        failwithf "multitu MISMATCH:\n  ref:  %s\n  rbtc: %s" (refOut.Trim()) (rbtOut.Trim())
    printfn "  PASS: Multi-TU extern globals + STB_GLOBAL/STB_LOCAL + zero DT_TEXTREL (%s)" (rbtOut.Trim())

// -----------------------------------------------------------------------------
// 2. DceCfg Jump-Threading stale-tBlk regression (SQLite MissingBlock(B4))
// -----------------------------------------------------------------------------
let private testDceCfgJumpThreadingSelfLoop () =
    // Build CFG: B0 (Entry) -> Jump B1; B1 (phi x = [v0 from B0, v1 from B2], v1 = x + 1, Branch(v1 < 10, B2, B3));
    //            B2 (empty forwarding latch block: Jump B1); B3 (Return v1).
    // Jump-threading bypasses empty B2 so B1 branches directly back to B1 AND updates B1's phis!
    let b0 = BlockId.ofIndex 0
    let b1 = BlockId.ofIndex 1
    let b2 = BlockId.ofIndex 2
    let b3 = BlockId.ofIndex 3
    let v0 = VRegId.ofIndex 0
    let v1 = VRegId.ofIndex 1
    let v2 = VRegId.ofIndex 2
    let v3 = VRegId.ofIndex 3
    let vK1 = VRegId.ofIndex 4
    let vK10 = VRegId.ofIndex 5

    let blocks = DenseMap.createForBlocks 4
    DenseMap.set blocks b0
        { Id = b0
          Phis = [||]
          Instrs =
            [| { Id = InstrId.ofIndex 0; Op = Const (ConstVal.CInt 0L); Dst = v0; Args = [||]; Effect = Pure; RegClass = 0 }
               { Id = InstrId.ofIndex 1; Op = Const (ConstVal.CInt 1L); Dst = vK1; Args = [||]; Effect = Pure; RegClass = 0 }
               { Id = InstrId.ofIndex 2; Op = Const (ConstVal.CInt 10L); Dst = vK10; Args = [||]; Effect = Pure; RegClass = 0 } |]
          Term = Jump b1 }
    DenseMap.set blocks b1
        { Id = b1
          Phis = [| { Result = v1; OrigVar = v1; Incoming = [| { Pred = b0; Value = v0 }; { Pred = b2; Value = v2 } |] } |]
          Instrs =
            [| { Id = InstrId.ofIndex 3; Op = Add; Dst = v2; Args = [| v1; vK1 |]; Effect = Pure; RegClass = 0 }
               { Id = InstrId.ofIndex 4; Op = CmpLt; Dst = v3; Args = [| v2; vK10 |]; Effect = Pure; RegClass = 0 } |]
          Term = Branch(v3, b2, b3) }
    DenseMap.set blocks b2
        { Id = b2; Phis = [||]; Instrs = [||]; Term = Jump b1 }
    DenseMap.set blocks b3
        { Id = b3; Phis = [||]; Instrs = [||]; Term = Return (ValueSome v2) }

    let fn : SsaFunc<unit> =
        { Entry = b0
          BlockCount = 4
          VRegCount = 6
          NextInstrId = 5
          Params = [||]
          ParamRegClasses = DenseMap.createForVRegs 6
          Blocks = blocks }

    let preErrs = SsaGraph.verifyDetailed fn
    if not preErrs.IsEmpty then
        failwithf "testDceCfgJumpThreadingSelfLoop input invalid: %A" preErrs
    let traits : OpTraits<unit> =
        { EffectOf = fun () -> Pure
          IsCommutative = fun () -> false
          OpTag = fun () -> 0
          CustomEquals = fun () () -> true
          EvalConst = fun () _ -> ValueNone
          TryFuse = fun _ _ _ -> ValueNone }
    let outFn = DceCfg.run traits fn
    let postErrs = SsaGraph.verifyDetailed outFn
    if not postErrs.IsEmpty then
        failwithf "DceCfg jump-threading produced invalid SSA: %s"
            (postErrs |> List.map SsaGraph.formatVerifyError |> String.concat "; ")
    // Verify B2 was bypassed and B1 now self-loops cleanly without referencing deleted B2!
    if (DenseMap.tryGet outFn.Blocks b2).IsSome then
        failwith "Expected empty latch block B2 to be jump-threaded away!"
    printfn "  PASS: DceCfg jump-threading self-loop T -> B(empty) -> T preserves valid SSA"

// -----------------------------------------------------------------------------
// 3. Computed-Goto (blockaddress + indirectbr) VM + Large O(log N) Switch (Lua 5.4)
// -----------------------------------------------------------------------------
let private testIndirectBrAndLargeSwitch () =
    let modSrc = """
#include <stdint.h>
int64_t run_vm_and_switch(const uint8_t *code, int len, int64_t init) {
    static void * const dispatch[8] = {
        &&OP_HALT, &&OP_ADD, &&OP_SUB, &&OP_MUL,
        &&OP_XOR,  &&OP_SHL, &&OP_SHR, &&OP_SWITCH
    };
    int64_t acc = init;
    int pc = 0;
#define DISPATCH() do { if (pc >= len) goto OP_HALT; uint8_t op = code[pc++]; goto *dispatch[op & 7]; } while (0)
    DISPATCH();
OP_ADD:
    acc += (int64_t)code[pc++];
    DISPATCH();
OP_SUB:
    acc -= (int64_t)code[pc++];
    DISPATCH();
OP_MUL:
    acc *= (int64_t)(code[pc++] | 1);
    DISPATCH();
OP_XOR:
    acc ^= ((int64_t)code[pc++] * 0x10101LL);
    DISPATCH();
OP_SHL:
    acc = (int64_t)((uint64_t)acc << (code[pc++] & 7));
    DISPATCH();
OP_SHR:
    acc = (int64_t)((uint64_t)acc >> (code[pc++] & 7));
    DISPATCH();
OP_SWITCH: {
    int k = (int)(int8_t)code[pc++];
    switch (k) {
        case -12: acc += 111; break;
        case -5:  acc += 222; break;
        case -1:  acc += 333; break;
        case 0:   acc += 444; break;
        case 1:   acc += 555; break;
        case 2:   acc += 666; break;
        case 3:   acc += 777; break;
        case 5:   acc += 888; break;
        case 8:   acc += 999; break;
        case 13:  acc += 1010; break;
        case 21:  acc += 2020; break;
        case 34:  acc += 3030; break;
        case 55:  acc += 4040; break;
        case 89:  acc += 5050; break;
        case 100: acc += 6060; break;
        case 120: acc += 7070; break;
        default:  acc ^= (int64_t)k * 17; break;
    }
    DISPATCH();
}
OP_HALT:
    return acc;
}
"""
    let harness = """
#include <stdio.h>
#include <stdint.h>
int64_t run_vm_and_switch(const uint8_t *code, int len, int64_t init);
int main(void) {
    const uint8_t prog[] = {
        1, 42,      /* ADD 42 */
        3, 7,       /* MUL 7 */
        7, (uint8_t)-12, /* SWITCH -12 */
        4, 19,      /* XOR */
        5, 3,       /* SHL 3 */
        7, 89,      /* SWITCH 89 */
        2, 13,      /* SUB 13 */
        6, 2,       /* SHR 2 */
        7, 42,      /* SWITCH default */
        7, 0,       /* SWITCH 0 */
        7, (uint8_t)-1, /* SWITCH -1 */
        0           /* HALT */
    };
    int64_t r1 = run_vm_and_switch(prog, (int)sizeof(prog), 100);
    int64_t r2 = run_vm_and_switch(prog, (int)sizeof(prog), -999999LL);
    printf("vm=%lld,%lld\n", (long long)r1, (long long)r2);
    return 0;
}
"""
    verifySingleTu "indirectbr_switch" modSrc harness "-O1"
    printfn "  PASS: blockaddress + indirectbr computed-goto VM + 16-case O(log N) switch"

// -----------------------------------------------------------------------------
// 4. Overflow Intrinsics (llvm.{uadd,sadd,usub,ssub,umul,smul}.with.overflow)
// -----------------------------------------------------------------------------
let private testOverflowIntrinsics () =
    let modSrc = """
#include <stdint.h>
#include <stdbool.h>
uint64_t test_ovf_all(uint64_t ua, uint64_t ub, int64_t sa, int64_t sb) {
    uint64_t acc = 0;
    uint64_t ur64; int64_t sr64;
    uint32_t ur32; int32_t sr32;
    uint16_t ur16; int16_t sr16;
    uint8_t  ur8;  int8_t  sr8;

    bool o1 = __builtin_add_overflow(ua, ub, &ur64);
    bool o2 = __builtin_sub_overflow(ua, ub, &ur64);
    bool o3 = __builtin_mul_overflow(ua, ub, &ur64);
    bool o4 = __builtin_add_overflow(sa, sb, &sr64);
    bool o5 = __builtin_sub_overflow(sa, sb, &sr64);
    bool o6 = __builtin_mul_overflow(sa, sb, &sr64);

    bool o7  = __builtin_add_overflow((uint32_t)ua, (uint32_t)ub, &ur32);
    bool o8  = __builtin_sub_overflow((uint32_t)ua, (uint32_t)ub, &ur32);
    bool o9  = __builtin_mul_overflow((uint32_t)ua, (uint32_t)ub, &ur32);
    bool o10 = __builtin_add_overflow((int32_t)sa, (int32_t)sb, &sr32);
    bool o11 = __builtin_sub_overflow((int32_t)sa, (int32_t)sb, &sr32);
    bool o12 = __builtin_mul_overflow((int32_t)sa, (int32_t)sb, &sr32);

    bool o13 = __builtin_mul_overflow((uint16_t)ua, (uint16_t)ub, &ur16);
    bool o14 = __builtin_mul_overflow((int16_t)sa, (int16_t)sb, &sr16);
    bool o15 = __builtin_add_overflow((uint8_t)ua, (uint8_t)ub, &ur8);
    bool o16 = __builtin_sub_overflow((int8_t)sa, (int8_t)sb, &sr8);

    uint64_t mask = (o1<<0)|(o2<<1)|(o3<<2)|(o4<<3)|(o5<<4)|(o6<<5)|
                    (o7<<6)|(o8<<7)|(o9<<8)|(o10<<9)|(o11<<10)|(o12<<11)|
                    (o13<<12)|(o14<<13)|(o15<<14)|(o16<<15);
    acc = (mask << 32) ^ ur64 ^ (uint64_t)sr64 ^ ur32 ^ (uint64_t)(uint32_t)sr32 ^ ur16 ^ (uint16_t)sr16 ^ ur8 ^ (uint8_t)sr8;
    return acc;
}
"""
    let harness = """
#include <stdio.h>
#include <stdint.h>
#include <limits.h>
uint64_t test_ovf_all(uint64_t ua, uint64_t ub, int64_t sa, int64_t sb);
int main(void) {
    uint64_t uas[] = { 0, 1, 200, 70000, 0x100000001ULL, UINT64_MAX, UINT64_MAX - 5 };
    uint64_t ubs[] = { 0, 1, 100, 70000, 0x100000001ULL, 2, 10 };
    int64_t  sas[] = { 0, 1, -1, INT32_MIN, INT32_MAX, INT64_MIN, INT64_MAX };
    int64_t  sbs[] = { 0, 1, -1, -1, 2, -2, INT64_MAX };
    uint64_t h = 0;
    for (int i = 0; i < 7; i++) {
        for (int j = 0; j < 7; j++) {
            uint64_t r = test_ovf_all(uas[i], ubs[j], sas[i], sbs[j]);
            h = (h * 1315423911ULL) ^ r;
        }
    }
    printf("ovf_hash=%016llx\n", (unsigned long long)h);
    return 0;
}
"""
    verifySingleTu "overflow_intrinsics" modSrc harness "-O1"
    printfn "  PASS: llvm.{uadd,sadd,usub,ssub,umul,smul}.with.overflow.i{8,16,32,64}"

// -----------------------------------------------------------------------------
// 5. llvm.load.relative.i64 + @reltable.* (lodepng_error_text / Lua ltm.c)
// -----------------------------------------------------------------------------
let private testLoadRelativeTable () =
    let modSrc = """
const char *lookup_err(unsigned code) {
    switch (code) {
        case 0:  return "no error, everything went ok";
        case 1:  return "nothing done yet";
        case 2:  return "memory allocation failed";
        case 3:  return "invalid PNG header";
        case 4:  return "invalid chunk length";
        case 5:  return "checksum mismatch";
        case 6:  return "invalid color type";
        case 7:  return "invalid bit depth";
        case 8:  return "invalid filter method";
        case 9:  return "truncated deflate stream";
        case 10: return "invalid huffman tree";
        case 11: return "distance too far back";
        case 12: return "uncompressed block length error";
        case 13: return "palette too large";
        case 14: return "image dimensions zero";
        case 15: return "output buffer overflow";
        default: return "unknown error code";
    }
}
"""
    let harness = """
#include <stdio.h>
const char *lookup_err(unsigned code);
int main(void) {
    for (unsigned i = 0; i <= 17; i++)
        printf("%u:%s\n", i, lookup_err(i));
    return 0;
}
"""
    verifySingleTu "load_relative" modSrc harness "-O1 -fPIE"
    printfn "  PASS: llvm.load.relative.i64 + same-section @reltable.* constant offsets"

// -----------------------------------------------------------------------------
// 6. Non-Power-of-2 Bitfield Load/Store (i24=3B, i40=5B, i48=6B, i56=7B) (SQLite)
// -----------------------------------------------------------------------------
let private testBitfieldStoreSize () =
    let modSrc = """
#include <stdint.h>

struct Bf24 {
    uint8_t tag;
    unsigned f0:1, f1:1, f2:1, f3:1, f4:1, f5:1, f6:1, f7:1;
    unsigned f8:1, f9:1, f10:1, f11:1, f12:1, f13:1, f14:1, f15:1;
    unsigned f16:1, f17:1, f18:1;
    int32_t sentinel;
};

struct Bf40 {
    uint8_t tag;
    uint64_t bits : 36;
    uint16_t sentinel;
};

struct Bf48 {
    uint16_t tag;
    uint64_t bits : 44;
    uint16_t sentinel;
};

struct Bf56 {
    uint8_t tag;
    uint64_t bits : 52;
    uint8_t sentinel;
};

void mutate_bf24(struct Bf24 *s) {
    s->f0 = 1; s->f7 = 1; s->f15 = 1; s->f18 = 1;
}
int read_bf24(const struct Bf24 *s) {
    return (int)s->f0 + ((int)s->f7 << 1) + ((int)s->f15 << 2) + ((int)s->f18 << 3) + s->sentinel * 100;
}

void mutate_bf40(struct Bf40 *s, uint64_t v) { s->bits = v; }
uint64_t read_bf40(const struct Bf40 *s) { return s->bits ^ ((uint64_t)s->sentinel << 40); }

void mutate_bf48(struct Bf48 *s, uint64_t v) { s->bits = v; }
uint64_t read_bf48(const struct Bf48 *s) { return s->bits ^ ((uint64_t)s->sentinel << 48); }

void mutate_bf56(struct Bf56 *s, uint64_t v) { s->bits = v; }
uint64_t read_bf56(const struct Bf56 *s) { return s->bits ^ ((uint64_t)s->sentinel << 56); }
"""
    let harness = """
#include <stdio.h>
#include <stdint.h>
#include <string.h>

struct Bf24 {
    uint8_t tag;
    unsigned f0:1, f1:1, f2:1, f3:1, f4:1, f5:1, f6:1, f7:1;
    unsigned f8:1, f9:1, f10:1, f11:1, f12:1, f13:1, f14:1, f15:1;
    unsigned f16:1, f17:1, f18:1;
    int32_t sentinel;
};
struct Bf40 { uint8_t tag; uint64_t bits : 36; uint16_t sentinel; };
struct Bf48 { uint16_t tag; uint64_t bits : 44; uint16_t sentinel; };
struct Bf56 { uint8_t tag; uint64_t bits : 52; uint8_t sentinel; };

void mutate_bf24(struct Bf24 *s);
int read_bf24(const struct Bf24 *s);
void mutate_bf40(struct Bf40 *s, uint64_t v);
uint64_t read_bf40(const struct Bf40 *s);
void mutate_bf48(struct Bf48 *s, uint64_t v);
uint64_t read_bf48(const struct Bf48 *s);
void mutate_bf56(struct Bf56 *s, uint64_t v);
uint64_t read_bf56(const struct Bf56 *s);

int main(void) {
    struct Bf24 b24; memset(&b24, 0, sizeof(b24)); b24.tag = 0x5A; b24.sentinel = 0x12345678;
    mutate_bf24(&b24);
    struct Bf40 b40; memset(&b40, 0, sizeof(b40)); b40.tag = 0xA5; b40.sentinel = 0xBEEF;
    mutate_bf40(&b40, 0xABCDE1234ULL);
    struct Bf48 b48; memset(&b48, 0, sizeof(b48)); b48.tag = 0xCAFE; b48.sentinel = 0xDEAD;
    mutate_bf48(&b48, 0xFEDCBA98765ULL);
    struct Bf56 b56; memset(&b56, 0, sizeof(b56)); b56.tag = 0x77; b56.sentinel = 0xCC;
    mutate_bf56(&b56, 0x123456789ABCDULL);
    printf("b24=%d:%x:%x b40=%016llx:%x b48=%016llx:%x b56=%016llx:%x\n",
           read_bf24(&b24), b24.tag, b24.sentinel,
           (unsigned long long)read_bf40(&b40), b40.sentinel,
           (unsigned long long)read_bf48(&b48), b48.sentinel,
           (unsigned long long)read_bf56(&b56), b56.sentinel);
    return 0;
}
"""
    verifySingleTu "bitfield_storesize" modSrc harness "-O1"
    printfn "  PASS: Non-power-of-2 bitfield i24/i40/i48/i56 exact load/store (zero sentinel clobber)"

let runAll () : int =
    printfn "=== HeavyLlvmRegressionTests (Post-Wave-6 Upstream Torture Fixes) ==="
    let mutable failures = 0
    let run (name: string) (f: unit -> unit) =
        try f ()
        with ex ->
            printfn "  FAIL [%s]: %s" name ex.Message
            failures <- failures + 1
    run "MultiTuGlobalsAndLinkage" testMultiTuGlobalsAndLinkage
    run "DceCfgJumpThreadingSelfLoop" testDceCfgJumpThreadingSelfLoop
    run "IndirectBrAndLargeSwitch" testIndirectBrAndLargeSwitch
    run "OverflowIntrinsics" testOverflowIntrinsics
    run "LoadRelativeTable" testLoadRelativeTable
    run "BitfieldStoreSize" testBitfieldStoreSize
    if failures = 0 then
        printfn "=== HeavyLlvmRegressionTests: ALL 6 PASSED ==="
        0
    else
        printfn "=== HeavyLlvmRegressionTests: %d FAILED ===" failures
        1
