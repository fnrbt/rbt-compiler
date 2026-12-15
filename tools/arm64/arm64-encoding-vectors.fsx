// Usage: dotnet fsi tools/arm64/arm64-encoding-vectors.fsx <path to Asm.dll>   (prints "word<TAB>asm")
// Compare with: clang -c -target arm64-apple-macos -march=armv8.1-a; objdump -d
#r "../../compiler/Asm/bin/Release/net10.0/Asm.dll"
open Js.Asm.Arm64Asm
let cases : (string * uint32) list = [
  "add x1, x2, #4095", addImm true 1 2 4095
  "add w1, w2, #7", addImm false 1 2 7
  "adds x3, x4, #1", addsImm true 3 4 1
  "sub sp, sp, #32", subImm true 31 31 32
  "subs x0, x1, #12", subsImm true 0 1 12
  "cmp x5, #100", cmpImm true 5 100
  "add x1, x2, #1, lsl #12", addImmLsl12 true 1 2 1
  "mov x29, sp", movSp 29 31
  "mov sp, x28", movSp 31 28
  "movz x3, #0x1234, lsl #16", movz true 3 0x1234 1
  "movk x3, #0xbeef, lsl #48", movk true 3 0xbeef 3
  "movn w3, #5", movn false 3 5 0
  "and x1, x2, #0xff", andImm true 1 2 0xffUL
  "and x1, x2, #0xfffffffffffffff0", andImm true 1 2 0xfffffffffffffff0UL
  "orr w1, w2, #0x80000000", orrImm false 1 2 0x80000000UL
  "eor x1, x2, #0x5555555555555555", eorImm true 1 2 0x5555555555555555UL
  "tst x1, #0x7", tstImm true 1 7UL
  "and x0, x0, #0xffff0000ffff0000", andImm true 0 0 0xffff0000ffff0000UL
  "and w0, w0, #0x3fe", andImm false 0 0 0x3feUL
  "and x7, x8, #0x7ffffffffffffffe", andImm true 7 8 0x7ffffffffffffffeUL
  "add x1, x2, x3", addReg true 1 2 3
  "add x1, x2, x3, lsl #3", addRegS true 1 2 3 Shift.LSL 3
  "adds w1, w2, w3", addsReg false 1 2 3
  "sub x1, x2, x3, asr #2", subRegS true 1 2 3 Shift.ASR 2
  "subs x1, x2, x3", subsReg true 1 2 3
  "cmp w4, w5", cmpReg false 4 5
  "neg x1, x2", negReg true 1 2
  "add sp, x28, x16", addRegExtSp 31 28 16 0
  "sub x0, sp, x1", subRegExtSp 0 31 1 0
  "cmp sp, x16", cmpRegExtSp 31 16
  "add x0, x1, w2, sxtw #3", addRegSxtw 0 1 2 3
  "add x0, x1, w2, uxtw", addRegUxtw 0 1 2 0
  "and x1, x2, x3", andReg true 1 2 3
  "orr w1, w2, w3", orrReg false 1 2 3
  "eor x1, x2, x3, lsr #4", eorRegS true 1 2 3 Shift.LSR 4
  "ands x1, x2, x3", andsReg true 1 2 3
  "tst w1, w2", tstReg false 1 2
  "mvn x1, x2", mvnReg true 1 2
  "mov x8, x0", movReg true 8 0
  "bic x1, x2, x3", bicReg true 1 2 3
  "mul x1, x2, x3", mul true 1 2 3
  "madd w1, w2, w3, w4", madd false 1 2 3 4
  "msub x1, x2, x3, x4", msub true 1 2 3 4
  "smull x1, w2, w3", smull 1 2 3
  "umull x1, w2, w3", umull 1 2 3
  "smulh x1, x2, x3", smulh 1 2 3
  "umulh x1, x2, x3", umulh 1 2 3
  "sdiv x1, x2, x3", sdiv true 1 2 3
  "udiv w1, w2, w3", udiv false 1 2 3
  "lsl x1, x2, x3", lslv true 1 2 3
  "lsr w1, w2, w3", lsrv false 1 2 3
  "asr x1, x2, x3", asrv true 1 2 3
  "ror x1, x2, x3", rorv true 1 2 3
  "lsl x1, x2, #3", lslImm true 1 2 3
  "lsl w1, w2, #31", lslImm false 1 2 31
  "lsr x1, x2, #63", lsrImm true 1 2 63
  "asr w1, w2, #5", asrImm false 1 2 5
  "ror x1, x2, #13", rorImm true 1 2 13
  "ubfx x1, x2, #4, #8", ubfx true 1 2 4 8
  "sbfx w1, w2, #3, #5", sbfx false 1 2 3 5
  "bfi x1, x2, #8, #16", bfi true 1 2 8 16
  "sxtb x1, w2", sxtb true 1 2
  "sxth w1, w2", sxth false 1 2
  "sxtw x1, w2", sxtw 1 2
  "uxtb w1, w2", uxtb 1 2
  "uxth w1, w2", uxth 1 2
  "mov w1, w2", uxtw 1 2
  "rbit x1, x2", rbit true 1 2
  "rev x1, x2", rev true 1 2
  "rev w1, w2", rev false 1 2
  "rev16 w1, w2", rev16 false 1 2
  "rev32 x1, x2", rev32 1 2
  "clz x1, x2", clz true 1 2
  "clz w1, w2", clz false 1 2
  "csel x1, x2, x3, eq", csel true 1 2 3 Cond.EQ
  "csinc w1, w2, w3, lt", csinc false 1 2 3 Cond.LT
  "csneg x1, x2, x3, ge", csneg true 1 2 3 Cond.GE
  "cset x1, hi", cset true 1 Cond.HI
  "csetm w1, ne", csetm false 1 Cond.NE
  "ccmp x1, #3, #4, eq", ccmpImm true 1 3 4 Cond.EQ
  "ccmp w1, w2, #1, ne", ccmpReg false 1 2 1 Cond.NE
  "ccmn x1, #1, #0, vs", ccmnImm true 1 1 0 Cond.VS
  "mrs x1, nzcv", mrsNzcv 1
  "msr nzcv, x1", msrNzcv 1
  "ldr x1, [x2, #4088]", ldrX 1 2 4088
  "str x1, [sp, #16]", strX 1 31 16
  "ldr w1, [x2, #12]", ldrW 1 2 12
  "strh w1, [x2, #6]", ldstUImm LdSt.Store 2 1 2 6
  "ldrb w1, [x2, #3]", ldstUImm LdSt.Load 1 1 2 3
  "ldrsw x1, [x2, #8]", ldstUImm LdSt.LoadSx64 4 1 2 8
  "ldrsb w1, [x2]", ldstUImm LdSt.LoadSx32 1 1 2 0
  "ldrsh x1, [x2, #2]", ldstUImm LdSt.LoadSx64 2 1 2 2
  "ldur x1, [x2, #-8]", ldstUnscaled LdSt.Load 8 1 2 -8
  "stur w1, [x29, #-4]", ldstUnscaled LdSt.Store 4 1 29 -4
  "str x1, [x28, #-8]!", ldstPre LdSt.Store 8 1 28 -8
  "ldr x16, [x28], #8", ldstPost LdSt.Load 8 16 28 8
  "ldr x1, [x2, x3]", ldstReg LdSt.Load 8 1 2 3 false
  "ldr x1, [x2, x3, lsl #3]", ldstReg LdSt.Load 8 1 2 3 true
  "strb w1, [x2, x3]", ldstReg LdSt.Store 1 1 2 3 false
  "ldrh w1, [x2, x3, lsl #1]", ldstReg LdSt.Load 2 1 2 3 true
  "ldp x29, x30, [sp], #16", ldpX PairMode.Post 29 30 31 16
  "stp x29, x30, [sp, #-16]!", stpX PairMode.Pre 29 30 31 -16
  "stp x19, x20, [sp, #32]", stpX PairMode.Offset 19 20 31 32
  "stp d8, d9, [sp, #-64]!", stpD PairMode.Pre 8 9 31 -64
  "ldp d8, d9, [sp, #16]", ldpD PairMode.Offset 8 9 31 16
  "ldr d1, [x2, #8]", ldrFpUImm 8 1 2 8
  "str s1, [x2, #4]", strFpUImm 4 1 2 4
  "ldur d1, [x2, #-8]", ldurFp 8 1 2 -8
  "stur d1, [x2, #-16]", sturFp 8 1 2 -16
  "ldr d1, [x2, x3, lsl #3]", ldrFpReg 8 1 2 3 true
  "str d1, [x2, x3]", strFpReg 8 1 2 3 false
  "ldr q1, [x2, #16]", ldrFpUImm 16 1 2 16
  "ldar x1, [x2]", ldar 8 1 2
  "ldarb w1, [x2]", ldar 1 1 2
  "stlr w1, [x2]", stlr 4 1 2
  "ldaxr x1, [x2]", ldaxr 8 1 2
  "stlxr w3, x1, [x2]", stlxr 8 3 1 2
  "casal x1, x2, [x3]", casal 8 1 2 3
  "casalb w1, w2, [x3]", casal 1 1 2 3
  "ldaddal w1, w2, [x3]", ldaddal 4 1 2 3
  "ldclral x1, x2, [x3]", ldclral 8 1 2 3
  "ldeoralh w1, w2, [x3]", ldeoral 2 1 2 3
  "ldsetal x1, x2, [x3]", ldsetal 8 1 2 3
  "swpal x1, x2, [x3]", swpal 8 1 2 3
  "br x16", br 16
  "blr x8", blr 8
  "ret", ret ()
  "ret x16", retReg 16
  "nop", nop ()
  "brk #0x3e8", brk 1000
  "dmb ish", dmbIsh ()
  "dmb ishld", dmbIshLd ()
  "dmb ishst", dmbIshSt ()
  "isb", isb ()
  "yield", yieldHint ()
  "mrs x1, cntvct_el0", mrsCntvct 1
  "mrs x1, cntfrq_el0", mrsCntfrq 1
  "fadd d1, d2, d3", fadd true 1 2 3
  "fsub s1, s2, s3", fsub false 1 2 3
  "fmul d1, d2, d3", fmul true 1 2 3
  "fdiv d1, d2, d3", fdiv true 1 2 3
  "fmax d1, d2, d3", fmax true 1 2 3
  "fmin d1, d2, d3", fmin true 1 2 3
  "fmaxnm d1, d2, d3", fmaxnm true 1 2 3
  "fminnm d1, d2, d3", fminnm true 1 2 3
  "fmov d1, d2", fmovReg true 1 2
  "fabs d1, d2", fabs true 1 2
  "fneg s1, s2", fneg false 1 2
  "fsqrt d1, d2", fsqrt true 1 2
  "fcvt s1, d2", fcvtDtoS 1 2
  "fcvt d1, s2", fcvtStoD 1 2
  "frintn d1, d2", frintn true 1 2
  "frintp d1, d2", frintp true 1 2
  "frintm d1, d2", frintm true 1 2
  "frintz d1, d2", frintz true 1 2
  "frinta d1, d2", frinta true 1 2
  "frintx d1, d2", frintx true 1 2
  "frinti d1, d2", frinti true 1 2
  "fcmp d1, d2", fcmp true 1 2
  "fcmp s1, #0.0", fcmpZero false 1
  "fccmp d1, d2, #5, vc", fccmp true 1 2 5 Cond.VC
  "fcsel d1, d2, d3, gt", fcsel true 1 2 3 Cond.GT
  "fmov d1, x2", fmovToFp true 1 2
  "fmov s1, w2", fmovToFp false 1 2
  "fmov x1, d2", fmovFromFp true 1 2
  "fmov w1, s2", fmovFromFp false 1 2
  "scvtf d1, x2", scvtf true true 1 2
  "scvtf d1, w2", scvtf false true 1 2
  "scvtf s1, x2", scvtf true false 1 2
  "ucvtf d1, x2", ucvtf true true 1 2
  "fcvtzs x1, d2", fcvtzs true true 1 2
  "fcvtzs w1, d2", fcvtzs false true 1 2
  "fcvtzu x1, d2", fcvtzu true true 1 2
  "fcvtzs w1, s2", fcvtzs false false 1 2
  "fcvtns x1, d2", fcvtns true true 1 2
  "fcvtms x1, d2", fcvtms true true 1 2
  "fcvtps x1, d2", fcvtps true true 1 2
  "fmov d1, #1.0", (tryFmovImm true 1 1.0).Value
  "fmov d1, #0.5", (tryFmovImm true 1 0.5).Value
  "fmov d1, #-2.5", (tryFmovImm true 1 -2.5).Value
  "fmov s1, #31.0", (tryFmovImm false 1 31.0).Value
  "fmov d1, #0.125", (tryFmovImm true 1 0.125).Value
  "cnt v1.8b, v2.8b", cnt8b 1 2
  "addv b1, v2.8b", addv8b 1 2
  "mov v1.16b, v2.16b", movV16 1 2
  "fmov x1, v2.d[1]", fmovFromHighD 1 2
  "fmov v1.d[1], x2", fmovToHighD 1 2
]
// branches with explicit offsets: emitted at label-relative positions in a separate block
let branches : (string * uint32) list = [
  "b .+64", b 64
  "b .-4", b -4
  "bl .+1024", bl 1024
  "b.ne .+8", bcond Cond.NE 8
  "b.lt .-16", bcond Cond.LT -16
  "cbz x1, .+12", cbz true 1 12
  "cbnz w2, .-8", cbnz false 2 -8
  "tbz x3, #40, .+16", tbz 3 40 16
  "tbnz w3, #3, .-4", tbnz 3 3 -4
  "adr x16, .+16", adr 16 16
  "adr x1, .-3", adr 1 -3
]
for (a, w) in cases @ branches do printfn "%08x\t%s" w a
// bitmask negative tests
for v in [0UL; 0xFFFFFFFFFFFFFFFFUL; 0x1234UL; 5UL] do
  printfn "# bitmask %x -> %A" v (tryEncodeBitmask true v)
// pcrel roundtrip
for (_, w) in branches do
  let off = getPcRelOffset w
  if setPcRelOffset w off <> w then printfn "# PCREL ROUNDTRIP FAIL %08x" w
// movImm sanity
for v in [0UL; 1UL; 0xFFFFUL; 0x10000UL; 0xFFFFFFFFFFFFFFFFUL; 0xFFFFFFFF00000000UL; 0x123456789ABCDEF0UL; 0x00FF00FF00FF00FFUL] do
  printfn "# movImm %x -> %d instrs" v (movImm true 0 v).Length
