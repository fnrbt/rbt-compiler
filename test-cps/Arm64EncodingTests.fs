/// AArch64 encodings, checked off-target (runs on every host).
///   * Raw encoder vectors (Arm64Asm): expected words come from
///     `clang -c -target arm64-apple-macos -march=armv8.1-a` + objdump
///     (tools/arm64/arm64-encoding-vectors.fsx regenerates the list).
///   * Arm64Masm sequences, encoded with Target.withTarget Arm64; expected
///     words were disassembled with objdump on the Mac (shown in the comments).
///   * Patch-site encode/read/reach behaviour.
/// Semantics are tested by executing code in MasmTests (on an arm64 host).
module TestCps.Arm64EncodingTests

open System
open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface
open Js.Asm.Arm64Asm

type private BCond = Js.Asm.BackendInterface.Cond

let private R0, R1, R2, R7 = Reg.R0, Reg.R1, Reg.R2, Reg.R7

let private encoderCases : (string * uint32 * (unit -> uint32)) list =
    [
      "add x1, x2, #4095", 0x913ffc41u, (fun () -> addImm true 1 2 4095)
      "add w1, w2, #7", 0x11001c41u, (fun () -> addImm false 1 2 7)
      "adds x3, x4, #1", 0xb1000483u, (fun () -> addsImm true 3 4 1)
      "sub sp, sp, #32", 0xd10083ffu, (fun () -> subImm true 31 31 32)
      "subs x0, x1, #12", 0xf1003020u, (fun () -> subsImm true 0 1 12)
      "cmp x5, #100", 0xf10190bfu, (fun () -> cmpImm true 5 100)
      "add x1, x2, #1, lsl #12", 0x91400441u, (fun () -> addImmLsl12 true 1 2 1)
      "mov x29, sp", 0x910003fdu, (fun () -> movSp 29 31)
      "mov sp, x28", 0x9100039fu, (fun () -> movSp 31 28)
      "movz x3, #0x1234, lsl #16", 0xd2a24683u, (fun () -> movz true 3 0x1234 1)
      "movk x3, #0xbeef, lsl #48", 0xf2f7dde3u, (fun () -> movk true 3 0xbeef 3)
      "movn w3, #5", 0x128000a3u, (fun () -> movn false 3 5 0)
      "and x1, x2, #0xff", 0x92401c41u, (fun () -> andImm true 1 2 0xffUL)
      "and x1, x2, #0xfffffffffffffff0", 0x927cec41u, (fun () -> andImm true 1 2 0xfffffffffffffff0UL)
      "orr w1, w2, #0x80000000", 0x32010041u, (fun () -> orrImm false 1 2 0x80000000UL)
      "eor x1, x2, #0x5555555555555555", 0xd200f041u, (fun () -> eorImm true 1 2 0x5555555555555555UL)
      "tst x1, #0x7", 0xf240083fu, (fun () -> tstImm true 1 7UL)
      "and x0, x0, #0xffff0000ffff0000", 0x92103c00u, (fun () -> andImm true 0 0 0xffff0000ffff0000UL)
      "and w0, w0, #0x3fe", 0x121f2000u, (fun () -> andImm false 0 0 0x3feUL)
      "and x7, x8, #0x7ffffffffffffffe", 0x927ff507u, (fun () -> andImm true 7 8 0x7ffffffffffffffeUL)
      "add x1, x2, x3", 0x8b030041u, (fun () -> addReg true 1 2 3)
      "add x1, x2, x3, lsl #3", 0x8b030c41u, (fun () -> addRegS true 1 2 3 Shift.LSL 3)
      "adds w1, w2, w3", 0x2b030041u, (fun () -> addsReg false 1 2 3)
      "sub x1, x2, x3, asr #2", 0xcb830841u, (fun () -> subRegS true 1 2 3 Shift.ASR 2)
      "subs x1, x2, x3", 0xeb030041u, (fun () -> subsReg true 1 2 3)
      "cmp w4, w5", 0x6b05009fu, (fun () -> cmpReg false 4 5)
      "neg x1, x2", 0xcb0203e1u, (fun () -> negReg true 1 2)
      "adc x1, x2, x3", 0x9a030041u, (fun () -> adc true 1 2 3)
      "adc w1, w2, w3", 0x1a030041u, (fun () -> adc false 1 2 3)
      "adcs x1, x2, x3", 0xba030041u, (fun () -> adcs true 1 2 3)
      "adcs w1, w2, w3", 0x3a030041u, (fun () -> adcs false 1 2 3)
      "sbc x1, x2, x3", 0xda030041u, (fun () -> sbc true 1 2 3)
      "sbc w1, w2, w3", 0x5a030041u, (fun () -> sbc false 1 2 3)
      "sbcs x1, x2, x3", 0xfa030041u, (fun () -> sbcs true 1 2 3)
      "sbcs w1, w2, w3", 0x7a030041u, (fun () -> sbcs false 1 2 3)
      "eor v1.16b, v2.16b, v3.16b", 0x6e231c41u, (fun () -> veor16b 1 2 3)
      "and v1.16b, v2.16b, v3.16b", 0x4e231c41u, (fun () -> vand16b 1 2 3)
      "orr v1.16b, v2.16b, v3.16b", 0x4ea31c41u, (fun () -> vorr16b 1 2 3)
      "add v1.4s, v2.4s, v3.4s", 0x4ea38441u, (fun () -> vadd4s 1 2 3)
      "add v1.2d, v2.2d, v3.2d", 0x4ee38441u, (fun () -> vadd2d 1 2 3)
      "sub v1.4s, v2.4s, v3.4s", 0x6ea38441u, (fun () -> vsub4s 1 2 3)
      "sub v1.2d, v2.2d, v3.2d", 0x6ee38441u, (fun () -> vsub2d 1 2 3)
      "shl v1.16b, v2.16b, #3", 0x4f0b5441u, (fun () -> vshl16b 1 2 3)
      "shl v1.8h, v2.8h, #5", 0x4f155441u, (fun () -> vshl8h 1 2 5)
      "shl v1.4s, v2.4s, #7", 0x4f275441u, (fun () -> vshl4s 1 2 7)
      "shl v1.2d, v2.2d, #13", 0x4f4d5441u, (fun () -> vshl2d 1 2 13)
      "ushr v1.16b, v2.16b, #3", 0x6f0d0441u, (fun () -> vushr16b 1 2 3)
      "ushr v1.8h, v2.8h, #5", 0x6f1b0441u, (fun () -> vushr8h 1 2 5)
      "ushr v1.4s, v2.4s, #7", 0x6f390441u, (fun () -> vushr4s 1 2 7)
      "ushr v1.2d, v2.2d, #13", 0x6f730441u, (fun () -> vushr2d 1 2 13)
      "ldr q1, [x2, #32]", 0x3dc00841u, (fun () -> ldrFpUImm 16 1 2 32)
      "str q1, [x2, #32]", 0x3d800841u, (fun () -> strFpUImm 16 1 2 32)
      "add sp, x28, x16", 0x8b30639fu, (fun () -> addRegExtSp 31 28 16 0)
      "sub x0, sp, x1", 0xcb2163e0u, (fun () -> subRegExtSp 0 31 1 0)
      "cmp sp, x16", 0xeb3063ffu, (fun () -> cmpRegExtSp 31 16)
      "add x0, x1, w2, sxtw #3", 0x8b22cc20u, (fun () -> addRegSxtw 0 1 2 3)
      "add x0, x1, w2, uxtw", 0x8b224020u, (fun () -> addRegUxtw 0 1 2 0)
      "and x1, x2, x3", 0x8a030041u, (fun () -> andReg true 1 2 3)
      "orr w1, w2, w3", 0x2a030041u, (fun () -> orrReg false 1 2 3)
      "eor x1, x2, x3, lsr #4", 0xca431041u, (fun () -> eorRegS true 1 2 3 Shift.LSR 4)
      "ands x1, x2, x3", 0xea030041u, (fun () -> andsReg true 1 2 3)
      "tst w1, w2", 0x6a02003fu, (fun () -> tstReg false 1 2)
      "mvn x1, x2", 0xaa2203e1u, (fun () -> mvnReg true 1 2)
      "mov x8, x0", 0xaa0003e8u, (fun () -> movReg true 8 0)
      "bic x1, x2, x3", 0x8a230041u, (fun () -> bicReg true 1 2 3)
      "mul x1, x2, x3", 0x9b037c41u, (fun () -> mul true 1 2 3)
      "madd w1, w2, w3, w4", 0x1b031041u, (fun () -> madd false 1 2 3 4)
      "msub x1, x2, x3, x4", 0x9b039041u, (fun () -> msub true 1 2 3 4)
      "smull x1, w2, w3", 0x9b237c41u, (fun () -> smull 1 2 3)
      "umull x1, w2, w3", 0x9ba37c41u, (fun () -> umull 1 2 3)
      "smulh x1, x2, x3", 0x9b437c41u, (fun () -> smulh 1 2 3)
      "umulh x1, x2, x3", 0x9bc37c41u, (fun () -> umulh 1 2 3)
      "sdiv x1, x2, x3", 0x9ac30c41u, (fun () -> sdiv true 1 2 3)
      "udiv w1, w2, w3", 0x1ac30841u, (fun () -> udiv false 1 2 3)
      "lsl x1, x2, x3", 0x9ac32041u, (fun () -> lslv true 1 2 3)
      "lsr w1, w2, w3", 0x1ac32441u, (fun () -> lsrv false 1 2 3)
      "asr x1, x2, x3", 0x9ac32841u, (fun () -> asrv true 1 2 3)
      "ror x1, x2, x3", 0x9ac32c41u, (fun () -> rorv true 1 2 3)
      "lsl x1, x2, #3", 0xd37df041u, (fun () -> lslImm true 1 2 3)
      "lsl w1, w2, #31", 0x53010041u, (fun () -> lslImm false 1 2 31)
      "lsr x1, x2, #63", 0xd37ffc41u, (fun () -> lsrImm true 1 2 63)
      "asr w1, w2, #5", 0x13057c41u, (fun () -> asrImm false 1 2 5)
      "ror x1, x2, #13", 0x93c23441u, (fun () -> rorImm true 1 2 13)
      "ubfx x1, x2, #4, #8", 0xd3442c41u, (fun () -> ubfx true 1 2 4 8)
      "sbfx w1, w2, #3, #5", 0x13031c41u, (fun () -> sbfx false 1 2 3 5)
      "bfi x1, x2, #8, #16", 0xb3783c41u, (fun () -> bfi true 1 2 8 16)
      "sxtb x1, w2", 0x93401c41u, (fun () -> sxtb true 1 2)
      "sxth w1, w2", 0x13003c41u, (fun () -> sxth false 1 2)
      "sxtw x1, w2", 0x93407c41u, (fun () -> sxtw 1 2)
      "uxtb w1, w2", 0x53001c41u, (fun () -> uxtb 1 2)
      "uxth w1, w2", 0x53003c41u, (fun () -> uxth 1 2)
      "mov w1, w2", 0x2a0203e1u, (fun () -> uxtw 1 2)
      "rbit x1, x2", 0xdac00041u, (fun () -> rbit true 1 2)
      "rev x1, x2", 0xdac00c41u, (fun () -> rev true 1 2)
      "rev w1, w2", 0x5ac00841u, (fun () -> rev false 1 2)
      "rev16 w1, w2", 0x5ac00441u, (fun () -> rev16 false 1 2)
      "rev32 x1, x2", 0xdac00841u, (fun () -> rev32 1 2)
      "clz x1, x2", 0xdac01041u, (fun () -> clz true 1 2)
      "clz w1, w2", 0x5ac01041u, (fun () -> clz false 1 2)
      "csel x1, x2, x3, eq", 0x9a830041u, (fun () -> csel true 1 2 3 Cond.EQ)
      "csinc w1, w2, w3, lt", 0x1a83b441u, (fun () -> csinc false 1 2 3 Cond.LT)
      "csneg x1, x2, x3, ge", 0xda83a441u, (fun () -> csneg true 1 2 3 Cond.GE)
      "cset x1, hi", 0x9a9f97e1u, (fun () -> cset true 1 Cond.HI)
      "csetm w1, ne", 0x5a9f03e1u, (fun () -> csetm false 1 Cond.NE)
      "ccmp x1, #3, #4, eq", 0xfa430824u, (fun () -> ccmpImm true 1 3 4 Cond.EQ)
      "ccmp w1, w2, #1, ne", 0x7a421021u, (fun () -> ccmpReg false 1 2 1 Cond.NE)
      "ccmn x1, #1, #0, vs", 0xba416820u, (fun () -> ccmnImm true 1 1 0 Cond.VS)
      "mrs x1, nzcv", 0xd53b4201u, (fun () -> mrsNzcv 1)
      "msr nzcv, x1", 0xd51b4201u, (fun () -> msrNzcv 1)
      "ldr x1, [x2, #4088]", 0xf947fc41u, (fun () -> ldrX 1 2 4088)
      "str x1, [sp, #16]", 0xf9000be1u, (fun () -> strX 1 31 16)
      "ldr w1, [x2, #12]", 0xb9400c41u, (fun () -> ldrW 1 2 12)
      "strh w1, [x2, #6]", 0x79000c41u, (fun () -> ldstUImm LdSt.Store 2 1 2 6)
      "ldrb w1, [x2, #3]", 0x39400c41u, (fun () -> ldstUImm LdSt.Load 1 1 2 3)
      "ldrsw x1, [x2, #8]", 0xb9800841u, (fun () -> ldstUImm LdSt.LoadSx64 4 1 2 8)
      "ldrsb w1, [x2]", 0x39c00041u, (fun () -> ldstUImm LdSt.LoadSx32 1 1 2 0)
      "ldrsh x1, [x2, #2]", 0x79800441u, (fun () -> ldstUImm LdSt.LoadSx64 2 1 2 2)
      "ldur x1, [x2, #-8]", 0xf85f8041u, (fun () -> ldstUnscaled LdSt.Load 8 1 2 -8)
      "stur w1, [x29, #-4]", 0xb81fc3a1u, (fun () -> ldstUnscaled LdSt.Store 4 1 29 -4)
      "str x1, [x28, #-8]!", 0xf81f8f81u, (fun () -> ldstPre LdSt.Store 8 1 28 -8)
      "ldr x16, [x28], #8", 0xf8408790u, (fun () -> ldstPost LdSt.Load 8 16 28 8)
      "ldr x1, [x2, x3]", 0xf8636841u, (fun () -> ldstReg LdSt.Load 8 1 2 3 false)
      "ldr x1, [x2, x3, lsl #3]", 0xf8637841u, (fun () -> ldstReg LdSt.Load 8 1 2 3 true)
      "strb w1, [x2, x3]", 0x38236841u, (fun () -> ldstReg LdSt.Store 1 1 2 3 false)
      "ldrh w1, [x2, x3, lsl #1]", 0x78637841u, (fun () -> ldstReg LdSt.Load 2 1 2 3 true)
      "ldp x29, x30, [sp], #16", 0xa8c17bfdu, (fun () -> ldpX PairMode.Post 29 30 31 16)
      "stp x29, x30, [sp, #-16]!", 0xa9bf7bfdu, (fun () -> stpX PairMode.Pre 29 30 31 -16)
      "stp x19, x20, [sp, #32]", 0xa90253f3u, (fun () -> stpX PairMode.Offset 19 20 31 32)
      "stp d8, d9, [sp, #-64]!", 0x6dbc27e8u, (fun () -> stpD PairMode.Pre 8 9 31 -64)
      "ldp d8, d9, [sp, #16]", 0x6d4127e8u, (fun () -> ldpD PairMode.Offset 8 9 31 16)
      "ldr d1, [x2, #8]", 0xfd400441u, (fun () -> ldrFpUImm 8 1 2 8)
      "str s1, [x2, #4]", 0xbd000441u, (fun () -> strFpUImm 4 1 2 4)
      "ldur d1, [x2, #-8]", 0xfc5f8041u, (fun () -> ldurFp 8 1 2 -8)
      "stur d1, [x2, #-16]", 0xfc1f0041u, (fun () -> sturFp 8 1 2 -16)
      "ldr d1, [x2, x3, lsl #3]", 0xfc637841u, (fun () -> ldrFpReg 8 1 2 3 true)
      "str d1, [x2, x3]", 0xfc236841u, (fun () -> strFpReg 8 1 2 3 false)
      "ldr q1, [x2, #16]", 0x3dc00441u, (fun () -> ldrFpUImm 16 1 2 16)
      "ldar x1, [x2]", 0xc8dffc41u, (fun () -> ldar 8 1 2)
      "ldarb w1, [x2]", 0x08dffc41u, (fun () -> ldar 1 1 2)
      "stlr w1, [x2]", 0x889ffc41u, (fun () -> stlr 4 1 2)
      "ldaxr x1, [x2]", 0xc85ffc41u, (fun () -> ldaxr 8 1 2)
      "stlxr w3, x1, [x2]", 0xc803fc41u, (fun () -> stlxr 8 3 1 2)
      "casal x1, x2, [x3]", 0xc8e1fc62u, (fun () -> casal 8 1 2 3)
      "casalb w1, w2, [x3]", 0x08e1fc62u, (fun () -> casal 1 1 2 3)
      "ldaddal w1, w2, [x3]", 0xb8e10062u, (fun () -> ldaddal 4 1 2 3)
      "ldclral x1, x2, [x3]", 0xf8e11062u, (fun () -> ldclral 8 1 2 3)
      "ldeoralh w1, w2, [x3]", 0x78e12062u, (fun () -> ldeoral 2 1 2 3)
      "ldsetal x1, x2, [x3]", 0xf8e13062u, (fun () -> ldsetal 8 1 2 3)
      "swpal x1, x2, [x3]", 0xf8e18062u, (fun () -> swpal 8 1 2 3)
      "br x16", 0xd61f0200u, (fun () -> br 16)
      "blr x8", 0xd63f0100u, (fun () -> blr 8)
      "ret", 0xd65f03c0u, (fun () -> ret ())
      "ret x16", 0xd65f0200u, (fun () -> retReg 16)
      "nop", 0xd503201fu, (fun () -> nop ())
      "brk #0x3e8", 0xd4207d00u, (fun () -> brk 1000)
      "dmb ish", 0xd5033bbfu, (fun () -> dmbIsh ())
      "dmb ishld", 0xd50339bfu, (fun () -> dmbIshLd ())
      "dmb ishst", 0xd5033abfu, (fun () -> dmbIshSt ())
      "isb", 0xd5033fdfu, (fun () -> isb ())
      "yield", 0xd503203fu, (fun () -> yieldHint ())
      "mrs x1, cntvct_el0", 0xd53be041u, (fun () -> mrsCntvct 1)
      "mrs x1, cntfrq_el0", 0xd53be001u, (fun () -> mrsCntfrq 1)
      "fadd d1, d2, d3", 0x1e632841u, (fun () -> fadd true 1 2 3)
      "fsub s1, s2, s3", 0x1e233841u, (fun () -> fsub false 1 2 3)
      "fmul d1, d2, d3", 0x1e630841u, (fun () -> fmul true 1 2 3)
      "fdiv d1, d2, d3", 0x1e631841u, (fun () -> fdiv true 1 2 3)
      "fmax d1, d2, d3", 0x1e634841u, (fun () -> fmax true 1 2 3)
      "fmin d1, d2, d3", 0x1e635841u, (fun () -> fmin true 1 2 3)
      "fmaxnm d1, d2, d3", 0x1e636841u, (fun () -> fmaxnm true 1 2 3)
      "fminnm d1, d2, d3", 0x1e637841u, (fun () -> fminnm true 1 2 3)
      "fmov d1, d2", 0x1e604041u, (fun () -> fmovReg true 1 2)
      "fabs d1, d2", 0x1e60c041u, (fun () -> fabs true 1 2)
      "fneg s1, s2", 0x1e214041u, (fun () -> fneg false 1 2)
      "fsqrt d1, d2", 0x1e61c041u, (fun () -> fsqrt true 1 2)
      "fcvt s1, d2", 0x1e624041u, (fun () -> fcvtDtoS 1 2)
      "fcvt d1, s2", 0x1e22c041u, (fun () -> fcvtStoD 1 2)
      "frintn d1, d2", 0x1e644041u, (fun () -> frintn true 1 2)
      "frintp d1, d2", 0x1e64c041u, (fun () -> frintp true 1 2)
      "frintm d1, d2", 0x1e654041u, (fun () -> frintm true 1 2)
      "frintz d1, d2", 0x1e65c041u, (fun () -> frintz true 1 2)
      "frinta d1, d2", 0x1e664041u, (fun () -> frinta true 1 2)
      "frintx d1, d2", 0x1e674041u, (fun () -> frintx true 1 2)
      "frinti d1, d2", 0x1e67c041u, (fun () -> frinti true 1 2)
      "fcmp d1, d2", 0x1e622020u, (fun () -> fcmp true 1 2)
      "fcmp s1, #0.0", 0x1e202028u, (fun () -> fcmpZero false 1)
      "fccmp d1, d2, #5, vc", 0x1e627425u, (fun () -> fccmp true 1 2 5 Cond.VC)
      "fcsel d1, d2, d3, gt", 0x1e63cc41u, (fun () -> fcsel true 1 2 3 Cond.GT)
      "fmov d1, x2", 0x9e670041u, (fun () -> fmovToFp true 1 2)
      "fmov s1, w2", 0x1e270041u, (fun () -> fmovToFp false 1 2)
      "fmov x1, d2", 0x9e660041u, (fun () -> fmovFromFp true 1 2)
      "fmov w1, s2", 0x1e260041u, (fun () -> fmovFromFp false 1 2)
      "scvtf d1, x2", 0x9e620041u, (fun () -> scvtf true true 1 2)
      "scvtf d1, w2", 0x1e620041u, (fun () -> scvtf false true 1 2)
      "scvtf s1, x2", 0x9e220041u, (fun () -> scvtf true false 1 2)
      "ucvtf d1, x2", 0x9e630041u, (fun () -> ucvtf true true 1 2)
      "fcvtzs x1, d2", 0x9e780041u, (fun () -> fcvtzs true true 1 2)
      "fcvtzs w1, d2", 0x1e780041u, (fun () -> fcvtzs false true 1 2)
      "fcvtzu x1, d2", 0x9e790041u, (fun () -> fcvtzu true true 1 2)
      "fcvtzs w1, s2", 0x1e380041u, (fun () -> fcvtzs false false 1 2)
      "fcvtns x1, d2", 0x9e600041u, (fun () -> fcvtns true true 1 2)
      "fcvtms x1, d2", 0x9e700041u, (fun () -> fcvtms true true 1 2)
      "fcvtps x1, d2", 0x9e680041u, (fun () -> fcvtps true true 1 2)
      "fmov d1, #1.0", 0x1e6e1001u, (fun () -> (tryFmovImm true 1 1.0).Value)
      "fmov d1, #0.5", 0x1e6c1001u, (fun () -> (tryFmovImm true 1 0.5).Value)
      "fmov d1, #-2.5", 0x1e709001u, (fun () -> (tryFmovImm true 1 -2.5).Value)
      "fmov s1, #31.0", 0x1e27f001u, (fun () -> (tryFmovImm false 1 31.0).Value)
      "fmov d1, #0.125", 0x1e681001u, (fun () -> (tryFmovImm true 1 0.125).Value)
      "cnt v1.8b, v2.8b", 0x0e205841u, (fun () -> cnt8b 1 2)
      "addv b1, v2.8b", 0x0e31b841u, (fun () -> addv8b 1 2)
      "mov v1.16b, v2.16b", 0x4ea21c41u, (fun () -> movV16 1 2)
      "fmov x1, v2.d[1]", 0x9eae0041u, (fun () -> fmovFromHighD 1 2)
      "fmov v1.d[1], x2", 0x9eaf0041u, (fun () -> fmovToHighD 1 2)    ]

/// PC-relative encoders (offsets relative to the instruction itself).
let private branchCases : (string * uint32 * (unit -> uint32)) list =
    [
      "b .+64", 0x14000010u, (fun () -> b 64)
      "b .-4", 0x17ffffffu, (fun () -> b -4)
      "bl .+1024", 0x94000100u, (fun () -> bl 1024)
      "b.ne .+8", 0x54000041u, (fun () -> bcond Cond.NE 8)
      "b.lt .-16", 0x54ffff8bu, (fun () -> bcond Cond.LT -16)
      "cbz x1, .+12", 0xb4000061u, (fun () -> cbz true 1 12)
      "cbnz w2, .-8", 0x35ffffc2u, (fun () -> cbnz false 2 -8)
      "tbz x3, #40, .+16", 0xb6400083u, (fun () -> tbz 3 40 16)
      "tbnz w3, #3, .-4", 0x371fffe3u, (fun () -> tbnz 3 3 -4)
      "adr x16, .+16", 0x10000090u, (fun () -> adr 16 16)
      "adr x1, .-3", 0x30ffffe1u, (fun () -> adr 1 -3)    ]

let private masmCases () : (string * uint32[] * (unit -> byte[])) list =
    [
      // mov x8, x3
      "mov64 R0,R1", [| 0xaa0303e8u |], (fun () -> Masm.mov W64 R0 R1)
      // mov sp, x3
      "mov64 SP<-R1", [| 0x9100007fu |], (fun () -> Masm.mov W64 Reg.SP R1)
      // mov x3, sp
      "mov64 R1<-SP", [| 0x910003e3u |], (fun () -> Masm.mov W64 R1 Reg.SP)
      // mov w8, w3
      "mov32 R0,R1", [| 0x2a0303e8u |], (fun () -> Masm.mov W32 R0 R1)
      // mov x8, #0xdef0 ; movk x8, #0x9abc, lsl #16 ; movk x8, #0x5678, lsl #32 ; movk x8, #0x1234, lsl #48
      "movImm64 0x123456789ABCDEF0", [| 0xd29bde08u; 0xf2b35788u; 0xf2cacf08u; 0xf2e24688u |], (fun () -> Masm.movImm W64 R0 0x123456789ABCDEF0L)
      // mov x8, #-0x1
      "movImm64 -1", [| 0x92800008u |], (fun () -> Masm.movImm W64 R0 -1L)
      // mov w8, #-0x10000
      "movImm32 0xFFFF0000", [| 0x52bfffe8u |], (fun () -> Masm.movImm W32 R0 0xFFFF0000L)
      // mov x8, #0xbeef ; movk x8, #0xdead, lsl #16 ; movk x8, #0x0, lsl #32 ; movk x8, #0x0, lsl #48
      "movImm64Fixed", [| 0xd297dde8u; 0xf2bbd5a8u; 0xf2c00008u; 0xf2e00008u |], (fun () -> fst (Masm.movImm64Fixed R0 0xDEADBEEFUL))
      // ldr x8, [x3, #0x8]
      "load W64 [R1+8]", [| 0xf9400468u |], (fun () -> Masm.load W64 false R0 (Mem.at R1 8))
      // ldursw x8, [x3, #-0x4]
      "load W32 signed [R1-4]", [| 0xb89fc068u |], (fun () -> Masm.load W32 true R0 (Mem.at R1 -4))
      // mov x16, #0x86a0 ; movk x16, #0x1, lsl #16 ; ldrb w8, [x3, x16]
      "load W8 [R1+100000]", [| 0xd290d410u; 0xf2a00030u; 0x38706868u |], (fun () -> Masm.load W8 false R0 (Mem.at R1 100000))
      // ldr x8, [x3, x2, lsl #3]
      "load W64 [R1+R2*8]", [| 0xf8627868u |], (fun () -> Masm.load W64 false R0 (Mem.idx R1 R2 8 0))
      // add x16, x3, x2, uxtx #2 ; ldrh w8, [x16, #0x6]
      "load W16 [R1+R2*4+6]", [| 0x8b226870u; 0x79400e08u |], (fun () -> Masm.load W16 false R0 (Mem.idx R1 R2 4 6))
      // ldr x8, [sp, #0x10]
      "load W64 [SP+16]", [| 0xf9400be8u |], (fun () -> Masm.load W64 false R0 (Mem.at Reg.SP 16))
      // stur x8, [x29, #-0x8]
      "store W64 [FP-8]", [| 0xf81f83a8u |], (fun () -> Masm.store W64 (Mem.at Reg.FP -8) R0)
      // str wzr, [x3]
      "storeImm W32 [R1] 0", [| 0xb900007fu |], (fun () -> Masm.storeImm W32 (Mem.at R1 0) 0L)
      // mov x15, #0x2a ; str x15, [x3, #0x8]
      "storeImm W64 [R1+8] 42", [| 0xd280054fu; 0xf900046fu |], (fun () -> Masm.storeImm W64 (Mem.at R1 8) 42L)
      // add x8, x3, x2, uxtx #1 ; add x8, x8, #0xc
      "lea R0 [R1+R2*2+12]", [| 0x8b226468u; 0x91003108u |], (fun () -> Masm.lea R0 (Mem.idx R1 R2 2 12))
      // add x8, sp, #0x20
      "lea R0 [SP+32]", [| 0x910083e8u |], (fun () -> Masm.lea R0 (Mem.at Reg.SP 32))
      // ldr w15, [x3, #0x4] ; add w15, w15, #0x1 ; str w15, [x3, #0x4]
      "aluMem Add W32 [R1+4] 1", [| 0xb940046fu; 0x110005efu; 0xb900046fu |], (fun () -> Masm.aluMem Add W32 (Mem.at R1 4) (Imm 1L))
      // add x8, x3, #0x1, lsl #12
      "alu Add W64 R0 R1 imm 4096", [| 0x91400468u |], (fun () -> Masm.alu Add W64 R0 R1 (Imm 4096L))
      // add x8, x3, #0x12, lsl #12 ; add x8, x8, #0x345
      "alu Add W64 R0 R1 imm 0x12345", [| 0x91404868u; 0x910d1508u |], (fun () -> Masm.alu Add W64 R0 R1 (Imm 0x12345L))
      // sub sp, sp, #0x20
      "alu Sub W64 SP SP imm 32", [| 0xd10083ffu |], (fun () -> Masm.alu Sub W64 Reg.SP Reg.SP (Imm 32L))
      // sub sp, sp, x3
      "alu Sub W64 SP SP R1", [| 0xcb2363ffu |], (fun () -> Masm.alu Sub W64 Reg.SP Reg.SP (Rg R1))
      // and x8, x3, #0xfffffffffffffff0
      "alu And W64 R0 R1 imm -16", [| 0x927cec68u |], (fun () -> Masm.alu And W64 R0 R1 (Imm -16L))
      // mov x16, #0x2345 ; movk x16, #0x1, lsl #16 ; and x8, x3, x16
      "alu And W64 R0 R1 imm 0x12345", [| 0xd28468b0u; 0xf2a00030u; 0x8a100068u |], (fun () -> Masm.alu And W64 R0 R1 (Imm 0x12345L))
      // neg w16, w2 ; ror w8, w3, w16
      "alu Rol W32 R0 R1 R2", [| 0x4b0203f0u; 0x1ad02c68u |], (fun () -> Masm.alu Rol W32 R0 R1 (Rg R2))
      // ror x8, x3, #0x38
      "alu Rol W64 R0 R1 imm 8", [| 0x93c3e068u |], (fun () -> Masm.alu Rol W64 R0 R1 (Imm 8L))
      // asr w8, w3, #1
      "alu Sar W32 R0 R1 imm 33", [| 0x13017c68u |], (fun () -> Masm.alu Sar W32 R0 R1 (Imm 33L))
      // rbit x8, x3 ; clz x8, x8
      "unary Ctz W64", [| 0xdac00068u; 0xdac01108u |], (fun () -> Masm.unary Ctz W64 R0 R1)
      // fmov s16, w3 ; cnt.8b v16, v16 ; addv.8b b16, v16 ; fmov w8, s16
      "unary Popcnt W32", [| 0x1e270070u; 0x0e205a10u; 0x0e31ba10u; 0x1e260208u |], (fun () -> Masm.unary Popcnt W32 R0 R1)
      // rev16 w8, w3 ; uxth w8, w8
      "unary Bswap W16", [| 0x5ac00468u; 0x53003d08u |], (fun () -> Masm.unary Bswap W16 R0 R1)
      // smulh x8, x3, x2
      "mulHigh signed", [| 0x9b427c68u |], (fun () -> Masm.mulHigh true R0 R1 R2)
      // sdiv x16, x3, x2 ; msub x3, x16, x2, x3 ; mov x8, x16
      "divRem signed W64 q r", [| 0x9ac20c70u; 0x9b028e03u; 0xaa1003e8u |], (fun () -> Masm.divRem true W64 (ValueSome R0) (ValueSome R1) R1 R2)
      // sxtb x8, w3
      "extend signed W8", [| 0x93401c68u |], (fun () -> Masm.extend true W8 R0 R1)
      // cmn x3, #0x5 ; cset x8, lt
      "setCond CCmp Lt W64 R1 imm -5", [| 0xb100147fu; 0x9a9fa7e8u |], (fun () -> Masm.setCond (BCond.CCmp(Lt, W64, R1, Imm -5L)) R0)
      // tst w3, #0xff ; cset x8, ne
      "setCond CTest W32 imm 0xff", [| 0x72001c7fu; 0x9a9f07e8u |], (fun () -> Masm.setCond (BCond.CTest(false, W32, R1, Imm 0xFFL)) R0)
      // fcmp d0, d1 ; cset x8, ls
      "setCond CFloat FLe Double", [| 0x1e612000u; 0x9a9f87e8u |], (fun () -> Masm.setCond (BCond.CFloat(FLe, Double, FReg.F0, FReg.F1)) R0)
      // mul x16, x3, x2 ; smulh x17, x3, x2 ; cmp x17, x16, asr #63 ; mov x8, x16 ; cset x0, ne
      "setCond CMulOverflows W64", [| 0x9b027c70u; 0x9b427c71u; 0xeb90fe3fu; 0xaa1003e8u; 0x9a9f07e0u |], (fun () -> Masm.setCond (BCond.CMulOverflows(W64, R0, R1, Rg R2)) R7)
      // mov w17, #0xa ; smull x16, w3, w17 ; cmp x16, w16, sxtw ; mov w8, w16 ; cset x0, ne
      "setCond CMulOverflows W32", [| 0x52800151u; 0x9b317c70u; 0xeb30c21fu; 0x2a1003e8u; 0x9a9f07e0u |], (fun () -> Masm.setCond (BCond.CMulOverflows(W32, R0, R1, Imm 10L)) R7)
      // subs w8, w3, #0x1 ; cset x0, vs
      "setCond CAddOverflows W32 imm -1", [| 0x71000468u; 0x9a9f77e0u |], (fun () -> Masm.setCond (BCond.CAddOverflows(W32, R0, R1, Imm -1L)) R7)
      // ldr x16, [x2, #0x10] ; cmp x3, x16 ; cset x8, hi
      "setCond CCmpMem GtU W64", [| 0xf9400850u; 0xeb10007fu; 0x9a9f97e8u |], (fun () -> Masm.setCond (BCond.CCmpMem(GtU, W64, R1, Mem.at R2 16)) R0)
      // cmp w3, w2 ; csel x8, x3, x2, eq
      "select CCmp Eq W32", [| 0x6b02007fu; 0x9a820068u |], (fun () -> Masm.select (BCond.CCmp(Eq, W32, R1, Rg R2)) W64 R0 R1 R2)
      // fmin d0, d1, d2
      "fBin FMin Double", [| 0x1e625820u |], (fun () -> Masm.fBin FMin Double FReg.F0 FReg.F1 FReg.F2)
      // frintm s0, s1
      "fUnary FFloor Single", [| 0x1e254020u |], (fun () -> Masm.fUnary FFloor Single FReg.F0 FReg.F1)
      // fcvt s0, d1
      "fConvert to Single", [| 0x1e624020u |], (fun () -> Masm.fConvert Single FReg.F0 FReg.F1)
      // uxth w16, w3 ; ucvtf d0, w16
      "intToFloat unsigned W16 Double", [| 0x53003c70u; 0x1e630200u |], (fun () -> Masm.intToFloat false W16 Double FReg.F0 R1)
      // fcvtzs x16, d1 ; cmn x16, #0x1 ; fccmp d1, d1, #0x1, vc ; mov x17, #-0x8000000000000000 ; csel x8, x17, x16, vs
      "floatToInt MinOnInvalid signed W64 Double", [| 0x9e780030u; 0xb100061fu; 0x1e617421u; 0xd2f00011u; 0x9a906228u |], (fun () -> Masm.floatToInt MinOnInvalid true W64 Double R0 FReg.F1)
      // fcvtzs x16, s1 ; cmp x16, w16, sxtw ; fccmp s1, s1, #0x0, eq ; mov w17, #-0x80000000 ; csel w8, w16, w17, eq
      "floatToInt MinOnInvalid signed W32 Single", [| 0x9e380030u; 0xeb30c21fu; 0x1e210420u; 0x52b00011u; 0x1a910208u |], (fun () -> Masm.floatToInt MinOnInvalid true W32 Single R0 FReg.F1)
      // fcvtzs x16, d1 ; cmp xzr, x16, lsr #32 ; fccmp d1, d1, #0x0, eq ; mov w17, #-0x80000000 ; csel w8, w16, w17, eq
      "floatToInt MinOnInvalid unsigned W32 Double", [| 0x9e780030u; 0xeb5083ffu; 0x1e610420u; 0x52b00011u; 0x1a910208u |], (fun () -> Masm.floatToInt MinOnInvalid false W32 Double R0 FReg.F1)
      // fcvtzu x16, d1 ; fcvtzs x17, d1 ; cmn x16, #0x1 ; ccmp x17, #0x0, #0x8, ne ; fccmp d1, d1, #0x8, ge ; mov x17, #-0x8000000000000000 ; csel x8, x16, x17, ge
      "floatToInt MinOnInvalid unsigned W64 Double", [| 0x9e790030u; 0x9e780031u; 0xb100061fu; 0xfa401a28u; 0x1e61a428u; 0xd2f00011u; 0x9a91a208u |], (fun () -> Masm.floatToInt MinOnInvalid false W64 Double R0 FReg.F1)
      // fcvtzu w8, d1
      "floatToInt Saturate unsigned W32 Double", [| 0x1e790028u |], (fun () -> Masm.floatToInt Saturate false W32 Double R0 FReg.F1)
      // ldr d0, [x3, x2, lsl #3]
      "fLoad Double [R1+R2*8]", [| 0xfc627860u |], (fun () -> Masm.fLoad Double FReg.F0 (Mem.idx R1 R2 8 0))
      // stur s0, [x3, #-0x4]
      "fStore Single [R1-4]", [| 0xbc1fc060u |], (fun () -> Masm.fStore Single (Mem.at R1 -4) FReg.F0)
      // fmov x8, d1
      "fBitsToReg Double", [| 0x9e660028u |], (fun () -> Masm.fBitsToReg Double R0 FReg.F1)
      // fmov s0, w3
      "regToFBits Single", [| 0x1e270060u |], (fun () -> Masm.regToFBits Single FReg.F0 R1)
      // add x16, x3, #0x8 ; ldar w8, [x16]
      "atomicLoad W32 [R1+8]", [| 0x91002070u; 0x88dffe08u |], (fun () -> Masm.atomicLoad W32 R0 (Mem.at R1 8))
      // stlr x8, [x3]
      "atomicStore W64 [R1]", [| 0xc89ffc68u |], (fun () -> Masm.atomicStore W64 (Mem.at R1 0) R0)
      // neg x15, x2 ; ldaddal x15, x8, [x3]
      "atomicRmw ASub W64", [| 0xcb0203efu; 0xf8ef0068u |], (fun () -> Masm.atomicRmw ASub W64 R0 (Mem.at R1 0) R2)
      // mvn x15, x2 ; ldclralb w15, w8, [x3]
      "atomicRmw AAnd W8", [| 0xaa2203efu; 0x38ef1068u |], (fun () -> Masm.atomicRmw AAnd W8 R0 (Mem.at R1 0) R2)
      // swpalh w2, w8, [x3]
      "atomicRmw AXchg W16", [| 0x78e28068u |], (fun () -> Masm.atomicRmw AXchg W16 R0 (Mem.at R1 0) R2)
      // mov x15, x2 ; casal x15, x0, [x3] ; mov x8, x15
      "compareExchange W64", [| 0xaa0203efu; 0xc8effc60u; 0xaa0f03e8u |], (fun () -> Masm.compareExchange W64 R0 (Mem.at R1 0) R2 R7)
      // dmb ish
      "fence", [| 0xd5033bbfu |], (fun () -> Masm.fence ())
      // stp x2, x3, [sp, #-0x20]! ; str x8, [sp, #0x10]
      "push [R0;R1;R2]", [| 0xa9be0fe2u; 0xf9000be8u |], (fun () -> Masm.push [ R0; R1; R2 ])
      // ldr x8, [sp, #0x10] ; ldp x2, x3, [sp], #0x20
      "pop [R0;R1;R2]", [| 0xf9400be8u; 0xa8c20fe2u |], (fun () -> Masm.pop [ R0; R1; R2 ])
      // str x19, [sp, #-0x10]!
      "push [R3]", [| 0xf81f0ff3u |], (fun () -> Masm.push [ Reg.R3 ])
      // ldr x19, [sp], #0x10
      "pop [R3]", [| 0xf84107f3u |], (fun () -> Masm.pop [ Reg.R3 ])
      // sub sp, sp, #0x30
      "adjustSp -48", [| 0xd100c3ffu |], (fun () -> Masm.adjustSp -48)
      // add sp, sp, #0x10, lsl #12
      "adjustSp 0x10000", [| 0x914043ffu |], (fun () -> Masm.adjustSp 0x10000)
      // stp x29, x30, [sp, #-0x10]! ; mov x29, sp
      "enterFrame", [| 0xa9bf7bfdu; 0x910003fdu |], (fun () -> Masm.enterFrame ())
      // mov sp, x29 ; ldp x29, x30, [sp], #0x10
      "leaveFrame", [| 0x910003bfu; 0xa8c17bfdu |], (fun () -> Masm.leaveFrame ())
      // blr x3
      "callReg R1", [| 0xd63f0060u |], (fun () -> Masm.callReg R1)
      // br x3
      "jumpReg R1", [| 0xd61f0060u |], (fun () -> Masm.jumpReg R1)
      // ret
      "ret", [| 0xd65f03c0u |], (fun () -> Masm.ret ())
      // cbz x3, <pc>
      "branch CZero short", [| 0xb4000003u |], (fun () -> fst (Masm.branch (BCond.CZero R1) false))
      // cbnz x3, <pc> ; b <pc>
      "branch CZero long", [| 0xb5000043u; 0x14000000u |], (fun () -> fst (Masm.branch (BCond.CZero R1) true))
      // mov w16, #0x2345 ; movk w16, #0x1, lsl #16 ; cmp w3, w16 ; b.lo <pc> ; b <pc>
      "branch CCmp GeU W32 imm 0x12345 long", [| 0x528468b0u; 0x72a00030u; 0x6b10007fu; 0x54000043u; 0x14000000u |], (fun () -> fst (Masm.branch (BCond.CCmp(GeU, W32, R1, Imm 0x12345L)) true))
      // b <pc>
      "jump", [| 0x14000000u |], (fun () -> fst (Masm.jump true))
      // bl <pc>
      "callRel", [| 0x94000000u |], (fun () -> fst (Masm.callRel ()))
      // mov x16, #0x0 ; movk x16, #0x0, lsl #16 ; movk x16, #0x0, lsl #32 ; movk x16, #0x0, lsl #48 ; blr x16
      "callAbs", [| 0xd2800010u; 0xf2a00010u; 0xf2c00010u; 0xf2e00010u; 0xd63f0200u |], (fun () -> fst (Masm.callAbs ()))
      // mov x16, #0x0 ; movk x16, #0x0, lsl #16 ; movk x16, #0x0, lsl #32 ; movk x16, #0x0, lsl #48 ; br x16
      "jumpAbs", [| 0xd2800010u; 0xf2a00010u; 0xf2c00010u; 0xf2e00010u; 0xd61f0200u |], (fun () -> fst (Masm.jumpAbs ()))
      // adr x8, <pc>
      "leaRel R0", [| 0x10000008u |], (fun () -> fst (Masm.leaRel R0))
      // udf #0x7
      "trap 7", [| 0x00000007u |], (fun () -> Masm.trap 7)
      // brk #0
      "breakpoint", [| 0xd4200000u |], (fun () -> Masm.breakpoint ())
      // nop ; nop
      "nops 8", [| 0xd503201fu; 0xd503201fu |], (fun () -> Masm.nops 8)
      // yield
      "spinHint", [| 0xd503203fu |], (fun () -> Masm.spinHint ())
      // mrs x8, CNTVCT_EL0
      "readCycleCounter R0", [| 0xd53be048u |], (fun () -> Masm.readCycleCounter R0)
      // cmp x2, #0x8 ; b.lo <pc> ; ldr x16, [x3], #0x8 ; str x16, [x8], #0x8 ; sub x2, x2, #0x8 ; cmp x2, #0x8 ; b.hs <pc> ; cbz x2, <pc> ; ldrb w16, [x3], #0x1 ; strb w16, [x8], #0x1 ; subs x2, x2, #0x1 ; b.ne <pc>
      "copyBytes", [| 0xf100205fu; 0x540000c3u; 0xf8408470u; 0xf8008510u; 0xd1002042u; 0xf100205fu; 0x54ffff82u; 0xb40000a2u; 0x38401470u; 0x38001510u; 0xf1000442u; 0x54ffffa1u |], (fun () -> Masm.copyBytes R0 R1 R2)
      // uxtb w16, w3 ; orr x16, x16, x16, lsl #8 ; orr x16, x16, x16, lsl #16 ; orr x16, x16, x16, lsl #32 ; cmp x2, #0x8 ; b.lo <pc> ; str x16, [x8], #0x8 ; sub x2, x2, #0x8 ; cmp x2, #0x8 ; b.hs <pc> ; cbz x2, <pc> ; strb w16, [x8], #0x1 ; subs x2, x2, #0x1 ; b.ne <pc>
      "fillBytes", [| 0x53001c70u; 0xaa102210u; 0xaa104210u; 0xaa108210u; 0xf100205fu; 0x540000a3u; 0xf8008510u; 0xd1002042u; 0xf100205fu; 0x54ffffa2u; 0xb4000082u; 0x38001510u; 0xf1000442u; 0x54ffffc1u |], (fun () -> Masm.fillBytes R0 R1 R2)
      // carry-chain & 128-bit NEON SIMD
      "addFlags W64", [| 0xab020068u |], (fun () -> Masm.addFlags W64 R0 R1 (Rg R2))
      "adc W64", [| 0xba020068u |], (fun () -> Masm.adc W64 R0 R1 (Rg R2))
      "subFlags W64", [| 0xeb020068u |], (fun () -> Masm.subFlags W64 R0 R1 (Rg R2))
      "sbb W64", [| 0xfa020068u |], (fun () -> Masm.sbb W64 R0 R1 (Rg R2))
      "carryToReg", [| 0x9a9f37e8u |], (fun () -> Masm.carryToReg R0)
      "borrowToReg", [| 0x9a9f27e8u |], (fun () -> Masm.borrowToReg R0)
      "vLoad [R1+16]", [| 0x3dc00460u |], (fun () -> Masm.vLoad VReg.V0 (Mem.at R1 16))
      "vStore [R1+32]", [| 0x3d800861u |], (fun () -> Masm.vStore (Mem.at R1 32) VReg.V1)
      "vXor", [| 0x6e221c20u |], (fun () -> Masm.vXor VReg.V0 VReg.V1 VReg.V2)
      "vAnd", [| 0x4e221c20u |], (fun () -> Masm.vAnd VReg.V0 VReg.V1 VReg.V2)
      "vOr", [| 0x4ea21c20u |], (fun () -> Masm.vOr VReg.V0 VReg.V1 VReg.V2)
      "vAdd32", [| 0x4ea28420u |], (fun () -> Masm.vAdd32 VReg.V0 VReg.V1 VReg.V2)
      "vAdd64", [| 0x4ee28420u |], (fun () -> Masm.vAdd64 VReg.V0 VReg.V1 VReg.V2)
      "vSub32", [| 0x6ea28420u |], (fun () -> Masm.vSub32 VReg.V0 VReg.V1 VReg.V2)
      "vSub64", [| 0x6ee28420u |], (fun () -> Masm.vSub64 VReg.V0 VReg.V1 VReg.V2)
      "vShl V32x4 7", [| 0x4f275420u |], (fun () -> Masm.vShl V32x4 VReg.V0 VReg.V1 7)
      "vShr V32x4 25", [| 0x6f270420u |], (fun () -> Masm.vShr V32x4 VReg.V0 VReg.V1 25)
      "vRotl32 7", [| 0x4f275430u; 0x6f270420u; 0x4eb01c00u |], (fun () -> Masm.vRotl32 VReg.V0 VReg.V1 7)    ]

let private words (bytes: byte[]) =
    Array.init (bytes.Length / 4) (fun i -> BitConverter.ToUInt32(bytes, i * 4))

let runAll () : int =
    let mutable failures = 0
    let mutable passes = 0
    let fail (name: string) (msg: string) =
        failures <- failures + 1
        printfn "FAIL arm64-encoding %s: %s" name msg
    let ok () = passes <- passes + 1
    // 1. raw encoders
    for (asm, expected, enc) in encoderCases @ branchCases do
        let got = try enc () with e -> fail asm e.Message; 0u
        if got = expected then ok () else fail asm (sprintf "got 0x%08x expected 0x%08x" got expected)
    for (asm, w, _) in branchCases do
        let off = getPcRelOffset w
        if setPcRelOffset w off = w then ok () else fail asm "pc-relative offset roundtrip"
    for v in [ 0UL; UInt64.MaxValue; 0x1234UL; 5UL ] do
        if (tryEncodeBitmask true v).IsNone then ok () else fail (sprintf "bitmask 0x%X" v) "should not be encodable"
    // 2. Masm sequences (cross-target)
    Target.withTarget Target.Arm64 (fun () ->
        for (name, expected, emit) in masmCases () do
            match (try Ok(emit ()) with e -> Error e.Message) with
            | Error m -> fail name m
            | Ok bytes ->
                let got = words bytes
                if got = expected then ok ()
                else fail name (sprintf "got [%s] expected [%s]" (got |> Array.map (sprintf "%08x") |> String.concat " ") (expected |> Array.map (sprintf "%08x") |> String.concat " "))
        // 3. sites
        let m = Masm.current ()
        let expectThrow name f =
            match (try f (); None with _ -> Some()) with
            | Some() -> ok ()
            | None -> fail name "expected an exception"
        let roundtrip name (bytes: byte[], site: Site) (siteAddr: int64) (target: int64) =
            let code = Array.append (Array.zeroCreate 8) bytes
            let s = { site with Pos = site.Pos + 8 }
            if m.SiteReaches(s, siteAddr, target) then ok () else fail name "SiteReaches false"
            m.PatchSite(code, 0, s, siteAddr, target)
            let back = m.ReadSite(code, 0, s, siteAddr)
            if back = target then ok () else fail name (sprintf "ReadSite 0x%X expected 0x%X" back target)
        let a = 0x460000001000L
        for (name, enc) in [ "branch short", (fun () -> Masm.branch (BCond.CCmp(Lt, W64, R1, Rg R2)) false)
                             "branch cbz short", (fun () -> Masm.branch (BCond.CZero R1) false) ] do
            for t in [ a + 4L; a - 4L; a + (1L <<< 20) - 4L; a - (1L <<< 20) ] do roundtrip name (enc ()) a t
            expectThrow (name + " out of reach") (fun () -> let (b, s) = enc () in m.PatchSite(b, 0, s, a, a + (1L <<< 20)))
            expectThrow (name + " misaligned") (fun () -> let (b, s) = enc () in m.PatchSite(b, 0, s, a, a + 2L))
        for (name, enc) in [ "branch long", (fun () -> Masm.branch (BCond.CCmp(Lt, W64, R1, Rg R2)) true)
                             "jump", (fun () -> Masm.jump true); "callRel", (fun () -> Masm.callRel ()) ] do
            for t in [ a + 4L; a - 4L; a + (1L <<< 27) - 4L; a - (1L <<< 27) ] do roundtrip name (enc ()) a t
            expectThrow (name + " out of reach") (fun () -> let (b, s) = enc () in m.PatchSite(b, 0, s, a, a + (1L <<< 27)))
        for t in [ a + 1L; a - 3L; a + (1L <<< 20) - 1L; a - (1L <<< 20) ] do roundtrip "leaRel" (Masm.leaRel R0) a t
        expectThrow "leaRel out of reach" (fun () -> let (b, s) = Masm.leaRel R0 in m.PatchSite(b, 0, s, a, a + (1L <<< 20)))
        for t in [ 0L; -1L; 0x7FFF_1234_5678_9ABCL ] do
            roundtrip "callAbs" (Masm.callAbs ()) a t
            roundtrip "movImm64Fixed" (Masm.movImm64Fixed R0 0UL) a t
        // patched branch encodes the right instruction
        let (b, s) = Masm.branch (BCond.CCmp(Eq, W64, R1, Rg R2)) false
        m.PatchSite(b, 0, s, 100L, 100L + 64L)
        if words b = [| cmpReg true 3 2; bcond Js.Asm.Arm64Asm.Cond.EQ 64 |] then ok () else fail "patched b.eq" "wrong words")
    printfn "arm64 encoding tests: %d passed, %d failed" passes failures
    failures
