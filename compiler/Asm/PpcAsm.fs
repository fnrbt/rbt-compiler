/// PowerPC Big-Endian (PPC64-BE 970/Cell PPE & PPC32-BE 7447A G4) ISA encoder.
///
/// Freestanding, zero external dependencies. Every instruction is a fixed-width
/// 32-bit Big-Endian word (`toBytes` emits MSB first).
///
/// All encodings are verified bit-for-bit against LLVM (`clang --target=powerpc64-unknown-linux-gnu`
/// and `--target=powerpc-unknown-linux-gnu`) in `test-cps/PpcEmuTests.fs`.
module Js.Asm.PpcAsm

open System

// ============================================================================
// Big-Endian Byte Serialization Helpers
// ============================================================================

/// Encode a single 32-bit PowerPC instruction word to 4 Big-Endian bytes.
let inline toBytes (w: uint32) : byte[] =
    [| byte (w >>> 24); byte (w >>> 16); byte (w >>> 8); byte w |]

/// Encode an array of 32-bit PowerPC instruction words to Big-Endian bytes.
let toBytesArray (ws: uint32[]) : byte[] =
    let out = Array.zeroCreate<byte> (ws.Length * 4)
    for i = 0 to ws.Length - 1 do
        let w = ws.[i]
        let o = i * 4
        out.[o] <- byte (w >>> 24)
        out.[o + 1] <- byte (w >>> 16)
        out.[o + 2] <- byte (w >>> 8)
        out.[o + 3] <- byte w
    out

/// Read a Big-Endian 32-bit instruction word from `code` at byte offset `idx`.
let inline readWord (code: byte[]) (idx: int) : uint32 =
    (uint32 code.[idx] <<< 24)
    ||| (uint32 code.[idx + 1] <<< 16)
    ||| (uint32 code.[idx + 2] <<< 8)
    ||| uint32 code.[idx + 3]

/// Write a Big-Endian 32-bit instruction word into `code` at byte offset `idx`.
let inline writeWord (code: byte[]) (idx: int) (w: uint32) : unit =
    code.[idx] <- byte (w >>> 24)
    code.[idx + 1] <- byte (w >>> 16)
    code.[idx + 2] <- byte (w >>> 8)
    code.[idx + 3] <- byte w

/// Write a Big-Endian 16-bit integer into `buf` at `idx`.
let inline writeU16BE (buf: byte[]) (idx: int) (v: uint16) : unit =
    buf.[idx] <- byte (v >>> 8)
    buf.[idx + 1] <- byte v

/// Write a Big-Endian 32-bit integer into `buf` at `idx`.
let inline writeU32BE (buf: byte[]) (idx: int) (v: uint32) : unit =
    writeWord buf idx v

/// Write a Big-Endian 64-bit integer into `buf` at `idx`.
let inline writeU64BE (buf: byte[]) (idx: int) (v: uint64) : unit =
    buf.[idx] <- byte (v >>> 56)
    buf.[idx + 1] <- byte (v >>> 48)
    buf.[idx + 2] <- byte (v >>> 40)
    buf.[idx + 3] <- byte (v >>> 32)
    buf.[idx + 4] <- byte (v >>> 24)
    buf.[idx + 5] <- byte (v >>> 16)
    buf.[idx + 6] <- byte (v >>> 8)
    buf.[idx + 7] <- byte v

/// Read a Big-Endian 16-bit integer from `buf` at `idx`.
let inline readU16BE (buf: byte[]) (idx: int) : uint16 =
    (uint16 buf.[idx] <<< 8) ||| uint16 buf.[idx + 1]

/// Read a Big-Endian 64-bit integer from `buf` at `idx`.
let inline readU64BE (buf: byte[]) (idx: int) : uint64 =
    (uint64 buf.[idx] <<< 56)
    ||| (uint64 buf.[idx + 1] <<< 48)
    ||| (uint64 buf.[idx + 2] <<< 40)
    ||| (uint64 buf.[idx + 3] <<< 32)
    ||| (uint64 buf.[idx + 4] <<< 24)
    ||| (uint64 buf.[idx + 5] <<< 16)
    ||| (uint64 buf.[idx + 6] <<< 8)
    ||| uint64 buf.[idx + 7]

// ============================================================================
// Register Conventions & Abstract Register Mappings
// ============================================================================

module Regs =
    /// Volatile scratch 0 (never used as rA in D-form/addi/addis/load/store).
    [<Literal>]
    let SCR0 = 0
    /// Stack pointer (16-byte aligned with backchain at [r1 + 0]).
    [<Literal>]
    let SP = 1
    /// TOC / SDA2 pointer (reserved, never clobbered).
    [<Literal>]
    let TOC = 2
    /// Volatile scratch 1 (safe as base register rA).
    [<Literal>]
    let SCR1 = 12
    /// TLS / SDA thread pointer (reserved, never clobbered).
    [<Literal>]
    let TLS = 13
    /// Frame pointer (callee-saved).
    [<Literal>]
    let FP = 31
    /// Volatile FP scratch register (`f0`; `f1..f13` are native FP args, `f1` is FP return).
    [<Literal>]
    let FSCR = 0

    /// PPC64-BE abstract Machine.Reg (0..25) -> physical GPR (r0..r31):
    ///   R0→r9 (JIT result)  R1→r6 (arg3)  R2→r5 (arg2)  R3→r14 (callee-saved)
    ///   SP→r1               FP→r31        R6→r4 (arg1)  R7→r3 (arg0/ret)
    ///   R8→r7 (arg4)        R9→r8 (arg5)  R10→r10       R11→r11
    ///   R12→r15 (allocPtr)  R13→r16       R14→r17 (heapBase) R15→r18
    ///   R16..R25 → r19..r28 (extended callee-saved GPRs)
    /// Reserved: r0 (SCR0), r2 (TOC), r12 (SCR1), r13 (TLS).
    let abstractMap64 : int[] =
        [| 9; 6; 5; 14; 1; 31; 4; 3; 7; 8; 10; 11; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28 |]

    /// PPC32-BE abstract Machine.Reg (0..15) -> (hiGpr, loGpr) 32-bit physical register pairs.
    /// Single-word 32-bit pointer registers (SP=r1, FP=r31, R12=r15, R14=r17) have hi = -1
    /// (their upper 32 bits are architecturally zero on 32-bit PowerPC).
    /// Native 64-bit SVR4 Big-Endian arg/ret pairs:
    ///   arg0/ret (R7) = r3:r4, arg1/ret2 (R6) = r5:r6, arg2 (R2) = r7:r8, arg3 (R1) = r9:r10.
    /// Callee-saved: R3=(r14,r28), R12=r15, R13=(r16,r29), R14=r17, R15=(r18,r30), FP=r31.
    /// Reserved: r0 (SCR0), r1 (SP), r2 (TOC), r12 (SCR1), r13 (TLS).
    let abstractPairs32 : struct (int * int)[] =
        [| struct (11, 19)  // R0  (JIT result)
           struct (9, 10)   // R1  (arg3: r9:r10)
           struct (7, 8)    // R2  (arg2: r7:r8)
           struct (14, 28)  // R3  (callee-saved)
           struct (-1, 1)   // SP  (r1, 32-bit pointer)
           struct (-1, 31)  // FP  (r31, 32-bit pointer)
           struct (5, 6)    // R6  (arg1/ret2: r5:r6)
           struct (3, 4)    // R7  (arg0/ret: r3:r4)
           struct (20, 21)  // R8
           struct (22, 23)  // R9
           struct (24, 25)  // R10
           struct (26, 27)  // R11
           struct (-1, 15)  // R12 (allocPtr, 32-bit pointer, callee-saved)
           struct (16, 29)  // R13 (callee-saved)
           struct (-1, 17)  // R14 (heapBase, 32-bit pointer, callee-saved)
           struct (18, 30)  // R15 (callee-saved)
        |]

    /// Primary (low-word) GPR per abstract Machine.Reg on PPC32-BE (for Abi.ppc32be.Physical).
    let abstractMap32 : int[] =
        abstractPairs32 |> Array.map (fun struct (_, lo) -> lo)

    /// Abstract FReg (F0..F15) -> physical FPR (f1..f16). `f0` is reserved as `FSCR`.
    /// `f1..f8` match PowerPC ABI FP argument registers 0..7; `f1` is the FP return register.
    let fAbstractMap : int[] = Array.init 16 (fun i -> i + 1)

// ============================================================================
// Special Purpose Registers (SPR) & Condition Codes
// ============================================================================

module Spr =
    [<Literal>]
    let XER = 1
    [<Literal>]
    let LR = 8
    [<Literal>]
    let CTR = 9
    [<Literal>]
    let TBL = 268
    [<Literal>]
    let TBU = 269

/// PowerPC Condition Register bit indices inside CR0 (0..3).
module CrBit =
    [<Literal>]
    let LT = 0
    [<Literal>]
    let GT = 1
    [<Literal>]
    let EQ = 2
    [<Literal>]
    let SO = 3  // Summary Overflow / FP Unordered (UN)

/// PowerPC Branch Options (BO field, 5 bits).
module Bo =
    /// Branch if CR[BI] == 0 (false).
    [<Literal>]
    let False = 4
    /// Branch if CR[BI] == 1 (true).
    [<Literal>]
    let True = 12
    /// Branch always (unconditional).
    [<Literal>]
    let Always = 20

/// Condition descriptor: branch when CR[Bi] == (Bo = Bo.True).
[<Struct>]
type Cond =
    { Bo: int
      Bi: int }

module Cond =
    let LT = { Bo = Bo.True;  Bi = CrBit.LT }
    let GE = { Bo = Bo.False; Bi = CrBit.LT }
    let GT = { Bo = Bo.True;  Bi = CrBit.GT }
    let LE = { Bo = Bo.False; Bi = CrBit.GT }
    let EQ = { Bo = Bo.True;  Bi = CrBit.EQ }
    let NE = { Bo = Bo.False; Bi = CrBit.EQ }
    let SO = { Bo = Bo.True;  Bi = CrBit.SO }
    let NS = { Bo = Bo.False; Bi = CrBit.SO }

    let invert (c: Cond) : Cond =
        { Bo = (if c.Bo = Bo.True then Bo.False else Bo.True); Bi = c.Bi }

// ============================================================================
// Low-Level Format Builders
// ============================================================================

let inline private reg5 (r: int) =
    if uint32 r > 31u then invalidArg "r" (sprintf "PowerPC register out of range: %d" r)
    uint32 r

let inline private cr3 (bf: int) =
    if uint32 bf > 7u then invalidArg "bf" (sprintf "CR field out of range: %d" bf)
    uint32 bf

let inline private formD (op: uint32) (a: int) (b: int) (imm16: int) : uint32 =
    (op <<< 26) ||| (reg5 a <<< 21) ||| (reg5 b <<< 16) ||| (uint32 imm16 &&& 0xFFFFu)

let inline private formDS (op: uint32) (a: int) (b: int) (disp: int) (xo: uint32) : uint32 =
    if (disp &&& 3) <> 0 || disp < -32768 || disp > 32764 then
        invalidArg "disp" (sprintf "DS-form displacement must be 4-byte aligned in [-32768, 32764]: %d" disp)
    (op <<< 26) ||| (reg5 a <<< 21) ||| (reg5 b <<< 16) ||| (uint32 disp &&& 0xFFFCu) ||| (xo &&& 3u)

let inline private formX (op: uint32) (a: int) (b: int) (c: int) (xo: uint32) (rc: bool) : uint32 =
    (op <<< 26) ||| (reg5 a <<< 21) ||| (reg5 b <<< 16) ||| (reg5 c <<< 11) ||| ((xo &&& 0x3FFu) <<< 1) ||| (if rc then 1u else 0u)

let inline private formXO (rd: int) (ra: int) (rb: int) (oe: bool) (xo: uint32) (rc: bool) : uint32 =
    (31u <<< 26)
    ||| (reg5 rd <<< 21)
    ||| (reg5 ra <<< 16)
    ||| (reg5 rb <<< 11)
    ||| (if oe then 1u <<< 10 else 0u)
    ||| ((xo &&& 0x1FFu) <<< 1)
    ||| (if rc then 1u else 0u)

let inline private formM (op: uint32) (rs: int) (ra: int) (shOrRb: int) (mb: int) (me: int) (rc: bool) : uint32 =
    (op <<< 26)
    ||| (reg5 rs <<< 21)
    ||| (reg5 ra <<< 16)
    ||| (reg5 shOrRb <<< 11)
    ||| (reg5 mb <<< 6)
    ||| (reg5 me <<< 1)
    ||| (if rc then 1u else 0u)

let inline private formMD (rs: int) (ra: int) (sh: int) (m: int) (xo: uint32) (rc: bool) : uint32 =
    if uint32 sh > 63u then invalidArg "sh" (sprintf "MD-form shift out of range: %d" sh)
    if uint32 m > 63u then invalidArg "m" (sprintf "MD-form mask bit out of range: %d" m)
    (30u <<< 26)
    ||| (reg5 rs <<< 21)
    ||| (reg5 ra <<< 16)
    ||| ((uint32 sh &&& 31u) <<< 11)
    ||| ((uint32 m &&& 31u) <<< 6)
    ||| (((uint32 m >>> 5) &&& 1u) <<< 5)
    ||| ((xo &&& 7u) <<< 2)
    ||| (((uint32 sh >>> 5) &&& 1u) <<< 1)
    ||| (if rc then 1u else 0u)

let inline private formMDS (rs: int) (ra: int) (rb: int) (m: int) (xo: uint32) (rc: bool) : uint32 =
    if uint32 m > 63u then invalidArg "m" (sprintf "MDS-form mask bit out of range: %d" m)
    (30u <<< 26)
    ||| (reg5 rs <<< 21)
    ||| (reg5 ra <<< 16)
    ||| (reg5 rb <<< 11)
    ||| ((uint32 m &&& 31u) <<< 6)
    ||| (((uint32 m >>> 5) &&& 1u) <<< 5)
    ||| ((xo &&& 0xFu) <<< 1)
    ||| (if rc then 1u else 0u)

let inline private formA (op: uint32) (frd: int) (fra: int) (frb: int) (frc: int) (xo: uint32) (rc: bool) : uint32 =
    (op <<< 26)
    ||| (reg5 frd <<< 21)
    ||| (reg5 fra <<< 16)
    ||| (reg5 frb <<< 11)
    ||| (reg5 frc <<< 6)
    ||| ((xo &&& 0x1Fu) <<< 1)
    ||| (if rc then 1u else 0u)

// ============================================================================
// Integer Arithmetic & Logical Immediate (D-form)
// ============================================================================

let inline addi (rd: int) (ra: int) (simm16: int) = formD 14u rd ra simm16
let inline addis (rd: int) (ra: int) (simm16: int) = formD 15u rd ra simm16
let inline li (rd: int) (simm16: int) = addi rd 0 simm16
let inline lis (rd: int) (simm16: int) = addis rd 0 simm16

let inline addic (rd: int) (ra: int) (simm16: int) = formD 12u rd ra simm16
let inline addic_dot (rd: int) (ra: int) (simm16: int) = formD 13u rd ra simm16
let inline subfic (rd: int) (ra: int) (simm16: int) = formD 8u rd ra simm16
let inline mulli (rd: int) (ra: int) (simm16: int) = formD 7u rd ra simm16

let inline ori (ra: int) (rs: int) (uimm16: int) = formD 24u rs ra uimm16
let inline oris (ra: int) (rs: int) (uimm16: int) = formD 25u rs ra uimm16
let inline xori (ra: int) (rs: int) (uimm16: int) = formD 26u rs ra uimm16
let inline xoris (ra: int) (rs: int) (uimm16: int) = formD 27u rs ra uimm16
let inline andi_dot (ra: int) (rs: int) (uimm16: int) = formD 28u rs ra uimm16
let inline andis_dot (ra: int) (rs: int) (uimm16: int) = formD 29u rs ra uimm16

/// Architectural NOP (`ori 0, 0, 0` = `0x60000000`).
let inline nop () = 0x60000000u

/// Low-priority spin-wait hint (`or 27, 27, 27` = `0x7F7BDB78`; NOP on G4/G5, yield hint on Cell/POWER).
let inline yieldHint () = 0x7F7BDB78u

// ============================================================================
// Integer Arithmetic (XO-form, 32-bit & 64-bit)
// ============================================================================

let inline add (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 266u false
let inline add_dot (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 266u true
let inline addo_dot (rd: int) (ra: int) (rb: int) = formXO rd ra rb true 266u true
let inline addc (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 10u false
let inline addc_dot (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 10u true
let inline adde (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 138u false
let inline adde_dot (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 138u true
let inline addze (rd: int) (ra: int) = formXO rd ra 0 false 202u false
let inline addme (rd: int) (ra: int) = formXO rd ra 0 false 234u false

/// rd := rb - ra (note PowerPC subf operand order!).
let inline subf (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 40u false
let inline subf_dot (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 40u true
let inline subfo_dot (rd: int) (ra: int) (rb: int) = formXO rd ra rb true 40u true
let inline subfc (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 8u false
let inline subfc_dot (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 8u true
let inline subfe (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 136u false
let inline subfe_dot (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 136u true
let inline subfze (rd: int) (ra: int) = formXO rd ra 0 false 200u false
let inline subfme (rd: int) (ra: int) = formXO rd ra 0 false 232u false
let inline neg (rd: int) (ra: int) = formXO rd ra 0 false 104u false
let inline neg_dot (rd: int) (ra: int) = formXO rd ra 0 false 104u true

// 32-bit multiply & divide (PPC32 & PPC64)
let inline mullw (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 235u false
let inline mullwo_dot (rd: int) (ra: int) (rb: int) = formXO rd ra rb true 235u true
let inline mulhw (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 75u false
let inline mulhwu (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 11u false
let inline divw (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 491u false
let inline divwu (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 459u false

// 64-bit multiply & divide (PPC64 only)
let inline mulld (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 233u false
let inline mulldo_dot (rd: int) (ra: int) (rb: int) = formXO rd ra rb true 233u true
let inline mulhd (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 73u false
let inline mulhdu (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 9u false
let inline divd (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 489u false
let inline divdu (rd: int) (ra: int) (rb: int) = formXO rd ra rb false 457u false

// ============================================================================
// Integer Logical, Extend, Count Leading Zeros (X-form)
// ============================================================================

let inline and_ (ra: int) (rs: int) (rb: int) = formX 31u rs ra rb 28u false
let inline and_dot (ra: int) (rs: int) (rb: int) = formX 31u rs ra rb 28u true
let inline andc (ra: int) (rs: int) (rb: int) = formX 31u rs ra rb 60u false
let inline or_ (ra: int) (rs: int) (rb: int) = formX 31u rs ra rb 444u false
let inline or_dot (ra: int) (rs: int) (rb: int) = formX 31u rs ra rb 444u true
let inline mr (ra: int) (rs: int) = or_ ra rs rs
let inline orc (ra: int) (rs: int) (rb: int) = formX 31u rs ra rb 412u false
let inline xor_ (ra: int) (rs: int) (rb: int) = formX 31u rs ra rb 316u false
let inline nor (ra: int) (rs: int) (rb: int) = formX 31u rs ra rb 124u false
let inline not_ (ra: int) (rs: int) = nor ra rs rs
let inline eqv (ra: int) (rs: int) (rb: int) = formX 31u rs ra rb 284u false
let inline nand (ra: int) (rs: int) (rb: int) = formX 31u rs ra rb 476u false

let inline extsb (ra: int) (rs: int) = formX 31u rs ra 0 954u false
let inline extsh (ra: int) (rs: int) = formX 31u rs ra 0 922u false
/// 64-bit sign-extend word (PPC64 only).
let inline extsw (ra: int) (rs: int) = formX 31u rs ra 0 986u false

let inline cntlzw (ra: int) (rs: int) = formX 31u rs ra 0 26u false
/// 64-bit count leading zeros (PPC64 only).
let inline cntlzd (ra: int) (rs: int) = formX 31u rs ra 0 58u false

// ============================================================================
// Shifts & Rotates (32-bit M-form/X-form & 64-bit MD-form/X-form)
// ============================================================================

// 32-bit shifts & rotates (PPC32 & PPC64)
let inline slw (ra: int) (rs: int) (rb: int) = formX 31u rs ra rb 24u false
let inline srw (ra: int) (rs: int) (rb: int) = formX 31u rs ra rb 536u false
let inline sraw (ra: int) (rs: int) (rb: int) = formX 31u rs ra rb 792u false
let inline srawi (ra: int) (rs: int) (sh: int) =
    if uint32 sh > 31u then invalidArg "sh" (sprintf "srawi shift out of range: %d" sh)
    formX 31u rs ra sh 824u false

let inline rlwinm (ra: int) (rs: int) (sh: int) (mb: int) (me: int) = formM 21u rs ra sh mb me false
let inline rlwnm (ra: int) (rs: int) (rb: int) (mb: int) (me: int) = formM 23u rs ra rb mb me false
let inline rlwimi (ra: int) (rs: int) (sh: int) (mb: int) (me: int) = formM 20u rs ra sh mb me false

/// 32-bit shift left immediate (`rlwinm ra, rs, n, 0, 31-n`).
let inline slwi (ra: int) (rs: int) (n: int) = rlwinm ra rs n 0 (31 - n)
/// 32-bit logical shift right immediate (`rlwinm ra, rs, 32-n, n, 31`).
let inline srwi (ra: int) (rs: int) (n: int) = rlwinm ra rs ((32 - n) &&& 31) n 31
/// 32-bit rotate left immediate (`rlwinm ra, rs, n, 0, 31`).
let inline rotlwi (ra: int) (rs: int) (n: int) = rlwinm ra rs (n &&& 31) 0 31
/// Clear high `n` bits of low 32 bits (`rlwinm ra, rs, 0, n, 31`).
let inline clrlwi (ra: int) (rs: int) (n: int) = rlwinm ra rs 0 n 31

// 64-bit shifts & rotates (PPC64 only)
let inline sld (ra: int) (rs: int) (rb: int) = formX 31u rs ra rb 27u false
let inline srd (ra: int) (rs: int) (rb: int) = formX 31u rs ra rb 539u false
let inline srad (ra: int) (rs: int) (rb: int) = formX 31u rs ra rb 794u false
let inline sradi (ra: int) (rs: int) (sh: int) =
    if uint32 sh > 63u then invalidArg "sh" (sprintf "sradi shift out of range: %d" sh)
    (31u <<< 26)
    ||| (reg5 rs <<< 21)
    ||| (reg5 ra <<< 16)
    ||| ((uint32 sh &&& 31u) <<< 11)
    ||| (413u <<< 2)
    ||| (((uint32 sh >>> 5) &&& 1u) <<< 1)

let inline rldicl (ra: int) (rs: int) (sh: int) (mb: int) = formMD rs ra sh mb 0u false
let inline rldicr (ra: int) (rs: int) (sh: int) (me: int) = formMD rs ra sh me 1u false
let inline rldic (ra: int) (rs: int) (sh: int) (mb: int) = formMD rs ra sh mb 2u false
let inline rldimi (ra: int) (rs: int) (sh: int) (mb: int) = formMD rs ra sh mb 3u false
let inline rldcl (ra: int) (rs: int) (rb: int) (mb: int) = formMDS rs ra rb mb 8u false
let inline rldcr (ra: int) (rs: int) (rb: int) (me: int) = formMDS rs ra rb me 9u false

/// 64-bit shift left immediate (`rldicr ra, rs, n, 63-n`).
let inline sldi (ra: int) (rs: int) (n: int) = rldicr ra rs n (63 - n)
/// 64-bit logical shift right immediate (`rldicl ra, rs, 64-n, n`).
let inline srdi (ra: int) (rs: int) (n: int) = rldicl ra rs ((64 - n) &&& 63) n
/// 64-bit clear high `n` bits (`rldicl ra, rs, 0, n`).
let inline clrldi (ra: int) (rs: int) (n: int) = rldicl ra rs 0 n
/// 64-bit rotate left immediate (`rldicl ra, rs, n, 0`).
let inline rotldi (ra: int) (rs: int) (n: int) = rldicl ra rs (n &&& 63) 0

// ============================================================================
// Integer Compares (D-form & X-form, 32-bit & 64-bit)
// ============================================================================

let inline cmpwi (bf: int) (ra: int) (simm16: int) =
    (11u <<< 26) ||| (cr3 bf <<< 23) ||| (reg5 ra <<< 16) ||| (uint32 simm16 &&& 0xFFFFu)

let inline cmplwi (bf: int) (ra: int) (uimm16: int) =
    (10u <<< 26) ||| (cr3 bf <<< 23) ||| (reg5 ra <<< 16) ||| (uint32 uimm16 &&& 0xFFFFu)

let inline cmpdi (bf: int) (ra: int) (simm16: int) =
    (11u <<< 26) ||| (cr3 bf <<< 23) ||| (1u <<< 21) ||| (reg5 ra <<< 16) ||| (uint32 simm16 &&& 0xFFFFu)

let inline cmpldi (bf: int) (ra: int) (uimm16: int) =
    (10u <<< 26) ||| (cr3 bf <<< 23) ||| (1u <<< 21) ||| (reg5 ra <<< 16) ||| (uint32 uimm16 &&& 0xFFFFu)

let inline cmpw (bf: int) (ra: int) (rb: int) =
    (31u <<< 26) ||| (cr3 bf <<< 23) ||| (reg5 ra <<< 16) ||| (reg5 rb <<< 11)

let inline cmplw (bf: int) (ra: int) (rb: int) =
    (31u <<< 26) ||| (cr3 bf <<< 23) ||| (reg5 ra <<< 16) ||| (reg5 rb <<< 11) ||| (32u <<< 1)

let inline cmpd (bf: int) (ra: int) (rb: int) =
    (31u <<< 26) ||| (cr3 bf <<< 23) ||| (1u <<< 21) ||| (reg5 ra <<< 16) ||| (reg5 rb <<< 11)

let inline cmpld (bf: int) (ra: int) (rb: int) =
    (31u <<< 26) ||| (cr3 bf <<< 23) ||| (1u <<< 21) ||| (reg5 ra <<< 16) ||| (reg5 rb <<< 11) ||| (32u <<< 1)

// ============================================================================
// Memory Loads & Stores (D-form, DS-form, X-form, Byte-Reversed)
// ============================================================================

// D-form loads & stores (PPC32 & PPC64)
let inline lbz (rd: int) (disp: int) (ra: int) = formD 34u rd ra disp
let inline lbzu (rd: int) (disp: int) (ra: int) = formD 35u rd ra disp
let inline lhz (rd: int) (disp: int) (ra: int) = formD 40u rd ra disp
let inline lhzu (rd: int) (disp: int) (ra: int) = formD 41u rd ra disp
let inline lha (rd: int) (disp: int) (ra: int) = formD 42u rd ra disp
let inline lhau (rd: int) (disp: int) (ra: int) = formD 43u rd ra disp
let inline lwz (rd: int) (disp: int) (ra: int) = formD 32u rd ra disp
let inline lwzu (rd: int) (disp: int) (ra: int) = formD 33u rd ra disp

let inline stb (rs: int) (disp: int) (ra: int) = formD 38u rs ra disp
let inline stbu (rs: int) (disp: int) (ra: int) = formD 39u rs ra disp
let inline sth (rs: int) (disp: int) (ra: int) = formD 44u rs ra disp
let inline sthu (rs: int) (disp: int) (ra: int) = formD 45u rs ra disp
let inline stw (rs: int) (disp: int) (ra: int) = formD 36u rs ra disp
let inline stwu (rs: int) (disp: int) (ra: int) = formD 37u rs ra disp

// DS-form 64-bit loads & stores (PPC64 only; disp must be 4-byte aligned!)
let inline ld (rd: int) (disp: int) (ra: int) = formDS 58u rd ra disp 0u
let inline ldu (rd: int) (disp: int) (ra: int) = formDS 58u rd ra disp 1u
let inline lwa (rd: int) (disp: int) (ra: int) = formDS 58u rd ra disp 2u
let inline std (rs: int) (disp: int) (ra: int) = formDS 62u rs ra disp 0u
let inline stdu (rs: int) (disp: int) (ra: int) = formDS 62u rs ra disp 1u

// X-form indexed loads & stores
let inline lbzx (rd: int) (ra: int) (rb: int) = formX 31u rd ra rb 87u false
let inline lhzx (rd: int) (ra: int) (rb: int) = formX 31u rd ra rb 279u false
let inline lhax (rd: int) (ra: int) (rb: int) = formX 31u rd ra rb 343u false
let inline lwzx (rd: int) (ra: int) (rb: int) = formX 31u rd ra rb 23u false
let inline lwax (rd: int) (ra: int) (rb: int) = formX 31u rd ra rb 341u false
let inline ldx (rd: int) (ra: int) (rb: int) = formX 31u rd ra rb 21u false

let inline stbx (rs: int) (ra: int) (rb: int) = formX 31u rs ra rb 215u false
let inline sthx (rs: int) (ra: int) (rb: int) = formX 31u rs ra rb 407u false
let inline stwx (rs: int) (ra: int) (rb: int) = formX 31u rs ra rb 151u false
let inline stdx (rs: int) (ra: int) (rb: int) = formX 31u rs ra rb 149u false

// Byte-reversed indexed loads & stores
let inline lhbrx (rd: int) (ra: int) (rb: int) = formX 31u rd ra rb 790u false
let inline lwbrx (rd: int) (ra: int) (rb: int) = formX 31u rd ra rb 534u false
let inline sthbrx (rs: int) (ra: int) (rb: int) = formX 31u rs ra rb 918u false
let inline stwbrx (rs: int) (ra: int) (rb: int) = formX 31u rs ra rb 662u false

// ============================================================================
// Branches & Condition Register Ops (I-form, B-form, XL-form)
// ============================================================================

/// Unconditional PC-relative branch (`b target`), byte offset in [-33554432, +33554428], 4-byte aligned.
let inline b (relBytes: int) : uint32 =
    if (relBytes &&& 3) <> 0 || relBytes < -33554432 || relBytes > 33554428 then
        invalidArg "relBytes" (sprintf "b offset out of range: %d" relBytes)
    (18u <<< 26) ||| (uint32 relBytes &&& 0x03FFFFFCu)

/// Unconditional PC-relative branch and link (`bl target`).
let inline bl (relBytes: int) : uint32 =
    b relBytes ||| 1u

/// Conditional PC-relative branch (`bc bo, bi, target`), byte offset in [-32768, +32764], 4-byte aligned.
let inline bc (bo: int) (bi: int) (relBytes: int) : uint32 =
    if (relBytes &&& 3) <> 0 || relBytes < -32768 || relBytes > 32764 then
        invalidArg "relBytes" (sprintf "bc offset out of range: %d" relBytes)
    (16u <<< 26) ||| (reg5 bo <<< 21) ||| (reg5 bi <<< 16) ||| (uint32 relBytes &&& 0xFFFCu)

/// Conditional branch and link (`bcl bo, bi, target`).
let inline bcl (bo: int) (bi: int) (relBytes: int) : uint32 =
    bc bo bi relBytes ||| 1u

/// Architectural link-stack-neutral PC capture: `bcl 20, 31, .+4` (`0x429F0005`).
let inline bclGetPc () : uint32 = bcl 20 31 4

/// Conditional branch using `Cond`.
let inline bcond (c: Cond) (relBytes: int) : uint32 = bc c.Bo c.Bi relBytes

let inline bclr (bo: int) (bi: int) (lk: bool) = formX 19u bo bi 0 16u lk
let inline bcctr (bo: int) (bi: int) (lk: bool) = formX 19u bo bi 0 528u lk

let inline blr () = 0x4E800020u
let inline bctr () = 0x4E800420u
let inline bctrl () = 0x4E800421u

// CR logical ops (XL-form)
let inline crand (bt: int) (ba: int) (bb: int) = formX 19u bt ba bb 257u false
let inline crandc (bt: int) (ba: int) (bb: int) = formX 19u bt ba bb 129u false
let inline creqv (bt: int) (ba: int) (bb: int) = formX 19u bt ba bb 289u false
let inline crnand (bt: int) (ba: int) (bb: int) = formX 19u bt ba bb 225u false
let inline crnor (bt: int) (ba: int) (bb: int) = formX 19u bt ba bb 33u false
let inline cror (bt: int) (ba: int) (bb: int) = formX 19u bt ba bb 449u false
let inline crorc (bt: int) (ba: int) (bb: int) = formX 19u bt ba bb 417u false
let inline crxor (bt: int) (ba: int) (bb: int) = formX 19u bt ba bb 193u false

let inline mfcr (rd: int) = formX 31u rd 0 0 19u false
let inline mtcrf (fxm: int) (rs: int) =
    (31u <<< 26) ||| (reg5 rs <<< 21) ||| ((uint32 fxm &&& 0xFFu) <<< 12) ||| (144u <<< 1)

// ============================================================================
// SPR, TimeBase, System Call, Traps, Atomics, Memory Barriers
// ============================================================================

let inline private encodeSpr10 (spr: int) : uint32 =
    if uint32 spr > 1023u then invalidArg "spr" (sprintf "SPR out of range: %d" spr)
    (((uint32 spr &&& 0x1Fu) <<< 5) ||| ((uint32 spr >>> 5) &&& 0x1Fu)) <<< 11

let inline mfspr (rd: int) (spr: int) : uint32 =
    (31u <<< 26) ||| (reg5 rd <<< 21) ||| encodeSpr10 spr ||| (339u <<< 1)

let inline mtspr (spr: int) (rs: int) : uint32 =
    (31u <<< 26) ||| (reg5 rs <<< 21) ||| encodeSpr10 spr ||| (467u <<< 1)

let inline mflr (rd: int) = mfspr rd Spr.LR
let inline mtlr (rs: int) = mtspr Spr.LR rs
let inline mfctr (rd: int) = mfspr rd Spr.CTR
let inline mtctr (rs: int) = mtspr Spr.CTR rs
let inline mfxer (rd: int) = mfspr rd Spr.XER
let inline mtxer (rs: int) = mtspr Spr.XER rs
/// Move from Time Base Lower (`mfspr rd, 268`, canonical clang encoding on both PPC32 & PPC64).
let inline mftb (rd: int) = mfspr rd Spr.TBL
/// Move from Time Base Upper (`mfspr rd, 269`).
let inline mftbu (rd: int) = mfspr rd Spr.TBU

/// System call (`sc` = `0x44000002`).
let inline sc () = 0x44000002u

/// Trap word (`tw to, ra, rb`). `tw 31, 0, 0` (`0x7FE00008`) is unconditional `trap`.
let inline tw (toBits: int) (ra: int) (rb: int) = formX 31u toBits ra rb 4u false
/// Trap word immediate (`twi to, ra, simm16`). `twi 31, 0, code` carries diagnostic trap code!
let inline twi (toBits: int) (ra: int) (simm16: int) = formD 3u toBits ra simm16
/// Unconditional trap (`tw 31, 0, 0` = `0x7FE00008`).
let inline trap () = tw 31 0 0
/// Diagnostic unconditional trap encoding `code` in the 16-bit immediate (`twi 31, 0, code`).
let inline trapCode (code: int) = twi 31 0 (code &&& 0xFFFF)

// LL/SC Atomics
let inline lwarx (rd: int) (ra: int) (rb: int) = formX 31u rd ra rb 20u false
let inline stwcx_dot (rs: int) (ra: int) (rb: int) = formX 31u rs ra rb 150u true
/// 64-bit load doubleword and reserve indexed (PPC64 only).
let inline ldarx (rd: int) (ra: int) (rb: int) = formX 31u rd ra rb 84u false
/// 64-bit store doubleword conditional indexed (PPC64 only).
let inline stdcx_dot (rs: int) (ra: int) (rb: int) = formX 31u rs ra rb 214u true

// Memory Barriers
let inline sync () = 0x7C0004ACu
let inline lwsync () = 0x7C2004ACu
let inline eieio () = 0x7C0006ACu
let inline isync () = 0x4C00012Cu

// ============================================================================
// IEEE-754 Floating-Point (Double & Single — Hardware FPU on G4 7447A & G5 970)
// ============================================================================

let inline lfs (frd: int) (disp: int) (ra: int) = formD 48u frd ra disp
let inline lfsu (frd: int) (disp: int) (ra: int) = formD 49u frd ra disp
let inline lfd (frd: int) (disp: int) (ra: int) = formD 50u frd ra disp
let inline lfdu (frd: int) (disp: int) (ra: int) = formD 51u frd ra disp

let inline stfs (frs: int) (disp: int) (ra: int) = formD 52u frs ra disp
let inline stfsu (frs: int) (disp: int) (ra: int) = formD 53u frs ra disp
let inline stfd (frs: int) (disp: int) (ra: int) = formD 54u frs ra disp
let inline stfdu (frs: int) (disp: int) (ra: int) = formD 55u frs ra disp

let inline lfsx (frd: int) (ra: int) (rb: int) = formX 31u frd ra rb 535u false
let inline lfdx (frd: int) (ra: int) (rb: int) = formX 31u frd ra rb 599u false
let inline stfsx (frs: int) (ra: int) (rb: int) = formX 31u frs ra rb 663u false
let inline stfdx (frs: int) (ra: int) (rb: int) = formX 31u frs ra rb 727u false

// Unary FP
let inline fmr (frd: int) (frb: int) = formX 63u frd 0 frb 72u false
let inline fneg (frd: int) (frb: int) = formX 63u frd 0 frb 40u false
let inline fabs (frd: int) (frb: int) = formX 63u frd 0 frb 264u false
let inline fnabs (frd: int) (frb: int) = formX 63u frd 0 frb 136u false
let inline frsp (frd: int) (frb: int) = formX 63u frd 0 frb 12u false

// Binary & FMA Double (op=63)
let inline fadd (frd: int) (fra: int) (frb: int) = formA 63u frd fra frb 0 21u false
let inline fsub (frd: int) (fra: int) (frb: int) = formA 63u frd fra frb 0 20u false
let inline fmul (frd: int) (fra: int) (frc: int) = formA 63u frd fra 0 frc 25u false
let inline fdiv (frd: int) (fra: int) (frb: int) = formA 63u frd fra frb 0 18u false
let inline fsqrt (frd: int) (frb: int) = formA 63u frd 0 frb 0 22u false
let inline fmadd (frd: int) (fra: int) (frc: int) (frb: int) = formA 63u frd fra frb frc 29u false
let inline fmsub (frd: int) (fra: int) (frc: int) (frb: int) = formA 63u frd fra frb frc 28u false
let inline fnmadd (frd: int) (fra: int) (frc: int) (frb: int) = formA 63u frd fra frb frc 31u false
let inline fnmsub (frd: int) (fra: int) (frc: int) (frb: int) = formA 63u frd fra frb frc 30u false

// Binary Single (op=59)
let inline fadds (frd: int) (fra: int) (frb: int) = formA 59u frd fra frb 0 21u false
let inline fsubs (frd: int) (fra: int) (frb: int) = formA 59u frd fra frb 0 20u false
let inline fmuls (frd: int) (fra: int) (frc: int) = formA 59u frd fra 0 frc 25u false
let inline fdivs (frd: int) (fra: int) (frb: int) = formA 59u frd fra frb 0 18u false
let inline fsqrts (frd: int) (frb: int) = formA 59u frd 0 frb 0 22u false

// FP Compare & Conversions
let inline fcmpu (bf: int) (fra: int) (frb: int) =
    (63u <<< 26) ||| (cr3 bf <<< 23) ||| (reg5 fra <<< 16) ||| (reg5 frb <<< 11)

let inline fcmpo (bf: int) (fra: int) (frb: int) =
    (63u <<< 26) ||| (cr3 bf <<< 23) ||| (reg5 fra <<< 16) ||| (reg5 frb <<< 11) ||| (32u <<< 1)

/// Convert floating-point to 32-bit signed integer with round toward zero (PPC32 & PPC64).
let inline fctiwz (frd: int) (frb: int) = formX 63u frd 0 frb 15u false
/// Convert floating-point to 32-bit signed integer using FPSCR rounding mode (PPC32 & PPC64).
let inline fctiw (frd: int) (frb: int) = formX 63u frd 0 frb 14u false
/// Convert 64-bit signed integer in FPR to double (PPC64 only).
let inline fcfid (frd: int) (frb: int) = formX 63u frd 0 frb 846u false
/// Convert double to 64-bit signed integer in FPR, round toward zero (PPC64 only).
let inline fctidz (frd: int) (frb: int) = formX 63u frd 0 frb 815u false
/// Convert double to 64-bit signed integer in FPR using FPSCR rounding mode (PPC64 only).
let inline fctid (frd: int) (frb: int) = formX 63u frd 0 frb 814u false

let inline mffs (frd: int) = formX 63u frd 0 0 583u false
let inline mtfsf (fm: int) (frb: int) =
    (63u <<< 26) ||| ((uint32 fm &&& 0xFFu) <<< 17) ||| (reg5 frb <<< 11) ||| (711u <<< 1)

// ============================================================================
// Immediate Materialization Sequences
// ============================================================================

/// Shortest 32-bit immediate load into `rd` (1-2 instructions, sign-extended on PPC64).
let movImm32Signed (rd: int) (v: int32) : uint32[] =
    if v >= -32768 && v <= 32767 then
        [| li rd v |]
    else
        let hi = v >>> 16
        let lo = v &&& 0xFFFF
        if lo = 0 then [| lis rd hi |]
        else [| lis rd hi; ori rd rd lo |]

/// Shortest unsigned 32-bit immediate load into `rd` (zero-extended on PPC64!).
let movImm32Unsigned (rd: int) (is64: bool) (u: uint32) : uint32[] =
    if u <= 0x7FFFu then
        [| li rd (int u) |]
    elif not is64 then
        let hi = int (int16 (u >>> 16))
        let lo = int (u &&& 0xFFFFu)
        if lo = 0 then [| lis rd hi |]
        else [| lis rd hi; ori rd rd lo |]
    else
        // On PPC64, `lis` sign-extends bit 31 into bits 63..32!
        if (u &&& 0x80000000u) = 0u then
            let hi = int (u >>> 16)
            let lo = int (u &&& 0xFFFFu)
            if lo = 0 then [| lis rd hi |]
            else [| lis rd hi; ori rd rd lo |]
        else
            let hi = int (u >>> 16)
            let lo = int (u &&& 0xFFFFu)
            if hi = 0 then [| li rd 0; ori rd rd lo |]
            elif lo = 0 then [| li rd 0; oris rd rd hi |]
            else [| li rd 0; oris rd rd hi; ori rd rd lo |]

/// Shortest 64-bit immediate load into `rd` (PPC64 only, 1-5 instructions).
let movImm64 (rd: int) (u: uint64) : uint32[] =
    let s = int64 u
    if s >= -32768L && s <= 32767L then
        [| li rd (int s) |]
    elif s >= -2147483648L && s <= 2147483647L then
        movImm32Signed rd (int32 s)
    elif u <= 0xFFFFFFFFUL then
        movImm32Unsigned rd true (uint32 u)
    else
        let hi32 = uint32 (u >>> 32)
        let lo32 = uint32 u
        let w = ResizeArray<uint32>(5)
        w.AddRange(movImm32Signed rd (int32 hi32))
        w.Add(sldi rd rd 32)
        let loHi = int (lo32 >>> 16)
        let loLo = int (lo32 &&& 0xFFFFu)
        if loHi <> 0 then w.Add(oris rd rd loHi)
        if loLo <> 0 then w.Add(ori rd rd loLo)
        w.ToArray()

/// Fixed 5-instruction (20-byte) patchable 64-bit immediate load (PPC64).
let movImm64Fixed (rd: int) (u: uint64) : uint32[] =
    let h1 = int (int16 (u >>> 48))
    let h0 = int ((u >>> 32) &&& 0xFFFFUL)
    let l1 = int ((u >>> 16) &&& 0xFFFFUL)
    let l0 = int (u &&& 0xFFFFUL)
    [| lis rd h1
       ori rd rd h0
       sldi rd rd 32
       oris rd rd l1
       ori rd rd l0 |]

/// Fixed 2-instruction (8-byte) patchable 32-bit immediate load (PPC32).
let movImm32Fixed (rd: int) (u: uint32) : uint32[] =
    let hi = int (int16 (u >>> 16))
    let lo = int (u &&& 0xFFFFu)
    [| lis rd hi
       ori rd rd lo |]
