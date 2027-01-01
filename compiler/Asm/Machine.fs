/// Target-neutral machine model shared by every backend and every emitter.
///
/// Emitters (LowCodeGen, FSharpCodeGen, js/Compile, BaselineV4, wasm) describe
/// code with these types and the `Masm` operations; each target backend
/// (X64Masm, Arm64Masm) encodes them. Nothing here names an x64 or AArch64
/// register, instruction or flag. See docs/BACKENDS.md.
module Js.Asm.Machine

// ============================================================================
// Registers
// ============================================================================

/// The abstract general-purpose register file: 14 general registers plus the
/// stack and frame pointers. Every target maps each abstract register to one
/// physical register (`Abi.physical`); emitters never see physical numbers.
///
/// Abstract registers carry NO calling-convention role. Roles (return value,
/// argument i, callee-saved, allocation pointer, heap base, ...) come from
/// `Abi` / the JIT convention and differ per target: e.g. on AArch64 the
/// return register and argument 0 are the same register.
type Reg =
    | R0 = 0
    | R1 = 1
    | R2 = 2
    | R3 = 3
    | SP = 4
    | FP = 5
    | R6 = 6
    | R7 = 7
    | R8 = 8
    | R9 = 9
    | R10 = 10
    | R11 = 11
    | R12 = 12
    | R13 = 13
    | R14 = 14
    | R15 = 15
    /// Extended GPRs available on 32-GPR RISC targets (AArch64, PPC64-BE);
    /// never allocated on x86-64 or PPC32-BE.
    | R16 = 16
    | R17 = 17
    | R18 = 18
    | R19 = 19
    | R20 = 20
    | R21 = 21
    | R22 = 22
    | R23 = 23
    | R24 = 24
    | R25 = 25

/// Abstract floating-point / vector registers F0..F15 (64-bit scalar use).
type FReg =
    | F0 = 0 | F1 = 1 | F2 = 2 | F3 = 3 | F4 = 4 | F5 = 5 | F6 = 6 | F7 = 7
    | F8 = 8 | F9 = 9 | F10 = 10 | F11 = 11 | F12 = 12 | F13 = 13 | F14 = 14 | F15 = 15

/// Abstract 128-bit SIMD vector registers V0..V15 (XMM0..XMM15 on x64,
/// Q0..Q15 / V0.16B..V15.16B on AArch64; aliases F0..F15).
type VReg =
    | V0 = 0 | V1 = 1 | V2 = 2 | V3 = 3 | V4 = 4 | V5 = 5 | V6 = 6 | V7 = 7
    | V8 = 8 | V9 = 9 | V10 = 10 | V11 = 11 | V12 = 12 | V13 = 13 | V14 = 14 | V15 = 15

/// Lane geometry for 128-bit SIMD vector shift/lane operations.
type VLane =
    | V16x8
    | V32x4
    | V64x2

// ============================================================================
// Operands
// ============================================================================

/// Operation / access width. Integer operations are W32 or W64; W32 results
/// are zero-extended into the full register on every target. W8/W16 exist for
/// memory accesses and extensions only.
type Width =
    | W8
    | W16
    | W32
    | W64

module Width =
    let bytes w = match w with W8 -> 1 | W16 -> 2 | W32 -> 4 | W64 -> 8
    let bits w = bytes w * 8

/// Floating-point precision.
type Prec =
    | Single
    | Double

/// A memory operand: [Base + Index * Scale + Disp]. Scale is 1, 2, 4 or 8.
/// Any displacement is legal; a backend materializes what its addressing
/// modes cannot encode.
[<Struct>]
type Mem =
    { Base: Reg
      Index: Reg voption
      Scale: int
      Disp: int }

module Mem =
    let at (b: Reg) (disp: int) = { Base = b; Index = ValueNone; Scale = 1; Disp = disp }
    let idx (b: Reg) (i: Reg) (scale: int) (disp: int) =
        if scale <> 1 && scale <> 2 && scale <> 4 && scale <> 8 then invalidArg "scale" (sprintf "scale %d" scale)
        { Base = b; Index = ValueSome i; Scale = scale; Disp = disp }

/// Second source operand of integer operations: a register or any 64-bit
/// immediate (backends materialize immediates their encodings cannot hold).
[<Struct>]
type Operand =
    | Rg of reg: Reg
    | Imm of imm: int64

// ============================================================================
// Operations
// ============================================================================

/// Two-source integer ALU operations: dst = a OP b.
/// Shift/rotate counts are taken modulo the width (as on every supported target).
type AluOp =
    | Add
    | Sub
    | And
    | Or
    | Xor
    | Mul      // low half of the product
    | Shl
    | Shr      // logical
    | Sar      // arithmetic
    | Rol
    | Ror

type UnaryOp =
    | Neg
    | Not
    | Clz       // count leading zeros (width when zero)
    | Ctz       // count trailing zeros (width when zero)
    | Popcnt
    | Bswap     // byte reverse within the width

type FBinOp =
    | FAdd
    | FSub
    | FMul
    | FDiv
    /// IEEE minimum/maximum as JS Math.min/max and Wasm f64.min/max define
    /// them: NaN if either operand is NaN; -0 < +0.
    | FMin
    | FMax

type FUnaryOp =
    | FNeg
    | FAbs
    | FSqrt
    | FRoundNearestEven
    | FFloor
    | FCeil
    | FTrunc

/// What a float -> integer truncation produces when the value is NaN or out
/// of range. Language semantics choose; each backend implements both.
type TruncMode =
    /// Clamp to the integer range, NaN -> 0 (Wasm trunc_sat, Java).
    /// Signed: [MIN, MAX]; unsigned: [0, 2^w - 1].
    | Saturate
    /// The bit pattern 0x80000000 / 0x8000000000000000 when the value is NaN
    /// or trunc(v) is outside the destination range (signed: [MIN, MAX];
    /// unsigned: [0, 2^w)), so callers can test for it (JS ToInt32 fast
    /// paths). For signed conversions that pattern is also the valid result
    /// for v = MIN exactly; callers that care must range-check.
    | MinOnInvalid

/// C11 / LLVM atomic memory ordering.
type MemOrder =
    | Relaxed
    | Acquire
    | Release
    | AcqRel
    | SeqCst

type AtomicOp =
    | AAdd
    | ASub
    | AAnd
    | ANand
    | AOr
    | AXor
    | AXchg
    | AMax
    | AMin
    | AUMax
    | AUMin

// ============================================================================
// Conditions (fused compare-and-test; there is no flags register in the model)
// ============================================================================

type Cmp =
    | Eq
    | Ne
    | Lt  // signed
    | Le
    | Gt
    | Ge
    | LtU // unsigned
    | LeU
    | GtU
    | GeU

module Cmp =
    let negate c =
        match c with
        | Eq -> Ne | Ne -> Eq | Lt -> Ge | Ge -> Lt | Le -> Gt | Gt -> Le
        | LtU -> GeU | GeU -> LtU | LeU -> GtU | GtU -> LeU
    /// The condition with operands swapped (a < b  <=>  b > a).
    let swap c =
        match c with
        | Eq -> Eq | Ne -> Ne | Lt -> Gt | Gt -> Lt | Le -> Ge | Ge -> Le
        | LtU -> GtU | GtU -> LtU | LeU -> GeU | GeU -> LeU

/// Float comparisons. All ordered relations are FALSE when either operand is
/// NaN; FNe is TRUE when either is NaN (IEEE != semantics, as in JS and Wasm).
type FCmp =
    | FEq
    | FNe
    | FLt
    | FLe
    | FGt
    | FGe
    | FUnordered
    | FOrdered

module FCmp =
    let negate c =
        match c with
        | FEq -> FNe | FNe -> FEq | FUnordered -> FOrdered | FOrdered -> FUnordered
        // !(a < b) is "a >= b or unordered": not expressible as a single FCmp.
        | FLt | FLe | FGt | FGe -> invalidArg "c" "negating an ordered float relation needs an explicit unordered branch"
