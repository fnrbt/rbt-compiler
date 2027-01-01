/// The backend interface: conditions, patch sites and the macro-assembler
/// (`IMasm`) every target implements. See docs/BACKENDS.md.
module Js.Asm.BackendInterface

open Js.Asm.Machine

// ============================================================================
// Conditions
// ============================================================================

/// A fused test: the backend emits whatever compare/test the condition needs
/// together with the consumer (branch, set, select). No flags state is visible
/// to emitters and nothing may assume flags survive between instructions.
type Cond =
    // ---- general forms ----
    /// a CMP b (signed/unsigned per Cmp) at the given width.
    | CCmp of Cmp * Width * Reg * Operand
    /// reg CMP [mem] at the given width (signed/unsigned per Cmp). Clobbers no
    /// abstract register (A64 loads into backend scratch). For hot leaves with
    /// no free register, e.g. comparing against RuntimeContext fields.
    | CCmpMem of Cmp * Width * Reg * Mem
    /// Compare memory to a sign-extended immediate at the given width.
    | CMemEq of equal: bool * Width * Mem * int32
    /// (a AND b) == 0 when `zero`, else (a AND b) != 0.
    | CTest of zero: bool * Width * Reg * Operand
    /// Float comparison (see FCmp for NaN semantics).
    | CFloat of FCmp * Prec * FReg * FReg
    /// dst := a + b (width); the condition is "signed overflow occurred".
    | CAddOverflows of Width * dst: Reg * a: Reg * b: Operand
    /// dst := a - b; true on signed overflow.
    | CSubOverflows of Width * dst: Reg * a: Reg * b: Operand
    /// dst := a * b (low half); true when the signed result does not fit the width.
    | CMulOverflows of Width * dst: Reg * a: Reg * b: Operand
    // ---- shorthands ----
    // CEqual..CAbove: 64-bit register compares. CEqual32..CAbove32: 32-bit
    // register compares. CxxxImm32: 64-BIT compare of the register against a
    // sign-extended 32-bit immediate ("Imm32" names the immediate, not the width).
    | CZero of Reg          // reg == 0
    | CNotZero of Reg       // reg != 0
    | CEqual of Reg * Reg
    | CNotEqual of Reg * Reg
    | CLess of Reg * Reg    // signed
    | CGreater of Reg * Reg
    | CBelow of Reg * Reg   // unsigned
    | CAbove of Reg * Reg
    | CEqual32 of Reg * Reg
    | CNotEqual32 of Reg * Reg
    | CLess32 of Reg * Reg
    | CGreater32 of Reg * Reg
    | CBelow32 of Reg * Reg
    | CAbove32 of Reg * Reg
    | CEqualImm32 of Reg * int32
    | CNotEqualImm32 of Reg * int32
    | CLessImm32 of Reg * int32
    | CGreaterImm32 of Reg * int32
    | CBelowImm32 of Reg * int32
    | CAboveImm32 of Reg * int32

module Cond =
    /// Rewrite shorthands into general forms.
    let normalize (c: Cond) : Cond =
        match c with
        | CZero r -> CTest(true, W64, r, Rg r)
        | CNotZero r -> CTest(false, W64, r, Rg r)
        | CEqual(a, b) -> CCmp(Eq, W64, a, Rg b)
        | CNotEqual(a, b) -> CCmp(Ne, W64, a, Rg b)
        | CLess(a, b) -> CCmp(Lt, W64, a, Rg b)
        | CGreater(a, b) -> CCmp(Gt, W64, a, Rg b)
        | CBelow(a, b) -> CCmp(LtU, W64, a, Rg b)
        | CAbove(a, b) -> CCmp(GtU, W64, a, Rg b)
        | CEqual32(a, b) -> CCmp(Eq, W32, a, Rg b)
        | CNotEqual32(a, b) -> CCmp(Ne, W32, a, Rg b)
        | CLess32(a, b) -> CCmp(Lt, W32, a, Rg b)
        | CGreater32(a, b) -> CCmp(Gt, W32, a, Rg b)
        | CBelow32(a, b) -> CCmp(LtU, W32, a, Rg b)
        | CAbove32(a, b) -> CCmp(GtU, W32, a, Rg b)
        | CEqualImm32(r, i) -> CCmp(Eq, W64, r, Imm(int64 i))
        | CNotEqualImm32(r, i) -> CCmp(Ne, W64, r, Imm(int64 i))
        | CLessImm32(r, i) -> CCmp(Lt, W64, r, Imm(int64 i))
        | CGreaterImm32(r, i) -> CCmp(Gt, W64, r, Imm(int64 i))
        | CBelowImm32(r, i) -> CCmp(LtU, W64, r, Imm(int64 i))
        | CAboveImm32(r, i) -> CCmp(GtU, W64, r, Imm(int64 i))
        | other -> other

    /// The condition that is true exactly when `c` is false. Overflow
    /// conditions cannot be negated (they have a side effect): branch on them
    /// with both targets instead.
    let negate (c: Cond) : Cond =
        match normalize c with
        | CCmp(cmp, w, a, b) -> CCmp(Cmp.negate cmp, w, a, b)
        | CCmpMem(cmp, w, a, m) -> CCmpMem(Cmp.negate cmp, w, a, m)
        | CMemEq(eq, w, m, n) -> CMemEq(not eq, w, m, n)
        | CTest(z, w, a, b) -> CTest(not z, w, a, b)
        | CFloat(f, p, a, b) -> CFloat(FCmp.negate f, p, a, b)
        | CAddOverflows _ | CSubOverflows _ | CMulOverflows _ ->
            invalidArg "c" "overflow / flags conditions cannot be negated"
        | other -> other

// ============================================================================
// Patch sites
// ============================================================================

/// A position-dependent field left in emitted code, to be filled once the
/// target (or the code's final address) is known. Only the backend that
/// emitted a site knows its encoding; callers keep the (kind, site) pair the
/// emitting operation returned and hand it back to `IMasm.PatchSite`.
type SiteKind =
    /// Branch with the short reach (`IMasm.ShortReach`).
    | ShortBranch
    /// Branch with the tiny reach (e.g. ARM64 TBZ/TBNZ ±32 KiB; same as ShortBranch on x64/PPC).
    | TinyBranch
    /// Branch / jump / call with the long reach (`IMasm.LongReach`).
    | LongBranch
    /// PC-relative address materialization (`IMasm.LeaRel`): reach `LeaReach`.
    | AddressOf
    /// A fixed-size 64-bit immediate load (`MovImm64Fixed`); site = its start.
    | Imm64

/// A site inside a code byte array: `Pos` is the offset the emitting
/// operation reported, relative to the start of the bytes it returned plus
/// wherever those bytes were placed.
[<Struct>]
type Site = { Kind: SiteKind; Pos: int }

// ============================================================================
// The macro-assembler
// ============================================================================

/// One target's encoder for the neutral machine model. Every member returns
/// the bytes of a self-contained instruction sequence for the CURRENT target.
/// Semantics are defined in docs/BACKENDS.md; the essentials:
///   * Registers are abstract (`Machine.Reg`); a backend may additionally use
///     its reserved scratch registers inside a sequence, never an abstract one
///     that is not an operand (x64 has no reserved scratch: it saves/restores
///     around a sequence when it needs one).
///   * W32 results are zero-extended to 64 bits.
///   * No flags survive a sequence; conditions are fused (`Cond`).
///   * Stack: SP moves only by multiples of `Abi.current().StackGranule`;
///     `Push`/`Pop` handle padding.
///   * SP as an operand is legal ONLY in: Mov W64 to or from SP; Mem.Base = SP
///     (Load/Store/StoreImm/Lea/FLoad/FStore/atomics); Alu Add/Sub W64 with
///     dst = a = SP and an immediate or register b (the caller keeps the result
///     granule-aligned, e.g. rounds a dynamic size up first); AdjustSp; AlignSp.
///     Anything else with SP is undefined (backends may reject it).
type IMasm =
    abstract Name: string

    // ---- moves and immediates ----
    abstract Mov: w: Width * dst: Reg * src: Reg -> byte[]
    /// Shortest sequence loading `imm` (W32: low 32 bits, zero-extended).
    abstract MovImm: w: Width * dst: Reg * imm: int64 -> byte[]
    /// Fixed-size, patchable 64-bit load; returns bytes and the Imm64 site.
    abstract MovImm64Fixed: dst: Reg * imm: uint64 -> byte[] * Site

    // ---- memory ----
    /// Load `w` bytes; W8/W16/W32 zero-extend unless `signed` (then sign-extend to 64).
    abstract Load: w: Width * signed: bool * dst: Reg * mem: Mem -> byte[]
    abstract Store: w: Width * mem: Mem * src: Reg -> byte[]
    abstract StoreImm: w: Width * mem: Mem * imm: int64 -> byte[]
    /// dst := effective address of mem.
    abstract Lea: dst: Reg * mem: Mem -> byte[]
    /// Non-atomic read-modify-write of memory: [mem] := [mem] op b (Add/Sub/And/Or/Xor).
    abstract AluMem: op: AluOp * w: Width * mem: Mem * b: Operand -> byte[]

    // ---- integer arithmetic ----
    /// dst := a op b. Any of dst, a, b may alias.
    abstract Alu: op: AluOp * w: Width * dst: Reg * a: Reg * b: Operand -> byte[]
    abstract Unary: op: UnaryOp * w: Width * dst: Reg * src: Reg -> byte[]
    /// dst := high 64 bits of the 128-bit product a * b.
    abstract MulHigh: signed: bool * dst: Reg * a: Reg * b: Reg -> byte[]
    /// quot := a / b, rem := a % b (truncating). Division by zero and
    /// MIN / -1 are UNDEFINED: emitters check before dividing (x64 traps,
    /// AArch64 does not). quot and rem must differ when both are given.
    abstract DivRem: signed: bool * w: Width * quot: Reg voption * rem: Reg voption * a: Reg * b: Reg -> byte[]
    /// dst := sign- or zero-extension of the low `from` bits of src, to 64 bits.
    abstract Extend: signed: bool * from: Width * dst: Reg * src: Reg -> byte[]

    // ---- multi-limb carry-chain arithmetic ----
    /// dst := a + b and set the carry flag (starts an AddFlags -> Adc chain).
    /// Load/Store/Mov between carry-chain steps preserve the carry flag.
    abstract AddFlags: w: Width * dst: Reg * a: Reg * b: Operand -> byte[]
    /// dst := a - b and set the borrow flag (starts a SubFlags -> Sbb chain).
    abstract SubFlags: w: Width * dst: Reg * a: Reg * b: Operand -> byte[]
    /// dst := a + b + carry and update the carry flag (x64 ADC, ARM64 ADCS).
    abstract Adc: w: Width * dst: Reg * a: Reg * b: Operand -> byte[]
    /// dst := a - b - borrow and update the borrow flag (x64 SBB, ARM64 SBCS).
    abstract Sbb: w: Width * dst: Reg * a: Reg * b: Operand -> byte[]
    /// dst := current carry flag (0 or 1), without clobbering flags.
    abstract CarryToReg: dst: Reg -> byte[]
    /// dst := current borrow flag (0 or 1), without clobbering flags.
    abstract BorrowToReg: dst: Reg -> byte[]

    // ---- 128-bit SIMD vectors (SSE2 on x64, NEON on AArch64) ----
    abstract VMov: dst: VReg * src: VReg -> byte[]
    /// Unaligned 128-bit vector load.
    abstract VLoad: dst: VReg * mem: Mem -> byte[]
    /// Unaligned 128-bit vector store.
    abstract VStore: mem: Mem * src: VReg -> byte[]
    /// 128-bit bitwise XOR (SSE pxor / NEON eor .16b).
    abstract VXor: dst: VReg * a: VReg * b: VReg -> byte[]
    /// 128-bit bitwise AND (SSE pand / NEON and .16b).
    abstract VAnd: dst: VReg * a: VReg * b: VReg -> byte[]
    /// 128-bit bitwise OR (SSE por / NEON orr .16b).
    abstract VOr: dst: VReg * a: VReg * b: VReg -> byte[]
    /// 4x32-bit lane wrapping addition (SSE paddd / NEON add .4s).
    abstract VAdd32: dst: VReg * a: VReg * b: VReg -> byte[]
    /// 2x64-bit lane wrapping addition (SSE paddq / NEON add .2d).
    abstract VAdd64: dst: VReg * a: VReg * b: VReg -> byte[]
    /// 4x32-bit lane wrapping subtraction (SSE psubd / NEON sub .4s).
    abstract VSub32: dst: VReg * a: VReg * b: VReg -> byte[]
    /// 2x64-bit lane wrapping subtraction (SSE psubq / NEON sub .2d).
    abstract VSub64: dst: VReg * a: VReg * b: VReg -> byte[]
    /// Per-lane logical shift left by immediate `count` (0..laneBits-1; >= laneBits zeroes).
    abstract VShl: lane: VLane * dst: VReg * src: VReg * count: int -> byte[]
    /// Per-lane logical shift right by immediate `count` (0..laneBits-1; >= laneBits zeroes).
    abstract VShr: lane: VLane * dst: VReg * src: VReg * count: int -> byte[]
    /// 4x32-bit lane rotate left by `count &&& 31`.
    abstract VRotl32: dst: VReg * src: VReg * count: int -> byte[]

    // ---- conditions ----
    /// dst := cond ? 1 : 0 (full register). dst may alias any input operand
    /// of the condition (the condition is evaluated before dst is written).
    /// For CAdd/Sub/MulOverflows, dst must differ from the condition's own dst.
    abstract SetCond: cond: Cond * dst: Reg -> byte[]
    /// dst := cond ? ifTrue : ifFalse. dst may alias ifTrue, ifFalse and any
    /// input operand of the condition (same overflow-cond restriction as SetCond).
    abstract Select: cond: Cond * w: Width * dst: Reg * ifTrue: Reg * ifFalse: Reg -> byte[]

    // ---- floating point ----
    abstract FMov: p: Prec * dst: FReg * src: FReg -> byte[]
    abstract FLoad: p: Prec * dst: FReg * mem: Mem -> byte[]
    abstract FStore: p: Prec * mem: Mem * src: FReg -> byte[]
    abstract FBin: op: FBinOp * p: Prec * dst: FReg * a: FReg * b: FReg -> byte[]
    abstract FUnary: op: FUnaryOp * p: Prec * dst: FReg * src: FReg -> byte[]
    /// Convert between precisions: dst (toPrec) := src (the other precision).
    abstract FConvert: toPrec: Prec * dst: FReg * src: FReg -> byte[]
    abstract IntToFloat: signed: bool * w: Width * p: Prec * dst: FReg * src: Reg -> byte[]
    abstract FloatToInt: mode: TruncMode * signed: bool * w: Width * p: Prec * dst: Reg * src: FReg -> byte[]
    /// Bit moves: Single <-> low 32 bits, Double <-> 64 bits.
    abstract FBitsToReg: p: Prec * dst: Reg * src: FReg -> byte[]
    abstract RegToFBits: p: Prec * dst: FReg * src: Reg -> byte[]

    // ---- atomics (all sequentially consistent) ----
    abstract AtomicLoad: w: Width * dst: Reg * mem: Mem -> byte[]
    abstract AtomicStore: w: Width * mem: Mem * src: Reg -> byte[]
    /// old := [mem]; [mem] := old op src. `old` may not alias src or the address registers.
    abstract AtomicRmw: op: AtomicOp * w: Width * old: Reg * mem: Mem * src: Reg -> byte[]
    /// old := [mem]; if old == expected then [mem] := desired.
    abstract CompareExchange: w: Width * old: Reg * mem: Mem * expected: Reg * desired: Reg -> byte[]
    abstract Fence: unit -> byte[]

    // ---- stack and frames ----
    /// Push registers; afterwards regs.[k] is at [SP + 8 * (n-1-k)] (the last
    /// listed is at [SP]), exactly as n successive x64 pushes. Occupies
    /// `Abi.pushSize n` bytes (padding above the registers).
    abstract Push: regs: Reg list -> byte[]
    /// As Push, but each word is a register or any 64-bit immediate (same
    /// layout and size). Clobbers no abstract register. Undo with Pop of
    /// registers or AdjustSp(Abi.pushSize n).
    abstract PushOps: ops: Operand list -> byte[]
    /// Inverse of `Push` with the same list.
    abstract Pop: regs: Reg list -> byte[]
    /// SP := SP + delta (delta a multiple of the stack granule).
    abstract AdjustSp: delta: int -> byte[]
    /// SP := SP rounded down to Abi StackAlign (x64 `and rsp,-16`; nothing on
    /// AArch64, where SP is always aligned). For code entered at unknown
    /// alignment before a native call; save SP first (Mov to a callee-saved reg).
    abstract AlignSp: unit -> byte[]
    /// Establish a frame: afterwards [FP] = caller's FP, [FP + 8] = return
    /// address, [FP + 16 + 8i] = the i-th 8-byte slot the caller pushed before
    /// the call, and SP = FP.
    abstract EnterFrame: unit -> byte[]
    /// Undo EnterFrame (SP := FP, restore FP and the return address).
    abstract LeaveFrame: unit -> byte[]

    // ---- control flow ----
    abstract CallReg: target: Reg -> byte[]
    abstract JumpReg: target: Reg -> byte[]
    /// Return to the caller (after LeaveFrame, or from a frameless leaf that
    /// has not changed SP or made calls).
    abstract Ret: unit -> byte[]
    /// Conditional branch: bytes and the site to patch with the target.
    abstract Branch: cond: Cond * long: bool -> byte[] * Site
    abstract Jump: long: bool -> byte[] * Site
    /// Direct call with the long reach (target patched later).
    abstract CallRel: unit -> byte[] * Site
    /// Call / jump to an absolute address (any distance): bytes and the site to
    /// patch with the address (kind Imm64 or LongBranch, backend's choice).
    abstract CallAbs: unit -> byte[] * Site
    abstract JumpAbs: unit -> byte[] * Site
    /// dst := address of a code position (patched later; reach `LeaReach`).
    abstract LeaRel: dst: Reg -> byte[] * Site
    /// Fill a site: `siteAddr` is the address (or buffer offset) where the
    /// site's bytes are placed, `targetAddr` the target in the same space.
    abstract PatchSite: code: byte[] * codeOffset: int * site: Site * siteAddr: int64 * targetAddr: int64 -> unit
    /// Read back the target of a filled site (inverse of PatchSite).
    abstract ReadSite: code: byte[] * codeOffset: int * site: Site * siteAddr: int64 -> int64
    /// True iff PatchSite(code, _, site, siteAddr, targetAddr) would succeed:
    /// the target is within that site kind's exact encodable range (ranges
    /// are asymmetric and backend-defined) and alignment is satisfied. Use
    /// this, not ShortReach, for branch relaxation.
    abstract SiteReaches: site: Site * siteAddr: int64 * targetAddr: int64 -> bool
    abstract ShortReach: int
    abstract LongReach: int64
    abstract LeaReach: int64

    // ---- misc ----
    /// Unconditional trap (illegal instruction); `code` is a diagnostic id.
    abstract Trap: code: int -> byte[]
    abstract Breakpoint: unit -> byte[]
    /// Padding: exactly `bytes` long (a multiple of `InstrAlign`).
    abstract Nops: bytes: int -> byte[]
    /// Code alignment unit: 1 on x64, 4 on AArch64.
    abstract InstrAlign: int
    abstract SpinHint: unit -> byte[]
    abstract ReadCycleCounter: dst: Reg -> byte[]
    /// memcpy of `count` bytes; clobbers dstPtr, srcPtr and count.
    abstract CopyBytes: dstPtr: Reg * srcPtr: Reg * count: Reg -> byte[]
    /// memset of `count` bytes to the low byte of `value`; clobbers dstPtr and count.
    abstract FillBytes: dstPtr: Reg * value: Reg * count: Reg -> byte[]

// ============================================================================
// Structured-assembly backend handle (StructuredAsm). Target-driven: the one
// implementation (`Backend.MasmBackend`) wraps the target's IMasm; obtain it
// with `Backend.current ()`. All encoding goes through IMasm.
// ============================================================================

/// Backend handle passed through the code generators to StructuredAsm.
type IBackend =
    /// Name of the backend's target (the IMasm name, e.g. "x64").
    abstract member Name : string
