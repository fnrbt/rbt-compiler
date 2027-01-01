/// Big-Endian PowerPC `IMasm` backends:
///   - `Ppc64Masm` (`Target.Ppc64BE`, `WordSize = 8`, PowerPC 970 / Cell PPE)
///   - `Ppc32Masm` (`Target.Ppc32BE`, `WordSize = 4`, PowerPC 7447A iBook G4)
///
/// Both emit fixed-width 32-bit Big-Endian PowerPC instructions via `PpcAsm`
/// and relocate patch sites via `PpcReloc`. `Ppc32Masm` emits 100% pure 32-bit
/// PowerPC 7447A ISA (zero 64-bit-only opcodes), lowering 64-bit `W64` values
/// onto `(hi, lo)` 32-bit GPR pairs while using the hardware 64-bit FPU (`f0..f31`).
module Js.Asm.PpcCodeGen

open System
open Js.Asm.Machine
open Js.Asm.BackendInterface

module P = Js.Asm.PpcAsm
module R = Js.Asm.PpcReloc

// ============================================================================
// Shared Helpers
// ============================================================================

[<Literal>]
let private SCR0 = P.Regs.SCR0   // r0 (NEVER used as rA in D/DS/addi/addis/load/store)
[<Literal>]
let private SP = P.Regs.SP       // r1
[<Literal>]
let private SCR1 = P.Regs.SCR1   // r12 (safe as rA base register)
[<Literal>]
let private FP = P.Regs.FP       // r31
[<Literal>]
let private FSCR = P.Regs.FSCR   // f0

/// Instruction-word accumulator (emits Big-Endian bytes).
type private Code(?cap: int) =
    let ws = ResizeArray<uint32>(defaultArg cap 16)
    member _.E(w: uint32) = ws.Add w
    member _.EA(arr: uint32[]) = ws.AddRange arr
    member _.Count = ws.Count
    member _.Set(i: int, w: uint32) = ws.[i] <- w
    member _.EmitAt(w: uint32) = let i = ws.Count in ws.Add w; i
    member _.Bytes = P.toBytesArray (ws.ToArray())

let inline private single (w: uint32) : byte[] = P.toBytes w

let inline private fpr (f: FReg) : int = P.Regs.fAbstractMap.[int f]

let inline private is64Width (w: Width) =
    match w with
    | W64 -> true
    | W32 -> false
    | _ -> invalidArg "w" (sprintf "integer operations are W32 or W64 (got W%d)" (Width.bits w))

let inline private log2Scale (s: int) =
    match s with
    | 1 -> 0
    | 2 -> 1
    | 4 -> 2
    | 8 -> 3
    | _ -> invalidArg "scale" (sprintf "unsupported scale %d" s)

let inline private cmpToPpcCond (cmp: Cmp) : P.Cond =
    match cmp with
    | Eq -> P.Cond.EQ
    | Ne -> P.Cond.NE
    | Lt | LtU -> P.Cond.LT
    | Le | LeU -> P.Cond.LE
    | Gt | GtU -> P.Cond.GT
    | Ge | GeU -> P.Cond.GE

let inline private isUnsignedCmp (cmp: Cmp) =
    match cmp with
    | LtU | LeU | GtU | GeU -> true
    | _ -> false

let inline private pushBytes8 (n: int) =
    if n = 0 then 0 else ((n * 8 + 15) / 16) * 16

/// Emit `fcmpu 0, fra, frb` plus any CR0 logical op, returning the `P.Cond` for `fc`.
let private emitFCmp (c: Code) (fc: FCmp) (fra: int) (frb: int) : P.Cond =
    c.E(P.fcmpu 0 fra frb)
    match fc with
    | FEq -> P.Cond.EQ
    | FNe -> P.Cond.NE
    | FLt -> P.Cond.LT
    | FGt -> P.Cond.GT
    | FLe ->
        // ordered <= : LT || EQ (false on NaN because both LT and EQ are 0)
        c.E(P.cror P.CrBit.EQ P.CrBit.LT P.CrBit.EQ)
        P.Cond.EQ
    | FGe ->
        c.E(P.cror P.CrBit.EQ P.CrBit.GT P.CrBit.EQ)
        P.Cond.EQ
    | FUnordered -> P.Cond.SO
    | FOrdered -> P.Cond.NS

/// Emit `fmin` / `fmax` with exact IEEE-754 + JS/Wasm semantics (NaN propagates; -0.0 < +0.0).
let private emitFMinMax (c: Code) (isMin: bool) (isDouble: bool) (fd: int) (fa: int) (fb: int) =
    let _ = isDouble
    // Check NaN: if fa is NaN -> fd = fa; if fb is NaN -> fd = fb.
    // Check ordered: if fa < fb (for min) or fa > fb (for max) -> fa; if reverse -> fb.
    // If equal (handles -0.0 vs +0.0): for min, pick negative if either is negative (fadd doesn't work for -0/+0 -> +0; compare via stack sign bit or fmul/fsub).
    // Stack-free clean sequence using fcmpu:
    //   fcmpu 0, fa, fb
    //   bso   nan_path
    //   blt   (isMin -> takeA, else takeB)
    //   bgt   (isMin -> takeB, else takeA)
    //   // equal: for min, (-0.0, +0.0) -> -0.0; for max, (-0.0, +0.0) -> +0.0.
    //   // On IEEE-754: if a == b == ±0:
    //   //   max(-0, +0) = (-0) + (+0) = +0! And max(x, x) = x!
    //   //   min(-0, +0) = -((-(-0)) + (-(+0))) = -(+0 + -0) = -(+0) = -0!
    //   //   Check non-zero equal x == y: fadd/fsub would give 2x, so only use that trick? No!
    //   //   Simple: if a == b, check if a == 0? Even simpler: store fa to temp stack slot to test sign bit!
    // Patch jump targets carefully:
    let emitTake (src: int) =
        if fd <> src then c.E(P.fmr fd src)
    // Handle aliasing: save fa/fb via FSCR if needed, or copy at end.
    // Use stack scratch (16 bytes) only on the equal-value branch!
    c.E(P.fcmpu 0 fa fb)
    let bUn = c.EmitAt(P.bcond P.Cond.SO 0)
    let bLt = c.EmitAt(P.bcond P.Cond.LT 0)
    let bGt = c.EmitAt(P.bcond P.Cond.GT 0)
    // Equal path: test sign bit of fa in memory (big-endian byte 0 bit 7 = sign!)
    c.E(P.addi SP SP -16)
    c.E(P.stfd fa 8 SP)
    c.E(P.lbz SCR0 8 SP)
    c.E(P.addi SP SP 16)
    c.E(P.andi_dot SCR0 SCR0 0x80)
    // If isMin: if fa is negative (SCR0 != 0) take fa, else take fb.
    // If isMax: if fa is negative (SCR0 != 0) take fb, else take fa.
    let bEqChoose = c.EmitAt(P.bcond (if isMin then P.Cond.NE else P.Cond.EQ) 0)
    let bEqOther = c.EmitAt(P.b 0)

    let nanPath = c.Count
    c.E(P.fcmpu 0 fa fa)
    let bFaNan = c.EmitAt(P.bcond P.Cond.SO 0)
    // else fb is NaN
    let takeB = c.Count
    emitTake fb
    let bDoneB = c.EmitAt(P.b 0)

    let takeA = c.Count
    emitTake fa
    let doneIdx = c.Count

    // Patch using exact indices:
    c.Set(bUn, P.bcond P.Cond.SO ((nanPath - bUn) * 4))
    c.Set(bLt, P.bcond P.Cond.LT (((if isMin then takeA else takeB) - bLt) * 4))
    c.Set(bGt, P.bcond P.Cond.GT (((if isMin then takeB else takeA) - bGt) * 4))
    c.Set(bEqChoose, P.bcond (if isMin then P.Cond.NE else P.Cond.EQ) ((takeA - bEqChoose) * 4))
    c.Set(bEqOther, P.b ((takeB - bEqOther) * 4))
    c.Set(bFaNan, P.bcond P.Cond.SO ((takeA - bFaNan) * 4))
    c.Set(bDoneB, P.b ((doneIdx - bDoneB) * 4))

/// Emit `frint` (FTrunc / FFloor / FCeil / FRoundNearestEven) using pure IEEE-754 arithmetic
/// (compatible with PPC 7447A G4, 970 G5, and Cell PPE without ISA 2.05 `friz`/`frim`/`frip`/`frin`).
let private emitFRound (c: Code) (op: FUnaryOp) (isDouble: bool) (fd: int) (fs: int) =
    // For |x| >= 2^52 (or NaN), x is already an integer (or NaN): return x unchanged.
    // Otherwise:
    //   Load magic 2^52 (0x43300000_00000000) into FSCR (keeping sign of x via stack).
    //   Round-to-nearest-even: r = (|x| + 2^52) - 2^52, restore sign!
    //   Trunc: if |r| > |x| then |r| -= 1.0, restore sign!
    //   Floor: if r > x then r -= 1.0!
    //   Ceil:  if r < x then r += 1.0!
    // Use 32 bytes of stack for temp constants (no clobber of any abstract FPR).
    c.E(P.addi SP SP -32)
    c.E(P.stfd fs 8 SP)           // [SP+8]  = original x
    c.E(P.fabs fd fs)             // fd = |x|
    // Load 2^52 = 0x43300000_00000000 into FSCR
    c.E(P.lis SCR0 0x4330)
    c.E(P.stw SCR0 16 SP)
    c.E(P.li SCR0 0)
    c.E(P.stw SCR0 20 SP)
    c.E(P.lfd FSCR 16 SP)         // FSCR = 2^52
    c.E(P.fcmpu 0 fd FSCR)
    let bLarge = c.EmitAt(P.bcond P.Cond.GE 0)
    let bNan = c.EmitAt(P.bcond P.Cond.SO 0)

    // Small finite: fd = (|x| + 2^52) - 2^52 (nearest-even magnitude!)
    c.E(P.fadd fd fd FSCR)
    c.E(P.fsub fd fd FSCR)
    // Restore original sign bit from [SP+8] byte 0 bit 7:
    c.E(P.lbz SCR0 8 SP)
    c.E(P.andi_dot SCR0 SCR0 0x80)
    let bPos = c.EmitAt(P.bcond P.Cond.EQ 0)
    c.E(P.fneg fd fd)
    let afterSign = c.Count
    c.Set(bPos, P.bcond P.Cond.EQ ((afterSign - bPos) * 4))

    match op with
    | FRoundNearestEven -> ()
    | FTrunc ->
        // Reload original x into FSCR; if x >= 0 and fd > x -> fd -= 1; if x < 0 and fd < x -> fd += 1
        c.E(P.lfd FSCR 8 SP)
        c.E(P.fabs FSCR FSCR)     // |x|
        c.E(P.stfd fd 16 SP)      // save signed r
        c.E(P.fabs fd fd)         // |r|
        c.E(P.fcmpu 0 fd FSCR)
        c.E(P.lfd fd 16 SP)       // restore signed r
        let bOk = c.EmitAt(P.bcond P.Cond.LE 0)
        // Load 1.0 = 0x3FF00000_00000000 into FSCR
        c.E(P.lis SCR0 0x3FF0)
        c.E(P.stw SCR0 16 SP)
        c.E(P.li SCR0 0)
        c.E(P.stw SCR0 20 SP)
        c.E(P.lfd FSCR 16 SP)
        c.E(P.lbz SCR0 8 SP)
        c.E(P.andi_dot SCR0 SCR0 0x80)
        let bNeg = c.EmitAt(P.bcond P.Cond.NE 0)
        c.E(P.fsub fd fd FSCR)
        let bDone1 = c.EmitAt(P.b 0)
        let negLbl = c.Count
        c.E(P.fadd fd fd FSCR)
        let endTrunc = c.Count
        c.Set(bOk, P.bcond P.Cond.LE ((endTrunc - bOk) * 4))
        c.Set(bNeg, P.bcond P.Cond.NE ((negLbl - bNeg) * 4))
        c.Set(bDone1, P.b ((endTrunc - bDone1) * 4))
    | FFloor ->
        // If fd > x then fd -= 1.0
        c.E(P.lfd FSCR 8 SP)
        c.E(P.fcmpu 0 fd FSCR)
        let bOk = c.EmitAt(P.bcond P.Cond.LE 0)
        c.E(P.lis SCR0 0x3FF0)
        c.E(P.stw SCR0 16 SP)
        c.E(P.li SCR0 0)
        c.E(P.stw SCR0 20 SP)
        c.E(P.lfd FSCR 16 SP)
        c.E(P.fsub fd fd FSCR)
        let endFloor = c.Count
        c.Set(bOk, P.bcond P.Cond.LE ((endFloor - bOk) * 4))
    | FCeil ->
        // If fd < x then fd += 1.0
        c.E(P.lfd FSCR 8 SP)
        c.E(P.fcmpu 0 fd FSCR)
        let bOk = c.EmitAt(P.bcond P.Cond.GE 0)
        c.E(P.lis SCR0 0x3FF0)
        c.E(P.stw SCR0 16 SP)
        c.E(P.li SCR0 0)
        c.E(P.stw SCR0 20 SP)
        c.E(P.lfd FSCR 16 SP)
        c.E(P.fadd fd fd FSCR)
        let endCeil = c.Count
        c.Set(bOk, P.bcond P.Cond.GE ((endCeil - bOk) * 4))
    | _ -> invalidArg "op" "emitFRound: unexpected op"

    let bFinish = c.EmitAt(P.b 0)
    let largePath = c.Count
    c.E(P.lfd fd 8 SP)
    let finishPath = c.Count
    if not isDouble then c.E(P.frsp fd fd)
    c.E(P.addi SP SP 32)
    c.Set(bLarge, P.bcond P.Cond.GE ((largePath - bLarge) * 4))
    c.Set(bNan, P.bcond P.Cond.SO ((largePath - bNan) * 4))
    c.Set(bFinish, P.b ((finishPath - bFinish) * 4))

/// Emit `bcond cc` (short or long) and return the patch site.
let private emitBranchWithCond (c: Code) (cc: P.Cond) (long: bool) : byte[] * Site =
    if long then
        c.E(P.bcond (P.Cond.invert cc) 8)
        let pos = c.Count * 4
        c.E(P.b 0)
        c.Bytes, { Kind = LongBranch; Pos = pos }
    else
        let pos = c.Count * 4
        c.E(P.bcond cc 0)
        c.Bytes, { Kind = ShortBranch; Pos = pos }

// ============================================================================
// PPC64-BE Backend (`Target.Ppc64BE`, WordSize = 8, PowerPC 970 / Cell PPE)
// ============================================================================

module private Ppc64 =
    let inline phys (r: Reg) = P.Regs.abstractMap64.[int r]

    let inline gp (r: Reg) =
        if r = Reg.SP then invalidArg "reg" "SP is not a legal operand here"
        phys r

    /// rd := ra + imm (ra must NOT be r0!). Uses `tmp` (SCR0 or SCR1) if imm > 16 bits.
    let addConst (c: Code) (is64: bool) (rd: int) (ra: int) (imm: int64) (tmp: int) =
        let imm = if is64 then imm else int64 (int32 imm)
        if imm = 0L then
            if rd <> ra then c.E(P.mr rd ra)
            if not is64 then c.E(P.clrldi rd rd 32)
        elif imm >= -32768L && imm <= 32767L then
            c.E(P.addi rd ra (int imm))
            if not is64 then c.E(P.clrldi rd rd 32)
        elif imm >= -0x7FFF8000L && imm <= 0x7FFF7FFFL then
            let hi, lo = R.splitHaLo imm
            c.E(P.addis rd ra (int hi))
            if lo <> 0s then c.E(P.addi rd rd (int lo))
            if not is64 then c.E(P.clrldi rd rd 32)
        else
            c.EA(P.movImm64 tmp (uint64 imm))
            c.E(P.add rd ra tmp)
            if not is64 then c.E(P.clrldi rd rd 32)

    /// Materialize effective address of `m` into `rd` (rd must NOT be r0). May clobber SCR0.
    let leaP (c: Code) (rd: int) (m: Mem) =
        let bas = phys m.Base
        match m.Index with
        | ValueNone -> addConst c true rd bas (int64 m.Disp) SCR0
        | ValueSome ix ->
            let ixp = gp ix
            let sh = log2Scale m.Scale
            if sh = 0 then
                c.E(P.add rd bas ixp)
            else
                c.E(P.sldi SCR0 ixp sh)
                c.E(P.add rd bas SCR0)
            if m.Disp <> 0 then
                addConst c true rd rd (int64 m.Disp) SCR0

    /// Address mode for PPC64 memory accesses.
    type Addr =
        | DDisp of baseReg: int * disp: int
        | XIdx of baseReg: int * idxReg: int

    /// Form address for `m`. `needAlign4` is true for DS-form `ld`/`std`/`lwa`.
    /// May use SCR1 (base) and SCR0 (index).
    let formAddr (c: Code) (needAlign4: bool) (m: Mem) : Addr =
        let bas = phys m.Base
        let dispOk d =
            d >= -32768 && d <= 32767 && (not needAlign4 || ((d &&& 3) = 0 && d <= 32764))
        match m.Index with
        | ValueNone ->
            if dispOk m.Disp then DDisp(bas, m.Disp)
            else
                leaP c SCR1 m
                DDisp(SCR1, 0)
        | ValueSome ix ->
            let ixp = gp ix
            if m.Disp = 0 && m.Scale = 1 then
                XIdx(bas, ixp)
            elif m.Disp = 0 then
                c.E(P.sldi SCR0 ixp (log2Scale m.Scale))
                XIdx(bas, SCR0)
            else
                leaP c SCR1 m
                DDisp(SCR1, 0)

    let emitLoad (c: Code) (w: Width) (signed: bool) (rt: int) (m: Mem) =
        let needDs = (w = W64) || (w = W32 && signed)
        match formAddr c needDs m with
        | DDisp(ra, disp) ->
            match w, signed with
            | W8, false -> c.E(P.lbz rt disp ra)
            | W8, true -> c.E(P.lbz rt disp ra); c.E(P.extsb rt rt)
            | W16, false -> c.E(P.lhz rt disp ra)
            | W16, true -> c.E(P.lha rt disp ra)
            | W32, false -> c.E(P.lwz rt disp ra)
            | W32, true -> c.E(P.lwa rt disp ra)
            | W64, _ -> c.E(P.ld rt disp ra)
        | XIdx(ra, rb) ->
            match w, signed with
            | W8, false -> c.E(P.lbzx rt ra rb)
            | W8, true -> c.E(P.lbzx rt ra rb); c.E(P.extsb rt rt)
            | W16, false -> c.E(P.lhzx rt ra rb)
            | W16, true -> c.E(P.lhax rt ra rb)
            | W32, false -> c.E(P.lwzx rt ra rb)
            | W32, true -> c.E(P.lwax rt ra rb)
            | W64, _ -> c.E(P.ldx rt ra rb)

    let emitStore (c: Code) (w: Width) (m: Mem) (rs: int) =
        // If rs is SCR0, avoid clobbering SCR0 in formAddr: save rs? Callers ensure rs <> SCR0 when m has index/big disp.
        let needDs = (w = W64)
        match formAddr c needDs m with
        | DDisp(ra, disp) ->
            match w with
            | W8 -> c.E(P.stb rs disp ra)
            | W16 -> c.E(P.sth rs disp ra)
            | W32 -> c.E(P.stw rs disp ra)
            | W64 -> c.E(P.std rs disp ra)
        | XIdx(ra, rb) ->
            match w with
            | W8 -> c.E(P.stbx rs ra rb)
            | W16 -> c.E(P.sthx rs ra rb)
            | W32 -> c.E(P.stwx rs ra rb)
            | W64 -> c.E(P.stdx rs ra rb)

    let emitFLoad (c: Code) (p: Prec) (fd: int) (m: Mem) =
        match formAddr c false m with
        | DDisp(ra, disp) ->
            c.E(if p = Double then P.lfd fd disp ra else P.lfs fd disp ra)
        | XIdx(ra, rb) ->
            c.E(if p = Double then P.lfdx fd ra rb else P.lfsx fd ra rb)

    let emitFStore (c: Code) (p: Prec) (m: Mem) (fs: int) =
        match formAddr c false m with
        | DDisp(ra, disp) ->
            c.E(if p = Double then P.stfd fs disp ra else P.stfs fs disp ra)
        | XIdx(ra, rb) ->
            c.E(if p = Double then P.stfdx fs ra rb else P.stfsx fs ra rb)

    let eaReg (c: Code) (m: Mem) : int =
        if m.Index.IsNone && m.Disp = 0 then phys m.Base
        else
            leaP c SCR1 m
            SCR1

    /// Physical ALU: rd := ra op b (no SP except Add/Sub handled separately). `tmp` = SCR0 or SCR1.
    let aluP (c: Code) (tmp: int) (op: AluOp) (is64: bool) (rd: int) (ra: int) (b: Operand) =
        let materialize (imm: int64) =
            if is64 then c.EA(P.movImm64 tmp (uint64 imm))
            else c.EA(P.movImm32Unsigned tmp true (uint32 imm))
            tmp
        let maskW32 () = if not is64 then c.E(P.clrldi rd rd 32)
        match op, b with
        | Add, Imm i -> addConst c is64 rd ra i tmp
        | Sub, Imm i -> addConst c is64 rd ra (0L - i) tmp
        | Add, Rg r -> c.E(P.add rd ra (gp r)); maskW32 ()
        | Sub, Rg r -> c.E(P.subf rd (gp r) ra); maskW32 ()
        | And, Imm i ->
            let v = if is64 then uint64 i else uint64 (uint32 i)
            if v <= 0xFFFFUL then c.E(P.andi_dot rd ra (int v))
            elif (v &&& 0xFFFFUL) = 0UL && (v >>> 32) = 0UL then c.E(P.andis_dot rd ra (int (v >>> 16)))
            else
                let rb = materialize i
                c.E(P.and_ rd ra rb); maskW32 ()
        | And, Rg r -> c.E(P.and_ rd ra (gp r)); maskW32 ()
        | Or, Imm i ->
            let v = if is64 then uint64 i else uint64 (uint32 i)
            if v = 0UL then (if rd <> ra then c.E(P.mr rd ra)); maskW32 ()
            elif v <= 0xFFFFUL then c.E(P.ori rd ra (int v)); maskW32 ()
            elif (v &&& 0xFFFFUL) = 0UL && (v >>> 32) = 0UL then c.E(P.oris rd ra (int (v >>> 16))); maskW32 ()
            elif (v >>> 32) = 0UL then
                c.E(P.oris rd ra (int (v >>> 16)))
                c.E(P.ori rd rd (int (v &&& 0xFFFFUL)))
                maskW32 ()
            else
                let rb = materialize i
                c.E(P.or_ rd ra rb); maskW32 ()
        | Or, Rg r -> c.E(P.or_ rd ra (gp r)); maskW32 ()
        | Xor, Imm i ->
            let v = if is64 then uint64 i else uint64 (uint32 i)
            if v = 0UL then (if rd <> ra then c.E(P.mr rd ra)); maskW32 ()
            elif v <= 0xFFFFUL then c.E(P.xori rd ra (int v)); maskW32 ()
            elif (v &&& 0xFFFFUL) = 0UL && (v >>> 32) = 0UL then c.E(P.xoris rd ra (int (v >>> 16))); maskW32 ()
            elif (v >>> 32) = 0UL then
                c.E(P.xoris rd ra (int (v >>> 16)))
                c.E(P.xori rd rd (int (v &&& 0xFFFFUL)))
                maskW32 ()
            else
                let rb = materialize i
                c.E(P.xor_ rd ra rb); maskW32 ()
        | Xor, Rg r -> c.E(P.xor_ rd ra (gp r)); maskW32 ()
        | Mul, Imm i ->
            if i >= -32768L && i <= 32767L then
                c.E(P.mulli rd ra (int i)); maskW32 ()
            else
                let rb = materialize i
                c.E(if is64 then P.mulld rd ra rb else P.mullw rd ra rb); maskW32 ()
        | Mul, Rg r ->
            c.E(if is64 then P.mulld rd ra (gp r) else P.mullw rd ra (gp r)); maskW32 ()
        | Shl, Imm i ->
            let sh = if is64 then int i &&& 63 else int i &&& 31
            if sh = 0 then (if rd <> ra then c.E(P.mr rd ra)); maskW32 ()
            elif is64 then c.E(P.sldi rd ra sh)
            else c.E(P.slwi rd ra sh)
        | Shl, Rg r ->
            let rb = gp r
            if is64 then
                c.E(P.andi_dot tmp rb 63)
                c.E(P.sld rd ra tmp)
            else
                c.E(P.andi_dot tmp rb 31)
                c.E(P.slw rd ra tmp)
        | Shr, Imm i ->
            let sh = if is64 then int i &&& 63 else int i &&& 31
            if sh = 0 then (if rd <> ra then c.E(P.mr rd ra)); maskW32 ()
            elif is64 then c.E(P.srdi rd ra sh)
            else c.E(P.srwi rd ra sh)
        | Shr, Rg r ->
            let rb = gp r
            if is64 then
                c.E(P.andi_dot tmp rb 63)
                c.E(P.srd rd ra tmp)
            else
                c.E(P.andi_dot tmp rb 31)
                c.E(P.srw rd ra tmp)
        | Sar, Imm i ->
            let sh = if is64 then int i &&& 63 else int i &&& 31
            if sh = 0 then (if rd <> ra then c.E(P.mr rd ra)); maskW32 ()
            elif is64 then c.E(P.sradi rd ra sh)
            else c.E(P.srawi rd ra sh); maskW32 ()
        | Sar, Rg r ->
            let rb = gp r
            if is64 then
                c.E(P.andi_dot tmp rb 63)
                c.E(P.srad rd ra tmp)
            else
                c.E(P.andi_dot tmp rb 31)
                c.E(P.sraw rd ra tmp)
                maskW32 ()
        | Rol, Imm i ->
            if is64 then c.E(P.rotldi rd ra (int i &&& 63))
            else c.E(P.rotlwi rd ra (int i &&& 31))
        | Rol, Rg r ->
            if is64 then c.E(P.rldcl rd ra (gp r) 0)
            else c.E(P.rlwnm rd ra (gp r) 0 31)
        | Ror, Imm i ->
            if is64 then c.E(P.rotldi rd ra ((64 - (int i &&& 63)) &&& 63))
            else c.E(P.rotlwi rd ra ((32 - (int i &&& 31)) &&& 31))
        | Ror, Rg r ->
            c.E(P.neg tmp (gp r))
            if is64 then c.E(P.rldcl rd ra tmp 0)
            else c.E(P.rlwnm rd ra tmp 0 31)

    /// Evaluate fused `Cond` into CR0, returning the `P.Cond` to test.
    let emitCond (c: Code) (cond: Cond) : P.Cond =
        match Cond.normalize cond with
        | CCmp(cmp, w, a, Rg b) ->
            let is64 = is64Width w
            let ra, rb = gp a, gp b
            match is64, isUnsignedCmp cmp with
            | true, false -> c.E(P.cmpd 0 ra rb)
            | true, true -> c.E(P.cmpld 0 ra rb)
            | false, false -> c.E(P.cmpw 0 ra rb)
            | false, true -> c.E(P.cmplw 0 ra rb)
            cmpToPpcCond cmp
        | CCmp(cmp, w, a, Imm imm) ->
            let is64 = is64Width w
            let ra = gp a
            let uns = isUnsignedCmp cmp
            if uns then
                let u = if is64 then uint64 imm else uint64 (uint32 imm)
                if u <= 0xFFFFUL then
                    c.E(if is64 then P.cmpldi 0 ra (int u) else P.cmplwi 0 ra (int u))
                else
                    if is64 then c.EA(P.movImm64 SCR0 u) else c.EA(P.movImm32Unsigned SCR0 true (uint32 u))
                    c.E(if is64 then P.cmpld 0 ra SCR0 else P.cmplw 0 ra SCR0)
            else
                let s = if is64 then imm else int64 (int32 imm)
                if s >= -32768L && s <= 32767L then
                    c.E(if is64 then P.cmpdi 0 ra (int s) else P.cmpwi 0 ra (int s))
                else
                    c.EA(P.movImm64 SCR0 (uint64 s))
                    c.E(if is64 then P.cmpd 0 ra SCR0 else P.cmpw 0 ra SCR0)
            cmpToPpcCond cmp
        | CCmpMem(cmp, w, a, mem) ->
            let is64 = (w = W64)
            let uns = isUnsignedCmp cmp
            emitLoad c w (not uns) SCR1 mem
            let ra = gp a
            match is64, uns with
            | true, false -> c.E(P.cmpd 0 ra SCR1)
            | true, true -> c.E(P.cmpld 0 ra SCR1)
            | false, false -> c.E(P.cmpw 0 ra SCR1)
            | false, true -> c.E(P.cmplw 0 ra SCR1)
            cmpToPpcCond cmp
        | CMemEq(eq, w, mem, imm32) ->
            let is64 = (w = W64)
            emitLoad c w (w = W8 || w = W16 || w = W32 |> fun _ -> false) SCR1 mem
            let v =
                match w with
                | W8 -> int64 (byte imm32)
                | W16 -> int64 (uint16 imm32)
                | W32 -> int64 (uint32 imm32)
                | W64 -> int64 imm32
            if v >= -32768L && v <= 32767L then
                c.E(if is64 then P.cmpdi 0 SCR1 (int v) else P.cmpwi 0 SCR1 (int v))
            else
                c.EA(P.movImm64 SCR0 (uint64 v))
                c.E(if is64 then P.cmpd 0 SCR1 SCR0 else P.cmpw 0 SCR1 SCR0)
            if eq then P.Cond.EQ else P.Cond.NE
        | CTest(zero, w, a, Rg b) ->
            let is64 = is64Width w
            let ra, rb = gp a, gp b
            if is64 then
                if ra = rb then c.E(P.cmpdi 0 ra 0)
                else c.E(P.and_dot SCR0 ra rb)
            else
                if ra = rb then c.E(P.cmpwi 0 ra 0)
                else
                    c.E(P.and_ SCR0 ra rb)
                    c.E(P.cmpwi 0 SCR0 0)
            if zero then P.Cond.EQ else P.Cond.NE
        | CTest(zero, w, a, Imm imm) ->
            let is64 = is64Width w
            let ra = gp a
            let u = if is64 then uint64 imm else uint64 (uint32 imm)
            if u <= 0xFFFFUL then
                c.E(P.andi_dot SCR0 ra (int u))
            elif (u &&& 0xFFFFUL) = 0UL && (u >>> 32) = 0UL then
                c.E(P.andis_dot SCR0 ra (int (u >>> 16)))
            else
                if is64 then c.EA(P.movImm64 SCR0 u) else c.EA(P.movImm32Unsigned SCR0 true (uint32 u))
                c.E(P.and_ SCR0 ra SCR0)
                c.E(if is64 then P.cmpdi 0 SCR0 0 else P.cmpwi 0 SCR0 0)
            if zero then P.Cond.EQ else P.Cond.NE
        | CFloat(fc, _p, a, b) ->
            emitFCmp c fc (fpr a) (fpr b)
        | CAddOverflows(w, dst, a, b) ->
            let is64 = is64Width w
            let rd, ra = gp dst, gp a
            let rb =
                match b with
                | Rg r -> gp r
                | Imm i ->
                    c.EA(P.movImm64 SCR1 (uint64 (if is64 then i else int64 (int32 i))))
                    SCR1
            // sum in SCR0; overflow iff ((sum ^ ra) & (sum ^ rb)) < 0
            c.E(P.add SCR0 ra rb)
            c.E(P.xor_ SCR1 SCR0 ra)
            c.E(P.mtctr SCR0)        // save sum
            c.E(P.xor_ SCR0 SCR0 rb)
            c.E(P.and_ SCR1 SCR1 SCR0)
            c.E(P.mfctr SCR0)
            c.E(if is64 then P.cmpdi 0 SCR1 0 else P.cmpwi 0 SCR1 0)
            if is64 then c.E(P.mr rd SCR0) else c.E(P.clrldi rd SCR0 32)
            P.Cond.LT
        | CSubOverflows(w, dst, a, b) ->
            let is64 = is64Width w
            let rd, ra = gp dst, gp a
            let rb =
                match b with
                | Rg r -> gp r
                | Imm i ->
                    c.EA(P.movImm64 SCR1 (uint64 (if is64 then i else int64 (int32 i))))
                    SCR1
            // diff = ra - rb in SCR0; overflow iff ((ra ^ rb) & (diff ^ ra)) < 0
            c.E(P.subf SCR0 rb ra)
            c.E(P.xor_ SCR1 ra rb)
            c.E(P.mtctr SCR0)
            c.E(P.xor_ SCR0 SCR0 ra)
            c.E(P.and_ SCR1 SCR1 SCR0)
            c.E(P.mfctr SCR0)
            c.E(if is64 then P.cmpdi 0 SCR1 0 else P.cmpwi 0 SCR1 0)
            if is64 then c.E(P.mr rd SCR0) else c.E(P.clrldi rd SCR0 32)
            P.Cond.LT
        | CMulOverflows(w, dst, a, b) ->
            let is64 = is64Width w
            let rd, ra = gp dst, gp a
            let rb =
                match b with
                | Rg r -> gp r
                | Imm i ->
                    c.EA(P.movImm64 SCR1 (uint64 (if is64 then i else int64 (int32 i))))
                    SCR1
            if is64 then
                c.E(P.mulhd SCR0 ra rb)
                c.E(P.mulld rd ra rb)
                c.E(P.sradi SCR1 rd 63)
                c.E(P.cmpd 0 SCR0 SCR1)
            else
                c.E(P.extsw SCR0 ra)
                c.E(P.extsw SCR1 rb)
                c.E(P.mulld SCR0 SCR0 SCR1)
                c.E(P.extsw SCR1 SCR0)
                c.E(P.cmpd 0 SCR0 SCR1)
                c.E(P.clrldi rd SCR0 32)
            P.Cond.NE
        | _ -> invalidOp "Cond.normalize should eliminate shorthands"

    let pushCore (c: Code) (ops: Operand list) =
        let n = List.length ops
        if n > 0 then
            let size = pushBytes8 n
            addConst c true SP SP (int64 -size) SCR0
            ops |> List.iteri (fun k op ->
                let off = 8 * (n - 1 - k)
                match op with
                | Rg r ->
                    if r = Reg.SP then invalidArg "ops" "cannot push SP"
                    c.E(P.std (phys r) off SP)
                | Imm i ->
                    c.EA(P.movImm64 SCR0 (uint64 i))
                    c.E(P.std SCR0 off SP))

    let emitIntToFloat (c: Code) (signed: bool) (w: Width) (p: Prec) (fd: int) (rs: int) =
        c.E(P.addi SP SP -16)
        match signed, w with
        | true, W64 ->
            c.E(P.std rs 8 SP)
            c.E(P.lfd fd 8 SP)
            c.E(P.fcfid fd fd)
        | true, W32 ->
            c.E(P.extsw SCR0 rs)
            c.E(P.std SCR0 8 SP)
            c.E(P.lfd fd 8 SP)
            c.E(P.fcfid fd fd)
        | true, W16 ->
            c.E(P.extsh SCR0 rs)
            c.E(P.std SCR0 8 SP)
            c.E(P.lfd fd 8 SP)
            c.E(P.fcfid fd fd)
        | true, W8 ->
            c.E(P.extsb SCR0 rs)
            c.E(P.std SCR0 8 SP)
            c.E(P.lfd fd 8 SP)
            c.E(P.fcfid fd fd)
        | false, W8 ->
            c.E(P.andi_dot SCR0 rs 0xFF)
            c.E(P.std SCR0 8 SP)
            c.E(P.lfd fd 8 SP)
            c.E(P.fcfid fd fd)
        | false, W16 ->
            c.E(P.andi_dot SCR0 rs 0xFFFF)
            c.E(P.std SCR0 8 SP)
            c.E(P.lfd fd 8 SP)
            c.E(P.fcfid fd fd)
        | false, W32 ->
            c.E(P.clrldi SCR0 rs 32)
            c.E(P.std SCR0 8 SP)
            c.E(P.lfd fd 8 SP)
            c.E(P.fcfid fd fd)
        | false, W64 ->
            // Unsigned 64-bit -> double via fcfid:
            // If rs >= 0 (bit 63 == 0): fcfid directly.
            // If rs < 0  (bit 63 == 1): (rs >>> 1) | (rs & 1) -> fcfid -> * 2.0 (round-to-odd preserves exact rounding!).
            c.E(P.cmpdi 0 rs 0)
            let bNeg = c.EmitAt(P.bcond P.Cond.LT 0)
            c.E(P.std rs 8 SP)
            c.E(P.lfd fd 8 SP)
            c.E(P.fcfid fd fd)
            let bDone = c.EmitAt(P.b 0)
            let negLbl = c.Count
            c.E(P.srdi SCR0 rs 1)
            c.E(P.andi_dot SCR1 rs 1)
            c.E(P.or_ SCR0 SCR0 SCR1)
            c.E(P.std SCR0 8 SP)
            c.E(P.lfd fd 8 SP)
            c.E(P.fcfid fd fd)
            c.E(P.fadd fd fd fd)
            let endLbl = c.Count
            c.Set(bNeg, P.bcond P.Cond.LT ((negLbl - bNeg) * 4))
            c.Set(bDone, P.b ((endLbl - bDone) * 4))
        if p = Single then c.E(P.frsp fd fd)
        c.E(P.addi SP SP 16)

    let emitFloatToInt (c: Code) (mode: TruncMode) (signed: bool) (w: Width) (rd: int) (fs: int) =
        // Handle NaN + out-of-range saturation/MinOnInvalid cleanly using fctidz (PPC64).
        c.E(P.addi SP SP -16)
        match mode, signed, w with
        | Saturate, true, W64 ->
            c.E(P.fcmpu 0 fs fs)
            let bNan = c.EmitAt(P.bcond P.Cond.SO 0)
            c.E(P.fctidz FSCR fs)
            c.E(P.stfd FSCR 8 SP)
            c.E(P.ld rd 8 SP)
            let bDone = c.EmitAt(P.b 0)
            let nanLbl = c.Count
            c.E(P.li rd 0)
            let endLbl = c.Count
            c.Set(bNan, P.bcond P.Cond.SO ((nanLbl - bNan) * 4))
            c.Set(bDone, P.b ((endLbl - bDone) * 4))
        | MinOnInvalid, true, W64 ->
            // On PPC64, fctidz returns 0x8000000000000000 for NaN & <= -2^63, and 0x7FFFFFFFFFFFFFFF for >= 2^63.
            // MinOnInvalid wants 0x8000000000000000 for NaN and for >= 2^63 as well!
            c.E(P.fctidz FSCR fs)
            c.E(P.stfd FSCR 8 SP)
            c.E(P.ld rd 8 SP)
            // Check if fs >= 2^63 (0x43E00000_00000000) -> load 0x8000000000000000
            c.E(P.lis SCR0 0x43E0)
            c.E(P.sldi SCR0 SCR0 32)
            c.E(P.std SCR0 8 SP)
            c.E(P.lfd FSCR 8 SP)
            c.E(P.fcmpu 0 fs FSCR)
            let bOk = c.EmitAt(P.bcond P.Cond.LT 0)
            c.E(P.li rd 1)
            c.E(P.sldi rd rd 63)
            let endLbl = c.Count
            c.Set(bOk, P.bcond P.Cond.LT ((endLbl - bOk) * 4))
        | Saturate, true, W32 ->
            c.E(P.fcmpu 0 fs fs)
            let bNan = c.EmitAt(P.bcond P.Cond.SO 0)
            c.E(P.fctiwz FSCR fs)
            c.E(P.stfd FSCR 8 SP)
            c.E(P.lwz rd 12 SP)
            let bDone = c.EmitAt(P.b 0)
            let nanLbl = c.Count
            c.E(P.li rd 0)
            let endLbl = c.Count
            c.Set(bNan, P.bcond P.Cond.SO ((nanLbl - bNan) * 4))
            c.Set(bDone, P.b ((endLbl - bDone) * 4))
        | MinOnInvalid, true, W32 ->
            c.E(P.fctidz FSCR fs)
            c.E(P.stfd FSCR 8 SP)
            c.E(P.ld SCR0 8 SP)
            c.E(P.extsw SCR1 SCR0)
            c.E(P.cmpd 0 SCR0 SCR1)
            let bBad = c.EmitAt(P.bcond P.Cond.NE 0)
            c.E(P.fcmpu 0 fs fs)
            let bNan = c.EmitAt(P.bcond P.Cond.SO 0)
            c.E(P.clrldi rd SCR0 32)
            let bDone = c.EmitAt(P.b 0)
            let badLbl = c.Count
            c.EA(P.movImm32Unsigned rd true 0x80000000u)
            let endLbl = c.Count
            c.Set(bBad, P.bcond P.Cond.NE ((badLbl - bBad) * 4))
            c.Set(bNan, P.bcond P.Cond.SO ((badLbl - bNan) * 4))
            c.Set(bDone, P.b ((endLbl - bDone) * 4))
        | _, false, W32 ->
            c.E(P.fctidz FSCR fs)
            c.E(P.stfd FSCR 8 SP)
            c.E(P.ld SCR0 8 SP)
            if mode = Saturate then
                c.E(P.fcmpu 0 fs fs)
                let bNan = c.EmitAt(P.bcond P.Cond.SO 0)
                c.E(P.cmpdi 0 SCR0 0)
                let bNeg = c.EmitAt(P.bcond P.Cond.LT 0)
                c.E(P.srdi SCR1 SCR0 32)
                c.E(P.cmpdi 0 SCR1 0)
                let bHi = c.EmitAt(P.bcond P.Cond.NE 0)
                c.E(P.clrldi rd SCR0 32)
                let bDone1 = c.EmitAt(P.b 0)
                let zeroLbl = c.Count
                c.E(P.li rd 0)
                let bDone2 = c.EmitAt(P.b 0)
                let maxLbl = c.Count
                c.EA(P.movImm32Unsigned rd true 0xFFFFFFFFu)
                let endLbl = c.Count
                c.Set(bNan, P.bcond P.Cond.SO ((zeroLbl - bNan) * 4))
                c.Set(bNeg, P.bcond P.Cond.LT ((zeroLbl - bNeg) * 4))
                c.Set(bHi, P.bcond P.Cond.NE ((maxLbl - bHi) * 4))
                c.Set(bDone1, P.b ((endLbl - bDone1) * 4))
                c.Set(bDone2, P.b ((endLbl - bDone2) * 4))
            else
                c.E(P.fcmpu 0 fs fs)
                let bNan = c.EmitAt(P.bcond P.Cond.SO 0)
                c.E(P.srdi SCR1 SCR0 32)
                c.E(P.cmpdi 0 SCR1 0)
                let bBad = c.EmitAt(P.bcond P.Cond.NE 0)
                c.E(P.clrldi rd SCR0 32)
                let bDone = c.EmitAt(P.b 0)
                let badLbl = c.Count
                c.EA(P.movImm32Unsigned rd true 0x80000000u)
                let endLbl = c.Count
                c.Set(bNan, P.bcond P.Cond.SO ((badLbl - bNan) * 4))
                c.Set(bBad, P.bcond P.Cond.NE ((badLbl - bBad) * 4))
                c.Set(bDone, P.b ((endLbl - bDone) * 4))
        | _, false, W64 ->
            // Unsigned 64-bit: split around 2^63 (0x43E00000_00000000)
            c.E(P.fcmpu 0 fs fs)
            let bNan = c.EmitAt(P.bcond P.Cond.SO 0)
            c.E(P.li SCR0 0)
            c.E(P.std SCR0 8 SP)
            c.E(P.lfd FSCR 8 SP)
            c.E(P.fcmpu 0 fs FSCR)
            let bNeg = c.EmitAt(P.bcond P.Cond.LT 0)
            // Load 2^63 into FSCR
            c.E(P.lis SCR0 0x43E0)
            c.E(P.sldi SCR0 SCR0 32)
            c.E(P.std SCR0 8 SP)
            c.E(P.lfd FSCR 8 SP)
            c.E(P.fcmpu 0 fs FSCR)
            let bGe63 = c.EmitAt(P.bcond P.Cond.GE 0)
            // [0, 2^63): fctidz directly
            c.E(P.fctidz FSCR fs)
            c.E(P.stfd FSCR 8 SP)
            c.E(P.ld rd 8 SP)
            let bDone1 = c.EmitAt(P.b 0)
            // >= 2^63: subtract 2^63, fctidz, set bit 63 (or saturate/invalid if >= 2^64)
            let ge63Lbl = c.Count
            c.E(P.fsub FSCR fs FSCR)
            c.E(P.fctidz FSCR FSCR)
            c.E(P.stfd FSCR 8 SP)
            c.E(P.ld rd 8 SP)
            // Check overflow (>= 2^64 -> rd == 0x7FFFFFFFFFFFFFFF and fs >= 2^64)
            c.E(P.lis SCR0 0x43F0)
            c.E(P.sldi SCR0 SCR0 32)
            c.E(P.std SCR0 8 SP)
            c.E(P.lfd FSCR 8 SP)
            c.E(P.fcmpu 0 fs FSCR)
            let bOv = c.EmitAt(P.bcond P.Cond.GE 0)
            c.E(P.li SCR0 1)
            c.E(P.sldi SCR0 SCR0 63)
            c.E(P.or_ rd rd SCR0)
            let bDone2 = c.EmitAt(P.b 0)
            let ovLbl = c.Count
            if mode = Saturate then c.E(P.li rd -1)
            else
                c.E(P.li rd 1)
                c.E(P.sldi rd rd 63)
            let bDone3 = c.EmitAt(P.b 0)
            let badLbl = c.Count
            if mode = Saturate then c.E(P.li rd 0)
            else
                c.E(P.li rd 1)
                c.E(P.sldi rd rd 63)
            let endLbl = c.Count
            c.Set(bNan, P.bcond P.Cond.SO ((badLbl - bNan) * 4))
            c.Set(bNeg, P.bcond P.Cond.LT ((badLbl - bNeg) * 4))
            c.Set(bGe63, P.bcond P.Cond.GE ((ge63Lbl - bGe63) * 4))
            c.Set(bOv, P.bcond P.Cond.GE ((ovLbl - bOv) * 4))
            c.Set(bDone1, P.b ((endLbl - bDone1) * 4))
            c.Set(bDone2, P.b ((endLbl - bDone2) * 4))
            c.Set(bDone3, P.b ((endLbl - bDone3) * 4))
        | _, _, _ -> invalidArg "w" (sprintf "FloatToInt width W%d" (Width.bits w))
        c.E(P.addi SP SP 16)

type Ppc64Masm() =
    interface IMasm with
        member _.Name = "ppc64-be"

        // ---- moves and immediates ----
        member _.Mov(w, dst, src) =
            if dst = src && w = W64 then [||]
            else
                let c = Code(2)
                if w = W64 then c.E(P.mr (Ppc64.phys dst) (Ppc64.phys src))
                else c.E(P.clrldi (Ppc64.gp dst) (Ppc64.gp src) 32)
                c.Bytes

        member _.MovImm(w, dst, imm) =
            let rd = Ppc64.gp dst
            if w = W64 then P.toBytesArray (P.movImm64 rd (uint64 imm))
            else P.toBytesArray (P.movImm32Unsigned rd true (uint32 imm))

        member _.MovImm64Fixed(dst, imm) =
            P.toBytesArray (P.movImm64Fixed (Ppc64.gp dst) imm), { Kind = Imm64; Pos = 0 }

        // ---- memory ----
        member _.Load(w, signed, dst, mem) =
            let c = Code(6)
            Ppc64.emitLoad c w signed (Ppc64.gp dst) mem
            c.Bytes

        member _.Store(w, mem, src) =
            let c = Code(6)
            Ppc64.emitStore c w mem (Ppc64.gp src)
            c.Bytes

        member _.StoreImm(w, mem, imm) =
            let c = Code(10)
            let ea = Ppc64.eaReg c mem
            if w = W64 then c.EA(P.movImm64 SCR0 (uint64 imm))
            else c.EA(P.movImm32Unsigned SCR0 true (uint32 imm))
            match w with
            | W8 -> c.E(P.stb SCR0 0 ea)
            | W16 -> c.E(P.sth SCR0 0 ea)
            | W32 -> c.E(P.stw SCR0 0 ea)
            | W64 -> c.E(P.std SCR0 0 ea)
            c.Bytes

        member _.Lea(dst, mem) =
            let c = Code(6)
            Ppc64.leaP c (Ppc64.phys dst) mem
            c.Bytes

        member _.AluMem(op, w, mem, b) =
            let c = Code(16)
            let is64 = is64Width w
            let ea = Ppc64.eaReg c mem
            // Save ea in CTR so SCR1 is free during ALU if needed
            c.E(P.mtctr ea)
            c.E(if is64 then P.ld SCR1 0 ea else P.lwz SCR1 0 ea)
            Ppc64.aluP c SCR0 op is64 SCR1 SCR1 b
            c.E(P.mfctr SCR0) // careful: cannot use SCR0 as rA! Put value in SCR0, ea in SCR1:
            c.Set(c.Count - 1, P.mr SCR0 SCR1)
            c.E(P.mfctr SCR1)
            c.E(if is64 then P.std SCR0 0 SCR1 else P.stw SCR0 0 SCR1)
            c.Bytes

        // ---- integer arithmetic ----
        member _.Alu(op, w, dst, a, b) =
            let c = Code(8)
            if dst = Reg.SP && a = Reg.SP && w = W64 && (op = Add || op = Sub) then
                match op, b with
                | Add, Imm i -> Ppc64.addConst c true SP SP i SCR0
                | Sub, Imm i -> Ppc64.addConst c true SP SP (0L - i) SCR0
                | Add, Rg r -> c.E(P.add SP SP (Ppc64.gp r))
                | Sub, Rg r -> c.E(P.subf SP (Ppc64.gp r) SP)
                | _ -> invalidArg "op" "illegal SP ALU"
            else
                Ppc64.aluP c SCR0 op (is64Width w) (Ppc64.gp dst) (Ppc64.gp a) b
            c.Bytes

        member _.Unary(op, w, dst, src) =
            let c = Code(20)
            let is64 = is64Width w
            let rd, rs = Ppc64.gp dst, Ppc64.gp src
            match op with
            | Neg ->
                c.E(P.neg rd rs)
                if not is64 then c.E(P.clrldi rd rd 32)
            | Not ->
                c.E(P.not_ rd rs)
                if not is64 then c.E(P.clrldi rd rd 32)
            | Clz ->
                c.E(if is64 then P.cntlzd rd rs else P.cntlzw rd rs)
            | Ctz ->
                // ctz(x) = W - cntlz(~x & (x - 1))
                c.E(P.addi SCR0 rs -1)
                c.E(P.andc SCR0 SCR0 rs)
                c.E(if is64 then P.cntlzd SCR0 SCR0 else P.cntlzw SCR0 SCR0)
                c.E(P.subfic rd SCR0 (if is64 then 64 else 32))
            | Popcnt ->
                // Portable SWAR popcnt (works on G5 970 & Cell PPE without POWER7 popcntd!)
                if is64 then
                    c.E(P.mr SCR1 rs)
                    c.E(P.srdi SCR0 SCR1 1)
                    c.EA(P.movImm64 rd 0x5555555555555555UL)
                    c.E(P.and_ SCR0 SCR0 rd)
                    c.E(P.subf SCR1 SCR0 SCR1)
                    c.EA(P.movImm64 rd 0x3333333333333333UL)
                    c.E(P.srdi SCR0 SCR1 2)
                    c.E(P.and_ SCR1 SCR1 rd)
                    c.E(P.and_ SCR0 SCR0 rd)
                    c.E(P.add SCR1 SCR1 SCR0)
                    c.E(P.srdi SCR0 SCR1 4)
                    c.E(P.add SCR1 SCR1 SCR0)
                    c.EA(P.movImm64 rd 0x0F0F0F0F0F0F0F0FUL)
                    c.E(P.and_ SCR1 SCR1 rd)
                    c.EA(P.movImm64 rd 0x0101010101010101UL)
                    c.E(P.mulld SCR1 SCR1 rd)
                    c.E(P.srdi rd SCR1 56)
                else
                    c.E(P.clrldi SCR1 rs 32)
                    c.E(P.srwi SCR0 SCR1 1)
                    c.EA(P.movImm32Unsigned rd true 0x55555555u)
                    c.E(P.and_ SCR0 SCR0 rd)
                    c.E(P.subf SCR1 SCR0 SCR1)
                    c.EA(P.movImm32Unsigned rd true 0x33333333u)
                    c.E(P.srwi SCR0 SCR1 2)
                    c.E(P.and_ SCR1 SCR1 rd)
                    c.E(P.and_ SCR0 SCR0 rd)
                    c.E(P.add SCR1 SCR1 SCR0)
                    c.E(P.srwi SCR0 SCR1 4)
                    c.E(P.add SCR1 SCR1 SCR0)
                    c.EA(P.movImm32Unsigned rd true 0x0F0F0F0Fu)
                    c.E(P.and_ SCR1 SCR1 rd)
                    c.EA(P.movImm32Unsigned rd true 0x01010101u)
                    c.E(P.mullw SCR1 SCR1 rd)
                    c.E(P.srwi rd SCR1 24)
            | Bswap ->
                if is64 then
                    // Store to temp stack slot and load with lwbrx (clean, 7 insns, handles aliasing)
                    c.E(P.addi SP SP -16)
                    c.E(P.std rs 8 SP)
                    c.E(P.li SCR0 12)
                    c.E(P.lwbrx SCR1 SP SCR0)  // byte-swapped low 32 -> becomes high 32
                    c.E(P.li SCR0 8)
                    c.E(P.lwbrx rd SP SCR0)    // byte-swapped high 32 -> becomes low 32
                    c.E(P.rldimi rd SCR1 32 0)
                    c.E(P.addi SP SP 16)
                else
                    c.E(P.rotlwi SCR0 rs 8)
                    c.E(P.rlwimi SCR0 rs 24 0 7)
                    c.E(P.rlwimi SCR0 rs 24 16 23)
                    c.E(P.mr rd SCR0)
            c.Bytes

        member _.MulHigh(signed, dst, a, b) =
            let rd, ra, rb = Ppc64.gp dst, Ppc64.gp a, Ppc64.gp b
            single (if signed then P.mulhd rd ra rb else P.mulhdu rd ra rb)

        member _.DivRem(signed, w, quot, rem, a, b) =
            let c = Code(8)
            let is64 = is64Width w
            let ra, rb = Ppc64.gp a, Ppc64.gp b
            let emitDiv q =
                match is64, signed with
                | true, true -> c.E(P.divd q ra rb)
                | true, false -> c.E(P.divdu q ra rb)
                | false, true -> c.E(P.divw q ra rb)
                | false, false -> c.E(P.divwu q ra rb)
            let emitRem r q =
                c.E(if is64 then P.mulld SCR0 q rb else P.mullw SCR0 q rb)
                c.E(P.subf r SCR0 ra)
                if not is64 then c.E(P.clrldi r r 32)
            match quot, rem with
            | ValueSome q, ValueNone ->
                let rq = Ppc64.gp q
                emitDiv rq
                if not is64 then c.E(P.clrldi rq rq 32)
            | ValueNone, ValueSome r ->
                let rr = Ppc64.gp r
                emitDiv SCR1
                emitRem rr SCR1
            | ValueSome q, ValueSome r ->
                let rq, rr = Ppc64.gp q, Ppc64.gp r
                if rq = ra || rq = rb then
                    emitDiv SCR1
                    emitRem rr SCR1
                    if is64 then c.E(P.mr rq SCR1) else c.E(P.clrldi rq SCR1 32)
                else
                    emitDiv rq
                    emitRem rr rq
                    if not is64 then c.E(P.clrldi rq rq 32)
            | ValueNone, ValueNone -> ()
            c.Bytes

        member _.Extend(signed, from, dst, src) =
            let c = Code(2)
            let rd, rs = Ppc64.gp dst, Ppc64.gp src
            match signed, from with
            | true, W8 -> c.E(P.extsb rd rs)
            | false, W8 -> c.E(P.clrldi rd rs 56)
            | true, W16 -> c.E(P.extsh rd rs)
            | false, W16 -> c.E(P.clrldi rd rs 48)
            | true, W32 -> c.E(P.extsw rd rs)
            | false, W32 -> c.E(P.clrldi rd rs 32)
            | _, W64 -> if rd <> rs then c.E(P.mr rd rs)
            c.Bytes

        // ---- multi-limb carry-chain arithmetic ----
        member _.AddFlags(w, dst, a, b) =
            let c = Code(6)
            let rd, ra = Ppc64.gp dst, Ppc64.gp a
            let rb =
                match b with
                | Rg r -> Ppc64.gp r
                | Imm i -> c.EA(P.movImm64 SCR0 (uint64 i)); SCR0
            c.E(P.addc rd ra rb)
            if w = W32 then c.E(P.clrldi rd rd 32)
            c.Bytes

        member _.SubFlags(w, dst, a, b) =
            let c = Code(6)
            let rd, ra = Ppc64.gp dst, Ppc64.gp a
            let rb =
                match b with
                | Rg r -> Ppc64.gp r
                | Imm i -> c.EA(P.movImm64 SCR0 (uint64 i)); SCR0
            c.E(P.subfc rd rb ra)
            if w = W32 then c.E(P.clrldi rd rd 32)
            c.Bytes

        member _.Adc(w, dst, a, b) =
            let c = Code(6)
            let rd, ra = Ppc64.gp dst, Ppc64.gp a
            let rb =
                match b with
                | Rg r -> Ppc64.gp r
                | Imm i -> c.EA(P.movImm64 SCR0 (uint64 i)); SCR0
            c.E(P.adde rd ra rb)
            if w = W32 then c.E(P.clrldi rd rd 32)
            c.Bytes

        member _.Sbb(w, dst, a, b) =
            let c = Code(6)
            let rd, ra = Ppc64.gp dst, Ppc64.gp a
            let rb =
                match b with
                | Rg r -> Ppc64.gp r
                | Imm i -> c.EA(P.movImm64 SCR0 (uint64 i)); SCR0
            c.E(P.subfe rd rb ra)
            if w = W32 then c.E(P.clrldi rd rd 32)
            c.Bytes

        member _.CarryToReg(dst) =
            let rd = Ppc64.gp dst
            // XER.CA is bit 29 (0x20000000); rlwinm rotates left by 3 into bit 0 without clobbering XER!
            P.toBytesArray [| P.mfxer rd; P.rlwinm rd rd 3 31 31 |]

        member _.BorrowToReg(dst) =
            let rd = Ppc64.gp dst
            P.toBytesArray [| P.mfxer rd; P.rlwinm rd rd 3 31 31; P.xori rd rd 1 |]

        // ---- 128-bit SIMD vectors (not enabled on scalar PPC64 backend) ----
        member _.VMov(_, _) = raise (NotSupportedException "Ppc64Masm: V128 SIMD not supported")
        member _.VLoad(_, _) = raise (NotSupportedException "Ppc64Masm: V128 SIMD not supported")
        member _.VStore(_, _) = raise (NotSupportedException "Ppc64Masm: V128 SIMD not supported")
        member _.VXor(_, _, _) = raise (NotSupportedException "Ppc64Masm: V128 SIMD not supported")
        member _.VAnd(_, _, _) = raise (NotSupportedException "Ppc64Masm: V128 SIMD not supported")
        member _.VOr(_, _, _) = raise (NotSupportedException "Ppc64Masm: V128 SIMD not supported")
        member _.VAdd32(_, _, _) = raise (NotSupportedException "Ppc64Masm: V128 SIMD not supported")
        member _.VAdd64(_, _, _) = raise (NotSupportedException "Ppc64Masm: V128 SIMD not supported")
        member _.VSub32(_, _, _) = raise (NotSupportedException "Ppc64Masm: V128 SIMD not supported")
        member _.VSub64(_, _, _) = raise (NotSupportedException "Ppc64Masm: V128 SIMD not supported")
        member _.VShl(_, _, _, _) = raise (NotSupportedException "Ppc64Masm: V128 SIMD not supported")
        member _.VShr(_, _, _, _) = raise (NotSupportedException "Ppc64Masm: V128 SIMD not supported")
        member _.VRotl32(_, _, _) = raise (NotSupportedException "Ppc64Masm: V128 SIMD not supported")

        // ---- conditions ----
        member _.SetCond(cond, dst) =
            let c = Code(8)
            let cc = Ppc64.emitCond c cond
            let rd = Ppc64.gp dst
            c.E(P.mfcr rd)
            c.E(P.rlwinm rd rd (cc.Bi + 1) 31 31)
            if cc.Bo = P.Bo.False then c.E(P.xori rd rd 1)
            c.Bytes

        member _.Select(cond, w, dst, ifTrue, ifFalse) =
            let c = Code(10)
            let cc = Ppc64.emitCond c cond
            let rd, rt, rf = Ppc64.gp dst, Ppc64.gp ifTrue, Ppc64.gp ifFalse
            c.E(P.mr SCR0 rt)
            c.E(P.bcond cc 8)
            c.E(P.mr SCR0 rf)
            if is64Width w then c.E(P.mr rd SCR0) else c.E(P.clrldi rd SCR0 32)
            c.Bytes

        // ---- floating point ----
        member _.FMov(_p, dst, src) =
            if dst = src then [||] else single (P.fmr (fpr dst) (fpr src))

        member _.FLoad(p, dst, mem) =
            let c = Code(6)
            Ppc64.emitFLoad c p (fpr dst) mem
            c.Bytes

        member _.FStore(p, mem, src) =
            let c = Code(6)
            Ppc64.emitFStore c p mem (fpr src)
            c.Bytes

        member _.FBin(op, p, dst, a, b) =
            let d = p = Double
            let fd, fa, fb = fpr dst, fpr a, fpr b
            match op with
            | FAdd -> single (if d then P.fadd fd fa fb else P.fadds fd fa fb)
            | FSub -> single (if d then P.fsub fd fa fb else P.fsubs fd fa fb)
            | FMul -> single (if d then P.fmul fd fa fb else P.fmuls fd fa fb)
            | FDiv -> single (if d then P.fdiv fd fa fb else P.fdivs fd fa fb)
            | FMin -> let c = Code(16) in emitFMinMax c true d fd fa fb; c.Bytes
            | FMax -> let c = Code(16) in emitFMinMax c false d fd fa fb; c.Bytes

        member _.FUnary(op, p, dst, src) =
            let d = p = Double
            let fd, fs = fpr dst, fpr src
            match op with
            | FNeg -> single (P.fneg fd fs)
            | FAbs -> single (P.fabs fd fs)
            | FSqrt -> single (if d then P.fsqrt fd fs else P.fsqrts fd fs)
            | FRoundNearestEven | FFloor | FCeil | FTrunc ->
                let c = Code(32)
                emitFRound c op d fd fs
                c.Bytes

        member _.FConvert(toPrec, dst, src) =
            match toPrec with
            | Double -> if dst = src then [||] else single (P.fmr (fpr dst) (fpr src))
            | Single -> single (P.frsp (fpr dst) (fpr src))

        member _.IntToFloat(signed, w, p, dst, src) =
            let c = Code(16)
            Ppc64.emitIntToFloat c signed w p (fpr dst) (Ppc64.gp src)
            c.Bytes

        member _.FloatToInt(mode, signed, w, _p, dst, src) =
            let c = Code(28)
            Ppc64.emitFloatToInt c mode signed w (Ppc64.gp dst) (fpr src)
            c.Bytes

        member _.FBitsToReg(p, dst, src) =
            let rd, fs = Ppc64.gp dst, fpr src
            if p = Double then
                P.toBytesArray [| P.stdu SP -16 SP; P.stfd fs 8 SP; P.ld rd 8 SP; P.addi SP SP 16 |]
            else
                P.toBytesArray [| P.stdu SP -16 SP; P.stfs fs 8 SP; P.lwz rd 8 SP; P.addi SP SP 16 |]

        member _.RegToFBits(p, dst, src) =
            let fd, rs = fpr dst, Ppc64.gp src
            if p = Double then
                P.toBytesArray [| P.stdu SP -16 SP; P.std rs 8 SP; P.lfd fd 8 SP; P.addi SP SP 16 |]
            else
                P.toBytesArray [| P.stdu SP -16 SP; P.stw rs 8 SP; P.lfs fd 8 SP; P.addi SP SP 16 |]

        // ---- atomics (sequentially consistent) ----
        member _.AtomicLoad(w, dst, mem) =
            let c = Code(8)
            c.E(P.sync ())
            Ppc64.emitLoad c w false (Ppc64.gp dst) mem
            c.E(P.isync ())
            c.Bytes

        member _.AtomicStore(w, mem, src) =
            let c = Code(8)
            c.E(P.sync ())
            Ppc64.emitStore c w mem (Ppc64.gp src)
            c.E(P.sync ())
            c.Bytes

        member _.AtomicRmw(op, w, old, mem, src) =
            let c = Code(14)
            let is64 = is64Width w
            let ea = Ppc64.eaReg c mem
            let ro, rs = Ppc64.gp old, Ppc64.gp src
            c.E(P.sync ())
            let loop = c.Count
            c.E(if is64 then P.ldarx ro 0 ea else P.lwarx ro 0 ea)
            match op with
            | AAdd -> c.E(P.add SCR0 ro rs)
            | ASub -> c.E(P.subf SCR0 rs ro)
            | AAnd -> c.E(P.and_ SCR0 ro rs)
            | ANand -> c.E(P.nand SCR0 ro rs)
            | AOr -> c.E(P.or_ SCR0 ro rs)
            | AXor -> c.E(P.xor_ SCR0 ro rs)
            | AXchg -> c.E(P.mr SCR0 rs)
            | AMax | AMin | AUMax | AUMin ->
                let isSigned = op = AMax || op = AMin
                if isSigned then
                    c.E(if is64 then P.cmpd 0 ro rs else P.cmpw 0 ro rs)
                else
                    c.E(if is64 then P.cmpld 0 ro rs else P.cmplw 0 ro rs)
                c.E(P.mr SCR0 ro)
                let keepRo = if op = AMax || op = AUMax then P.Cond.GE else P.Cond.LE
                c.E(P.bcond keepRo 8)
                c.E(P.mr SCR0 rs)
            c.E(if is64 then P.stdcx_dot SCR0 0 ea else P.stwcx_dot SCR0 0 ea)
            c.E(P.bcond P.Cond.NE ((loop - c.Count) * 4))
            c.E(P.isync ())
            if not is64 then c.E(P.clrldi ro ro 32)
            c.Bytes

        member _.CompareExchange(w, old, mem, expected, desired) =
            let c = Code(16)
            let is64 = is64Width w
            let ea = Ppc64.eaReg c mem
            let ro, re, rd = Ppc64.gp old, Ppc64.gp expected, Ppc64.gp desired
            // Put ea in SCR1 (it might be an abstract reg that aliases ro!)
            if ea <> SCR1 then c.E(P.mr SCR1 ea)
            c.E(P.sync ())
            let loop = c.Count
            c.E(if is64 then P.ldarx SCR0 0 SCR1 else P.lwarx SCR0 0 SCR1)
            c.E(if is64 then P.cmpd 0 SCR0 re else P.cmpw 0 SCR0 re)
            let bMismatch = c.EmitAt(P.bcond P.Cond.NE 0)
            c.E(if is64 then P.stdcx_dot rd 0 SCR1 else P.stwcx_dot rd 0 SCR1)
            c.E(P.bcond P.Cond.NE ((loop - c.Count) * 4))
            let doneLbl = c.Count
            c.Set(bMismatch, P.bcond P.Cond.NE ((doneLbl - bMismatch) * 4))
            c.E(P.isync ())
            if is64 then c.E(P.mr ro SCR0) else c.E(P.clrldi ro SCR0 32)
            c.Bytes

        member _.Fence() = single (P.sync ())

        // ---- stack and frames ----
        member _.PushOps(ops) =
            let c = Code(16)
            Ppc64.pushCore c ops
            c.Bytes

        member _.Push(regs) =
            let c = Code(16)
            Ppc64.pushCore c (regs |> List.map Rg)
            c.Bytes

        member _.Pop(regs) =
            let c = Code(16)
            let n = List.length regs
            if n > 0 then
                if regs |> List.contains Reg.SP then invalidArg "regs" "cannot pop into SP"
                let size = pushBytes8 n
                let rs = regs |> List.rev |> List.map Ppc64.phys |> Array.ofList
                for j = 0 to n - 1 do
                    c.E(P.ld rs.[j] (8 * j) SP)
                Ppc64.addConst c true SP SP (int64 size) SCR0
            c.Bytes

        member _.AdjustSp(delta) =
            if delta % 16 <> 0 then invalidArg "delta" (sprintf "Ppc64Masm.AdjustSp %d: not a multiple of 16" delta)
            let c = Code(4)
            Ppc64.addConst c true SP SP (int64 delta) SCR0
            c.Bytes

        member _.AlignSp() = [||]

        /// Frame record matching JitConvention.Frame & PowerPC backchain:
        ///   [FP + 0] = caller FP (stack backchain), [FP + 8] = saved LR, SP = FP (16-aligned).
        member _.EnterFrame() =
            P.toBytesArray [|
                P.mflr SCR0
                P.stdu FP -16 SP
                P.std SCR0 8 SP
                P.mr FP SP |]

        member _.LeaveFrame() =
            P.toBytesArray [|
                P.mr SP FP
                P.ld SCR0 8 SP
                P.ld FP 0 SP
                P.mtlr SCR0
                P.addi SP SP 16 |]

        // ---- control flow ----
        member _.CallReg(target) =
            P.toBytesArray [| P.mtctr (Ppc64.gp target); P.bctrl () |]

        member _.JumpReg(target) =
            P.toBytesArray [| P.mtctr (Ppc64.gp target); P.bctr () |]

        member _.Ret() = single (P.blr ())

        member _.Branch(cond, long) =
            let c = Code(12)
            let cc = Ppc64.emitCond c cond
            emitBranchWithCond c cc long

        member _.Jump(_long) = single (P.b 0), { Kind = LongBranch; Pos = 0 }
        member _.CallRel() = single (P.bl 0), { Kind = LongBranch; Pos = 0 }

        member _.CallAbs() =
            P.toBytesArray (Array.append (P.movImm64Fixed SCR1 0UL) [| P.mtctr SCR1; P.bctrl () |]),
            { Kind = Imm64; Pos = 0 }

        member _.JumpAbs() =
            P.toBytesArray (Array.append (P.movImm64Fixed SCR1 0UL) [| P.mtctr SCR1; P.bctr () |]),
            { Kind = Imm64; Pos = 0 }

        member _.LeaRel(dst) =
            P.toBytesArray (R.emitLeaRelWords (Ppc64.gp dst)), { Kind = AddressOf; Pos = 0 }

        member _.PatchSite(code, codeOffset, site, siteAddr, targetAddr) =
            R.patchSite true code codeOffset site siteAddr targetAddr

        member _.ReadSite(code, codeOffset, site, siteAddr) =
            R.readSite true code codeOffset site siteAddr

        member _.SiteReaches(site, siteAddr, targetAddr) =
            R.reaches site.Kind (targetAddr - siteAddr)

        member _.ShortReach = int R.ShortBranchMax
        member _.LongReach = R.LongBranchMax
        member _.LeaReach = R.LeaMax

        // ---- misc ----
        member _.Trap(code) = single (P.trapCode code)
        member _.Breakpoint() = single (P.trap ())

        member _.Nops(bytes) =
            if bytes < 0 || bytes % 4 <> 0 then invalidArg "bytes" (sprintf "Nops %d: not a multiple of 4" bytes)
            P.toBytesArray (Array.create (bytes / 4) (P.nop ()))

        member _.InstrAlign = 4
        member _.SpinHint() = single (P.yieldHint ())
        member _.ReadCycleCounter(dst) = single (P.mftb (Ppc64.gp dst))

        member _.CopyBytes(dstPtr, srcPtr, count) =
            let pd, ps, pc = Ppc64.gp dstPtr, Ppc64.gp srcPtr, Ppc64.gp count
            let c = Code(16)
            // 8-byte loop while count >= 8
            c.E(P.cmpldi 0 pc 8)
            c.E(P.bcond P.Cond.LT (7 * 4))
            c.E(P.ld SCR0 0 ps)
            c.E(P.std SCR0 0 pd)
            c.E(P.addi ps ps 8)
            c.E(P.addi pd pd 8)
            c.E(P.addi pc pc -8)
            c.E(P.cmpldi 0 pc 8)
            c.E(P.bcond P.Cond.GE (-6 * 4))
            // 1-byte tail loop
            c.E(P.cmpdi 0 pc 0)
            c.E(P.bcond P.Cond.EQ (7 * 4))
            c.E(P.lbz SCR0 0 ps)
            c.E(P.stb SCR0 0 pd)
            c.E(P.addi ps ps 1)
            c.E(P.addi pd pd 1)
            c.E(P.addi pc pc -1)
            c.E(P.cmpdi 0 pc 0)
            c.E(P.bcond P.Cond.NE (-6 * 4))
            c.Bytes

        member _.FillBytes(dstPtr, value, count) =
            let pd, pv, pc = Ppc64.gp dstPtr, Ppc64.gp value, Ppc64.gp count
            let c = Code(20)
            // Broadcast low byte of pv into all 8 bytes of SCR0
            c.E(P.andi_dot SCR0 pv 0xFF)
            c.E(P.sldi SCR1 SCR0 8)
            c.E(P.or_ SCR0 SCR0 SCR1)
            c.E(P.sldi SCR1 SCR0 16)
            c.E(P.or_ SCR0 SCR0 SCR1)
            c.E(P.sldi SCR1 SCR0 32)
            c.E(P.or_ SCR0 SCR0 SCR1)
            // 8-byte loop
            c.E(P.cmpldi 0 pc 8)
            c.E(P.bcond P.Cond.LT (6 * 4))
            c.E(P.std SCR0 0 pd)
            c.E(P.addi pd pd 8)
            c.E(P.addi pc pc -8)
            c.E(P.cmpldi 0 pc 8)
            c.E(P.bcond P.Cond.GE (-5 * 4))
            // 1-byte tail
            c.E(P.cmpdi 0 pc 0)
            c.E(P.bcond P.Cond.EQ (6 * 4))
            c.E(P.stb SCR0 0 pd)
            c.E(P.addi pd pd 1)
            c.E(P.addi pc pc -1)
            c.E(P.cmpdi 0 pc 0)
            c.E(P.bcond P.Cond.NE (-5 * 4))
            c.Bytes

// ============================================================================
// PPC32-BE Backend (`Target.Ppc32BE`, WordSize = 4, PowerPC 7447A iBook G4)
// 100% Pure 32-Bit PowerPC ISA (ZERO 64-bit-only instructions!)
// ============================================================================

module private Ppc32 =
    let inline pair (r: Reg) = P.Regs.abstractPairs32.[int r]
    let inline loOf (r: Reg) = let struct (_, l) = pair r in l
    let inline hiOf (r: Reg) = let struct (h, _) = pair r in h

    let inline gpPair (r: Reg) =
        if r = Reg.SP then invalidArg "reg" "SP is not a legal operand here"
        pair r

    /// Read high word of `r` into a physical GPR: returns `hi` if present, else emits `li fallback, 0` and returns `fallback`.
    let inline readHi (c: Code) (hi: int) (fallback: int) : int =
        if hi >= 0 then hi
        else
            c.E(P.li fallback 0)
            fallback

    let inline setHiZero (c: Code) (hi: int) =
        if hi >= 0 then c.E(P.li hi 0)

    let inline setHiImm (c: Code) (hi: int) (v: uint32) =
        if hi >= 0 then c.EA(P.movImm32Signed hi (int32 v))

    /// 32-bit `rd := ra + imm32` (ra must NOT be r0!).
    let addConst32 (c: Code) (rd: int) (ra: int) (imm: int32) (tmp: int) =
        if imm = 0 then
            if rd <> ra then c.E(P.mr rd ra)
        elif imm >= -32768 && imm <= 32767 then
            c.E(P.addi rd ra imm)
        else
            let hi, lo = R.splitHaLo (int64 imm)
            c.E(P.addis rd ra (int hi))
            if lo <> 0s then c.E(P.addi rd rd (int lo))
            ignore tmp

    /// Materialize 32-bit effective address of `m` into `rd` (rd must NOT be r0). May clobber SCR0.
    let leaP32 (c: Code) (rd: int) (m: Mem) =
        let bas = loOf m.Base
        match m.Index with
        | ValueNone -> addConst32 c rd bas m.Disp SCR0
        | ValueSome ix ->
            let ixp = loOf ix
            let sh = log2Scale m.Scale
            if sh = 0 then
                c.E(P.add rd bas ixp)
            else
                c.E(P.slwi SCR0 ixp sh)
                c.E(P.add rd bas SCR0)
            if m.Disp <> 0 then
                addConst32 c rd rd m.Disp SCR0

    /// Address for 32-bit loads/stores (returns `eaReg` which is NEVER r0, and a 16-bit displacement).
    let formAddr32 (c: Code) (extraSpan: int) (m: Mem) : int * int =
        let bas = loOf m.Base
        match m.Index with
        | ValueNone when m.Disp >= -32768 && m.Disp + extraSpan <= 32767 ->
            bas, m.Disp
        | _ ->
            leaP32 c SCR1 m
            SCR1, 0

    let eaReg32 (c: Code) (m: Mem) : int =
        if m.Index.IsNone && m.Disp = 0 then loOf m.Base
        else
            leaP32 c SCR1 m
            SCR1

    let emitLoad32 (c: Code) (w: Width) (signed: bool) (dst: Reg) (m: Mem) =
        let struct (dHi, dLo) = gpPair dst
        match w with
        | W64 ->
            let bas, disp = formAddr32 c 4 m
            // Avoid clobbering `bas` before reading the second word!
            if dHi >= 0 && dHi = bas then
                c.E(P.lwz dLo (disp + 4) bas)
                c.E(P.lwz dHi disp bas)
            else
                if dHi >= 0 then c.E(P.lwz dHi disp bas)
                c.E(P.lwz dLo (disp + 4) bas)
        | W32 ->
            let bas, disp = formAddr32 c 0 m
            c.E(P.lwz dLo disp bas)
            if signed then
                if dHi >= 0 then c.E(P.srawi dHi dLo 31)
            else
                setHiZero c dHi
        | W16 ->
            let bas, disp = formAddr32 c 0 m
            if signed then
                c.E(P.lha dLo disp bas)
                if dHi >= 0 then c.E(P.srawi dHi dLo 31)
            else
                c.E(P.lhz dLo disp bas)
                setHiZero c dHi
        | W8 ->
            let bas, disp = formAddr32 c 0 m
            c.E(P.lbz dLo disp bas)
            if signed then
                c.E(P.extsb dLo dLo)
                if dHi >= 0 then c.E(P.srawi dHi dLo 31)
            else
                setHiZero c dHi

    let emitStore32 (c: Code) (w: Width) (m: Mem) (src: Reg) =
        let struct (sHi, sLo) = gpPair src
        match w with
        | W64 ->
            let bas, disp = formAddr32 c 4 m
            let sh = readHi c sHi SCR0
            c.E(P.stw sh disp bas)
            c.E(P.stw sLo (disp + 4) bas)
        | W32 ->
            let bas, disp = formAddr32 c 0 m
            c.E(P.stw sLo disp bas)
        | W16 ->
            let bas, disp = formAddr32 c 0 m
            c.E(P.sth sLo disp bas)
        | W8 ->
            let bas, disp = formAddr32 c 0 m
            c.E(P.stb sLo disp bas)

    let emitFLoad32 (c: Code) (p: Prec) (fd: int) (m: Mem) =
        let bas, disp = formAddr32 c 0 m
        c.E(if p = Double then P.lfd fd disp bas else P.lfs fd disp bas)

    let emitFStore32 (c: Code) (p: Prec) (m: Mem) (fs: int) =
        let bas, disp = formAddr32 c 0 m
        c.E(if p = Double then P.stfd fs disp bas else P.stfs fs disp bas)

    /// 32-bit ALU on single physical GPRs: `rd := ra op b32`. Uses `tmp` if needed.
    let alu32P (c: Code) (tmp: int) (op: AluOp) (rd: int) (ra: int) (b: Choice<int, uint32>) =
        match op, b with
        | Add, Choice1Of2 rb -> c.E(P.add rd ra rb)
        | Add, Choice2Of2 u -> addConst32 c rd ra (int32 u) tmp
        | Sub, Choice1Of2 rb -> c.E(P.subf rd rb ra)
        | Sub, Choice2Of2 u -> addConst32 c rd ra (0 - int32 u) tmp
        | And, Choice1Of2 rb -> c.E(P.and_ rd ra rb)
        | And, Choice2Of2 u ->
            if u <= 0xFFFFu then c.E(P.andi_dot rd ra (int u))
            elif (u &&& 0xFFFFu) = 0u then c.E(P.andis_dot rd ra (int (u >>> 16)))
            else c.EA(P.movImm32Signed tmp (int32 u)); c.E(P.and_ rd ra tmp)
        | Or, Choice1Of2 rb -> c.E(P.or_ rd ra rb)
        | Or, Choice2Of2 u ->
            if u = 0u then (if rd <> ra then c.E(P.mr rd ra))
            elif u <= 0xFFFFu then c.E(P.ori rd ra (int u))
            elif (u &&& 0xFFFFu) = 0u then c.E(P.oris rd ra (int (u >>> 16)))
            else c.E(P.oris rd ra (int (u >>> 16))); c.E(P.ori rd rd (int (u &&& 0xFFFFu)))
        | Xor, Choice1Of2 rb -> c.E(P.xor_ rd ra rb)
        | Xor, Choice2Of2 u ->
            if u = 0u then (if rd <> ra then c.E(P.mr rd ra))
            elif u <= 0xFFFFu then c.E(P.xori rd ra (int u))
            elif (u &&& 0xFFFFu) = 0u then c.E(P.xoris rd ra (int (u >>> 16)))
            else c.E(P.xoris rd ra (int (u >>> 16))); c.E(P.xori rd rd (int (u &&& 0xFFFFu)))
        | Mul, Choice1Of2 rb -> c.E(P.mullw rd ra rb)
        | Mul, Choice2Of2 u ->
            let s = int32 u
            if s >= -32768 && s <= 32767 then c.E(P.mulli rd ra s)
            else c.EA(P.movImm32Signed tmp s); c.E(P.mullw rd ra tmp)
        | Shl, Choice1Of2 rb ->
            c.E(P.andi_dot tmp rb 31)
            c.E(P.slw rd ra tmp)
        | Shl, Choice2Of2 u ->
            let sh = int u &&& 31
            if sh = 0 then (if rd <> ra then c.E(P.mr rd ra))
            else c.E(P.slwi rd ra sh)
        | Shr, Choice1Of2 rb ->
            c.E(P.andi_dot tmp rb 31)
            c.E(P.srw rd ra tmp)
        | Shr, Choice2Of2 u ->
            let sh = int u &&& 31
            if sh = 0 then (if rd <> ra then c.E(P.mr rd ra))
            else c.E(P.srwi rd ra sh)
        | Sar, Choice1Of2 rb ->
            c.E(P.andi_dot tmp rb 31)
            c.E(P.sraw rd ra tmp)
        | Sar, Choice2Of2 u ->
            let sh = int u &&& 31
            if sh = 0 then (if rd <> ra then c.E(P.mr rd ra))
            else c.E(P.srawi rd ra sh)
        | Rol, Choice1Of2 rb -> c.E(P.rlwnm rd ra rb 0 31)
        | Rol, Choice2Of2 u -> c.E(P.rotlwi rd ra (int u &&& 31))
        | Ror, Choice1Of2 rb ->
            c.E(P.neg tmp rb)
            c.E(P.rlwnm rd ra tmp 0 31)
        | Ror, Choice2Of2 u -> c.E(P.rotlwi rd ra ((32 - (int u &&& 31)) &&& 31))

    /// 64-bit ALU on PPC32 `(hi, lo)` pairs! Handles all aliasing cleanly.
    let alu64P (c: Code) (op: AluOp) (dst: Reg) (a: Reg) (b: Operand) =
        let struct (dHi, dLo) = gpPair dst
        let struct (aHi, aLo) = gpPair a
        match op, b with
        | Add, Rg rb ->
            let struct (bHi, bLo) = gpPair rb
            c.E(P.addc dLo aLo bLo)
            if dHi >= 0 then
                let ah = readHi c aHi SCR0
                let bh = readHi c bHi SCR1
                c.E(P.adde dHi ah bh)
        | Add, Imm imm ->
            let u = uint64 imm
            let bLo = uint32 u
            let bHi = uint32 (u >>> 32)
            if bLo = 0u && bHi = 0u then
                if dLo <> aLo then c.E(P.mr dLo aLo)
                if dHi >= 0 && dHi <> aHi then
                    if aHi >= 0 then c.E(P.mr dHi aHi) else c.E(P.li dHi 0)
            elif dHi < 0 then
                addConst32 c dLo aLo (int32 bLo) SCR0
            else
                if int32 bLo >= -32768 && int32 bLo <= 32767 && bHi = (if int32 bLo < 0 then 0xFFFFFFFFu else 0u) then
                    // Sign-extended 16-bit immediate: addic + addme/addze!
                    c.E(P.addic dLo aLo (int (int32 bLo)))
                    let ah = readHi c aHi SCR0
                    if int32 bLo < 0 then c.E(P.addme dHi ah)
                    else c.E(P.addze dHi ah)
                else
                    c.EA(P.movImm32Signed SCR0 (int32 bLo))
                    c.E(P.addc dLo aLo SCR0)
                    let ah = readHi c aHi SCR0
                    c.EA(P.movImm32Signed SCR1 (int32 bHi))
                    c.E(P.adde dHi ah SCR1)
        | Sub, Rg rb ->
            let struct (bHi, bLo) = gpPair rb
            c.E(P.subfc dLo bLo aLo)
            if dHi >= 0 then
                let ah = readHi c aHi SCR0
                let bh = readHi c bHi SCR1
                c.E(P.subfe dHi bh ah)
        | Sub, Imm imm ->
            let u = uint64 imm
            let bLo = uint32 u
            let bHi = uint32 (u >>> 32)
            if dHi < 0 then
                addConst32 c dLo aLo (0 - int32 bLo) SCR0
            else
                c.EA(P.movImm32Signed SCR0 (int32 bLo))
                c.E(P.subfc dLo SCR0 aLo)
                let ah = readHi c aHi SCR0
                c.EA(P.movImm32Signed SCR1 (int32 bHi))
                c.E(P.subfe dHi SCR1 ah)
        | (And | Or | Xor), Rg rb ->
            let struct (bHi, bLo) = gpPair rb
            alu32P c SCR0 op dLo aLo (Choice1Of2 bLo)
            if dHi >= 0 then
                let ah = readHi c aHi SCR0
                let bh = readHi c bHi SCR1
                alu32P c SCR0 op dHi ah (Choice1Of2 bh)
        | (And | Or | Xor), Imm imm ->
            let u = uint64 imm
            let bLo = uint32 u
            let bHi = uint32 (u >>> 32)
            alu32P c SCR0 op dLo aLo (Choice2Of2 bLo)
            if dHi >= 0 then
                let ah = readHi c aHi SCR0
                alu32P c SCR1 op dHi ah (Choice2Of2 bHi)
        | Mul, Rg rb ->
            let struct (bHi, bLo) = gpPair rb
            // dHi = mulhwu(aLo, bLo) + aHi*bLo + aLo*bHi; dLo = mullw(aLo, bLo)
            if dHi >= 0 then
                c.E(P.mulhwu SCR0 aLo bLo)
                if aHi >= 0 then
                    c.E(P.mullw SCR1 aHi bLo)
                    c.E(P.add SCR0 SCR0 SCR1)
                if bHi >= 0 then
                    c.E(P.mullw SCR1 aLo bHi)
                    c.E(P.add SCR0 SCR0 SCR1)
                c.E(P.mullw dLo aLo bLo)
                c.E(P.mr dHi SCR0)
            else
                c.E(P.mullw dLo aLo bLo)
        | Mul, Imm imm ->
            let u = uint64 imm
            let bLo = uint32 u
            let bHi = uint32 (u >>> 32)
            if dHi >= 0 then
                c.EA(P.movImm32Signed SCR1 (int32 bLo))
                c.E(P.mulhwu SCR0 aLo SCR1)
                if aHi >= 0 then
                    c.E(P.mullw SCR1 aHi SCR1)
                    c.E(P.add SCR0 SCR0 SCR1)
                if bHi <> 0u then
                    c.EA(P.movImm32Signed SCR1 (int32 bHi))
                    c.E(P.mullw SCR1 aLo SCR1)
                    c.E(P.add SCR0 SCR0 SCR1)
                c.EA(P.movImm32Signed SCR1 (int32 bLo))
                c.E(P.mullw dLo aLo SCR1)
                c.E(P.mr dHi SCR0)
            else
                alu32P c SCR0 Mul dLo aLo (Choice2Of2 bLo)
        | Shl, Imm imm ->
            let sh = int imm &&& 63
            if sh = 0 then
                if dLo <> aLo then c.E(P.mr dLo aLo)
                if dHi >= 0 && dHi <> aHi then
                    if aHi >= 0 then c.E(P.mr dHi aHi) else c.E(P.li dHi 0)
            elif sh < 32 then
                if dHi >= 0 then
                    c.E(P.srwi SCR0 aLo (32 - sh))
                    if aHi >= 0 then
                        c.E(P.slwi dHi aHi sh)
                        c.E(P.or_ dHi dHi SCR0)
                    else
                        c.E(P.mr dHi SCR0)
                c.E(P.slwi dLo aLo sh)
            else
                let s2 = sh - 32
                if dHi >= 0 then
                    if s2 = 0 then c.E(P.mr dHi aLo) else c.E(P.slwi dHi aLo s2)
                c.E(P.li dLo 0)
        | Shl, Rg rb ->
            let bLo = loOf rb
            // Dynamic 64-bit shift left:
            //   sh = bLo & 63
            //   if sh < 32: hi = (aHi << sh) | (aLo >> (32-sh))  (note: PowerPC srw with 32 gives 0!!); lo = aLo << sh
            //   if sh >= 32: hi = aLo << (sh - 32); lo = 0
            c.E(P.andi_dot SCR0 bLo 63)
            c.E(P.cmpwi 0 SCR0 32)
            let bGe32 = c.EmitAt(P.bcond P.Cond.GE 0)
            // sh < 32
            if dHi >= 0 then
                c.E(P.subfic SCR1 SCR0 32)   // SCR1 = 32 - sh (in 1..32; PowerPC srw by 32 yields 0!)
                c.E(P.srw SCR1 aLo SCR1)
                if aHi >= 0 then
                    c.E(P.slw dHi aHi SCR0)
                    c.E(P.or_ dHi dHi SCR1)
                else
                    c.E(P.mr dHi SCR1)
            c.E(P.slw dLo aLo SCR0)
            let bDone = c.EmitAt(P.b 0)
            let ge32Lbl = c.Count
            c.E(P.addic SCR0 SCR0 -32)
            if dHi >= 0 then c.E(P.slw dHi aLo SCR0)
            c.E(P.li dLo 0)
            let endLbl = c.Count
            c.Set(bGe32, P.bcond P.Cond.GE ((ge32Lbl - bGe32) * 4))
            c.Set(bDone, P.b ((endLbl - bDone) * 4))
        | Shr, Imm imm ->
            let sh = int imm &&& 63
            if sh = 0 then
                if dLo <> aLo then c.E(P.mr dLo aLo)
                if dHi >= 0 && dHi <> aHi then
                    if aHi >= 0 then c.E(P.mr dHi aHi) else c.E(P.li dHi 0)
            elif sh < 32 then
                if aHi >= 0 then
                    c.E(P.slwi SCR0 aHi (32 - sh))
                    c.E(P.srwi dLo aLo sh)
                    c.E(P.or_ dLo dLo SCR0)
                    if dHi >= 0 then c.E(P.srwi dHi aHi sh)
                else
                    c.E(P.srwi dLo aLo sh)
                    setHiZero c dHi
            else
                let s2 = sh - 32
                if aHi >= 0 then
                    if s2 = 0 then c.E(P.mr dLo aHi) else c.E(P.srwi dLo aHi s2)
                else
                    c.E(P.li dLo 0)
                setHiZero c dHi
        | Shr, Rg rb ->
            let bLo = loOf rb
            c.E(P.andi_dot SCR0 bLo 63)
            c.E(P.cmpwi 0 SCR0 32)
            let bGe32 = c.EmitAt(P.bcond P.Cond.GE 0)
            if aHi >= 0 then
                c.E(P.subfic SCR1 SCR0 32)
                c.E(P.slw SCR1 aHi SCR1)    // PowerPC slw by 32 yields 0!
                c.E(P.srw dLo aLo SCR0)
                c.E(P.or_ dLo dLo SCR1)
                if dHi >= 0 then c.E(P.srw dHi aHi SCR0)
            else
                c.E(P.srw dLo aLo SCR0)
                setHiZero c dHi
            let bDone = c.EmitAt(P.b 0)
            let ge32Lbl = c.Count
            c.E(P.addic SCR0 SCR0 -32)
            if aHi >= 0 then c.E(P.srw dLo aHi SCR0) else c.E(P.li dLo 0)
            setHiZero c dHi
            let endLbl = c.Count
            c.Set(bGe32, P.bcond P.Cond.GE ((ge32Lbl - bGe32) * 4))
            c.Set(bDone, P.b ((endLbl - bDone) * 4))
        | Sar, Imm imm ->
            let sh = int imm &&& 63
            if sh = 0 then
                if dLo <> aLo then c.E(P.mr dLo aLo)
                if dHi >= 0 && dHi <> aHi then
                    if aHi >= 0 then c.E(P.mr dHi aHi) else c.E(P.li dHi 0)
            elif sh < 32 then
                if aHi >= 0 then
                    c.E(P.slwi SCR0 aHi (32 - sh))
                    c.E(P.srwi dLo aLo sh)
                    c.E(P.or_ dLo dLo SCR0)
                    if dHi >= 0 then c.E(P.srawi dHi aHi sh)
                else
                    c.E(P.srwi dLo aLo sh)
                    setHiZero c dHi
            else
                let s2 = sh - 32
                if aHi >= 0 then
                    if s2 = 0 then c.E(P.mr dLo aHi) else c.E(P.srawi dLo aHi s2)
                    if dHi >= 0 then c.E(P.srawi dHi aHi 31)
                else
                    c.E(P.li dLo 0)
                    setHiZero c dHi
        | Sar, Rg rb ->
            let bLo = loOf rb
            c.E(P.andi_dot SCR0 bLo 63)
            c.E(P.cmpwi 0 SCR0 32)
            let bGe32 = c.EmitAt(P.bcond P.Cond.GE 0)
            if aHi >= 0 then
                c.E(P.subfic SCR1 SCR0 32)
                c.E(P.slw SCR1 aHi SCR1)
                c.E(P.srw dLo aLo SCR0)
                c.E(P.or_ dLo dLo SCR1)
                if dHi >= 0 then c.E(P.sraw dHi aHi SCR0)
            else
                c.E(P.srw dLo aLo SCR0)
                setHiZero c dHi
            let bDone = c.EmitAt(P.b 0)
            let ge32Lbl = c.Count
            c.E(P.addic SCR0 SCR0 -32)
            if aHi >= 0 then
                c.E(P.sraw dLo aHi SCR0)
                if dHi >= 0 then c.E(P.srawi dHi aHi 31)
            else
                c.E(P.li dLo 0)
                setHiZero c dHi
            let endLbl = c.Count
            c.Set(bGe32, P.bcond P.Cond.GE ((ge32Lbl - bGe32) * 4))
            c.Set(bDone, P.b ((endLbl - bDone) * 4))
        | (Rol | Ror), _ ->
            // Implement 64-bit rotate via (a << n) | (a >> (64 - n)) using stack scratch
            c.E(P.addi SP SP -16)
            let ah = readHi c aHi SCR0
            c.E(P.stw ah 8 SP)
            c.E(P.stw aLo 12 SP)
            match b with
            | Imm imm ->
                let n =
                    let k = int imm &&& 63
                    if op = Rol then k else (64 - k) &&& 63
                if n = 0 then
                    c.E(P.lwz dLo 12 SP)
                    if dHi >= 0 then c.E(P.lwz dHi 8 SP)
                elif n < 32 then
                    c.E(P.lwz SCR0 8 SP)
                    c.E(P.lwz SCR1 12 SP)
                    if dHi >= 0 then
                        c.E(P.slwi dHi SCR0 n)
                        c.E(P.srwi SCR0 SCR1 (32 - n))
                        c.E(P.or_ dHi dHi SCR0)
                        c.E(P.lwz SCR0 8 SP)
                    c.E(P.slwi dLo SCR1 n)
                    c.E(P.srwi SCR0 SCR0 (32 - n))
                    c.E(P.or_ dLo dLo SCR0)
                elif n = 32 then
                    c.E(P.lwz dLo 8 SP)
                    if dHi >= 0 then c.E(P.lwz dHi 12 SP)
                else
                    let m = n - 32
                    c.E(P.lwz SCR0 8 SP)
                    c.E(P.lwz SCR1 12 SP)
                    if dHi >= 0 then
                        c.E(P.slwi dHi SCR1 m)
                        c.E(P.srwi SCR1 SCR0 (32 - m))
                        c.E(P.or_ dHi dHi SCR1)
                        c.E(P.lwz SCR1 12 SP)
                    c.E(P.slwi dLo SCR0 m)
                    c.E(P.srwi SCR1 SCR1 (32 - m))
                    c.E(P.or_ dLo dLo SCR1)
            | Rg rb ->
                // Dynamic rotate: store shift n = (op=Rol ? bLo&63 : (64-(bLo&63))&63) in CTR? Use stack slot [SP+4]
                let bLo = loOf rb
                if op = Rol then c.E(P.andi_dot SCR0 bLo 63)
                else
                    c.E(P.neg SCR0 bLo)
                    c.E(P.andi_dot SCR0 SCR0 63)
                c.E(P.cmpwi 0 SCR0 0)
                let bZero = c.EmitAt(P.bcond P.Cond.EQ 0)
                c.E(P.cmpwi 0 SCR0 32)
                let bGe32 = c.EmitAt(P.bcond P.Cond.GE 0)
                // 1..31
                c.E(P.subfic SCR1 SCR0 32)
                c.E(P.mtctr SCR1) // 32 - n
                if dHi >= 0 then
                    c.E(P.lwz SCR1 8 SP)
                    c.E(P.slw dHi SCR1 SCR0)
                    c.E(P.lwz SCR1 12 SP)
                    c.E(P.mfctr dLo) // temp
                    c.E(P.srw SCR1 SCR1 dLo)
                    c.E(P.or_ dHi dHi SCR1)
                c.E(P.lwz SCR1 12 SP)
                c.E(P.slw dLo SCR1 SCR0)
                c.E(P.lwz SCR1 8 SP)
                c.E(P.mfctr SCR0)
                c.E(P.srw SCR1 SCR1 SCR0)
                c.E(P.or_ dLo dLo SCR1)
                let bDone1 = c.EmitAt(P.b 0)
                let ge32Lbl = c.Count
                c.E(P.addic SCR0 SCR0 -32)
                c.E(P.subfic SCR1 SCR0 32)
                c.E(P.mtctr SCR1)
                if dHi >= 0 then
                    c.E(P.lwz SCR1 12 SP)
                    c.E(P.slw dHi SCR1 SCR0)
                    c.E(P.lwz SCR1 8 SP)
                    c.E(P.mfctr dLo)
                    c.E(P.srw SCR1 SCR1 dLo)
                    c.E(P.or_ dHi dHi SCR1)
                c.E(P.lwz SCR1 8 SP)
                c.E(P.slw dLo SCR1 SCR0)
                c.E(P.lwz SCR1 12 SP)
                c.E(P.mfctr SCR0)
                c.E(P.srw SCR1 SCR1 SCR0)
                c.E(P.or_ dLo dLo SCR1)
                let bDone2 = c.EmitAt(P.b 0)
                let zeroLbl = c.Count
                c.E(P.lwz dLo 12 SP)
                if dHi >= 0 then c.E(P.lwz dHi 8 SP)
                let endLbl = c.Count
                c.Set(bZero, P.bcond P.Cond.EQ ((zeroLbl - bZero) * 4))
                c.Set(bGe32, P.bcond P.Cond.GE ((ge32Lbl - bGe32) * 4))
                c.Set(bDone1, P.b ((endLbl - bDone1) * 4))
                c.Set(bDone2, P.b ((endLbl - bDone2) * 4))
            c.E(P.addi SP SP 16)

    /// Compare two 64-bit values `(aHi, aLo)` vs `(bHi, bLo)` into CR0 (sets LT/GT/EQ).
    let cmp64Pairs (c: Code) (unsigned: bool) (aHi: int) (aLo: int) (bHi: int) (bLo: int) =
        // Compare high words (signed or unsigned); if equal, compare low words UNSIGNED!
        c.E(if unsigned then P.cmplw 0 aHi bHi else P.cmpw 0 aHi bHi)
        c.E(P.bcond P.Cond.NE 8)
        c.E(P.cmplw 0 aLo bLo)

    /// Evaluate fused `Cond` into CR0 on PPC32, returning the `P.Cond`.
    let emitCond32 (c: Code) (cond: Cond) : P.Cond =
        match Cond.normalize cond with
        | CCmp(cmp, w, a, Rg b) ->
            let struct (aHi, aLo) = gpPair a
            let struct (bHi, bLo) = gpPair b
            let uns = isUnsignedCmp cmp
            if w = W32 then
                c.E(if uns then P.cmplw 0 aLo bLo else P.cmpw 0 aLo bLo)
            else
                let ah = readHi c aHi SCR0
                let bh = readHi c bHi SCR1
                cmp64Pairs c uns ah aLo bh bLo
            cmpToPpcCond cmp
        | CCmp(cmp, w, a, Imm imm) ->
            let struct (aHi, aLo) = gpPair a
            let uns = isUnsignedCmp cmp
            if w = W32 then
                if uns then
                    let u = uint32 imm
                    if u <= 0xFFFFu then c.E(P.cmplwi 0 aLo (int u))
                    else c.EA(P.movImm32Signed SCR0 (int32 u)); c.E(P.cmplw 0 aLo SCR0)
                else
                    let s = int32 imm
                    if s >= -32768 && s <= 32767 then c.E(P.cmpwi 0 aLo s)
                    else c.EA(P.movImm32Signed SCR0 s); c.E(P.cmpw 0 aLo SCR0)
            else
                let u = uint64 imm
                let bLo = uint32 u
                let bHi = uint32 (u >>> 32)
                if aHi < 0 && bHi = 0u then
                    // 32-bit pointer vs non-negative 32-bit constant: single unsigned compare!
                    if bLo <= 0xFFFFu then c.E(P.cmplwi 0 aLo (int bLo))
                    else c.EA(P.movImm32Signed SCR0 (int32 bLo)); c.E(P.cmplw 0 aLo SCR0)
                else
                    let ah = readHi c aHi SCR0
                    c.EA(P.movImm32Signed SCR1 (int32 bHi))
                    c.E(if uns then P.cmplw 0 ah SCR1 else P.cmpw 0 ah SCR1)
                    let bNe = c.EmitAt(P.bcond P.Cond.NE 0)
                    if bLo <= 0xFFFFu then c.E(P.cmplwi 0 aLo (int bLo))
                    else c.EA(P.movImm32Signed SCR1 (int32 bLo)); c.E(P.cmplw 0 aLo SCR1)
                    let endLbl = c.Count
                    c.Set(bNe, P.bcond P.Cond.NE ((endLbl - bNe) * 4))
            cmpToPpcCond cmp
        | CCmpMem(cmp, w, a, mem) ->
            let struct (aHi, aLo) = gpPair a
            let uns = isUnsignedCmp cmp
            match w with
            | W64 ->
                let bas, disp = formAddr32 c 4 mem
                // Load hi into SCR0, compare with aHi; if equal load lo into SCR0 and compare unsigned with aLo!
                // Careful if aHi < 0: need 0! Save bas in CTR so SCR1 is free.
                c.E(P.mtctr bas)
                c.E(P.lwz SCR1 disp bas)      // mem.hi in SCR1
                let ah = readHi c aHi SCR0
                c.E(if uns then P.cmplw 0 ah SCR1 else P.cmpw 0 ah SCR1)
                let bNe = c.EmitAt(P.bcond P.Cond.NE 0)
                c.E(P.mfctr SCR1)
                c.E(P.lwz SCR0 (disp + 4) SCR1)
                c.E(P.cmplw 0 aLo SCR0)
                let endLbl = c.Count
                c.Set(bNe, P.bcond P.Cond.NE ((endLbl - bNe) * 4))
            | _ ->
                let bas, disp = formAddr32 c 0 mem
                match w, uns with
                | W8, true -> c.E(P.lbz SCR0 disp bas)
                | W8, false -> c.E(P.lbz SCR0 disp bas); c.E(P.extsb SCR0 SCR0)
                | W16, true -> c.E(P.lhz SCR0 disp bas)
                | W16, false -> c.E(P.lha SCR0 disp bas)
                | _, _ -> c.E(P.lwz SCR0 disp bas)
                c.E(if uns then P.cmplw 0 aLo SCR0 else P.cmpw 0 aLo SCR0)
            cmpToPpcCond cmp
        | CMemEq(eq, w, mem, imm32) ->
            match w with
            | W64 ->
                let bas, disp = formAddr32 c 4 mem
                let v = int64 imm32
                let bHi = int32 (v >>> 32)
                let bLo = int32 v
                c.E(P.lwz SCR0 disp bas)
                c.E(P.cmpwi 0 SCR0 bHi) // bHi is 0 or -1!
                let bNe = c.EmitAt(P.bcond P.Cond.NE 0)
                c.E(P.lwz SCR0 (disp + 4) bas)
                if bLo >= -32768 && bLo <= 32767 then c.E(P.cmpwi 0 SCR0 bLo)
                else c.EA(P.movImm32Signed SCR1 bLo); c.E(P.cmpw 0 SCR0 SCR1)
                let endLbl = c.Count
                c.Set(bNe, P.bcond P.Cond.NE ((endLbl - bNe) * 4))
            | _ ->
                let bas, disp = formAddr32 c 0 mem
                match w with
                | W8 -> c.E(P.lbz SCR0 disp bas)
                | W16 -> c.E(P.lhz SCR0 disp bas)
                | _ -> c.E(P.lwz SCR0 disp bas)
                let v =
                    match w with
                    | W8 -> int32 (byte imm32)
                    | W16 -> int32 (uint16 imm32)
                    | _ -> imm32
                if v >= -32768 && v <= 32767 then c.E(P.cmpwi 0 SCR0 v)
                else c.EA(P.movImm32Signed SCR1 v); c.E(P.cmpw 0 SCR0 SCR1)
            if eq then P.Cond.EQ else P.Cond.NE
        | CTest(zero, w, a, Rg b) ->
            let struct (aHi, aLo) = gpPair a
            let struct (bHi, bLo) = gpPair b
            if w = W32 then
                if aLo = bLo then c.E(P.cmpwi 0 aLo 0)
                else c.E(P.and_dot SCR0 aLo bLo)
            else
                if aHi >= 0 && bHi >= 0 then
                    c.E(P.and_ SCR0 aLo bLo)
                    c.E(P.and_ SCR1 aHi bHi)
                    c.E(P.or_dot SCR0 SCR0 SCR1)
                else
                    c.E(P.and_dot SCR0 aLo bLo)
            if zero then P.Cond.EQ else P.Cond.NE
        | CTest(zero, w, a, Imm imm) ->
            let struct (aHi, aLo) = gpPair a
            let u = uint64 imm
            let mLo = uint32 u
            let mHi = if w = W64 then uint32 (u >>> 32) else 0u
            if mHi = 0u || aHi < 0 then
                if mLo <= 0xFFFFu then c.E(P.andi_dot SCR0 aLo (int mLo))
                elif (mLo &&& 0xFFFFu) = 0u then c.E(P.andis_dot SCR0 aLo (int (mLo >>> 16)))
                else c.EA(P.movImm32Signed SCR0 (int32 mLo)); c.E(P.and_dot SCR0 aLo SCR0)
            else
                c.EA(P.movImm32Signed SCR0 (int32 mLo))
                c.E(P.and_ SCR0 aLo SCR0)
                c.EA(P.movImm32Signed SCR1 (int32 mHi))
                c.E(P.and_ SCR1 aHi SCR1)
                c.E(P.or_dot SCR0 SCR0 SCR1)
            if zero then P.Cond.EQ else P.Cond.NE
        | CFloat(fc, _p, a, b) ->
            emitFCmp c fc (fpr a) (fpr b)
        | CAddOverflows(w, dst, a, b) ->
            let struct (dHi, dLo) = gpPair dst
            let struct (aHi, aLo) = gpPair a
            if w = W32 then
                let rb =
                    match b with
                    | Rg r -> loOf r
                    | Imm i -> c.EA(P.movImm32Signed SCR1 (int32 i)); SCR1
                c.E(P.add SCR0 aLo rb)
                c.E(P.xor_ SCR1 SCR0 aLo)
                c.E(P.mtctr SCR0)
                c.E(P.xor_ SCR0 SCR0 rb)
                c.E(P.and_ SCR1 SCR1 SCR0)
                c.E(P.mfctr dLo)
                setHiZero c dHi
                c.E(P.cmpwi 0 SCR1 0)
                P.Cond.LT
            else
                // Save original sign bits of aHi and bHi on stack to avoid aliasing issues
                c.E(P.addi SP SP -16)
                let ah = readHi c aHi SCR0
                c.E(P.stw ah 8 SP)
                match b with
                | Rg r ->
                    let bh = readHi c (hiOf r) SCR1
                    c.E(P.stw bh 12 SP)
                | Imm i ->
                    c.EA(P.movImm32Signed SCR1 (int32 (uint64 i >>> 32)))
                    c.E(P.stw SCR1 12 SP)
                alu64P c Add dst a b
                let dh = readHi c dHi SCR0
                c.E(P.lwz SCR1 8 SP)
                c.E(P.xor_ SCR1 dh SCR1)
                c.E(P.mtctr SCR1)
                c.E(P.lwz SCR1 12 SP)
                c.E(P.xor_ SCR1 dh SCR1)
                c.E(P.mfctr SCR0)
                c.E(P.and_ SCR1 SCR1 SCR0)
                c.E(P.addi SP SP 16)
                c.E(P.cmpwi 0 SCR1 0)
                P.Cond.LT
        | CSubOverflows(w, dst, a, b) ->
            let struct (dHi, dLo) = gpPair dst
            let struct (aHi, aLo) = gpPair a
            if w = W32 then
                let rb =
                    match b with
                    | Rg r -> loOf r
                    | Imm i -> c.EA(P.movImm32Signed SCR1 (int32 i)); SCR1
                c.E(P.subf SCR0 rb aLo)
                c.E(P.xor_ SCR1 aLo rb)
                c.E(P.mtctr SCR0)
                c.E(P.xor_ SCR0 SCR0 aLo)
                c.E(P.and_ SCR1 SCR1 SCR0)
                c.E(P.mfctr dLo)
                setHiZero c dHi
                c.E(P.cmpwi 0 SCR1 0)
                P.Cond.LT
            else
                c.E(P.addi SP SP -16)
                let ah = readHi c aHi SCR0
                c.E(P.stw ah 8 SP)
                match b with
                | Rg r ->
                    let bh = readHi c (hiOf r) SCR1
                    c.E(P.stw bh 12 SP)
                | Imm i ->
                    c.EA(P.movImm32Signed SCR1 (int32 (uint64 i >>> 32)))
                    c.E(P.stw SCR1 12 SP)
                alu64P c Sub dst a b
                let dh = readHi c dHi SCR0
                c.E(P.lwz SCR0 8 SP)
                c.E(P.lwz SCR1 12 SP)
                c.E(P.xor_ SCR1 SCR0 SCR1)    // aHi ^ bHi
                c.E(P.mtctr SCR1)
                c.E(P.xor_ SCR0 dh SCR0)      // dHi ^ aHi
                c.E(P.mfctr SCR1)
                c.E(P.and_ SCR1 SCR1 SCR0)
                c.E(P.addi SP SP 16)
                c.E(P.cmpwi 0 SCR1 0)
                P.Cond.LT
        | CMulOverflows(w, dst, a, b) ->
            let struct (dHi, dLo) = gpPair dst
            let struct (aHi, aLo) = gpPair a
            if w = W32 then
                let rb =
                    match b with
                    | Rg r -> loOf r
                    | Imm i -> c.EA(P.movImm32Signed SCR1 (int32 i)); SCR1
                c.E(P.mulhw SCR0 aLo rb)
                c.E(P.mullw dLo aLo rb)
                c.E(P.srawi SCR1 dLo 31)
                setHiZero c dHi
                c.E(P.cmpw 0 SCR0 SCR1)
                P.Cond.NE
            else
                // Compute 128-bit signed product high 64 bits via stack helper and compare with sign-ext of dHi
                // Fast check: compute signed 64x64->128 using unsigned 32x32 partial products + sign correction!
                c.E(P.addi SP SP -48)
                let ah = readHi c aHi SCR0
                c.E(P.stw ah 0 SP)
                c.E(P.stw aLo 4 SP)
                match b with
                | Rg r ->
                    let bh = readHi c (hiOf r) SCR1
                    c.E(P.stw bh 8 SP)
                    c.E(P.stw (loOf r) 12 SP)
                | Imm i ->
                    c.EA(P.movImm32Signed SCR1 (int32 (uint64 i >>> 32)))
                    c.E(P.stw SCR1 8 SP)
                    c.EA(P.movImm32Signed SCR1 (int32 i))
                    c.E(P.stw SCR1 12 SP)
                // Save callee-saved work regs r20, r21, r22, r23 at [SP+16..+31]
                c.E(P.stw 20 16 SP); c.E(P.stw 21 20 SP); c.E(P.stw 22 24 SP); c.E(P.stw 23 28 SP)
                c.E(P.stw 24 32 SP); c.E(P.stw 25 36 SP)
                // r20=aHi, r21=aLo, r22=bHi, r23=bLo
                c.E(P.lwz 20 0 SP); c.E(P.lwz 21 4 SP); c.E(P.lwz 22 8 SP); c.E(P.lwz 23 12 SP)
                // Unsigned 128-bit product: (p3, p2, p1, p0)
                // p0 = mullw(aLo, bLo); p1 = mulhwu(aLo, bLo)
                c.E(P.mullw 24 21 23)       // p0 in r24
                c.E(P.mulhwu 25 21 23)      // p1 in r25
                // Add aHi * bLo into (p2, p1)
                c.E(P.mullw SCR0 20 23)
                c.E(P.mulhwu SCR1 20 23)
                c.E(P.addc 25 25 SCR0)
                c.E(P.addze SCR1 SCR1)      // p2 partial in SCR1 -> save at [SP+40]
                c.E(P.stw SCR1 40 SP)
                // Add aLo * bHi into (p3, p2, p1)
                c.E(P.mullw SCR0 21 22)
                c.E(P.mulhwu SCR1 21 22)
                c.E(P.addc 25 25 SCR0)
                c.E(P.lwz SCR0 40 SP)
                c.E(P.adde SCR0 SCR0 SCR1)
                c.E(P.li SCR1 0)
                c.E(P.addze SCR1 SCR1)      // p3 carry in SCR1
                c.E(P.stw SCR0 40 SP)
                c.E(P.stw SCR1 44 SP)
                // Add aHi * bHi into (p3, p2)
                c.E(P.mullw SCR0 20 22)
                c.E(P.mulhwu SCR1 20 22)
                c.E(P.lwz 21 40 SP)
                c.E(P.addc 21 21 SCR0)      // p2 in r21
                c.E(P.lwz 23 44 SP)
                c.E(P.adde 23 23 SCR1)      // p3 in r23
                // Signed correction: if aHi < 0: (p3,p2) -= (bHi,bLo); if bHi < 0: (p3,p2) -= (aHi,aLo)
                c.E(P.cmpwi 0 20 0)
                let bANonNeg = c.EmitAt(P.bcond P.Cond.GE 0)
                c.E(P.lwz SCR0 12 SP)       // bLo
                c.E(P.subfc 21 SCR0 21)
                c.E(P.subfe 23 22 23)
                let aCorrDone = c.Count
                c.Set(bANonNeg, P.bcond P.Cond.GE ((aCorrDone - bANonNeg) * 4))
                c.E(P.cmpwi 0 22 0)
                let bBNonNeg = c.EmitAt(P.bcond P.Cond.GE 0)
                c.E(P.lwz SCR0 4 SP)        // aLo
                c.E(P.subfc 21 SCR0 21)
                c.E(P.subfe 23 20 23)
                let bCorrDone = c.Count
                c.Set(bBNonNeg, P.bcond P.Cond.GE ((bCorrDone - bBNonNeg) * 4))
                // Now low64 = (r25, r24), high64 = (r23, r21). Overflow iff (r23,r21) != (srawi r25 31, srawi r25 31)!
                c.E(P.srawi SCR0 25 31)
                c.E(P.xor_ SCR1 21 SCR0)
                c.E(P.xor_ SCR0 23 SCR0)
                c.E(P.or_dot SCR0 SCR0 SCR1)
                // Save low64 to [SP+0..+7] before restoring r20..r25
                c.E(P.stw 25 0 SP); c.E(P.stw 24 4 SP)
                c.E(P.lwz 20 16 SP); c.E(P.lwz 21 20 SP); c.E(P.lwz 22 24 SP); c.E(P.lwz 23 28 SP)
                c.E(P.lwz 24 32 SP); c.E(P.lwz 25 36 SP)
                if dHi >= 0 then c.E(P.lwz dHi 0 SP)
                c.E(P.lwz dLo 4 SP)
                c.E(P.addi SP SP 48)
                P.Cond.NE
        | _ -> invalidOp "Cond.normalize should eliminate shorthands"

    /// Inline 64-bit signed/unsigned restoring binary division on PPC32 (0 external helpers!).
    let emitDivRem64 (c: Code) (signed: bool) (quot: Reg voption) (rem: Reg voption) (a: Reg) (b: Reg) =
        let struct (aHi, aLo) = gpPair a
        let struct (bHi, bLo) = gpPair b
        // Stack frame (64 bytes):
        //   [SP+0..+23]: saved r20..r25
        //   [SP+24]: saved sign_q (bit 0 = negate quot)
        //   [SP+28]: saved sign_r (bit 0 = negate rem)
        //   [SP+32]: divHi, [SP+36]: divLo
        //   [SP+40]: outQHi, [SP+44]: outQLo
        //   [SP+48]: outRHi, [SP+52]: outRLo
        c.E(P.addi SP SP -64)
        let ah = readHi c aHi SCR0
        let bh = readHi c bHi SCR1
        // Save inputs first before touching r20..r25 (a or b might be r20..r25!)
        c.E(P.stw ah 40 SP); c.E(P.stw aLo 44 SP)
        c.E(P.stw bh 32 SP); c.E(P.stw bLo 36 SP)
        c.E(P.stw 20 0 SP); c.E(P.stw 21 4 SP); c.E(P.stw 22 8 SP)
        c.E(P.stw 23 12 SP); c.E(P.stw 24 16 SP); c.E(P.stw 25 20 SP)
        // Load: q=(r20,r21) = dividend, d=(r22,r23) = divisor, r=(r24,r25) = 0
        c.E(P.lwz 20 40 SP); c.E(P.lwz 21 44 SP)
        c.E(P.lwz 22 32 SP); c.E(P.lwz 23 36 SP)
        c.E(P.li 24 0); c.E(P.li 25 0)
        if signed then
            c.E(P.xor_ SCR0 20 22)
            c.E(P.stw SCR0 24 SP)    // sign_q in bit 31
            c.E(P.stw 20 28 SP)      // sign_r in bit 31
            // abs(dividend)
            c.E(P.cmpwi 0 20 0)
            let bAPos = c.EmitAt(P.bcond P.Cond.GE 0)
            c.E(P.subfic 21 21 0)
            c.E(P.subfze 20 20)
            let aDone = c.Count
            c.Set(bAPos, P.bcond P.Cond.GE ((aDone - bAPos) * 4))
            // abs(divisor)
            c.E(P.cmpwi 0 22 0)
            let bBPos = c.EmitAt(P.bcond P.Cond.GE 0)
            c.E(P.subfic 23 23 0)
            c.E(P.subfze 22 22)
            let bDone = c.Count
            c.Set(bBPos, P.bcond P.Cond.GE ((bDone - bBPos) * 4))
        // 64-iteration binary long division using CTR!
        c.E(P.li SCR0 64)
        c.E(P.mtctr SCR0)
        let loop = c.Count
        // Shift (r24,r25,r20,r21) left by 1 bit:
        c.E(P.addc 21 21 21)
        c.E(P.adde 20 20 20)
        c.E(P.adde 25 25 25)
        c.E(P.adde 24 24 24)
        // If (r24,r25) >=u (r22,r23): (r24,r25) -= (r22,r23); r21 |= 1
        c.E(P.subfc SCR1 23 25)     // SCR1 = rLo - dLo
        c.E(P.subfe SCR0 22 24)     // SCR0 = rHi - dHi - borrow; XER.CA = 1 iff r >=u d!
        c.E(P.subfze 24 24)         // dummy? NO! Check carry via mfxer or cmplw!
        // Replace those 3 lines with clean cmplw check:
        c.Set(c.Count - 3, P.cmplw 0 24 22)
        c.Set(c.Count - 2, P.bcond P.Cond.LT 24)  // skip subtract (+6 insns)
        c.Set(c.Count - 1, P.bcond P.Cond.GT 12)  // do subtract (+3 insns)
        c.E(P.cmplw 0 25 23)
        c.E(P.bcond P.Cond.LT 16)                 // skip subtract (+4 insns)
        c.E(P.subfc 25 23 25)
        c.E(P.subfe 24 22 24)
        c.E(P.ori 21 21 1)
        // bdnz loop (BO = 16, BI = 0)
        c.E(P.bc 16 0 ((loop - c.Count) * 4))
        if signed then
            c.E(P.lwz SCR0 24 SP)
            c.E(P.cmpwi 0 SCR0 0)
            let bQPos = c.EmitAt(P.bcond P.Cond.GE 0)
            c.E(P.subfic 21 21 0)
            c.E(P.subfze 20 20)
            let qDone = c.Count
            c.Set(bQPos, P.bcond P.Cond.GE ((qDone - bQPos) * 4))
            c.E(P.lwz SCR0 28 SP)
            c.E(P.cmpwi 0 SCR0 0)
            let bRPos = c.EmitAt(P.bcond P.Cond.GE 0)
            c.E(P.subfic 25 25 0)
            c.E(P.subfze 24 24)
            let rDone = c.Count
            c.Set(bRPos, P.bcond P.Cond.GE ((rDone - bRPos) * 4))
        c.E(P.stw 20 40 SP); c.E(P.stw 21 44 SP)
        c.E(P.stw 24 48 SP); c.E(P.stw 25 52 SP)
        c.E(P.lwz 20 0 SP); c.E(P.lwz 21 4 SP); c.E(P.lwz 22 8 SP)
        c.E(P.lwz 23 12 SP); c.E(P.lwz 24 16 SP); c.E(P.lwz 25 20 SP)
        match quot with
        | ValueSome q ->
            let struct (qHi, qLo) = gpPair q
            if qHi >= 0 then c.E(P.lwz qHi 40 SP)
            c.E(P.lwz qLo 44 SP)
        | ValueNone -> ()
        match rem with
        | ValueSome r ->
            let struct (rHi, rLo) = gpPair r
            if rHi >= 0 then c.E(P.lwz rHi 48 SP)
            c.E(P.lwz rLo 52 SP)
        | ValueNone -> ()
        c.E(P.addi SP SP 64)

    /// PPC32 IntToFloat using pure 32-bit PowerPC 7447A IEEE-754 magic bias (NO `fcfid`!).
    let emitIntToFloat32 (c: Code) (signed: bool) (w: Width) (p: Prec) (fd: int) (src: Reg) =
        let struct (sHi, sLo) = gpPair src
        // Stack: 32 bytes
        c.E(P.addi SP SP -32)
        let emitU32ToDouble (reg: int) (fTarget: int) =
            // 0x43300000_00000000 | reg  -  2^52
            c.E(P.lis SCR0 0x4330)
            c.E(P.stw SCR0 8 SP)
            c.E(P.stw reg 12 SP)
            c.E(P.lfd fTarget 8 SP)
            c.E(P.li SCR0 0)
            c.E(P.stw SCR0 12 SP)
            c.E(P.lfd FSCR 8 SP)
            c.E(P.fsub fTarget fTarget FSCR)
        let emitS32ToDouble (reg: int) (fTarget: int) =
            // 0x43300000_(reg ^ 0x80000000)  -  0x43300000_80000000
            c.E(P.lis SCR0 0x4330)
            c.E(P.stw SCR0 8 SP)
            c.E(P.xoris SCR0 reg 0x8000)
            c.E(P.stw SCR0 12 SP)
            c.E(P.lfd fTarget 8 SP)
            c.E(P.lis SCR0 0x8000)
            c.E(P.stw SCR0 12 SP)
            c.E(P.lfd FSCR 8 SP)
            c.E(P.fsub fTarget fTarget FSCR)
        match signed, w with
        | true, W8 ->
            c.E(P.extsb SCR1 sLo)
            emitS32ToDouble SCR1 fd
        | false, W8 ->
            c.E(P.andi_dot SCR1 sLo 0xFF)
            emitU32ToDouble SCR1 fd
        | true, W16 ->
            c.E(P.extsh SCR1 sLo)
            emitS32ToDouble SCR1 fd
        | false, W16 ->
            c.E(P.andi_dot SCR1 sLo 0xFFFF)
            emitU32ToDouble SCR1 fd
        | true, W32 ->
            emitS32ToDouble sLo fd
        | false, W32 ->
            emitU32ToDouble sLo fd
        | _, W64 ->
            // double(hi) * 2^32 + double(uint32 lo)
            let sh = readHi c sHi SCR1
            if signed then emitS32ToDouble sh fd else emitU32ToDouble sh fd
            // Multiply fd by 2^32 (0x41F00000_00000000)
            c.E(P.lis SCR0 0x41F0)
            c.E(P.stw SCR0 16 SP)
            c.E(P.li SCR0 0)
            c.E(P.stw SCR0 20 SP)
            c.E(P.lfd FSCR 16 SP)
            c.E(P.fmul fd fd FSCR)
            // Save fd to [SP+16], compute uint32(sLo) into FSCR? Wait: we only have fd and FSCR!
            // Store fd at [SP+16], compute uint32(sLo) into fd, reload [SP+16] into FSCR, fadd fd, FSCR, fd!
            c.E(P.stfd fd 16 SP)
            emitU32ToDouble sLo fd
            c.E(P.lfd FSCR 16 SP)
            c.E(P.fadd fd FSCR fd)
        if p = Single then c.E(P.frsp fd fd)
        c.E(P.addi SP SP 32)

    /// PPC32 FloatToInt using pure 32-bit PowerPC 7447A ISA (`fctiwz` for W32, IEEE-754 bit extraction for W64!).
    let emitFloatToInt32 (c: Code) (mode: TruncMode) (signed: bool) (w: Width) (dst: Reg) (fs: int) =
        let struct (dHi, dLo) = gpPair dst
        match w with
        | W32 when signed && mode = Saturate ->
            c.E(P.addi SP SP -16)
            c.E(P.fcmpu 0 fs fs)
            let bNan = c.EmitAt(P.bcond P.Cond.SO 0)
            c.E(P.fctiwz FSCR fs)
            c.E(P.stfd FSCR 8 SP)
            c.E(P.lwz dLo 12 SP)
            let bDone = c.EmitAt(P.b 0)
            let nanLbl = c.Count
            c.E(P.li dLo 0)
            let endLbl = c.Count
            c.Set(bNan, P.bcond P.Cond.SO ((nanLbl - bNan) * 4))
            c.Set(bDone, P.b ((endLbl - bDone) * 4))
            setHiZero c dHi
            c.E(P.addi SP SP 16)
        | _ ->
            // General IEEE-754 double bit extraction into 64-bit (r20=hi, r21=lo), pure 32-bit PPC32!
            c.E(P.addi SP SP -48)
            c.E(P.stfd fs 0 SP)      // [SP+0]=rawHi, [SP+4]=rawLo
            c.E(P.stw 20 16 SP); c.E(P.stw 21 20 SP); c.E(P.stw 22 24 SP); c.E(P.stw 23 28 SP)
            c.E(P.lwz 20 0 SP)       // rawHi
            c.E(P.lwz 21 4 SP)       // rawLo
            // r22 = exp = ((rawHi >>> 20) & 0x7FF) - 1023
            c.E(P.rlwinm 22 20 12 21 31)
            c.E(P.addi 22 22 -1023)
            // r23 = sign bit (rawHi & 0x80000000)
            c.E(P.andis_dot 23 20 0x8000)
            // Check exp < 0 (|x| < 1.0) -> 0
            c.E(P.cmpwi 0 22 0)
            let bZero = c.EmitAt(P.bcond P.Cond.LT 0)
            // Max valid exponent:
            let maxExp =
                match signed, w with
                | true, W64 -> 62
                | false, W64 -> 63
                | true, W32 -> 30
                | false, W32 -> 31
                | _ -> 62
            c.E(P.cmpwi 0 22 maxExp)
            let bOverflow = c.EmitAt(P.bcond P.Cond.GT 0)
            // If unsigned and negative (|x| >= 1.0 and sign != 0) -> underflow!
            let bNegU =
                if not signed then
                    c.E(P.cmpwi 0 23 0)
                    let idx = c.EmitAt(P.bcond P.Cond.NE 0)
                    idx
                else -1
            // Mantissa: r20 = (rawHi & 0xFFFFF) | 0x100000, r21 = rawLo (value = mant * 2^(exp - 52))
            c.E(P.rlwinm 20 20 0 12 31)
            c.E(P.oris 20 20 0x0010)
            c.E(P.addi SCR0 22 -52)  // shift = exp - 52
            c.E(P.cmpwi 0 SCR0 0)
            let bShiftLeft = c.EmitAt(P.bcond P.Cond.GE 0)
            // Right shift (r20,r21) by (-shift) = 52 - exp (in 1..52)
            c.E(P.neg SCR0 SCR0)
            c.E(P.cmpwi 0 SCR0 32)
            let bRGe32 = c.EmitAt(P.bcond P.Cond.GE 0)
            c.E(P.subfic SCR1 SCR0 32)
            c.E(P.slw SCR1 20 SCR1)
            c.E(P.srw 21 21 SCR0)
            c.E(P.or_ 21 21 SCR1)
            c.E(P.srw 20 20 SCR0)
            let bShiftDone1 = c.EmitAt(P.b 0)
            let rGe32Lbl = c.Count
            c.E(P.addic SCR0 SCR0 -32)
            c.E(P.srw 21 20 SCR0)
            c.E(P.li 20 0)
            let bShiftDone2 = c.EmitAt(P.b 0)
            // Left shift (r20,r21) by shift (in 0..11)
            let shLeftLbl = c.Count
            c.E(P.subfic SCR1 SCR0 32)
            c.E(P.srw SCR1 21 SCR1)
            c.E(P.slw 20 20 SCR0)
            c.E(P.or_ 20 20 SCR1)
            c.E(P.slw 21 21 SCR0)
            let afterShift = c.Count
            c.Set(bShiftLeft, P.bcond P.Cond.GE ((shLeftLbl - bShiftLeft) * 4))
            c.Set(bRGe32, P.bcond P.Cond.GE ((rGe32Lbl - bRGe32) * 4))
            c.Set(bShiftDone1, P.b ((afterShift - bShiftDone1) * 4))
            c.Set(bShiftDone2, P.b ((afterShift - bShiftDone2) * 4))
            // Apply sign if signed and negative
            if signed then
                c.E(P.cmpwi 0 23 0)
                let bPos = c.EmitAt(P.bcond P.Cond.EQ 0)
                c.E(P.subfic 21 21 0)
                c.E(P.subfze 20 20)
                let posDone = c.Count
                c.Set(bPos, P.bcond P.Cond.EQ ((posDone - bPos) * 4))
            let bFinish1 = c.EmitAt(P.b 0)

            let zeroLbl = c.Count
            c.E(P.li 20 0); c.E(P.li 21 0)
            let bFinish2 = c.EmitAt(P.b 0)

            let ovLbl = c.Count
            // Check exact signed MIN case (exp == maxExp+1, mant == 0, sign < 0)
            // and NaN (exp == 1024 && mant != 0)!
            if mode = Saturate then
                c.E(P.fcmpu 0 fs fs)
                let bNan = c.EmitAt(P.bcond P.Cond.SO 0)
                c.E(P.cmpwi 0 23 0)
                let bNegSat = c.EmitAt(P.bcond P.Cond.NE 0)
                // Positive overflow -> MAX
                match signed, w with
                | true, W64 -> c.EA(P.movImm32Signed 20 0x7FFFFFFF); c.E(P.li 21 -1)
                | false, W64 -> c.E(P.li 20 -1); c.E(P.li 21 -1)
                | true, W32 -> c.E(P.li 20 0); c.EA(P.movImm32Signed 21 0x7FFFFFFF)
                | false, W32 -> c.E(P.li 20 0); c.E(P.li 21 -1)
                | _ -> ()
                let bSatDone1 = c.EmitAt(P.b 0)
                let negSatLbl = c.Count
                match signed, w with
                | true, W64 -> c.E(P.lis 20 -32768); c.E(P.li 21 0)
                | true, W32 -> c.E(P.li 20 0); c.E(P.lis 21 -32768)
                | false, _ -> c.E(P.li 20 0); c.E(P.li 21 0)
                | _ -> ()
                let bSatDone2 = c.EmitAt(P.b 0)
                let nanSatLbl = c.Count
                c.E(P.li 20 0); c.E(P.li 21 0)
                let endSat = c.Count
                c.Set(bNan, P.bcond P.Cond.SO ((nanSatLbl - bNan) * 4))
                c.Set(bNegSat, P.bcond P.Cond.NE ((negSatLbl - bNegSat) * 4))
                c.Set(bSatDone1, P.b ((endSat - bSatDone1) * 4))
                c.Set(bSatDone2, P.b ((endSat - bSatDone2) * 4))
            else
                // MinOnInvalid: 0x80000000_00000000 (W64) or 0x00000000_80000000 (W32)
                match w with
                | W64 -> c.E(P.lis 20 -32768); c.E(P.li 21 0)
                | _ -> c.E(P.li 20 0); c.E(P.lis 21 -32768)

            let finishLbl = c.Count
            c.Set(bZero, P.bcond P.Cond.LT ((zeroLbl - bZero) * 4))
            c.Set(bOverflow, P.bcond P.Cond.GT ((ovLbl - bOverflow) * 4))
            if bNegU >= 0 then c.Set(bNegU, P.bcond P.Cond.NE ((ovLbl - bNegU) * 4))
            c.Set(bFinish1, P.b ((finishLbl - bFinish1) * 4))
            c.Set(bFinish2, P.b ((finishLbl - bFinish2) * 4))
            if w = W32 then c.E(P.li 20 0)
            c.E(P.stw 20 8 SP); c.E(P.stw 21 12 SP)
            c.E(P.lwz 20 16 SP); c.E(P.lwz 21 20 SP); c.E(P.lwz 22 24 SP); c.E(P.lwz 23 28 SP)
            if dHi >= 0 then c.E(P.lwz dHi 8 SP)
            c.E(P.lwz dLo 12 SP)
            c.E(P.addi SP SP 48)

    let pushCore32 (c: Code) (ops: Operand list) =
        let n = List.length ops
        if n > 0 then
            let size = pushBytes8 n
            addConst32 c SP SP (-size) SCR0
            ops |> List.iteri (fun k op ->
                let off = 8 * (n - 1 - k)
                match op with
                | Rg r ->
                    if r = Reg.SP then invalidArg "ops" "cannot push SP"
                    let struct (hi, lo) = pair r
                    let h = readHi c hi SCR0
                    c.E(P.stw h off SP)
                    c.E(P.stw lo (off + 4) SP)
                | Imm i ->
                    let u = uint64 i
                    c.EA(P.movImm32Signed SCR0 (int32 (u >>> 32)))
                    c.E(P.stw SCR0 off SP)
                    c.EA(P.movImm32Signed SCR0 (int32 u))
                    c.E(P.stw SCR0 (off + 4) SP))

type Ppc32Masm() =
    interface IMasm with
        member _.Name = "ppc32-be"

        // ---- moves and immediates ----
        member _.Mov(w, dst, src) =
            if dst = src && w = W64 then [||]
            else
                let c = Code(4)
                let struct (dHi, dLo) = Ppc32.pair dst
                let struct (sHi, sLo) = Ppc32.pair src
                if dLo <> sLo then c.E(P.mr dLo sLo)
                if dHi >= 0 then
                    if w = W32 then c.E(P.li dHi 0)
                    elif sHi >= 0 then (if dHi <> sHi then c.E(P.mr dHi sHi))
                    else c.E(P.li dHi 0)
                c.Bytes

        member _.MovImm(w, dst, imm) =
            let c = Code(4)
            let struct (dHi, dLo) = Ppc32.gpPair dst
            let u = uint64 imm
            c.EA(P.movImm32Signed dLo (int32 u))
            if dHi >= 0 then
                if w = W32 then c.E(P.li dHi 0)
                else c.EA(P.movImm32Signed dHi (int32 (u >>> 32)))
            c.Bytes

        member _.MovImm64Fixed(dst, imm) =
            let struct (dHi, dLo) = Ppc32.gpPair dst
            P.toBytesArray (R.emitMovImm64Fixed32Words dHi dLo imm), { Kind = Imm64; Pos = 0 }

        // ---- memory ----
        member _.Load(w, signed, dst, mem) =
            let c = Code(8)
            Ppc32.emitLoad32 c w signed dst mem
            c.Bytes

        member _.Store(w, mem, src) =
            let c = Code(8)
            Ppc32.emitStore32 c w mem src
            c.Bytes

        member _.StoreImm(w, mem, imm) =
            let c = Code(10)
            let ea = Ppc32.eaReg32 c mem
            match w with
            | W8 ->
                c.EA(P.movImm32Signed SCR0 (int32 (byte imm)))
                c.E(P.stb SCR0 0 ea)
            | W16 ->
                c.EA(P.movImm32Signed SCR0 (int32 (uint16 imm)))
                c.E(P.sth SCR0 0 ea)
            | W32 ->
                c.EA(P.movImm32Signed SCR0 (int32 imm))
                c.E(P.stw SCR0 0 ea)
            | W64 ->
                let u = uint64 imm
                c.EA(P.movImm32Signed SCR0 (int32 (u >>> 32)))
                c.E(P.stw SCR0 0 ea)
                c.EA(P.movImm32Signed SCR0 (int32 u))
                c.E(P.stw SCR0 4 ea)
            c.Bytes

        member _.Lea(dst, mem) =
            let c = Code(6)
            let struct (dHi, dLo) = Ppc32.pair dst
            Ppc32.leaP32 c dLo mem
            Ppc32.setHiZero c dHi
            c.Bytes

        member _.AluMem(op, w, mem, b) =
            let c = Code(24)
            let ea = Ppc32.eaReg32 c mem
            if w = W32 then
                c.E(P.mtctr ea)
                c.E(P.lwz SCR1 0 ea)
                let rhs = match b with Rg r -> Choice1Of2 (Ppc32.loOf r) | Imm i -> Choice2Of2 (uint32 i)
                Ppc32.alu32P c SCR0 op SCR1 SCR1 rhs
                c.E(P.mr SCR0 SCR1)
                c.E(P.mfctr SCR1)
                c.E(P.stw SCR0 0 SCR1)
            else
                // Save ea on stack, use r20/r21 temp pair for 64-bit RMW
                c.E(P.addi SP SP -16)
                c.E(P.stw ea 0 SP)
                c.E(P.stw 20 8 SP); c.E(P.stw 21 12 SP)
                c.E(P.lwz 20 0 ea); c.E(P.lwz 21 4 ea)
                match op, b with
                | Add, Rg r ->
                    let struct (bHi, bLo) = Ppc32.gpPair r
                    c.E(P.addc 21 21 bLo)
                    let bh = Ppc32.readHi c bHi SCR0
                    c.E(P.adde 20 20 bh)
                | Add, Imm i ->
                    let u = uint64 i
                    c.EA(P.movImm32Signed SCR0 (int32 u)); c.E(P.addc 21 21 SCR0)
                    c.EA(P.movImm32Signed SCR0 (int32 (u >>> 32))); c.E(P.adde 20 20 SCR0)
                | Sub, Rg r ->
                    let struct (bHi, bLo) = Ppc32.gpPair r
                    c.E(P.subfc 21 bLo 21)
                    let bh = Ppc32.readHi c bHi SCR0
                    c.E(P.subfe 20 bh 20)
                | Sub, Imm i ->
                    let u = uint64 i
                    c.EA(P.movImm32Signed SCR0 (int32 u)); c.E(P.subfc 21 SCR0 21)
                    c.EA(P.movImm32Signed SCR0 (int32 (u >>> 32))); c.E(P.subfe 20 SCR0 20)
                | (And | Or | Xor), Rg r ->
                    let struct (bHi, bLo) = Ppc32.gpPair r
                    Ppc32.alu32P c SCR0 op 21 21 (Choice1Of2 bLo)
                    let bh = Ppc32.readHi c bHi SCR0
                    Ppc32.alu32P c SCR1 op 20 20 (Choice1Of2 bh)
                | (And | Or | Xor), Imm i ->
                    let u = uint64 i
                    Ppc32.alu32P c SCR0 op 21 21 (Choice2Of2 (uint32 u))
                    Ppc32.alu32P c SCR0 op 20 20 (Choice2Of2 (uint32 (u >>> 32)))
                | _ -> invalidArg "op" (sprintf "AluMem unsupported op %A" op)
                c.E(P.lwz SCR1 0 SP)
                c.E(P.stw 20 0 SCR1); c.E(P.stw 21 4 SCR1)
                c.E(P.lwz 20 8 SP); c.E(P.lwz 21 12 SP)
                c.E(P.addi SP SP 16)
            c.Bytes

        // ---- integer arithmetic ----
        member _.Alu(op, w, dst, a, b) =
            let c = Code(16)
            if dst = Reg.SP && a = Reg.SP && w = W64 && (op = Add || op = Sub) then
                match op, b with
                | Add, Imm i -> Ppc32.addConst32 c SP SP (int32 i) SCR0
                | Sub, Imm i -> Ppc32.addConst32 c SP SP (0 - int32 i) SCR0
                | Add, Rg r -> c.E(P.add SP SP (Ppc32.loOf r))
                | Sub, Rg r -> c.E(P.subf SP (Ppc32.loOf r) SP)
                | _ -> invalidArg "op" "illegal SP ALU"
            elif w = W32 then
                let struct (dHi, dLo) = Ppc32.gpPair dst
                let aLo = Ppc32.loOf a
                let rhs = match b with Rg r -> Choice1Of2 (Ppc32.loOf r) | Imm i -> Choice2Of2 (uint32 i)
                Ppc32.alu32P c SCR0 op dLo aLo rhs
                Ppc32.setHiZero c dHi
            else
                Ppc32.alu64P c op dst a b
            c.Bytes

        member _.Unary(op, w, dst, src) =
            let c = Code(24)
            let struct (dHi, dLo) = Ppc32.gpPair dst
            let struct (sHi, sLo) = Ppc32.gpPair src
            let is64 = is64Width w
            let emitPopcnt32 (outR: int) (inR: int) =
                c.E(P.srwi SCR0 inR 1)
                c.EA(P.movImm32Signed SCR1 0x55555555)
                c.E(P.and_ SCR0 SCR0 SCR1)
                c.E(P.subf outR SCR0 inR)
                c.EA(P.movImm32Signed SCR1 0x33333333)
                c.E(P.srwi SCR0 outR 2)
                c.E(P.and_ outR outR SCR1)
                c.E(P.and_ SCR0 SCR0 SCR1)
                c.E(P.add outR outR SCR0)
                c.E(P.srwi SCR0 outR 4)
                c.E(P.add outR outR SCR0)
                c.EA(P.movImm32Signed SCR1 0x0F0F0F0F)
                c.E(P.and_ outR outR SCR1)
                c.EA(P.movImm32Signed SCR1 0x01010101)
                c.E(P.mullw outR outR SCR1)
                c.E(P.srwi outR outR 24)
            match op, is64 with
            | Neg, false ->
                c.E(P.neg dLo sLo)
                Ppc32.setHiZero c dHi
            | Neg, true ->
                c.E(P.subfic dLo sLo 0)
                if dHi >= 0 then
                    let sh = Ppc32.readHi c sHi SCR0
                    c.E(P.subfze dHi sh)
            | Not, false ->
                c.E(P.not_ dLo sLo)
                Ppc32.setHiZero c dHi
            | Not, true ->
                c.E(P.not_ dLo sLo)
                if dHi >= 0 then
                    let sh = Ppc32.readHi c sHi SCR0
                    c.E(P.not_ dHi sh)
            | Clz, false ->
                c.E(P.cntlzw dLo sLo)
                Ppc32.setHiZero c dHi
            | Clz, true ->
                if sHi < 0 then
                    c.E(P.cntlzw dLo sLo)
                    c.E(P.addi dLo dLo 32)
                else
                    c.E(P.cmpwi 0 sHi 0)
                    let bZeroHi = c.EmitAt(P.bcond P.Cond.EQ 0)
                    c.E(P.cntlzw dLo sHi)
                    let bDone = c.EmitAt(P.b 0)
                    let zeroHi = c.Count
                    c.E(P.cntlzw dLo sLo)
                    c.E(P.addi dLo dLo 32)
                    let endLbl = c.Count
                    c.Set(bZeroHi, P.bcond P.Cond.EQ ((zeroHi - bZeroHi) * 4))
                    c.Set(bDone, P.b ((endLbl - bDone) * 4))
                Ppc32.setHiZero c dHi
            | Ctz, false ->
                c.E(P.addi SCR0 sLo -1)
                c.E(P.andc SCR0 SCR0 sLo)
                c.E(P.cntlzw SCR0 SCR0)
                c.E(P.subfic dLo SCR0 32)
                Ppc32.setHiZero c dHi
            | Ctz, true ->
                c.E(P.cmpwi 0 sLo 0)
                let bZeroLo = c.EmitAt(P.bcond P.Cond.EQ 0)
                c.E(P.addi SCR0 sLo -1)
                c.E(P.andc SCR0 SCR0 sLo)
                c.E(P.cntlzw SCR0 SCR0)
                c.E(P.subfic dLo SCR0 32)
                let bDone = c.EmitAt(P.b 0)
                let zeroLo = c.Count
                if sHi >= 0 then
                    c.E(P.addi SCR0 sHi -1)
                    c.E(P.andc SCR0 SCR0 sHi)
                    c.E(P.cntlzw SCR0 SCR0)
                    c.E(P.subfic dLo SCR0 64)
                else
                    c.E(P.li dLo 64)
                let endLbl = c.Count
                c.Set(bZeroLo, P.bcond P.Cond.EQ ((zeroLo - bZeroLo) * 4))
                c.Set(bDone, P.b ((endLbl - bDone) * 4))
                Ppc32.setHiZero c dHi
            | Popcnt, false ->
                emitPopcnt32 dLo sLo
                Ppc32.setHiZero c dHi
            | Popcnt, true ->
                if sHi < 0 then
                    emitPopcnt32 dLo sLo
                else
                    c.E(P.mtctr sHi) // save sHi in case dst aliases src
                    emitPopcnt32 dLo sLo
                    c.E(P.addi SP SP -16)
                    c.E(P.stw dLo 8 SP)
                    c.E(P.mfctr dLo)
                    emitPopcnt32 dLo dLo
                    c.E(P.lwz SCR0 8 SP)
                    c.E(P.add dLo dLo SCR0)
                    c.E(P.addi SP SP 16)
                Ppc32.setHiZero c dHi
            | Bswap, false ->
                c.E(P.rotlwi SCR0 sLo 8)
                c.E(P.rlwimi SCR0 sLo 24 0 7)
                c.E(P.rlwimi SCR0 sLo 24 16 23)
                c.E(P.mr dLo SCR0)
                Ppc32.setHiZero c dHi
            | Bswap, true ->
                // Swap sLo -> dHi, sHi -> dLo via stack lwbrx (clean, handles aliasing!)
                c.E(P.addi SP SP -16)
                let sh = Ppc32.readHi c sHi SCR0
                c.E(P.stw sh 8 SP)
                c.E(P.stw sLo 12 SP)
                if dHi >= 0 then
                    c.E(P.li SCR0 12)
                    c.E(P.lwbrx dHi SP SCR0)
                c.E(P.li SCR0 8)
                c.E(P.lwbrx dLo SP SCR0)
                c.E(P.addi SP SP 16)
            c.Bytes

        member _.MulHigh(signed, dst, a, b) =
            // Full 64x64 -> high 64 bits on PPC32 (using the same 4-partial-product algorithm!)
            let c = Code(40)
            let struct (dHi, dLo) = Ppc32.gpPair dst
            let struct (aHi, aLo) = Ppc32.gpPair a
            let struct (bHi, bLo) = Ppc32.gpPair b
            c.E(P.addi SP SP -48)
            let ah = Ppc32.readHi c aHi SCR0
            let bh = Ppc32.readHi c bHi SCR1
            c.E(P.stw ah 0 SP); c.E(P.stw aLo 4 SP)
            c.E(P.stw bh 8 SP); c.E(P.stw bLo 12 SP)
            c.E(P.stw 20 16 SP); c.E(P.stw 21 20 SP); c.E(P.stw 22 24 SP); c.E(P.stw 23 28 SP)
            c.E(P.stw 24 32 SP); c.E(P.stw 25 36 SP)
            c.E(P.lwz 20 0 SP); c.E(P.lwz 21 4 SP); c.E(P.lwz 22 8 SP); c.E(P.lwz 23 12 SP)
            c.E(P.mulhwu 25 21 23)
            c.E(P.mullw SCR0 20 23); c.E(P.mulhwu SCR1 20 23)
            c.E(P.addc 25 25 SCR0); c.E(P.addze SCR1 SCR1); c.E(P.stw SCR1 40 SP)
            c.E(P.mullw SCR0 21 22); c.E(P.mulhwu SCR1 21 22)
            c.E(P.addc 25 25 SCR0)
            c.E(P.lwz SCR0 40 SP); c.E(P.adde SCR0 SCR0 SCR1)
            c.E(P.li SCR1 0); c.E(P.addze SCR1 SCR1)
            c.E(P.stw SCR0 40 SP); c.E(P.stw SCR1 44 SP)
            c.E(P.mullw SCR0 20 22); c.E(P.mulhwu SCR1 20 22)
            c.E(P.lwz 24 40 SP); c.E(P.addc 24 24 SCR0)   // p2 in r24
            c.E(P.lwz 25 44 SP); c.E(P.adde 25 25 SCR1)   // p3 in r25
            if signed then
                c.E(P.cmpwi 0 20 0)
                let bA = c.EmitAt(P.bcond P.Cond.GE 0)
                c.E(P.subfc 24 23 24); c.E(P.subfe 25 22 25)
                c.Set(bA, P.bcond P.Cond.GE ((c.Count - bA) * 4))
                c.E(P.cmpwi 0 22 0)
                let bB = c.EmitAt(P.bcond P.Cond.GE 0)
                c.E(P.subfc 24 21 24); c.E(P.subfe 25 20 25)
                c.Set(bB, P.bcond P.Cond.GE ((c.Count - bB) * 4))
            c.E(P.stw 25 0 SP); c.E(P.stw 24 4 SP)
            c.E(P.lwz 20 16 SP); c.E(P.lwz 21 20 SP); c.E(P.lwz 22 24 SP); c.E(P.lwz 23 28 SP)
            c.E(P.lwz 24 32 SP); c.E(P.lwz 25 36 SP)
            if dHi >= 0 then c.E(P.lwz dHi 0 SP)
            c.E(P.lwz dLo 4 SP)
            c.E(P.addi SP SP 48)
            c.Bytes

        member _.DivRem(signed, w, quot, rem, a, b) =
            let c = Code(16)
            if w = W32 then
                let ra, rb = Ppc32.loOf a, Ppc32.loOf b
                let emitDiv q = c.E(if signed then P.divw q ra rb else P.divwu q ra rb)
                let emitRem r q =
                    c.E(P.mullw SCR0 q rb)
                    c.E(P.subf r SCR0 ra)
                match quot, rem with
                | ValueSome q, ValueNone ->
                    let struct (qHi, qLo) = Ppc32.gpPair q
                    emitDiv qLo
                    Ppc32.setHiZero c qHi
                | ValueNone, ValueSome r ->
                    let struct (rHi, rLo) = Ppc32.gpPair r
                    emitDiv SCR1
                    emitRem rLo SCR1
                    Ppc32.setHiZero c rHi
                | ValueSome q, ValueSome r ->
                    let struct (qHi, qLo) = Ppc32.gpPair q
                    let struct (rHi, rLo) = Ppc32.gpPair r
                    if qLo = ra || qLo = rb then
                        emitDiv SCR1
                        emitRem rLo SCR1
                        c.E(P.mr qLo SCR1)
                    else
                        emitDiv qLo
                        emitRem rLo qLo
                    Ppc32.setHiZero c qHi
                    Ppc32.setHiZero c rHi
                | ValueNone, ValueNone -> ()
            else
                Ppc32.emitDivRem64 c signed quot rem a b
            c.Bytes

        member _.Extend(signed, from, dst, src) =
            let c = Code(4)
            let struct (dHi, dLo) = Ppc32.gpPair dst
            let struct (sHi, sLo) = Ppc32.gpPair src
            match signed, from with
            | true, W8 ->
                c.E(P.extsb dLo sLo)
                if dHi >= 0 then c.E(P.srawi dHi dLo 31)
            | false, W8 ->
                c.E(P.andi_dot dLo sLo 0xFF)
                Ppc32.setHiZero c dHi
            | true, W16 ->
                c.E(P.extsh dLo sLo)
                if dHi >= 0 then c.E(P.srawi dHi dLo 31)
            | false, W16 ->
                c.E(P.andi_dot dLo sLo 0xFFFF)
                Ppc32.setHiZero c dHi
            | true, W32 ->
                if dLo <> sLo then c.E(P.mr dLo sLo)
                if dHi >= 0 then c.E(P.srawi dHi dLo 31)
            | false, W32 ->
                if dLo <> sLo then c.E(P.mr dLo sLo)
                Ppc32.setHiZero c dHi
            | _, W64 ->
                if dLo <> sLo then c.E(P.mr dLo sLo)
                if dHi >= 0 && dHi <> sHi then
                    if sHi >= 0 then c.E(P.mr dHi sHi) else c.E(P.li dHi 0)
            c.Bytes

        // ---- multi-limb carry-chain arithmetic ----
        member _.AddFlags(w, dst, a, b) =
            let c = Code(8)
            let struct (dHi, dLo) = Ppc32.gpPair dst
            let struct (aHi, aLo) = Ppc32.gpPair a
            if w = W32 then
                let rb = match b with Rg r -> Ppc32.loOf r | Imm i -> c.EA(P.movImm32Signed SCR0 (int32 i)); SCR0
                c.E(P.addc dLo aLo rb)
                Ppc32.setHiZero c dHi
            else
                match b with
                | Rg r ->
                    let struct (bHi, bLo) = Ppc32.gpPair r
                    c.E(P.addc dLo aLo bLo)
                    let ah = Ppc32.readHi c aHi SCR0
                    let bh = Ppc32.readHi c bHi SCR1
                    c.E(P.adde (if dHi >= 0 then dHi else SCR0) ah bh)
                | Imm i ->
                    let u = uint64 i
                    c.EA(P.movImm32Signed SCR0 (int32 u)); c.E(P.addc dLo aLo SCR0)
                    let ah = Ppc32.readHi c aHi SCR0
                    c.EA(P.movImm32Signed SCR1 (int32 (u >>> 32)))
                    c.E(P.adde (if dHi >= 0 then dHi else SCR0) ah SCR1)
            c.Bytes

        member _.SubFlags(w, dst, a, b) =
            let c = Code(8)
            let struct (dHi, dLo) = Ppc32.gpPair dst
            let struct (aHi, aLo) = Ppc32.gpPair a
            if w = W32 then
                let rb = match b with Rg r -> Ppc32.loOf r | Imm i -> c.EA(P.movImm32Signed SCR0 (int32 i)); SCR0
                c.E(P.subfc dLo rb aLo)
                Ppc32.setHiZero c dHi
            else
                match b with
                | Rg r ->
                    let struct (bHi, bLo) = Ppc32.gpPair r
                    c.E(P.subfc dLo bLo aLo)
                    let ah = Ppc32.readHi c aHi SCR0
                    let bh = Ppc32.readHi c bHi SCR1
                    c.E(P.subfe (if dHi >= 0 then dHi else SCR0) bh ah)
                | Imm i ->
                    let u = uint64 i
                    c.EA(P.movImm32Signed SCR0 (int32 u)); c.E(P.subfc dLo SCR0 aLo)
                    let ah = Ppc32.readHi c aHi SCR0
                    c.EA(P.movImm32Signed SCR1 (int32 (u >>> 32)))
                    c.E(P.subfe (if dHi >= 0 then dHi else SCR0) SCR1 ah)
            c.Bytes

        member _.Adc(w, dst, a, b) =
            let c = Code(8)
            let struct (dHi, dLo) = Ppc32.gpPair dst
            let struct (aHi, aLo) = Ppc32.gpPair a
            if w = W32 then
                let rb = match b with Rg r -> Ppc32.loOf r | Imm i -> c.EA(P.movImm32Signed SCR0 (int32 i)); SCR0
                c.E(P.adde dLo aLo rb)
                Ppc32.setHiZero c dHi
            else
                match b with
                | Rg r ->
                    let struct (bHi, bLo) = Ppc32.gpPair r
                    c.E(P.adde dLo aLo bLo)
                    let ah = Ppc32.readHi c aHi SCR0
                    let bh = Ppc32.readHi c bHi SCR1
                    c.E(P.adde (if dHi >= 0 then dHi else SCR0) ah bh)
                | Imm i ->
                    let u = uint64 i
                    c.EA(P.movImm32Signed SCR0 (int32 u)); c.E(P.adde dLo aLo SCR0)
                    let ah = Ppc32.readHi c aHi SCR0
                    c.EA(P.movImm32Signed SCR1 (int32 (u >>> 32)))
                    c.E(P.adde (if dHi >= 0 then dHi else SCR0) ah SCR1)
            c.Bytes

        member _.Sbb(w, dst, a, b) =
            let c = Code(8)
            let struct (dHi, dLo) = Ppc32.gpPair dst
            let struct (aHi, aLo) = Ppc32.gpPair a
            if w = W32 then
                let rb = match b with Rg r -> Ppc32.loOf r | Imm i -> c.EA(P.movImm32Signed SCR0 (int32 i)); SCR0
                c.E(P.subfe dLo rb aLo)
                Ppc32.setHiZero c dHi
            else
                match b with
                | Rg r ->
                    let struct (bHi, bLo) = Ppc32.gpPair r
                    c.E(P.subfe dLo bLo aLo)
                    let ah = Ppc32.readHi c aHi SCR0
                    let bh = Ppc32.readHi c bHi SCR1
                    c.E(P.subfe (if dHi >= 0 then dHi else SCR0) bh ah)
                | Imm i ->
                    let u = uint64 i
                    c.EA(P.movImm32Signed SCR0 (int32 u)); c.E(P.subfe dLo SCR0 aLo)
                    let ah = Ppc32.readHi c aHi SCR0
                    c.EA(P.movImm32Signed SCR1 (int32 (u >>> 32)))
                    c.E(P.subfe (if dHi >= 0 then dHi else SCR0) SCR1 ah)
            c.Bytes

        member _.CarryToReg(dst) =
            let c = Code(3)
            let struct (dHi, dLo) = Ppc32.gpPair dst
            c.E(P.mfxer dLo)
            c.E(P.rlwinm dLo dLo 3 31 31)
            Ppc32.setHiZero c dHi
            c.Bytes

        member _.BorrowToReg(dst) =
            let c = Code(4)
            let struct (dHi, dLo) = Ppc32.gpPair dst
            c.E(P.mfxer dLo)
            c.E(P.rlwinm dLo dLo 3 31 31)
            c.E(P.xori dLo dLo 1)
            Ppc32.setHiZero c dHi
            c.Bytes

        // ---- 128-bit SIMD vectors ----
        member _.VMov(_, _) = raise (NotSupportedException "Ppc32Masm: V128 SIMD not supported")
        member _.VLoad(_, _) = raise (NotSupportedException "Ppc32Masm: V128 SIMD not supported")
        member _.VStore(_, _) = raise (NotSupportedException "Ppc32Masm: V128 SIMD not supported")
        member _.VXor(_, _, _) = raise (NotSupportedException "Ppc32Masm: V128 SIMD not supported")
        member _.VAnd(_, _, _) = raise (NotSupportedException "Ppc32Masm: V128 SIMD not supported")
        member _.VOr(_, _, _) = raise (NotSupportedException "Ppc32Masm: V128 SIMD not supported")
        member _.VAdd32(_, _, _) = raise (NotSupportedException "Ppc32Masm: V128 SIMD not supported")
        member _.VAdd64(_, _, _) = raise (NotSupportedException "Ppc32Masm: V128 SIMD not supported")
        member _.VSub32(_, _, _) = raise (NotSupportedException "Ppc32Masm: V128 SIMD not supported")
        member _.VSub64(_, _, _) = raise (NotSupportedException "Ppc32Masm: V128 SIMD not supported")
        member _.VShl(_, _, _, _) = raise (NotSupportedException "Ppc32Masm: V128 SIMD not supported")
        member _.VShr(_, _, _, _) = raise (NotSupportedException "Ppc32Masm: V128 SIMD not supported")
        member _.VRotl32(_, _, _) = raise (NotSupportedException "Ppc32Masm: V128 SIMD not supported")

        // ---- conditions ----
        member _.SetCond(cond, dst) =
            let c = Code(10)
            let cc = Ppc32.emitCond32 c cond
            let struct (dHi, dLo) = Ppc32.gpPair dst
            c.E(P.mfcr dLo)
            c.E(P.rlwinm dLo dLo (cc.Bi + 1) 31 31)
            if cc.Bo = P.Bo.False then c.E(P.xori dLo dLo 1)
            Ppc32.setHiZero c dHi
            c.Bytes

        member _.Select(cond, w, dst, ifTrue, ifFalse) =
            let c = Code(14)
            let cc = Ppc32.emitCond32 c cond
            let struct (dHi, dLo) = Ppc32.gpPair dst
            let struct (tHi, tLo) = Ppc32.gpPair ifTrue
            let struct (fHi, fLo) = Ppc32.gpPair ifFalse
            // Move into SCR0 (lo) and SCR1 (hi) safely for all aliasing!
            c.E(P.mr SCR0 tLo)
            if w = W64 && dHi >= 0 then
                if tHi >= 0 then c.E(P.mr SCR1 tHi) else c.E(P.li SCR1 0)
            let bTrue = c.EmitAt(P.bcond cc 0)
            c.E(P.mr SCR0 fLo)
            if w = W64 && dHi >= 0 then
                if fHi >= 0 then c.E(P.mr SCR1 fHi) else c.E(P.li SCR1 0)
            let doneLbl = c.Count
            c.Set(bTrue, P.bcond cc ((doneLbl - bTrue) * 4))
            c.E(P.mr dLo SCR0)
            if dHi >= 0 then
                if w = W64 then c.E(P.mr dHi SCR1) else c.E(P.li dHi 0)
            c.Bytes

        // ---- floating point (native 64-bit IEEE-754 FPU on PowerPC 7447A!) ----
        member _.FMov(_p, dst, src) =
            if dst = src then [||] else single (P.fmr (fpr dst) (fpr src))

        member _.FLoad(p, dst, mem) =
            let c = Code(6)
            Ppc32.emitFLoad32 c p (fpr dst) mem
            c.Bytes

        member _.FStore(p, mem, src) =
            let c = Code(6)
            Ppc32.emitFStore32 c p mem (fpr src)
            c.Bytes

        member _.FBin(op, p, dst, a, b) =
            let d = p = Double
            let fd, fa, fb = fpr dst, fpr a, fpr b
            match op with
            | FAdd -> single (if d then P.fadd fd fa fb else P.fadds fd fa fb)
            | FSub -> single (if d then P.fsub fd fa fb else P.fsubs fd fa fb)
            | FMul -> single (if d then P.fmul fd fa fb else P.fmuls fd fa fb)
            | FDiv -> single (if d then P.fdiv fd fa fb else P.fdivs fd fa fb)
            | FMin -> let c = Code(16) in emitFMinMax c true d fd fa fb; c.Bytes
            | FMax -> let c = Code(16) in emitFMinMax c false d fd fa fb; c.Bytes

        member _.FUnary(op, p, dst, src) =
            let d = p = Double
            let fd, fs = fpr dst, fpr src
            match op with
            | FNeg -> single (P.fneg fd fs)
            | FAbs -> single (P.fabs fd fs)
            | FSqrt -> single (if d then P.fsqrt fd fs else P.fsqrts fd fs)
            | FRoundNearestEven | FFloor | FCeil | FTrunc ->
                let c = Code(32)
                emitFRound c op d fd fs
                c.Bytes

        member _.FConvert(toPrec, dst, src) =
            match toPrec with
            | Double -> if dst = src then [||] else single (P.fmr (fpr dst) (fpr src))
            | Single -> single (P.frsp (fpr dst) (fpr src))

        member _.IntToFloat(signed, w, p, dst, src) =
            let c = Code(24)
            Ppc32.emitIntToFloat32 c signed w p (fpr dst) src
            c.Bytes

        member _.FloatToInt(mode, signed, w, _p, dst, src) =
            let c = Code(48)
            Ppc32.emitFloatToInt32 c mode signed w dst (fpr src)
            c.Bytes

        member _.FBitsToReg(p, dst, src) =
            let c = Code(6)
            let struct (dHi, dLo) = Ppc32.gpPair dst
            let fs = fpr src
            c.E(P.stwu SP -16 SP)
            if p = Double then
                c.E(P.stfd fs 8 SP)
                if dHi >= 0 then c.E(P.lwz dHi 8 SP)
                c.E(P.lwz dLo 12 SP)
            else
                c.E(P.stfs fs 8 SP)
                c.E(P.lwz dLo 8 SP)
                Ppc32.setHiZero c dHi
            c.E(P.addi SP SP 16)
            c.Bytes

        member _.RegToFBits(p, dst, src) =
            let c = Code(6)
            let fd = fpr dst
            let struct (sHi, sLo) = Ppc32.gpPair src
            c.E(P.stwu SP -16 SP)
            if p = Double then
                let sh = Ppc32.readHi c sHi SCR0
                c.E(P.stw sh 8 SP)
                c.E(P.stw sLo 12 SP)
                c.E(P.lfd fd 8 SP)
            else
                c.E(P.stw sLo 8 SP)
                c.E(P.lfs fd 8 SP)
            c.E(P.addi SP SP 16)
            c.Bytes

        // ---- atomics (32-bit LL/SC `lwarx`/`stwcx.`) ----
        member _.AtomicLoad(w, dst, mem) =
            let c = Code(10)
            c.E(P.sync ())
            Ppc32.emitLoad32 c w false dst mem
            c.E(P.isync ())
            c.Bytes

        member _.AtomicStore(w, mem, src) =
            let c = Code(10)
            c.E(P.sync ())
            Ppc32.emitStore32 c w mem src
            c.E(P.sync ())
            c.Bytes

        member _.AtomicRmw(op, w, old, mem, src) =
            let c = Code(16)
            let ea = Ppc32.eaReg32 c mem
            let struct (oHi, oLo) = Ppc32.gpPair old
            let sLo = Ppc32.loOf src
            let wordOff = if w = W64 then 4 else 0
            if wordOff <> 0 then
                c.E(P.addi SCR1 ea 4)
            elif ea <> SCR1 then
                c.E(P.mr SCR1 ea)
            c.E(P.sync ())
            let loop = c.Count
            c.E(P.lwarx oLo 0 SCR1)
            match op with
            | AAdd -> c.E(P.add SCR0 oLo sLo)
            | ASub -> c.E(P.subf SCR0 sLo oLo)
            | AAnd -> c.E(P.and_ SCR0 oLo sLo)
            | ANand -> c.E(P.nand SCR0 oLo sLo)
            | AOr -> c.E(P.or_ SCR0 oLo sLo)
            | AXor -> c.E(P.xor_ SCR0 oLo sLo)
            | AXchg -> c.E(P.mr SCR0 sLo)
            | AMax | AMin | AUMax | AUMin ->
                let isSigned = op = AMax || op = AMin
                c.E(if isSigned then P.cmpw 0 oLo sLo else P.cmplw 0 oLo sLo)
                c.E(P.mr SCR0 oLo)
                let keepRo = if op = AMax || op = AUMax then P.Cond.GE else P.Cond.LE
                c.E(P.bcond keepRo 8)
                c.E(P.mr SCR0 sLo)
            c.E(P.stwcx_dot SCR0 0 SCR1)
            c.E(P.bcond P.Cond.NE ((loop - c.Count) * 4))
            c.E(P.isync ())
            Ppc32.setHiZero c oHi
            c.Bytes

        member _.CompareExchange(w, old, mem, expected, desired) =
            let c = Code(16)
            let ea = Ppc32.eaReg32 c mem
            let struct (oHi, oLo) = Ppc32.gpPair old
            let eLo, dLo = Ppc32.loOf expected, Ppc32.loOf desired
            if w = W64 then c.E(P.addi SCR1 ea 4)
            elif ea <> SCR1 then c.E(P.mr SCR1 ea)
            c.E(P.sync ())
            let loop = c.Count
            c.E(P.lwarx SCR0 0 SCR1)
            c.E(P.cmpw 0 SCR0 eLo)
            let bMis = c.EmitAt(P.bcond P.Cond.NE 0)
            c.E(P.stwcx_dot dLo 0 SCR1)
            c.E(P.bcond P.Cond.NE ((loop - c.Count) * 4))
            let doneLbl = c.Count
            c.Set(bMis, P.bcond P.Cond.NE ((doneLbl - bMis) * 4))
            c.E(P.isync ())
            c.E(P.mr oLo SCR0)
            Ppc32.setHiZero c oHi
            c.Bytes

        member _.Fence() = single (P.sync ())

        // ---- stack and frames ----
        member _.PushOps(ops) =
            let c = Code(20)
            Ppc32.pushCore32 c ops
            c.Bytes

        member _.Push(regs) =
            let c = Code(20)
            Ppc32.pushCore32 c (regs |> List.map Rg)
            c.Bytes

        member _.Pop(regs) =
            let c = Code(20)
            let n = List.length regs
            if n > 0 then
                if regs |> List.contains Reg.SP then invalidArg "regs" "cannot pop into SP"
                let size = pushBytes8 n
                let rs = regs |> List.rev |> Array.ofList
                for j = 0 to n - 1 do
                    let struct (hi, lo) = Ppc32.pair rs.[j]
                    if hi >= 0 then c.E(P.lwz hi (8 * j) SP)
                    c.E(P.lwz lo (8 * j + 4) SP)
                Ppc32.addConst32 c SP SP size SCR0
            c.Bytes

        member _.AdjustSp(delta) =
            if delta % 16 <> 0 then invalidArg "delta" (sprintf "Ppc32Masm.AdjustSp %d: not a multiple of 16" delta)
            let c = Code(4)
            Ppc32.addConst32 c SP SP delta SCR0
            c.Bytes

        member _.AlignSp() = [||]

        /// 32-bit PowerPC frame record matching JitConvention.Frame (64-bit BE slots):
        ///   [FP + 0..7]  = caller FP (64-bit BE: 0 at +0, FP at +4)
        ///   [FP + 8..15] = saved LR  (64-bit BE: 0 at +8, LR at +12)
        ///   SP = FP (16-aligned).
        member _.EnterFrame() =
            P.toBytesArray [|
                P.mflr SCR0
                P.addi SP SP -16
                P.li SCR1 0
                P.stw SCR1 0 SP
                P.stw FP 4 SP
                P.stw SCR1 8 SP
                P.stw SCR0 12 SP
                P.mr FP SP |]

        member _.LeaveFrame() =
            P.toBytesArray [|
                P.mr SP FP
                P.lwz SCR0 12 SP
                P.lwz FP 4 SP
                P.mtlr SCR0
                P.addi SP SP 16 |]

        // ---- control flow ----
        member _.CallReg(target) =
            P.toBytesArray [| P.mtctr (Ppc32.loOf target); P.bctrl () |]

        member _.JumpReg(target) =
            P.toBytesArray [| P.mtctr (Ppc32.loOf target); P.bctr () |]

        member _.Ret() = single (P.blr ())

        member _.Branch(cond, long) =
            let c = Code(16)
            let cc = Ppc32.emitCond32 c cond
            emitBranchWithCond c cc long

        member _.Jump(_long) = single (P.b 0), { Kind = LongBranch; Pos = 0 }
        member _.CallRel() = single (P.bl 0), { Kind = LongBranch; Pos = 0 }

        member _.CallAbs() =
            P.toBytesArray (Array.append (R.emitMovImm64Fixed32Words -1 SCR1 0UL) [| P.mtctr SCR1; P.bctrl () |]),
            { Kind = Imm64; Pos = 0 }

        member _.JumpAbs() =
            P.toBytesArray (Array.append (R.emitMovImm64Fixed32Words -1 SCR1 0UL) [| P.mtctr SCR1; P.bctr () |]),
            { Kind = Imm64; Pos = 0 }

        member _.LeaRel(dst) =
            let struct (dHi, dLo) = Ppc32.gpPair dst
            let c = Code(8)
            c.EA(R.emitLeaRelWords dLo)
            Ppc32.setHiZero c dHi
            c.Bytes, { Kind = AddressOf; Pos = 0 }

        member _.PatchSite(code, codeOffset, site, siteAddr, targetAddr) =
            R.patchSite false code codeOffset site siteAddr targetAddr

        member _.ReadSite(code, codeOffset, site, siteAddr) =
            R.readSite false code codeOffset site siteAddr

        member _.SiteReaches(site, siteAddr, targetAddr) =
            R.reaches site.Kind (targetAddr - siteAddr)

        member _.ShortReach = int R.ShortBranchMax
        member _.LongReach = R.LongBranchMax
        member _.LeaReach = R.LeaMax

        // ---- misc ----
        member _.Trap(code) = single (P.trapCode code)
        member _.Breakpoint() = single (P.trap ())

        member _.Nops(bytes) =
            if bytes < 0 || bytes % 4 <> 0 then invalidArg "bytes" (sprintf "Nops %d: not a multiple of 4" bytes)
            P.toBytesArray (Array.create (bytes / 4) (P.nop ()))

        member _.InstrAlign = 4
        member _.SpinHint() = single (P.yieldHint ())

        member _.ReadCycleCounter(dst) =
            let c = Code(6)
            let struct (dHi, dLo) = Ppc32.gpPair dst
            if dHi >= 0 then
                // Canonical PPC32 64-bit TimeBase read loop (mftbu/mftb/mftbu):
                let loop = c.Count
                c.E(P.mftbu dHi)
                c.E(P.mftb dLo)
                c.E(P.mftbu SCR0)
                c.E(P.cmpw 0 dHi SCR0)
                c.E(P.bcond P.Cond.NE ((loop - c.Count) * 4))
            else
                c.E(P.mftb dLo)
            c.Bytes

        member _.CopyBytes(dstPtr, srcPtr, count) =
            let pd, ps, pc = Ppc32.loOf dstPtr, Ppc32.loOf srcPtr, Ppc32.loOf count
            let c = Code(18)
            // 4-byte loop while count >= 4
            c.E(P.cmplwi 0 pc 4)
            c.E(P.bcond P.Cond.LT (7 * 4))
            c.E(P.lwz SCR0 0 ps)
            c.E(P.stw SCR0 0 pd)
            c.E(P.addi ps ps 4)
            c.E(P.addi pd pd 4)
            c.E(P.addi pc pc -4)
            c.E(P.cmplwi 0 pc 4)
            c.E(P.bcond P.Cond.GE (-6 * 4))
            // 1-byte tail
            c.E(P.cmpwi 0 pc 0)
            c.E(P.bcond P.Cond.EQ (7 * 4))
            c.E(P.lbz SCR0 0 ps)
            c.E(P.stb SCR0 0 pd)
            c.E(P.addi ps ps 1)
            c.E(P.addi pd pd 1)
            c.E(P.addi pc pc -1)
            c.E(P.cmpwi 0 pc 0)
            c.E(P.bcond P.Cond.NE (-6 * 4))
            c.Bytes

        member _.FillBytes(dstPtr, value, count) =
            let pd, pv, pc = Ppc32.loOf dstPtr, Ppc32.loOf value, Ppc32.loOf count
            let c = Code(20)
            c.E(P.andi_dot SCR0 pv 0xFF)
            c.E(P.slwi SCR1 SCR0 8)
            c.E(P.or_ SCR0 SCR0 SCR1)
            c.E(P.slwi SCR1 SCR0 16)
            c.E(P.or_ SCR0 SCR0 SCR1)
            // 4-byte loop
            c.E(P.cmplwi 0 pc 4)
            c.E(P.bcond P.Cond.LT (6 * 4))
            c.E(P.stw SCR0 0 pd)
            c.E(P.addi pd pd 4)
            c.E(P.addi pc pc -4)
            c.E(P.cmplwi 0 pc 4)
            c.E(P.bcond P.Cond.GE (-5 * 4))
            // 1-byte tail
            c.E(P.cmpwi 0 pc 0)
            c.E(P.bcond P.Cond.EQ (6 * 4))
            c.E(P.stb SCR0 0 pd)
            c.E(P.addi pd pd 1)
            c.E(P.addi pc pc -1)
            c.E(P.cmpwi 0 pc 0)
            c.E(P.bcond P.Cond.NE (-5 * 4))
            c.Bytes

let ppc64Instance = Ppc64Masm() :> IMasm
let ppc32Instance = Ppc32Masm() :> IMasm
