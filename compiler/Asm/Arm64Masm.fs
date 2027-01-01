/// AArch64 backend of IMasm (built on Arm64Asm). See docs/BACKENDS.md.
///
/// Conventions inside this file:
///   * Abstract registers map to physical ones through `Abi.arm64`
///     (Arm64Asm.Regs.abstractMap). SP maps to 31 and is accepted only where
///     the contract allows it (Mov W64, Mem.Base, Add/Sub W64, AdjustSp, AlignSp).
///   * Backend scratch: x16/x17 for address formation and immediates,
///     x14/x15 for values (loaded operands, materialized store values), v16/v17
///     for FP/SIMD temporaries. x18 is never touched.
///   * Real AAPCS64 stack: SP always 16-aligned, bl/blr + lr, frame records
///     `stp x29, x30, [sp, #-16]!; mov x29, sp`.
module Js.Asm.Arm64Masm

open System
open Js.Asm.Machine
open Js.Asm.BackendInterface

module A = Js.Asm.Arm64Asm
type private AC = Js.Asm.Arm64Asm.Cond

// ============================================================================
// Helpers
// ============================================================================

[<Literal>]
let private X14 = 14
[<Literal>]
let private X15 = 15
[<Literal>]
let private X16 = 16
[<Literal>]
let private X17 = 17
[<Literal>]
let private R31 = 31   // SP or XZR depending on the instruction
[<Literal>]
let private V16 = 16

/// Instruction-word accumulator.
type private Code() =
    let ws = ResizeArray<uint32>(8)
    member _.E(w: uint32) = ws.Add w
    member _.EA(arr: uint32[]) = ws.AddRange arr
    member _.Count = ws.Count
    member _.Set(i: int, w: uint32) = ws.[i] <- w
    member _.Bytes = A.toBytesArray (ws.ToArray())

let private phys (r: Reg) = A.Regs.abstractMap.[int r]

/// A general register operand where SP is not allowed.
let private gp (r: Reg) =
    if r = Reg.SP then invalidArg "reg" "SP is not a legal operand here (see IMasm SP rules)"
    phys r

let private fpr (f: FReg) = int f
let private vpr (v: VReg) = int v

let private is64of (w: Width) =
    match w with
    | W64 -> true
    | W32 -> false
    | _ -> invalidArg "w" (sprintf "integer operations are W32 or W64 (got W%d)" (Width.bits w))

let private log2Scale (s: int) =
    match s with
    | 1 -> 0
    | 2 -> 1
    | 4 -> 2
    | 8 -> 3
    | _ -> invalidArg "scale" (sprintf "scale %d" s)

/// Immediate truncated to the operation width (W32: sign-extended low 32 bits).
let private truncImm (is64: bool) (i: int64) = if is64 then i else int64 (int32 i)

/// rd := rn + imm (64-bit when is64; rd/rn may be 31 = SP only when is64).
/// `tmp` is a scratch distinct from rn used when the immediate needs materializing.
let private addConst (c: Code) (is64: bool) (rd: int) (rn: int) (imm: int64) (tmp: int) =
    let imm = truncImm is64 imm
    let sp = rd = R31 || rn = R31
    if imm = 0L then
        if rd <> rn || not is64 then c.E(A.addImm is64 rd rn 0)
    elif imm <> Int64.MinValue && abs imm <= 4095L then
        if imm > 0L then c.E(A.addImm is64 rd rn (int imm)) else c.E(A.subImm is64 rd rn (int -imm))
    elif imm <> Int64.MinValue && abs imm < (1L <<< 24) then
        let mag = abs imm
        let hi = int (mag >>> 12)
        let lo = int (mag &&& 0xFFFL)
        if imm > 0L then
            c.E(A.addImmLsl12 is64 rd rn hi)
            if lo <> 0 then c.E(A.addImm is64 rd rd lo)
        else
            c.E(A.subImmLsl12 is64 rd rn hi)
            if lo <> 0 then c.E(A.subImm is64 rd rd lo)
    else
        c.EA(A.movImm is64 tmp (uint64 imm))
        if sp then c.E(A.addRegExtSp rd rn tmp 0) else c.E(A.addReg is64 rd rn tmp)

// ---- addressing ----

type private AM =
    | AImm of rn: int * off: int
    | AReg of rn: int * rm: int * scaled: bool

let private immOk (acc: int) (off: int) = A.canUImm acc off || (off >= -256 && off <= 255)

/// Address for an access of `acc` bytes; may use x16 and x17.
let private address (c: Code) (acc: int) (m: Mem) : AM =
    let bas = phys m.Base
    match m.Index with
    | ValueNone ->
        if immOk acc m.Disp then AImm(bas, m.Disp)
        else
            c.EA(A.movImm true X16 (uint64 (int64 m.Disp)))
            AReg(bas, X16, false)
    | ValueSome ix ->
        let ixp = gp ix
        if m.Disp = 0 && (m.Scale = 1 || m.Scale = acc) then AReg(bas, ixp, m.Scale <> 1)
        else
            c.E(A.addRegExtSp X16 bas ixp (log2Scale m.Scale))
            if immOk acc m.Disp then AImm(X16, m.Disp)
            else
                c.EA(A.movImm true X17 (uint64 (int64 m.Disp)))
                AReg(X16, X17, false)

let private ldst (c: Code) (op: A.LdSt) (acc: int) (rt: int) (am: AM) =
    match am with
    | AImm(rn, off) ->
        if A.canUImm acc off then c.E(A.ldstUImm op acc rt rn off) else c.E(A.ldstUnscaled op acc rt rn off)
    | AReg(rn, rm, sc) -> c.E(A.ldstReg op acc rt rn rm sc)

let private fldst (c: Code) (load: bool) (acc: int) (vt: int) (am: AM) =
    match am with
    | AImm(rn, off) ->
        if A.canUImm acc off then
            c.E(if load then A.ldrFpUImm acc vt rn off else A.strFpUImm acc vt rn off)
        else c.E(if load then A.ldurFp acc vt rn off else A.sturFp acc vt rn off)
    | AReg(rn, rm, sc) -> c.E(if load then A.ldrFpReg acc vt rn rm sc else A.strFpReg acc vt rn rm sc)

/// rd := effective address of m (64-bit; rd may be 31 = SP). Uses x17 for big displacements.
let private leaP (c: Code) (rd: int) (m: Mem) =
    let bas = phys m.Base
    match m.Index with
    | ValueNone -> addConst c true rd bas (int64 m.Disp) X17
    | ValueSome ix ->
        c.E(A.addRegExtSp rd bas (gp ix) (log2Scale m.Scale))
        if m.Disp <> 0 then addConst c true rd rd (int64 m.Disp) X17

/// A register holding the plain address [Xn] of m (for exclusive/LSE accesses).
let private eaReg (c: Code) (m: Mem) =
    if m.Index.IsNone && m.Disp = 0 then phys m.Base
    else
        leaP c X16 m
        X16

// ---- integer ALU on physical registers ----

type private PB =
    | PR of int
    | PI of int64

/// rd := rn op b on physical non-SP registers. `tmp` is a scratch distinct
/// from rd and rn (it may equal b's register).
let private aluP (c: Code) (tmp: int) (op: AluOp) (is64: bool) (rd: int) (rn: int) (b: PB) =
    let wbits = if is64 then 64 else 32
    let breg () =
        match b with
        | PR r -> r
        | PI i ->
            c.EA(A.movImm is64 tmp (uint64 i))
            tmp
    match op, b with
    | Add, PI i -> addConst c is64 rd rn i tmp
    | Sub, PI i -> addConst c is64 rd rn (0L - i) tmp
    | Add, PR r -> c.E(A.addReg is64 rd rn r)
    | Sub, PR r -> c.E(A.subReg is64 rd rn r)
    | (And | Or | Xor), PI i ->
        let ones = if is64 then UInt64.MaxValue else 0xFFFFFFFFUL
        let v = uint64 i &&& ones
        match op with
        | And when v = 0UL -> c.E(A.movz is64 rd 0 0)
        | And when v = ones -> c.E(A.movReg is64 rd rn)
        | (Or | Xor) when v = 0UL -> c.E(A.movReg is64 rd rn)
        | Or when v = ones -> c.E(A.movn is64 rd 0 0)
        | Xor when v = ones -> c.E(A.mvnReg is64 rd rn)
        | _ ->
            match A.tryEncodeBitmask is64 v with
            | Some _ ->
                c.E(
                    match op with
                    | And -> A.andImm is64 rd rn v
                    | Or -> A.orrImm is64 rd rn v
                    | _ -> A.eorImm is64 rd rn v)
            | None ->
                c.EA(A.movImm is64 tmp v)
                c.E(
                    match op with
                    | And -> A.andReg is64 rd rn tmp
                    | Or -> A.orrReg is64 rd rn tmp
                    | _ -> A.eorReg is64 rd rn tmp)
    | And, PR r -> c.E(A.andReg is64 rd rn r)
    | Or, PR r -> c.E(A.orrReg is64 rd rn r)
    | Xor, PR r -> c.E(A.eorReg is64 rd rn r)
    | Mul, _ ->
        let r = breg ()
        c.E(A.mul is64 rd rn r)
    | Shl, PI i -> c.E(A.lslImm is64 rd rn (int (i &&& int64 (wbits - 1))))
    | Shr, PI i -> c.E(A.lsrImm is64 rd rn (int (i &&& int64 (wbits - 1))))
    | Sar, PI i -> c.E(A.asrImm is64 rd rn (int (i &&& int64 (wbits - 1))))
    | Ror, PI i -> c.E(A.rorImm is64 rd rn (int (i &&& int64 (wbits - 1))))
    | Rol, PI i -> c.E(A.rorImm is64 rd rn ((wbits - int (i &&& int64 (wbits - 1))) &&& (wbits - 1)))
    | Shl, PR r -> c.E(A.lslv is64 rd rn r)
    | Shr, PR r -> c.E(A.lsrv is64 rd rn r)
    | Sar, PR r -> c.E(A.asrv is64 rd rn r)
    | Ror, PR r -> c.E(A.rorv is64 rd rn r)
    | Rol, PR r ->
        c.E(A.negReg is64 tmp r)
        c.E(A.rorv is64 rd rn tmp)

// ---- conditions ----

let private cmpCode (cmp: Cmp) =
    match cmp with
    | Eq -> AC.EQ
    | Ne -> AC.NE
    | Lt -> AC.LT
    | Le -> AC.LE
    | Gt -> AC.GT
    | Ge -> AC.GE
    | LtU -> AC.LO
    | LeU -> AC.LS
    | GtU -> AC.HI
    | GeU -> AC.HS

/// Condition codes after `fcmp a, b` (unordered sets NZCV = 0011):
/// every ordered relation is false on NaN, FNe is true.
let private fcmpCode (f: FCmp) =
    match f with
    | FEq -> AC.EQ
    | FNe -> AC.NE
    | FLt -> AC.MI
    | FLe -> AC.LS
    | FGt -> AC.GT
    | FGe -> AC.GE
    | FUnordered -> AC.VS
    | FOrdered -> AC.VC

let private operandP (c: Code) (is64: bool) (b: Operand) (tmp: int) =
    match b with
    | Rg r -> gp r
    | Imm i ->
        c.EA(A.movImm is64 tmp (uint64 i))
        tmp

/// Emit the flag-setting part of `cond`; return the A64 condition code that is
/// true exactly when `cond` holds. Uses x16/x17 only.
let private emitFlags (c: Code) (cond: Cond) : AC =
    match Cond.normalize cond with
    | CCmp(cmp, w, a, b) ->
        let is64 = is64of w
        let ra = gp a
        match b with
        | Imm i ->
            let i = truncImm is64 i
            if i >= 0L && i <= 4095L then c.E(A.cmpImm is64 ra (int i))
            elif i < 0L && i >= -4095L then c.E(A.cmnImm is64 ra (int -i))
            else
                c.EA(A.movImm is64 X16 (uint64 i))
                c.E(A.cmpReg is64 ra X16)
        | Rg rb -> c.E(A.cmpReg is64 ra (gp rb))
        cmpCode cmp
    | CCmpMem(cmp, w, a, m) ->
        let is64 = is64of w
        let ra = gp a
        let acc = if is64 then 8 else 4
        let am = address c acc m
        ldst c A.LdSt.Load acc X16 am   // x16 may be the address base: fine for a plain load
        c.E(A.cmpReg is64 ra X16)
        cmpCode cmp
    | CMemEq(eq, w, m, n) ->
        let acc = Width.bytes w
        ldst c A.LdSt.Load acc X16 (address c acc m)
        let value = match w with W8 -> n &&& 255 | W16 -> n &&& 65535 | _ -> n
        if value >= 0 && value <= 4095 then c.E(A.cmpImm (w = W64) X16 value)
        else
            c.EA(A.movImm (w = W64) X17 (uint64 (int64 value)))
            c.E(A.cmpReg (w = W64) X16 X17)
        if eq then AC.EQ else AC.NE
    | CTest(zero, w, a, b) ->
        let ra = gp a
        match w with
        | W8 | W16 ->
            // (a AND b) restricted to the low byte / halfword
            let m = if w = W8 then 0xFFUL else 0xFFFFUL
            match b with
            | Rg rb when rb = a -> c.E(A.tstImm false ra m)
            | Rg rb ->
                c.E(A.andReg false X16 ra (gp rb))
                c.E(A.tstImm false X16 m)
            | Imm i ->
                let v = uint64 i &&& m
                if v = 0UL then c.E(A.tstReg false R31 R31)
                else
                    match A.tryEncodeBitmask false v with
                    | Some _ -> c.E(A.tstImm false ra v)
                    | None ->
                        c.EA(A.movImm false X16 v)
                        c.E(A.tstReg false ra X16)
        | _ ->
            let is64 = is64of w
            match b with
            | Rg rb -> c.E(A.tstReg is64 ra (gp rb))
            | Imm i ->
                let ones = if is64 then UInt64.MaxValue else 0xFFFFFFFFUL
                let v = uint64 i &&& ones
                if v = 0UL then c.E(A.tstReg is64 R31 R31)   // always zero
                elif v = ones then c.E(A.tstReg is64 ra ra)
                else
                    match A.tryEncodeBitmask is64 v with
                    | Some _ -> c.E(A.tstImm is64 ra v)
                    | None ->
                        c.EA(A.movImm is64 X16 v)
                        c.E(A.tstReg is64 ra X16)
        if zero then AC.EQ else AC.NE
    | CFloat(f, p, a, b) ->
        c.E(A.fcmp (p = Double) (fpr a) (fpr b))
        fcmpCode f
    | CAddOverflows(w, dst, a, b)
    | CSubOverflows(w, dst, a, b) as k ->
        let is64 = is64of w
        let isSub = match k with CSubOverflows _ -> true | _ -> false
        let rd = gp dst
        let ra = gp a
        match b with
        | Imm i ->
            let i = truncImm is64 i
            let neg = i < 0L
            let mag = if neg then -i else i
            if i > -4096L && i < 4096L then
                // a + (-m) and a - m overflow identically (the mathematical result is the same).
                if isSub <> neg then c.E(A.subsImm is64 rd ra (int mag)) else c.E(A.addsImm is64 rd ra (int mag))
            else
                c.EA(A.movImm is64 X16 (uint64 i))
                c.E(if isSub then A.subsReg is64 rd ra X16 else A.addsReg is64 rd ra X16)
        | Rg r -> c.E(if isSub then A.subsReg is64 rd ra (gp r) else A.addsReg is64 rd ra (gp r))
        AC.VS
    | CMulOverflows(w, dst, a, b) ->
        let is64 = is64of w
        let ra = gp a
        let rb = operandP c is64 b X17
        if is64 then
            c.E(A.mul true X16 ra rb)
            c.E(A.smulh X17 ra rb)
            c.E(A.subsRegS true R31 X17 X16 A.Shift.ASR 63)   // cmp x17, x16, asr #63
            c.E(A.movReg true (gp dst) X16)
        else
            c.E(A.smull X16 ra rb)
            c.E(A.cmpRegExt true X16 X16 A.Extend.SXTW)
            c.E(A.movReg false (gp dst) X16)
        AC.NE
    | _ -> invalidArg "cond" "unnormalized condition"

/// cbz/cbnz candidate: (branch-if-zero, is64, reg).
let private cbzForm (cond: Cond) =
    match Cond.normalize cond with
    | CTest(z, w, a, Rg b) when a = b && a <> Reg.SP && (w = W32 || w = W64) -> Some(z, (w = W64), phys a)
    | CCmp((Eq | Ne) as k, w, a, Imm i) when a <> Reg.SP && (w = W32 || w = W64) && truncImm (w = W64) i = 0L ->
        Some((k = Eq), (w = W64), phys a)
    | _ -> None

/// tbz/tbnz candidate: (branch-if-zero, reg, bitIndex) when testing a single power-of-2 bit!
let private tbzForm (cond: Cond) =
    match Cond.normalize cond with
    | CTest(z, w, a, Imm i) when a <> Reg.SP ->
        let bits = Width.bits w
        let mask = if bits = 64 then uint64 i else uint64 i &&& ((1UL <<< bits) - 1UL)
        if mask <> 0UL && (mask &&& (mask - 1UL)) = 0UL then
            let mutable b = 0
            let mutable v = mask
            while (v &&& 1UL) = 0UL do
                v <- v >>> 1
                b <- b + 1
            if b < bits then Some(z, phys a, b) else None
        else None
    | _ -> None

// ---- reaches ----

let private tinyLim = 1L <<< 15    // imm14 * 4 (TBZ/TBNZ ±32 KiB)
let private shortLim = 1L <<< 20   // imm19 * 4
let private longLim = 1L <<< 27    // imm26 * 4
let private adrLim = 1L <<< 20     // imm21

let private reaches (kind: SiteKind) (off: int64) =
    match kind with
    | Imm64 -> true
    | AddressOf -> off >= -adrLim && off < adrLim
    | TinyBranch -> off &&& 3L = 0L && off >= -tinyLim && off < tinyLim
    | ShortBranch -> off &&& 3L = 0L && off >= -shortLim && off < shortLim
    | LongBranch -> off &&& 3L = 0L && off >= -longLim && off < longLim

let private pushBytes (n: int) = (n * 8 + 15) / 16 * 16

let private single (w: uint32) = A.word w

/// Push words (registers or immediates): ops.[k] at [SP + 8(n-1-k)], padded
/// to 16 bytes above. Immediates go through x16/x17 (zero = xzr); a pushed SP
/// is its value before the push (via x14). One SP update in total.
let private pushCore (c: Code) (ops: Operand list) =
    let n = List.length ops
    if n > 0 then
        let size = pushBytes n
        if ops |> List.contains (Rg Reg.SP) then c.E(A.movSp X14 R31)
        // slot j (at [sp + 8j]) holds ops.[n-1-j]
        let rs = ops |> List.rev |> Array.ofList
        let reg j tmp =
            match rs.[j] with
            | Rg r when r = Reg.SP -> X14
            | Rg r -> phys r
            | Imm 0L -> R31
            | Imm i ->
                c.EA(A.movImm true tmp (uint64 i))
                tmp
        let pre = size <= 512
        if not pre then addConst c true R31 R31 (int64 -size) X17
        let mutable j = 0
        while j < n do
            let off = 8 * j
            let ra = reg j X16
            let rb = if j + 1 < n then reg (j + 1) X17 else -1
            if j = 0 && pre then
                if n >= 2 then c.E(A.stpX A.PairMode.Pre ra rb R31 -size)
                else c.E(A.ldstPre A.LdSt.Store 8 ra R31 -size)
            elif rb >= 0 && off <= 504 then c.E(A.stpX A.PairMode.Offset ra rb R31 off)
            else
                c.E(A.strX ra R31 off)
                if rb >= 0 then c.E(A.strX rb R31 (off + 8))
            j <- j + 2

// ============================================================================
// The backend
// ============================================================================

type Arm64Masm() =
    interface IMasm with
        member _.Name = "arm64"

        // ---- moves and immediates ----
        member _.Mov(w, dst, src) =
            let c = Code()
            match w with
            | W64 ->
                if dst = Reg.SP || src = Reg.SP then c.E(A.movSp (phys dst) (phys src))
                elif dst <> src then c.E(A.movReg true (gp dst) (gp src))
            | W32 -> c.E(A.movReg false (gp dst) (gp src))
            | W16 -> c.E(A.uxth (gp dst) (gp src))
            | W8 -> c.E(A.uxtb (gp dst) (gp src))
            c.Bytes

        member _.MovImm(w, dst, imm) =
            let rd = gp dst
            match w with
            | W64 -> A.toBytesArray (A.movImm true rd (uint64 imm))
            | W32 -> A.toBytesArray (A.movImm false rd (uint64 imm))
            | W16 -> A.toBytesArray (A.movImm false rd (uint64 imm &&& 0xFFFFUL))
            | W8 -> A.toBytesArray (A.movImm false rd (uint64 imm &&& 0xFFUL))

        member _.MovImm64Fixed(dst, imm) =
            A.toBytesArray (A.movImm64Fixed (gp dst) imm), { Kind = Imm64; Pos = 0 }

        // ---- memory ----
        member _.Load(w, signed, dst, mem) =
            let c = Code()
            let acc = Width.bytes w
            let op = if signed && w <> W64 then A.LdSt.LoadSx64 else A.LdSt.Load
            let am = address c acc mem
            ldst c op acc (gp dst) am
            c.Bytes

        member _.Store(w, mem, src) =
            let c = Code()
            let acc = Width.bytes w
            let rs = gp src
            let am = address c acc mem
            ldst c A.LdSt.Store acc rs am
            c.Bytes

        member _.StoreImm(w, mem, imm) =
            let c = Code()
            let acc = Width.bytes w
            let mask = if acc = 8 then UInt64.MaxValue else (1UL <<< (8 * acc)) - 1UL
            let v = uint64 imm &&& mask
            let rs =
                if v = 0UL then R31   // xzr
                else
                    c.EA(A.movImm (acc = 8) X15 v)
                    X15
            let am = address c acc mem
            ldst c A.LdSt.Store acc rs am
            c.Bytes

        member _.Lea(dst, mem) =
            let c = Code()
            leaP c (gp dst) mem
            c.Bytes

        member _.AluMem(op, w, mem, b) =
            let c = Code()
            let acc = Width.bytes w
            let bb =
                match b with
                | Rg r -> PR(gp r)
                | Imm i -> PI i
            let am = address c acc mem
            ldst c A.LdSt.Load acc X15 am
            aluP c X14 op (w = W64) X15 X15 bb
            ldst c A.LdSt.Store acc X15 am
            c.Bytes

        // ---- integer arithmetic ----
        member _.Alu(op, w, dst, a, b) =
            let c = Code()
            let is64 = is64of w
            let spForm =
                (dst = Reg.SP || a = Reg.SP)
                && (match b with Rg r -> r <> Reg.SP | _ -> true)
            if spForm then
                if not is64 || (op <> Add && op <> Sub) then
                    invalidArg "dst" "SP is legal only in Add/Sub W64"
                let rd = phys dst
                let rn = phys a
                match b with
                | Imm i -> addConst c true rd rn (if op = Add then i else 0L - i) X16
                | Rg r ->
                    c.E(if op = Add then A.addRegExtSp rd rn (gp r) 0 else A.subRegExtSp rd rn (gp r) 0)
            else
                let bb =
                    match b with
                    | Rg r -> PR(gp r)
                    | Imm i -> PI i
                aluP c X16 op is64 (gp dst) (gp a) bb
            c.Bytes

        member _.Unary(op, w, dst, src) =
            let c = Code()
            let rd = gp dst
            let rn = gp src
            match op with
            | Bswap ->
                match w with
                | W64 -> c.E(A.rev true rd rn)
                | W32 -> c.E(A.rev false rd rn)
                | W16 ->
                    c.E(A.rev16 false rd rn)
                    c.E(A.uxth rd rd)
                | W8 -> c.E(A.uxtb rd rn)
            | _ ->
                let is64 = is64of w
                match op with
                | Neg -> c.E(A.negReg is64 rd rn)
                | Not -> c.E(A.mvnReg is64 rd rn)
                | Clz -> c.E(A.clz is64 rd rn)
                | Ctz ->
                    c.E(A.rbit is64 rd rn)
                    c.E(A.clz is64 rd rd)
                | Popcnt ->
                    c.E(A.fmovToFp is64 V16 rn)
                    c.E(A.cnt8b V16 V16)
                    c.E(A.addv8b V16 V16)
                    c.E(A.fmovFromFp false rd V16)
                | Bswap -> ()
            c.Bytes

        member _.MulHigh(signed, dst, a, b) =
            single (if signed then A.smulh (gp dst) (gp a) (gp b) else A.umulh (gp dst) (gp a) (gp b))

        member _.DivRem(signed, w, quot, rem, a, b) =
            let c = Code()
            let is64 = is64of w
            let ra = gp a
            let rb = gp b
            let div rd = c.E(if signed then A.sdiv is64 rd ra rb else A.udiv is64 rd ra rb)
            match quot, rem with
            | ValueSome q, ValueSome r when q = r -> invalidArg "rem" "quot and rem must differ"
            | ValueSome q, ValueNone -> div (gp q)
            | _, ValueSome r ->
                div X16
                c.E(A.msub is64 (gp r) X16 rb ra)
                match quot with
                | ValueSome q -> c.E(A.movReg is64 (gp q) X16)
                | ValueNone -> ()
            | ValueNone, ValueNone -> ()
            c.Bytes

        member _.Extend(signed, from, dst, src) =
            let rd = gp dst
            let rn = gp src
            single (
                match signed, from with
                | true, W8 -> A.sxtb true rd rn
                | true, W16 -> A.sxth true rd rn
                | true, W32 -> A.sxtw rd rn
                | false, W8 -> A.uxtb rd rn
                | false, W16 -> A.uxth rd rn
                | false, W32 -> A.uxtw rd rn
                | _, W64 -> A.movReg true rd rn)

        // ---- multi-limb carry-chain arithmetic ----
        member _.AddFlags(w, dst, a, b) =
            let c = Code()
            let is64 = is64of w
            let rd = gp dst
            let ra = gp a
            match b with
            | Rg r -> c.E(A.addsReg is64 rd ra (gp r))
            | Imm i ->
                let v = truncImm is64 i
                if v >= 0L && v <= 4095L then c.E(A.addsImm is64 rd ra (int v))
                else
                    c.EA(A.movImm is64 X16 (uint64 v))
                    c.E(A.addsReg is64 rd ra X16)
            c.Bytes

        member _.SubFlags(w, dst, a, b) =
            let c = Code()
            let is64 = is64of w
            let rd = gp dst
            let ra = gp a
            match b with
            | Rg r -> c.E(A.subsReg is64 rd ra (gp r))
            | Imm i ->
                let v = truncImm is64 i
                if v >= 0L && v <= 4095L then c.E(A.subsImm is64 rd ra (int v))
                else
                    c.EA(A.movImm is64 X16 (uint64 v))
                    c.E(A.subsReg is64 rd ra X16)
            c.Bytes

        member _.Adc(w, dst, a, b) =
            let c = Code()
            let is64 = is64of w
            let rd = gp dst
            let ra = gp a
            match b with
            | Rg r -> c.E(A.adcs is64 rd ra (gp r))
            | Imm i ->
                c.EA(A.movImm is64 X16 (uint64 (truncImm is64 i)))
                c.E(A.adcs is64 rd ra X16)
            c.Bytes

        member _.Sbb(w, dst, a, b) =
            let c = Code()
            let is64 = is64of w
            let rd = gp dst
            let ra = gp a
            match b with
            | Rg r -> c.E(A.sbcs is64 rd ra (gp r))
            | Imm i ->
                c.EA(A.movImm is64 X16 (uint64 (truncImm is64 i)))
                c.E(A.sbcs is64 rd ra X16)
            c.Bytes

        member _.CarryToReg(dst) = single (A.cset true (gp dst) AC.HS)
        member _.BorrowToReg(dst) = single (A.cset true (gp dst) AC.LO)

        // ---- 128-bit SIMD vectors (NEON) ----
        member _.VMov(dst, src) =
            if dst = src then [||]
            else single (A.movV16 (vpr dst) (vpr src))

        member _.VLoad(dst, mem) =
            let c = Code()
            let am = address c 16 mem
            fldst c true 16 (vpr dst) am
            c.Bytes

        member _.VStore(mem, src) =
            let c = Code()
            let am = address c 16 mem
            fldst c false 16 (vpr src) am
            c.Bytes

        member _.VXor(dst, a, b) = single (A.veor16b (vpr dst) (vpr a) (vpr b))
        member _.VAnd(dst, a, b) = single (A.vand16b (vpr dst) (vpr a) (vpr b))
        member _.VOr(dst, a, b) = single (A.vorr16b (vpr dst) (vpr a) (vpr b))
        member _.VAdd32(dst, a, b) = single (A.vadd4s (vpr dst) (vpr a) (vpr b))
        member _.VAdd64(dst, a, b) = single (A.vadd2d (vpr dst) (vpr a) (vpr b))
        member _.VSub32(dst, a, b) = single (A.vsub4s (vpr dst) (vpr a) (vpr b))
        member _.VSub64(dst, a, b) = single (A.vsub2d (vpr dst) (vpr a) (vpr b))

        member _.VShl(lane, dst, src, count) =
            if count < 0 then invalidArg "count" (sprintf "Arm64Masm vector shift count must be non-negative: %d" count)
            let vd = vpr dst
            let vn = vpr src
            let laneBits = match lane with V16x8 -> 16 | V32x4 -> 32 | V64x2 -> 64
            if count >= laneBits then single (A.veor16b vd vd vd)
            elif count = 0 then (if dst = src then [||] else single (A.movV16 vd vn))
            else
                single (
                    match lane with
                    | V16x8 -> A.vshl8h vd vn count
                    | V32x4 -> A.vshl4s vd vn count
                    | V64x2 -> A.vshl2d vd vn count)

        member _.VShr(lane, dst, src, count) =
            if count < 0 then invalidArg "count" (sprintf "Arm64Masm vector shift count must be non-negative: %d" count)
            let vd = vpr dst
            let vn = vpr src
            let laneBits = match lane with V16x8 -> 16 | V32x4 -> 32 | V64x2 -> 64
            if count >= laneBits then single (A.veor16b vd vd vd)
            elif count = 0 then (if dst = src then [||] else single (A.movV16 vd vn))
            else
                single (
                    match lane with
                    | V16x8 -> A.vushr8h vd vn count
                    | V32x4 -> A.vushr4s vd vn count
                    | V64x2 -> A.vushr2d vd vn count)

        member _.VRotl32(dst, src, count) =
            let c = count &&& 31
            let vd = vpr dst
            let vn = vpr src
            if c = 0 then
                if dst = src then [||] else single (A.movV16 vd vn)
            else
                A.toBytesArray [| A.vshl4s V16 vn c; A.vushr4s vd vn (32 - c); A.vorr16b vd vd V16 |]

        // ---- conditions ----
        member _.SetCond(cond, dst) =
            let c = Code()
            let cc = emitFlags c cond
            c.E(A.cset true (gp dst) cc)
            c.Bytes

        member _.Select(cond, w, dst, ifTrue, ifFalse) =
            let c = Code()
            let cc = emitFlags c cond
            c.E(A.csel (w = W64) (gp dst) (gp ifTrue) (gp ifFalse) cc)
            c.Bytes

        // ---- floating point ----
        member _.FMov(p, dst, src) = single (A.fmovReg (p = Double) (fpr dst) (fpr src))

        member _.FLoad(p, dst, mem) =
            let c = Code()
            let acc = if p = Double then 8 else 4
            let am = address c acc mem
            fldst c true acc (fpr dst) am
            c.Bytes

        member _.FStore(p, mem, src) =
            let c = Code()
            let acc = if p = Double then 8 else 4
            let am = address c acc mem
            fldst c false acc (fpr src) am
            c.Bytes

        member _.FBin(op, p, dst, a, b) =
            let d = p = Double
            let f =
                match op with
                | FAdd -> A.fadd
                | FSub -> A.fsub
                | FMul -> A.fmul
                | FDiv -> A.fdiv
                | FMin -> A.fmin
                | FMax -> A.fmax
            single (f d (fpr dst) (fpr a) (fpr b))

        member _.FUnary(op, p, dst, src) =
            let d = p = Double
            let f =
                match op with
                | FNeg -> A.fneg
                | FAbs -> A.fabs
                | FSqrt -> A.fsqrt
                | FRoundNearestEven -> A.frintn
                | FFloor -> A.frintm
                | FCeil -> A.frintp
                | FTrunc -> A.frintz
            single (f d (fpr dst) (fpr src))

        member _.FConvert(toPrec, dst, src) =
            single (
                match toPrec with
                | Double -> A.fcvtStoD (fpr dst) (fpr src)
                | Single -> A.fcvtDtoS (fpr dst) (fpr src))

        member _.IntToFloat(signed, w, p, dst, src) =
            let c = Code()
            let d = p = Double
            let rn = gp src
            let rn, x =
                match w with
                | W64 -> rn, true
                | W32 -> rn, false
                | W16 ->
                    c.E(if signed then A.sxth false X16 rn else A.uxth X16 rn)
                    X16, false
                | W8 ->
                    c.E(if signed then A.sxtb false X16 rn else A.uxtb X16 rn)
                    X16, false
            c.E(if signed then A.scvtf x d (fpr dst) rn else A.ucvtf x d (fpr dst) rn)
            c.Bytes

        member _.FloatToInt(mode, signed, w, p, dst, src) =
            let c = Code()
            let d = p = Double
            let vn = fpr src
            let rd = gp dst
            match mode, signed, w with
            | Saturate, true, W64 -> c.E(A.fcvtzs true d rd vn)
            | Saturate, true, W32 -> c.E(A.fcvtzs false d rd vn)
            | Saturate, false, W64 -> c.E(A.fcvtzu true d rd vn)
            | Saturate, false, W32 -> c.E(A.fcvtzu false d rd vn)
            | MinOnInvalid, true, W64 ->
                c.E(A.fcvtzs true d X16 vn)
                c.E(A.cmnImm true X16 1)                       // V iff saturated to INT64_MAX
                c.E(A.fccmp d vn vn A.Nzcv.V AC.VC)            // V iff also NaN
                c.E(A.movz true X17 0x8000 3)
                c.E(A.csel true rd X17 X16 AC.VS)
            | MinOnInvalid, true, W32 ->
                c.E(A.fcvtzs true d X16 vn)
                c.E(A.cmpRegExt true X16 X16 A.Extend.SXTW)    // EQ iff fits int32
                c.E(A.fccmp d vn vn 0 AC.EQ)                   // EQ iff also ordered
                c.E(A.movz false X17 0x8000 1)
                c.E(A.csel false rd X16 X17 AC.EQ)
            | MinOnInvalid, false, W32 ->
                c.E(A.fcvtzs true d X16 vn)
                c.E(A.subsRegS true R31 R31 X16 A.Shift.LSR 32) // EQ iff 0 <= x16 < 2^32
                c.E(A.fccmp d vn vn 0 AC.EQ)
                c.E(A.movz false X17 0x8000 1)
                c.E(A.csel false rd X16 X17 AC.EQ)
            | MinOnInvalid, false, W64 ->
                c.E(A.fcvtzu true d X16 vn)
                c.E(A.fcvtzs true d X17 vn)                    // negative iff value <= -1
                c.E(A.cmnImm true X16 1)                       // EQ iff saturated high
                c.E(A.ccmpImm true X17 0 A.Nzcv.N AC.NE)       // GE iff not saturated and x17 >= 0
                c.E(A.fccmp d vn vn A.Nzcv.N AC.GE)            // GE iff also ordered
                c.E(A.movz true X17 0x8000 3)
                c.E(A.csel true rd X16 X17 AC.GE)
            | _, _, _ -> invalidArg "w" (sprintf "FloatToInt width W%d" (Width.bits w))
            c.Bytes

        member _.FBitsToReg(p, dst, src) = single (A.fmovFromFp (p = Double) (gp dst) (fpr src))
        member _.RegToFBits(p, dst, src) = single (A.fmovToFp (p = Double) (fpr dst) (gp src))

        // ---- atomics ----
        member _.AtomicLoad(w, dst, mem) =
            let c = Code()
            let rn = eaReg c mem
            c.E(A.ldar (Width.bytes w) (gp dst) rn)
            c.Bytes

        member _.AtomicStore(w, mem, src) =
            let c = Code()
            let rn = eaReg c mem
            c.E(A.stlr (Width.bytes w) (gp src) rn)
            c.Bytes

        member _.AtomicRmw(op, w, old, mem, src) =
            let c = Code()
            let acc = Width.bytes w
            let rn = eaReg c mem
            let rs = gp src
            let ro = gp old
            match op with
            | AAdd -> c.E(A.ldaddal acc rs ro rn)
            | ASub ->
                c.E(A.negReg true X15 rs)
                c.E(A.ldaddal acc X15 ro rn)
            | AAnd ->
                c.E(A.mvnReg true X15 rs)
                c.E(A.ldclral acc X15 ro rn)
            | AOr -> c.E(A.ldsetal acc rs ro rn)
            | AXor -> c.E(A.ldeoral acc rs ro rn)
            | AXchg -> c.E(A.swpal acc rs ro rn)
            | ANand | AMax | AMin | AUMax | AUMin ->
                c.E(A.movReg true X14 rn)
                // Copy/extend rs into X17 before the loop so `old = src` aliasing is impossible.
                let isSigned = op = AMax || op = AMin
                match op with
                | ANand -> c.E(A.movReg true X17 rs)
                | _ ->
                    if isSigned then
                        match acc with
                        | 1 -> c.E(A.sxtb true X17 rs)
                        | 2 -> c.E(A.sxth true X17 rs)
                        | 4 -> c.E(A.sxtw X17 rs)
                        | _ -> c.E(A.movReg true X17 rs)
                    else
                        match acc with
                        | 1 -> c.E(A.uxtb X17 rs)
                        | 2 -> c.E(A.uxth X17 rs)
                        | 4 -> c.E(A.movReg false X17 rs)
                        | _ -> c.E(A.movReg true X17 rs)
                let loop = c.Count
                c.E(A.ldaxr acc ro X14)
                match op with
                | ANand ->
                    c.E(A.andReg true X15 ro X17)
                    c.E(A.mvnReg true X15 X15)
                | _ ->
                    if isSigned then
                        match acc with
                        | 1 -> c.E(A.sxtb true X15 ro)
                        | 2 -> c.E(A.sxth true X15 ro)
                        | 4 -> c.E(A.sxtw X15 ro)
                        | _ -> c.E(A.movReg true X15 ro)
                    else
                        match acc with
                        | 1 -> c.E(A.uxtb X15 ro)
                        | 2 -> c.E(A.uxth X15 ro)
                        | 4 -> c.E(A.movReg false X15 ro)
                        | _ -> c.E(A.movReg true X15 ro)
                    c.E(A.cmpReg true X15 X17)
                    let cond =
                        match op with
                        | AMax -> AC.GT
                        | AMin -> AC.LT
                        | AUMax -> AC.HI
                        | _ -> AC.LO
                    c.E(A.csel true X15 X15 X17 cond)
                c.E(A.stlxr acc X16 X15 X14)
                c.E(A.cbnz false X16 ((loop - c.Count) * 4))
            c.Bytes

        member _.CompareExchange(w, old, mem, expected, desired) =
            let c = Code()
            let acc = Width.bytes w
            let rn = eaReg c mem
            c.E(A.movReg true X15 (gp expected))
            c.E(A.casal acc X15 (gp desired) rn)
            c.E(A.movReg true (gp old) X15)
            c.Bytes

        member _.Fence() = single (A.dmbIsh ())

        // ---- stack and frames ----
        member _.PushOps(ops) =
            let c = Code()
            pushCore c ops
            c.Bytes

        member _.Push(regs) =
            let c = Code()
            pushCore c (regs |> List.map Rg)
            c.Bytes

        member _.Pop(regs) =
            let c = Code()
            let n = List.length regs
            if n > 0 then
                if regs |> List.contains Reg.SP then invalidArg "regs" "cannot pop into SP"
                let size = pushBytes n
                let rs = regs |> List.rev |> List.map phys |> Array.ofList
                let pairOk j = j + 1 < n && rs.[j] <> rs.[j + 1]
                // all slots except the first pair, then the first pair with SP writeback
                let mutable j = 2
                while j < n do
                    let off = 8 * j
                    if pairOk j && off + 8 <= 504 then c.E(A.ldpX A.PairMode.Offset rs.[j] rs.[j + 1] R31 off)
                    else
                        c.E(A.ldrX rs.[j] R31 off)
                        if j + 1 < n then c.E(A.ldrX rs.[j + 1] R31 (off + 8))
                    j <- j + 2
                if n = 1 then
                    c.E(A.ldstPost A.LdSt.Load 8 rs.[0] R31 size)   // size = 16
                elif pairOk 0 && size <= 504 then
                    c.E(A.ldpX A.PairMode.Post rs.[0] rs.[1] R31 size)
                else
                    c.E(A.ldrX rs.[0] R31 0)
                    c.E(A.ldrX rs.[1] R31 8)
                    addConst c true R31 R31 (int64 size) X17
            c.Bytes

        member _.AdjustSp(delta) =
            if delta % 16 <> 0 then invalidArg "delta" (sprintf "AdjustSp %d: not a multiple of 16" delta)
            let c = Code()
            addConst c true R31 R31 (int64 delta) X16
            c.Bytes

        member _.AlignSp() = [||]

        member _.EnterFrame() =
            A.toBytesArray [| A.stpX A.PairMode.Pre A.Regs.FP A.Regs.LR R31 -16; A.movSp A.Regs.FP R31 |]

        member _.LeaveFrame() =
            A.toBytesArray [| A.movSp R31 A.Regs.FP; A.ldpX A.PairMode.Post A.Regs.FP A.Regs.LR R31 16 |]

        // ---- control flow ----
        member _.CallReg(target) = single (A.blr (gp target))
        member _.JumpReg(target) = single (A.br (gp target))
        member _.Ret() = single (A.ret ())

        member _.Branch(cond, long) =
            let c = Code()
            match cbzForm cond with
            | Some(z, is64, r) ->
                if long then
                    c.E(if z then A.cbnz is64 r 8 else A.cbz is64 r 8)
                    let pos = c.Count * 4
                    c.E(A.b 0)
                    c.Bytes, { Kind = LongBranch; Pos = pos }
                else
                    let pos = c.Count * 4
                    c.E(if z then A.cbz is64 r 0 else A.cbnz is64 r 0)
                    c.Bytes, { Kind = ShortBranch; Pos = pos }
            | None ->
                match tbzForm cond with
                | Some(z, r, bit) ->
                    if long then
                        c.E(if z then A.tbnz r bit 8 else A.tbz r bit 8)
                        let pos = c.Count * 4
                        c.E(A.b 0)
                        c.Bytes, { Kind = LongBranch; Pos = pos }
                    else
                        let pos = c.Count * 4
                        c.E(if z then A.tbz r bit 0 else A.tbnz r bit 0)
                        c.Bytes, { Kind = TinyBranch; Pos = pos }
                | None ->
                    let cc = emitFlags c cond
                    if long then
                        c.E(A.bcond (A.Cond.invert cc) 8)
                        let pos = c.Count * 4
                        c.E(A.b 0)
                        c.Bytes, { Kind = LongBranch; Pos = pos }
                    else
                        let pos = c.Count * 4
                        c.E(A.bcond cc 0)
                        c.Bytes, { Kind = ShortBranch; Pos = pos }

        member _.Jump(_long) = single (A.b 0), { Kind = LongBranch; Pos = 0 }
        member _.CallRel() = single (A.bl 0), { Kind = LongBranch; Pos = 0 }

        member _.CallAbs() =
            A.toBytesArray (Array.append (A.movImm64Fixed X16 0UL) [| A.blr X16 |]), { Kind = Imm64; Pos = 0 }

        member _.JumpAbs() =
            A.toBytesArray (Array.append (A.movImm64Fixed X16 0UL) [| A.br X16 |]), { Kind = Imm64; Pos = 0 }

        member _.LeaRel(dst) = single (A.adr (gp dst) 0), { Kind = AddressOf; Pos = 0 }

        member _.PatchSite(code, codeOffset, site, siteAddr, targetAddr) =
            let idx = codeOffset + site.Pos
            match site.Kind with
            | Imm64 -> A.patchMovImm64Fixed code idx (uint64 targetAddr)
            | kind ->
                let off = targetAddr - siteAddr
                if not (reaches kind off) then
                    let kindName = match kind with ShortBranch -> "ShortBranch" | TinyBranch -> "TinyBranch" | LongBranch -> "LongBranch" | AddressOf -> "AddressOf" | Imm64 -> "Imm64"
                    invalidArg "targetAddr" (sprintf "Arm64Masm.PatchSite: %s site at 0x%X cannot reach 0x%X (offset %d)" kindName siteAddr targetAddr off)
                A.patchPcRel code idx (int off)

        member _.ReadSite(code, codeOffset, site, siteAddr) =
            let idx = codeOffset + site.Pos
            match site.Kind with
            | Imm64 -> int64 (A.readMovImm64Fixed code idx)
            | _ -> siteAddr + int64 (A.getPcRelOffset (A.readWord code idx))

        member _.SiteReaches(site, siteAddr, targetAddr) = reaches site.Kind (targetAddr - siteAddr)
        member _.ShortReach = int shortLim - 4
        member _.LongReach = longLim - 4L
        member _.LeaReach = adrLim - 1L

        // ---- misc ----
        member _.Trap(code) = single (A.udf code)
        member _.Breakpoint() = single (A.brk 0)

        member _.Nops(bytes) =
            if bytes < 0 || bytes % 4 <> 0 then invalidArg "bytes" (sprintf "Nops %d: not a multiple of 4" bytes)
            A.toBytesArray (Array.create (bytes / 4) (A.nop ()))

        member _.InstrAlign = 4
        member _.SpinHint() = single (A.yieldHint ())
        member _.ReadCycleCounter(dst) = single (A.mrsCntvct (gp dst))

        member _.CopyBytes(dstPtr, srcPtr, count) =
            let pd, ps, pc = gp dstPtr, gp srcPtr, gp count
            A.toBytesArray [|
                A.cmpImm true pc 8                            // 0
                A.bcond AC.LO (6 * 4)                         // 1 -> 7
                A.ldstPost A.LdSt.Load 8 X16 ps 8             // 2
                A.ldstPost A.LdSt.Store 8 X16 pd 8            // 3
                A.subImm true pc pc 8                         // 4
                A.cmpImm true pc 8                            // 5
                A.bcond AC.HS (-4 * 4)                        // 6 -> 2
                A.cbz true pc (5 * 4)                         // 7 -> 12
                A.ldstPost A.LdSt.Load 1 X16 ps 1             // 8
                A.ldstPost A.LdSt.Store 1 X16 pd 1            // 9
                A.subsImm true pc pc 1                        // 10
                A.bcond AC.NE (-3 * 4) |]                     // 11 -> 8

        member _.FillBytes(dstPtr, value, count) =
            let pd, pv, pc = gp dstPtr, gp value, gp count
            A.toBytesArray [|
                A.uxtb X16 pv                                 // 0
                A.orrRegS true X16 X16 X16 A.Shift.LSL 8      // 1
                A.orrRegS true X16 X16 X16 A.Shift.LSL 16     // 2
                A.orrRegS true X16 X16 X16 A.Shift.LSL 32     // 3
                A.cmpImm true pc 8                            // 4
                A.bcond AC.LO (5 * 4)                         // 5 -> 10
                A.ldstPost A.LdSt.Store 8 X16 pd 8            // 6
                A.subImm true pc pc 8                         // 7
                A.cmpImm true pc 8                            // 8
                A.bcond AC.HS (-3 * 4)                        // 9 -> 6
                A.cbz true pc (4 * 4)                         // 10 -> 14
                A.ldstPost A.LdSt.Store 1 X16 pd 1            // 11
                A.subsImm true pc pc 1                        // 12
                A.bcond AC.NE (-2 * 4) |]                     // 13 -> 11

/// Direct ARM64 `BIC dst, otherSrc, invertedSrc` (`dst = otherSrc & ~invertedSrc`).
let bic (w: Width) (dst: Reg) (invertedSrc: Reg) (otherSrc: Reg) : byte[] =
    single (A.bicReg (is64of w) (gp dst) (gp otherSrc) (gp invertedSrc))

/// Direct ARM64 `MADD/MSUB dst, mulA, mulB, acc` (`dst = acc +/- mulA * mulB`).
let maddMsub (isSub: bool) (w: Width) (dst: Reg) (mulA: Reg) (mulB: Reg) (acc: Reg) : byte[] =
    let f = if isSub then A.msub else A.madd
    single (f (is64of w) (gp dst) (gp mulA) (gp mulB) (gp acc))

/// Direct ARM64 shifted-register ALU (`dst = a op (b shift #amt)`).
let shiftedAlu (op: AluOp) (w: Width) (dst: Reg) (a: Reg) (b: Reg) (sh: A.Shift) (amt: int) : byte[] =
    let is64 = is64of w
    let rd, rn, rm = gp dst, gp a, gp b
    single (
        match op with
        | Add -> A.addRegS is64 rd rn rm sh amt
        | Sub -> A.subRegS is64 rd rn rm sh amt
        | And -> A.andRegS is64 rd rn rm sh amt
        | Or  -> A.orrRegS is64 rd rn rm sh amt
        | Xor -> A.eorRegS is64 rd rn rm sh amt
        | _ -> invalidArg "op" "Arm64Masm.shiftedAlu: unsupported op")

let instance = Arm64Masm() :> IMasm

/// Ordered atomic load on ARM64: Relaxed uses plain ldr; Acquire/SeqCst use ldar.
let atomicLoadOrdered (order: MemOrder) (w: Width) (dst: Reg) (mem: Mem) : byte[] =
    match order with
    | Relaxed -> instance.Load(w, false, dst, mem)
    | _ -> instance.AtomicLoad(w, dst, mem)

/// Ordered atomic store on ARM64: Relaxed uses plain str; Release/SeqCst use stlr.
let atomicStoreOrdered (order: MemOrder) (w: Width) (mem: Mem) (src: Reg) : byte[] =
    match order with
    | Relaxed -> instance.Store(w, mem, src)
    | _ -> instance.AtomicStore(w, mem, src)

/// Ordered memory fence on ARM64: Acquire=dmb ishld, Release=dmb ishst, AcqRel/SeqCst=dmb ish.
let fenceOrdered (order: MemOrder) : byte[] =
    match order with
    | Relaxed -> [||]
    | Acquire -> single (A.dmbIshLd ())
    | Release -> single (A.dmbIshSt ())
    | AcqRel | SeqCst -> single (A.dmbIsh ())

/// Ordered ARMv8.0-compatible LL/SC atomic RMW (`ldaxr`/`ldxr` + `stlxr`/`stxr`) supporting
/// all 11 C11 operations across 8/16/32/64-bit widths with exact memory ordering.
let atomicRmwOrdered (order: MemOrder) (op: AtomicOp) (w: Width) (old: Reg) (mem: Mem) (src: Reg) : byte[] =
    let c = Code()
    let acc = Width.bytes w
    let rn = eaReg c mem
    c.E(A.movReg true X14 rn)
    let rs = gp src
    let ro = gp old
    let isAcquire = match order with Acquire | AcqRel | SeqCst -> true | _ -> false
    let isRelease = match order with Release | AcqRel | SeqCst -> true | _ -> false
    let isSigned = op = AMax || op = AMin
    let extInto dst r =
        if isSigned then
            match acc with
            | 1 -> c.E(A.sxtb true dst r)
            | 2 -> c.E(A.sxth true dst r)
            | 4 -> c.E(A.sxtw dst r)
            | _ -> c.E(A.movReg true dst r)
        else
            match acc with
            | 1 -> c.E(A.uxtb dst r)
            | 2 -> c.E(A.uxth dst r)
            | 4 -> c.E(A.movReg false dst r)
            | _ -> c.E(A.movReg true dst r)
    match op with
    | AMax | AMin | AUMax | AUMin -> extInto X17 rs
    | _ -> c.E(A.movReg true X17 rs)
    let loop = c.Count
    c.E(if isAcquire then A.ldaxr acc ro X14 else A.ldxr acc ro X14)
    match op with
    | AAdd -> c.E(A.addReg true X15 ro X17)
    | ASub -> c.E(A.subReg true X15 ro X17)
    | AAnd -> c.E(A.andReg true X15 ro X17)
    | ANand ->
        c.E(A.andReg true X15 ro X17)
        c.E(A.mvnReg true X15 X15)
    | AOr -> c.E(A.orrReg true X15 ro X17)
    | AXor -> c.E(A.eorReg true X15 ro X17)
    | AXchg -> c.E(A.movReg true X15 X17)
    | AMax | AMin | AUMax | AUMin ->
        extInto X15 ro
        c.E(A.cmpReg true X15 X17)
        let cond =
            match op with
            | AMax -> AC.GT
            | AMin -> AC.LT
            | AUMax -> AC.HI
            | _ -> AC.LO
        c.E(A.csel true X15 X15 X17 cond)
    c.E(if isRelease then A.stlxr acc X16 X15 X14 else A.stxr acc X16 X15 X14)
    c.E(A.cbnz false X16 ((loop - c.Count) * 4))
    c.Bytes

/// Ordered ARMv8.0-compatible LL/SC compare-and-exchange (`ldaxr`/`ldxr` + `stlxr`/`stxr` + `clrex`).
/// Always retries spurious LL/SC store-exclusive failures so `old == expected` accurately reflects
/// whether the exchange succeeded (valid for both strong and weak C11/LLVM `cmpxchg`).
let compareExchangeOrdered (order: MemOrder) (_isWeak: bool) (w: Width) (old: Reg) (mem: Mem) (expected: Reg) (desired: Reg) : byte[] =
    let c = Code()
    let acc = Width.bytes w
    let rn = eaReg c mem
    c.E(A.movReg true X14 rn)
    let re = gp expected
    match acc with
    | 1 -> c.E(A.uxtb X17 re)
    | 2 -> c.E(A.uxth X17 re)
    | 4 -> c.E(A.movReg false X17 re)
    | _ -> c.E(A.movReg true X17 re)
    c.E(A.movReg true X15 (gp desired))
    let ro = gp old
    let isAcquire = match order with Acquire | AcqRel | SeqCst -> true | _ -> false
    let isRelease = match order with Release | AcqRel | SeqCst -> true | _ -> false
    let loop = c.Count
    c.E(if isAcquire then A.ldaxr acc ro X14 else A.ldxr acc ro X14)
    c.E(A.cmpReg true ro X17)
    c.E(A.bcond AC.NE (3 * 4))
    c.E(if isRelease then A.stlxr acc X16 X15 X14 else A.stxr acc X16 X15 X14)
    c.E(A.cbnz false X16 ((loop - c.Count) * 4))
    c.E(A.b (2 * 4))
    c.E(A.clrex ())
    c.Bytes

/// Emit ARM64 Local-Exec TLS address materialization:
///   mrs Xd, tpidr_el0
///   add Xd, Xd, #0, lsl #12   ; R_AARCH64_TLSLE_ADD_TPREL_HI12
///   add Xd, Xd, #0            ; R_AARCH64_TLSLE_ADD_TPREL_LO12_NC
let tlsLocalExec (dst: Reg) : byte[] * Site * Site =
    let rd = gp dst
    let bytes =
        A.toBytesArray
            [| A.mrsTpidrEl0 rd
               A.addImm12Shift true rd rd 0
               A.addImm true rd rd 0 |]
    bytes, { Kind = AddressOf; Pos = 4 }, { Kind = AddressOf; Pos = 8 }
