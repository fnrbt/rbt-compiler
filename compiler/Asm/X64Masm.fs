/// x64 backend of IMasm. See docs/BACKENDS.md.
///
/// Self-contained: a small generic x64 encoder (REX / ModRM / SIB / SSE) plus
/// the macro sequences. Encodings follow the forms the emitters used before
/// the backend boundary existed (mov = 89 /r, ALU imm = 83/81, loads with
/// mod00/disp8/disp32, one push per register, Jcc rel8/rel32 ...), so a
/// migrated emitter produces the same bytes.
///
/// x64 has no reserved scratch register: a sequence that needs a temporary
/// saves a non-operand register with push/pop (flags are preserved by
/// push/pop/mov), adjusting SP-based memory operands for the push.
///
/// CPU baseline: x86-64 with LZCNT, BMI1 (tzcnt), POPCNT and SSE4.1 (roundsd/ss).
/// lzcnt/tzcnt would silently execute as bsr/bsf on older CPUs, so the backend
/// refuses to start on an x64 host without them (`checkCpuBaseline`).
///
/// Site conventions (private to this backend):
///   ShortBranch: Pos = the rel8 field (last byte of the sequence); rel = target - (site + 1).
///   LongBranch / AddressOf: Pos = the rel32 field; rel = target - (site + 4).
///   Imm64: the 8-byte little-endian literal is at Pos + 2 (MovImm64Fixed: Pos = 0;
///          CallAbs = `call [rip+2]; jmp +8; dq` with Pos = 6; JumpAbs = `jmp [rip]; dq`, Pos = 4).
module Js.Asm.X64Masm

open System
#if !RBT
open System.Buffers.Binary
#endif
open Js.Asm.Machine
open Js.Asm.BackendInterface

[<Struct; RequireQualifiedAccess>]
type private Rm =
    | R of reg: int
    | M of mem: Mem

/// Byte emitter with internal rel8 labels (sequence-local control flow).
[<AllowNullLiteral>]
type private E() =
    let b = ResizeArray<byte>(32)
    let fixes = ResizeArray<struct (int * int)>()
    let labels = ResizeArray<int>()
#if RBT
    static member Scratch() = E()
#else
    [<ThreadStatic; DefaultValue>]
    static val mutable private scratch: E
    static member Scratch() =
        let s = E.scratch
        if isNull s then
            let n = E()
            E.scratch <- n
            n
        else
            s.Reset()
            s
#endif
    member _.Reset() =
        b.Clear()
        fixes.Clear()
        labels.Clear()
    member _.Pos = b.Count
    member _.Byte(x: int) = b.Add(byte x)
    member _.I16(v: int) = b.Add(byte v); b.Add(byte (v >>> 8))
    member _.I32(v: int) =
        b.Add(byte v); b.Add(byte (v >>> 8)); b.Add(byte (v >>> 16)); b.Add(byte (v >>> 24))
    member e.I64(v: uint64) =
        e.I32(int (uint32 v))
        e.I32(int (uint32 (v >>> 32)))
    member _.Raw(bs: byte[]) = b.AddRange bs
    member _.NewLabel() =
        labels.Add(-1)
        labels.Count - 1
    member _.Bind(l: int) = labels.[l] <- b.Count
    /// Jcc rel8 to an internal label (cc = x64 condition nibble).
    member _.Jcc8(cc: int, l: int) =
        b.Add(byte (0x70 + cc))
        fixes.Add(struct (b.Count, l))
        b.Add 0uy
    member _.Jmp8(l: int) =
        b.Add 0xEBuy
        fixes.Add(struct (b.Count, l))
        b.Add 0uy
    member private _.Resolve() =
        for struct (pos, l) in fixes do
            let target = labels.[l]
            if target < 0 then failwith "X64Masm: unbound internal label"
            let rel = target - (pos + 1)
            if rel < -128 || rel > 127 then failwithf "X64Masm: internal rel8 out of range (%d)" rel
            b.[pos] <- byte (sbyte rel)
    member e.ToArray() =
        e.Resolve()
        b.ToArray()
    member e.AppendTo(buf: Js.Asm.Encoding.CodeBuffer) =
        e.Resolve()
#if RBT
        buf.Emit(b.ToArray())
#else
        buf.EmitSpan(System.Runtime.InteropServices.CollectionsMarshal.AsSpan(b))
#endif

// ============================================================================
// Generic encoder
// ============================================================================

let inline private ri (r: Reg) = int r
let private RAX = Reg.R0
let private RCX = Reg.R1
let private RDX = Reg.R2
let private RSP = Reg.SP
let private RBP = Reg.FP
let private RSI = Reg.R6
let private RDI = Reg.R7

let private fits8 (v: int64) = v >= -128L && v <= 127L
let private fits32 (v: int64) = v >= int64 Int32.MinValue && v <= int64 Int32.MaxValue

let private rex (e: E) (w: bool) (r: bool) (x: bool) (b: bool) (force: bool) =
    if w || r || x || b || force then
        e.Byte(0x40 ||| (if w then 8 else 0) ||| (if r then 4 else 0) ||| (if x then 2 else 0) ||| (if b then 1 else 0))

let private isByteHi (r: int) = r >= 4 && r < 8

/// prefixes; REX (W, byte-register forcing); opcode bytes; ModRM [+SIB+disp].
/// `byteReg`: the reg field names an 8-bit register; `byteRm`: the rm register is 8-bit.
let inline private insBase (e: E) (pfx1: int) (pfx2: int) (w: bool) (byteReg: bool) (byteRm: bool) (op1: int) (op2: int) (op3: int) (opCount: int) (reg: int) (rm: Rm) =
    if pfx1 <> 0 then e.Byte pfx1
    if pfx2 <> 0 then e.Byte pfx2
    match rm with
    | Rm.R r ->
        rex e w (reg >= 8) false (r >= 8) ((byteReg && isByteHi reg) || (byteRm && isByteHi r))
        e.Byte op1
        if opCount >= 2 then e.Byte op2
        if opCount >= 3 then e.Byte op3
        e.Byte(0xC0 ||| ((reg &&& 7) <<< 3) ||| (r &&& 7))
    | Rm.M m ->
        let bse = ri m.Base
        let idx = match m.Index with ValueSome i -> ri i | ValueNone -> -1
        if idx = 4 then invalidArg "mem" "SP cannot be an index register"
        rex e w (reg >= 8) (idx >= 8) (bse >= 8) (byteReg && isByteHi reg)
        e.Byte op1
        if opCount >= 2 then e.Byte op2
        if opCount >= 3 then e.Byte op3
        let d = m.Disp
        let md = if d = 0 && (bse &&& 7) <> 5 then 0 elif fits8 (int64 d) then 1 else 2
        if idx < 0 && (bse &&& 7) <> 4 then
            e.Byte((md <<< 6) ||| ((reg &&& 7) <<< 3) ||| (bse &&& 7))
        else
            e.Byte((md <<< 6) ||| ((reg &&& 7) <<< 3) ||| 4)
            let ss =
                match m.Scale with
                | 1 -> 0 | 2 -> 1 | 4 -> 2 | 8 -> 3
                | s -> invalidArg "mem" (sprintf "scale %d" s)
            let ix = if idx < 0 then 4 else idx &&& 7
            e.Byte((ss <<< 6) ||| (ix <<< 3) ||| (bse &&& 7))
        if md = 1 then e.Byte d elif md = 2 then e.I32 d

let inline private ins1 (e: E) pfx w op1 reg rm = insBase e pfx 0 w false false op1 0 0 1 reg rm
let inline private ins2 (e: E) pfx w op1 op2 reg rm = insBase e pfx 0 w false false op1 op2 0 2 reg rm
let inline private ins3 (e: E) pfx w op1 op2 op3 reg rm = insBase e pfx 0 w false false op1 op2 op3 3 reg rm
let inline private insX1 (e: E) pfx w byteReg byteRm op1 reg rm = insBase e pfx 0 w byteReg byteRm op1 0 0 1 reg rm
let inline private insX2 (e: E) pfx w byteReg byteRm op1 op2 reg rm = insBase e pfx 0 w byteReg byteRm op1 op2 0 2 reg rm
let inline private insX1P2 (e: E) pfx1 pfx2 w byteReg byteRm op1 reg rm = insBase e pfx1 pfx2 w byteReg byteRm op1 0 0 1 reg rm
let inline private insX2P2 (e: E) pfx1 pfx2 w byteReg byteRm op1 op2 reg rm = insBase e pfx1 pfx2 w byteReg byteRm op1 op2 0 2 reg rm

let inline private wpfx (w: Width) = if w = W16 then 0x66 else 0
let private is64 (w: Width) = w = W64

let private push (e: E) (r: Reg) =
    if ri r >= 8 then e.Byte 0x41
    e.Byte(0x50 + (ri r &&& 7))

let private pop (e: E) (r: Reg) =
    if ri r >= 8 then e.Byte 0x41
    e.Byte(0x58 + (ri r &&& 7))

/// mov dst, src (89 /r); W32 zero-extends.
let private movRR (e: E) (w: Width) (dst: Reg) (src: Reg) =
    ins1 e 0 (is64 w) 0x89 (ri src) (Rm.R(ri dst))

let private mov64 e dst src = movRR e W64 dst src

let private movImm (e: E) (w: Width) (dst: Reg) (imm: int64) =
    let d = ri dst
    let b8 (v: uint32) =
        rex e false false false (d >= 8) false
        e.Byte(0xB8 + (d &&& 7))
        e.I32(int v)
    match w with
    | W64 ->
        if imm >= 0L && imm <= 0xFFFFFFFFL then b8 (uint32 imm)
        elif fits32 imm then
            ins1 e 0 true 0xC7 0 (Rm.R d)
            e.I32(int imm)
        else
            rex e true false false (d >= 8) false
            e.Byte(0xB8 + (d &&& 7))
            e.I64(uint64 imm)
    | W32 -> b8 (uint32 imm)
    | W16 -> b8 (uint32 (uint16 imm))
    | W8 -> b8 (uint32 (byte imm))

let private movabs (e: E) (dst: Reg) (imm: uint64) =
    let d = ri dst
    rex e true false false (d >= 8) false
    e.Byte(0xB8 + (d &&& 7))
    e.I64 imm

let private xchgRR (e: E) (a: Reg) (b: Reg) = ins1 e 0 true 0x87 (ri b) (Rm.R(ri a))

/// A register to borrow (push/pop) that is none of `avoid` and not SP.
let private pickTemp (avoid: Reg list) =
    [ Reg.R11; Reg.R10; Reg.R0; Reg.R1; Reg.R2; Reg.R6; Reg.R7; Reg.R8; Reg.R9; Reg.R3; Reg.R12; Reg.R13; Reg.R14; Reg.R15 ]
    |> List.find (fun r -> not (List.contains r avoid))

let private memRegs (m: Mem) =
    match m.Index with
    | ValueSome i -> [ m.Base; i ]
    | ValueNone -> [ m.Base ]

/// The operand after `k` pushes (SP-based addresses move).
let private adj (m: Mem) (k: int) = if m.Base = RSP then { m with Disp = m.Disp + 8 * k } else m

let private aluOpInfo (op: AluOp) =
    match op with
    | Add -> 0x01, 0
    | Or -> 0x09, 1
    | And -> 0x21, 4
    | Sub -> 0x29, 5
    | Xor -> 0x31, 6
    | _ -> invalidArg "op" "not a basic ALU op"

let private aluRR (e: E) (w: Width) (opc: int) (dst: Reg) (src: Reg) =
    ins1 e 0 (is64 w) opc (ri src) (Rm.R(ri dst))

/// op r/m, imm (83 ib or 81 id; W8 80 ib; W16 66 83/81 iw).
let private aluRI (e: E) (w: Width) (ext: int) (rm: Rm) (imm: int64) =
    match w with
    | W8 ->
        insX1 e 0 false false true 0x80 ext rm
        e.Byte(int imm)
    | W16 ->
        let v = int64 (int16 imm)
        if fits8 v then (ins1 e 0x66 false 0x83 ext rm; e.Byte(int v))
        else (ins1 e 0x66 false 0x81 ext rm; e.I16(int v))
    | W32 | W64 ->
        let v = if w = W32 then int64 (int32 imm) else imm
        if fits8 v then (ins1 e 0 (is64 w) 0x83 ext rm; e.Byte(int v))
        else (ins1 e 0 (is64 w) 0x81 ext rm; e.I32(int v))

let private imulRR (e: E) (w: Width) (dst: Reg) (src: Reg) =
    ins2 e 0 (is64 w) 0x0F 0xAF (ri dst) (Rm.R(ri src))

let private checkIntWidth (w: Width) =
    if w <> W32 && w <> W64 then invalidArg "w" (sprintf "integer operations are W32 or W64, not W%d" (Width.bits w))

let private shiftExt (op: AluOp) =
    match op with
    | Rol -> 0 | Ror -> 1 | Shl -> 4 | Shr -> 5 | Sar -> 7
    | _ -> invalidArg "op" "not a shift"

let private shiftCl (e: E) (w: Width) (ext: int) (r: Reg) = ins1 e 0 (is64 w) 0xD3 ext (Rm.R(ri r))

let private noSp (what: string) (rs: Reg list) =
    if List.contains RSP rs then invalidArg "reg" (sprintf "X64Masm.%s: SP is not a legal operand here" what)

/// VEX 3-byte register-register instruction (BMI1 / BMI2: SHLX, SHRX, SARX, RORX, ANDN).
let private vex3RR (e: E) (w64: bool) (mmmmm: int) (pp: int) (vvvv: int) (opc: int) (reg: int) (rm: int) =
    e.Byte 0xC4
    let rBit = if reg >= 8 then 0 else 0x80
    let xBit = 0x40
    let bBit = if rm >= 8 then 0 else 0x20
    e.Byte(rBit ||| xBit ||| bBit ||| (mmmmm &&& 0x1F))
    let wBit = if w64 then 0x80 else 0
    let vBits = ((~~~vvvv) &&& 0xF) <<< 3
    e.Byte(wBit ||| vBits ||| (pp &&& 3))
    e.Byte opc
    e.Byte(0xC0 ||| ((reg &&& 7) <<< 3) ||| (rm &&& 7))

/// dst := a op b. `flags`: the condition flags must be those of the operation
/// itself (CAddOverflows & co.).
let rec private alu (e: E) (flags: bool) (op: AluOp) (w: Width) (dst: Reg) (a: Reg) (b: Operand) =
    checkIntWidth w
    let w64 = is64 w
    let bigImm i = w64 && not (fits32 i)
    match op with
    | Add | Sub | And | Or | Xor ->
        if dst = RSP || a = RSP then
            if not (dst = RSP && a = RSP && (op = Add || op = Sub) && w64) then
                invalidArg "dst" "X64Masm.Alu: SP only as Add/Sub W64 with dst = a = SP"
        let opc, ext = aluOpInfo op
        let commut = op <> Sub
        match b with
        | Rg r ->
            if r = RSP then invalidArg "b" "X64Masm.Alu: SP is not a legal source"
            if dst = a then aluRR e w opc dst r
            elif dst = r then
                if commut then aluRR e w opc dst a
                elif not flags then
                    ins1 e 0 w64 0xF7 3 (Rm.R(ri dst)) // neg
                    aluRR e w 0x01 dst a
                else
                    let t = pickTemp [ dst; a; r ]
                    push e t
                    mov64 e t a
                    aluRR e w opc t r
                    mov64 e dst t
                    pop e t
            elif op = Add && not flags && dst <> a && dst <> RSP && a <> RSP && r <> RSP then
                // Single 3-operand LEA: `lea dst, [a + r]` (1 cycle, 0 extra mov!)
                ins1 e 0 w64 0x8D (ri dst) (Rm.M(Mem.idx a r 1 0))
            else
                movRR e w dst a
                aluRR e w opc dst r
        | Imm i ->
            if not (bigImm i) then
                let v = if w = W32 then int64 (int32 i) else i
                if w64 && not flags && dst <> a && dst <> RSP && a <> RSP
                   && (op = Add || (op = Sub && v <> Int64.MinValue && v <> int64 Int32.MinValue && fits32 (-v))) then
                    // Single 3-operand LEA: `lea dst, [a + disp]` / `lea dst, [a - disp]`
                    let disp = if op = Add then int v else int (-v)
                    ins1 e 0 w64 0x8D (ri dst) (Rm.M(Mem.at a disp))
                else
                    if dst <> a then movRR e w dst a
                    if w = W32 && dst = RAX && not (fits8 v) then
                        // accumulator form (05/0D/25/2D/35 id), as the emitters' aluEaxImm
                        e.Byte(opc + 4)
                        e.I32(int v)
                    else aluRI e w ext (Rm.R(ri dst)) i
            elif dst = RSP then invalidArg "b" "X64Masm.Alu: SP adjustment beyond 32 bits"
            elif dst <> a && commut then
                movabs e dst (uint64 i)
                aluRR e w opc dst a
            elif dst <> a && not flags then
                movabs e dst (uint64 (-i))
                aluRR e w 0x01 dst a
            else
                let t = pickTemp [ dst; a ]
                push e t
                movabs e t (uint64 i)
                if dst <> a then movRR e w dst a
                aluRR e w opc dst t
                pop e t
    | Mul ->
        noSp "Alu" [ dst; a ]
        match b with
        | Rg r ->
            if dst = a then imulRR e w dst r
            elif dst = r then imulRR e w dst a
            else
                movRR e w dst a
                imulRR e w dst r
        | Imm i when not flags && (i = 3L || i = 5L || i = 9L) ->
            // Single 1-cycle LEA: `lea dst, [a + a*2/4/8]` instead of 3-cycle IMUL!
            let scale = int (i - 1L)
            ins1 e 0 w64 0x8D (ri dst) (Rm.M(Mem.idx a a scale 0))
        | Imm i when not (bigImm i) ->
            let v = if w64 then i else int64 (int32 i)
            if fits8 v then
                ins1 e 0 w64 0x6B (ri dst) (Rm.R(ri a))
                e.Byte(int v)
            else
                ins1 e 0 w64 0x69 (ri dst) (Rm.R(ri a))
                e.I32(int v)
        | Imm i ->
            if dst <> a then
                movabs e dst (uint64 i)
                imulRR e w dst a
            else
                let t = pickTemp [ dst; a ]
                push e t
                movabs e t (uint64 i)
                imulRR e w dst t
                pop e t
    | Shl | Shr | Sar | Rol | Ror ->
        noSp "Alu" [ dst; a ]
        let ext = shiftExt op
        match b with
        | Imm i ->
            let bits = Width.bits w
            let c = int (i &&& int64 (bits - 1))
            if c = 0 then
                if dst <> a || w = W32 then movRR e w dst a
            elif op = Shl && c = 1 && dst <> a && not flags then
                // Single 3-operand LEA: `lea dst, [a + a]`
                ins1 e 0 w64 0x8D (ri dst) (Rm.M(Mem.idx a a 1 0))
            elif (op = Ror || op = Rol) && dst <> a && not flags && Js.Asm.Target.x64Bmi2Enabled then
                // BMI2 non-destructive 3-operand `RORX dst, a, #imm8`!
                let rotAmt = if op = Ror then c else (bits - c) &&& (bits - 1)
                vex3RR e w64 3 3 0 0xF0 (ri dst) (ri a)
                e.Byte rotAmt
            else
                if dst <> a then movRR e w dst a
                ins1 e 0 w64 0xC1 ext (Rm.R(ri dst))
                e.Byte c
        | Rg rc ->
            noSp "Alu" [ rc ]
            if (op = Shl || op = Shr || op = Sar) && not flags && Js.Asm.Target.x64Bmi2Enabled then
                // BMI2 3-operand `SHLX`/`SHRX`/`SARX dst, a, rc` — ZERO RCX push/pop!
                let pp = match op with Shl -> 1 | Sar -> 2 | _ -> 3
                vex3RR e w64 2 pp (ri rc) 0xF7 (ri dst) (ri a)
            elif rc = RCX then
                if dst <> RCX then
                    if dst <> a then movRR e w dst a
                    shiftCl e w ext dst
                elif a = RCX then shiftCl e w ext RCX
                else
                    // dst = count = RCX, value elsewhere: shift the value in place, restore it.
                    push e a
                    shiftCl e w ext a
                    mov64 e RCX a
                    pop e a
            elif dst = RCX then
                if a = RCX then
                    xchgRR e RCX rc
                    shiftCl e w ext rc
                    xchgRR e RCX rc
                else
                    push e a
                    mov64 e RCX rc
                    shiftCl e w ext a
                    mov64 e RCX a
                    pop e a
            else
                push e RCX
                if rc = dst then
                    mov64 e RCX rc
                    if a = RCX then ins1 e 0 true 0x8B (ri dst) (Rm.M(Mem.at RSP 0))
                    elif a <> dst then mov64 e dst a
                else
                    if dst <> a then mov64 e dst a
                    mov64 e RCX rc
                shiftCl e w ext dst
                pop e RCX

// ============================================================================
// Conditions
// ============================================================================

[<RequireQualifiedAccess>]
type private CC =
    | Simple of int
    | FEq
    | FNe

let private ccOfCmp (c: Cmp) =
    match c with
    | Eq -> 0x4 | Ne -> 0x5 | Lt -> 0xC | Ge -> 0xD | Le -> 0xE | Gt -> 0xF
    | LtU -> 0x2 | GeU -> 0x3 | LeU -> 0x6 | GtU -> 0x7

let private ucomis (e: E) (p: Prec) (a: FReg) (b: FReg) =
    ins2 e (if p = Double then 0x66 else 0) false 0x0F 0x2E (int a) (Rm.R(int b))

let private cmpOp (e: E) (w: Width) (a: Reg) (b: Operand) =
    match b with
    | Rg r ->
        insX1 e (wpfx w) (is64 w) (w = W8) (w = W8) (if w = W8 then 0x38 else 0x39) (ri r) (Rm.R(ri a))
    | Imm i when w = W64 && not (fits32 i) ->
        let t = pickTemp [ a ]
        push e t
        movabs e t (uint64 i)
        ins1 e 0 true 0x39 (ri t) (Rm.R(ri a))
        pop e t
    | Imm i -> aluRI e w 7 (Rm.R(ri a)) i

let private testOp (e: E) (w: Width) (a: Reg) (b: Operand) =
    match b with
    | Rg r ->
        insX1 e (wpfx w) (is64 w) (w = W8) (w = W8) (if w = W8 then 0x84 else 0x85) (ri r) (Rm.R(ri a))
    | Imm i when w = W64 && not (fits32 i) ->
        let t = pickTemp [ a ]
        push e t
        movabs e t (uint64 i)
        ins1 e 0 true 0x85 (ri t) (Rm.R(ri a))
        pop e t
    | Imm i ->
        match w with
        | W8 ->
            insX1 e 0 false false true 0xF6 0 (Rm.R(ri a))
            e.Byte(int i)
        | W16 ->
            ins1 e 0x66 false 0xF7 0 (Rm.R(ri a))
            e.I16(int i)
        | (W32 | W64) when i >= 0L && i <= 0xFFL ->
            if ri a = 0 then
                e.Byte 0xA8
                e.Byte(int i)
            else
                insX1 e 0 false false true 0xF6 0 (Rm.R(ri a))
                e.Byte(int i)
        | _ ->
            ins1 e 0 (is64 w) 0xF7 0 (Rm.R(ri a))
            e.I32(int i)

/// Emit the flag-setting part of a condition; returns how to consume it.
let private condTest (e: E) (c: Cond) : CC =
    match Cond.normalize c with
    | CCmp(cmp, w, a, b) ->
        cmpOp e w a b
        CC.Simple(ccOfCmp cmp)
    | CCmpMem(cmp, w, a, m) ->
        insX1 e (wpfx w) (is64 w) (w = W8) false (if w = W8 then 0x3A else 0x3B) (ri a) (Rm.M m)
        CC.Simple(ccOfCmp cmp)
    | CMemEq(eq, w, m, n) ->
        aluRI e w 7 (Rm.M m) (int64 n)
        CC.Simple(if eq then 0x4 else 0x5)
    | CTest(z, w, a, b) ->
        testOp e w a b
        CC.Simple(if z then 0x4 else 0x5)
    | CFloat(f, p, a, b) ->
        match f with
        | FEq -> ucomis e p a b; CC.FEq
        | FNe -> ucomis e p a b; CC.FNe
        | FLt -> ucomis e p b a; CC.Simple 0x7
        | FLe -> ucomis e p b a; CC.Simple 0x3
        | FGt -> ucomis e p a b; CC.Simple 0x7
        | FGe -> ucomis e p a b; CC.Simple 0x3
        | FUnordered -> ucomis e p a b; CC.Simple 0xA
        | FOrdered -> ucomis e p a b; CC.Simple 0xB
    | CAddOverflows(w, d, a, b) ->
        alu e true Add w d a b
        CC.Simple 0x0
    | CSubOverflows(w, d, a, b) ->
        alu e true Sub w d a b
        CC.Simple 0x0
    | CMulOverflows(w, d, a, b) ->
        alu e true Mul w d a b
        CC.Simple 0x0
    | _ -> failwith "X64Masm: unnormalized condition"

/// Jump to internal label `l` when the tested condition holds.
let private jumpIf (e: E) (cc: CC) (l: int) =
    match cc with
    | CC.Simple c -> e.Jcc8(c, l)
    | CC.FEq ->
        let skip = e.NewLabel()
        e.Jcc8(0xA, skip)
        e.Jcc8(0x4, l)
        e.Bind skip
    | CC.FNe ->
        e.Jcc8(0xA, l)
        e.Jcc8(0x5, l)

let private jumpIfNot (e: E) (cc: CC) (l: int) =
    match cc with
    | CC.Simple c -> e.Jcc8(c ^^^ 1, l)
    | CC.FEq -> jumpIf e CC.FNe l
    | CC.FNe -> jumpIf e CC.FEq l

let private setcc (e: E) (c: int) (dst: Reg) = insX2 e 0 false false true 0x0F (0x90 + c) 0 (Rm.R(ri dst))

let private movzx8 (e: E) (dst: Reg) (src: Reg) = insX2 e 0 true false true 0x0F 0xB6 (ri dst) (Rm.R(ri src))

// ============================================================================
// Floating point
// ============================================================================

let inline private sse (e: E) (pfx: int) (w: bool) (op: int) (reg: int) (rm: Rm) =
    ins2 e pfx w 0x0F op reg rm

let private scalarPfx (p: Prec) = if p = Double then 0xF2 else 0xF3
let private movaps (e: E) (dst: FReg) (src: FReg) = if dst <> src then sse e 0 false 0x28 (int dst) (Rm.R(int src))

let private fbinOpc (op: FBinOp) =
    match op with
    | FAdd -> 0x58 | FMul -> 0x59 | FSub -> 0x5C | FMin -> 0x5D | FDiv -> 0x5E | FMax -> 0x5F

let private fop (e: E) (p: Prec) (opc: int) (dst: FReg) (src: FReg) = sse e (scalarPfx p) false opc (int dst) (Rm.R(int src))

/// Bitwise packed op: andps/andpd (54), orps/orpd (56), xorps/xorpd (57).
let private fbits (e: E) (p: Prec) (opc: int) (dst: FReg) (src: FReg) =
    sse e (if p = Double then 0x66 else 0) false opc (int dst) (Rm.R(int src))

let private fbin (e: E) (op: FBinOp) (p: Prec) (dst: FReg) (a: FReg) (b: FReg) =
    match op with
    | FAdd | FSub | FMul | FDiv ->
        let opc = fbinOpc op
        let commut = op = FAdd || op = FMul
        if dst = a then fop e p opc dst b
        elif dst = b then
            if commut then fop e p opc dst a
            else
                // dst = b <> a: compute in a borrowed XMM register.
                let t = [ 0 .. 15 ] |> List.find (fun x -> x <> int dst && x <> int a) |> enum<FReg>
                aluRI e W64 5 (Rm.R(ri RSP)) 16L
                sse e 0 false 0x11 (int t) (Rm.M(Mem.at RSP 0)) // movups [rsp], t
                movaps e t a
                fop e p opc t b
                movaps e dst t
                sse e 0 false 0x10 (int t) (Rm.M(Mem.at RSP 0)) // movups t, [rsp]
                aluRI e W64 0 (Rm.R(ri RSP)) 16L
        else
            movaps e dst a
            fop e p opc dst b
    | FMin | FMax ->
        // NaN-propagating, -0 < +0 (minsd/maxsd alone return the second operand
        // for NaN and for ±0 pairs). min/max are symmetric: keep dst <> b.
        let a, b = if dst = b then b, a else a, b
        if a = b then movaps e dst a
        else
            movaps e dst a
            let nan = e.NewLabel()
            let ne = e.NewLabel()
            let fin = e.NewLabel()
            ucomis e p dst b
            e.Jcc8(0xA, nan)
            e.Jcc8(0x5, ne)
            fbits e p (if op = FMin then 0x56 else 0x54) dst b // equal (±0): or => -0 wins; and => +0 wins
            e.Jmp8 fin
            e.Bind nan
            fop e p 0x58 dst b // NaN + x = NaN
            e.Jmp8 fin
            e.Bind ne
            fop e p (fbinOpc op) dst b
            e.Bind fin

let private movqToGpr (e: E) (p: Prec) (dst: Reg) (src: FReg) =
    ins2 e 0x66 (p = Double) 0x0F 0x7E (int src) (Rm.R(ri dst))

let private movqToXmm (e: E) (p: Prec) (dst: FReg) (src: Reg) =
    ins2 e 0x66 (p = Double) 0x0F 0x6E (int dst) (Rm.R(ri src))

let private funary (e: E) (op: FUnaryOp) (p: Prec) (dst: FReg) (src: FReg) =
    let round mode =
        ins3 e 0x66 false 0x0F 0x3A (if p = Double then 0x0B else 0x0A) (int dst) (Rm.R(int src))
        e.Byte mode
    match op with
    | FSqrt -> fop e p 0x51 dst src
    | FRoundNearestEven -> round 0x08
    | FFloor -> round 0x09
    | FCeil -> round 0x0A
    | FTrunc -> round 0x0B
    | FNeg | FAbs ->
        if dst <> src then
            // mask in dst: all ones, then shifted to the sign bit / everything else
            sse e 0x66 false 0x76 (int dst) (Rm.R(int dst)) // pcmpeqd
            let shiftOp = if p = Double then 0x73 else 0x72
            sse e 0x66 false shiftOp (if op = FNeg then 6 else 2) (Rm.R(int dst))
            e.Byte(if p = Double then (if op = FNeg then 63 else 1) else (if op = FNeg then 31 else 1))
            fbits e p (if op = FNeg then 0x57 else 0x54) dst src
        else
            push e RAX
            movqToGpr e p RAX src
            // btc / btr bit 63 (31 for single)
            ins2 e 0 (p = Double) 0x0F 0xBA (if op = FNeg then 7 else 6) (Rm.R(ri RAX))
            e.Byte(if p = Double then 63 else 31)
            movqToXmm e p dst RAX
            pop e RAX

let private cvtsi2 (e: E) (p: Prec) (w64: bool) (dst: FReg) (src: Reg) =
    sse e (scalarPfx p) w64 0x2A (int dst) (Rm.R(ri src))

let private cvtt2si (e: E) (p: Prec) (w64: bool) (dst: Reg) (src: FReg) =
    sse e (scalarPfx p) w64 0x2C (ri dst) (Rm.R(int src))

let private movmsk (e: E) (p: Prec) (dst: Reg) (src: FReg) =
    sse e (if p = Double then 0x66 else 0) false 0x50 (ri dst) (Rm.R(int src))

let private xor32 (e: E) (r: Reg) = aluRR e W32 0x31 r r

/// dst := MIN of 64 bits (xor; bts 63).
let private min64 (e: E) (dst: Reg) =
    xor32 e dst
    ins2 e 0 true 0x0F 0xBA 5 (Rm.R(ri dst))
    e.Byte 63

let private intToFloat (e: E) (signed: bool) (w: Width) (p: Prec) (dst: FReg) (src: Reg) =
    checkIntWidth w
    match signed, w with
    | true, _ -> cvtsi2 e p (w = W64) dst src
    | false, W32 ->
        push e src
        movRR e W32 src src
        cvtsi2 e p true dst src
        pop e src
    | false, _ ->
        let big = e.NewLabel()
        let fin = e.NewLabel()
        let noLow = e.NewLabel()
        ins1 e 0 true 0x85 (ri src) (Rm.R(ri src))
        e.Jcc8(0x8, big) // js
        cvtsi2 e p true dst src
        e.Jmp8 fin
        e.Bind big
        push e src
        ins1 e 0 true 0xC1 5 (Rm.R(ri src)) // shr src, 1
        e.Byte 1
        e.Jcc8(0x3, noLow) // jnc
        aluRI e W64 1 (Rm.R(ri src)) 1L // or src, 1 (sticky bit)
        e.Bind noLow
        cvtsi2 e p true dst src
        fop e p 0x58 dst dst
        pop e src
        e.Bind fin

let private floatToInt (e: E) (mode: TruncMode) (signed: bool) (w: Width) (p: Prec) (dst: Reg) (src: FReg) =
    checkIntWidth w
    match signed, w with
    | true, _ when mode = MinOnInvalid -> cvtt2si e p (w = W64) dst src
    | true, _ ->
        let fin = e.NewLabel()
        let nan = e.NewLabel()
        cvtt2si e p (w = W64) dst src
        aluRI e w 7 (Rm.R(ri dst)) 1L // cmp dst, 1: overflows iff dst = MIN
        e.Jcc8(0x1, fin) // jno
        ucomis e p src src
        e.Jcc8(0xA, nan)
        movmsk e p dst src
        aluRI e W32 4 (Rm.R(ri dst)) 1L // and dst32, 1  (sign)
        aluRI e w 5 (Rm.R(ri dst)) 1L // sub dst, 1     (0 -> -1, 1 -> 0)
        ins2 e 0 (w = W64) 0x0F 0xBA 7 (Rm.R(ri dst)) // btc top bit: MAX / MIN
        e.Byte(Width.bits w - 1)
        e.Jmp8 fin
        e.Bind nan
        xor32 e dst
        e.Bind fin
    | false, W32 ->
        let fin = e.NewLabel()
        let over = e.NewLabel()
        let neg = e.NewLabel()
        cvtt2si e p true dst src
        ins1 e 0 true 0x85 (ri dst) (Rm.R(ri dst))
        e.Jcc8(0x8, neg) // js
        ins1 e 0 true 0xC1 1 (Rm.R(ri dst)) // ror dst, 32
        e.Byte 32
        ins1 e 0 false 0x85 (ri dst) (Rm.R(ri dst)) // test dst32 (= upper half)
        e.Jcc8(0x5, over)
        ins1 e 0 true 0xC1 5 (Rm.R(ri dst)) // shr dst, 32
        e.Byte 32
        e.Jmp8 fin
        e.Bind over
        movImm e W32 dst (if mode = Saturate then 0xFFFFFFFFL else 0x80000000L)
        e.Jmp8 fin
        e.Bind neg
        if mode = Saturate then
            let zero = e.NewLabel()
            movmsk e p dst src
            aluRI e W32 4 (Rm.R(ri dst)) 1L
            e.Jcc8(0x5, zero) // negative -> 0
            ucomis e p src src
            e.Jcc8(0xA, zero) // NaN -> 0
            e.Jmp8 over // +huge
            e.Bind zero
            xor32 e dst
        else
            e.Jmp8 over
        e.Bind fin
    | false, _ ->
        let fin = e.NewLabel()
        let nan = e.NewLabel()
        let big = e.NewLabel()
        let over = e.NewLabel()
        let two63 = Rm.M(Mem.at RSP 0)
        let savedSrc = Rm.M(Mem.at RSP 8)
        if p = Double then movabs e dst 0x43E0000000000000UL else movImm e W32 dst 0x5F000000L
        push e dst // [rsp+8]: scratch for saving src
        push e dst // [rsp+0]: 2^63
        sse e (if p = Double then 0x66 else 0) false 0x2E (int src) two63 // ucomis src, [rsp]
        e.Jcc8(0xA, nan)
        e.Jcc8(0x3, big) // jae: src >= 2^63
        cvtt2si e p true dst src
        ins1 e 0 true 0x85 (ri dst) (Rm.R(ri dst))
        e.Jcc8(0x9, fin) // jns: valid
        e.Jmp8 nan // negative
        e.Bind big
        sse e (scalarPfx p) false 0x11 (int src) savedSrc // save src (subtracting/adding 2^63 loses low mantissa bits if ULP > 2^63)
        sse e (scalarPfx p) false 0x5C (int src) two63 // src -= 2^63
        cvtt2si e p true dst src
        sse e (scalarPfx p) false 0x10 (int src) savedSrc // restore src
        ins1 e 0 true 0x85 (ri dst) (Rm.R(ri dst))
        e.Jcc8(0x8, over)
        ins2 e 0 true 0x0F 0xBA 7 (Rm.R(ri dst)) // btc dst, 63
        e.Byte 63
        e.Jmp8 fin
        e.Bind over
        if mode = Saturate then movImm e W64 dst -1L else min64 e dst
        e.Jmp8 fin
        e.Bind nan
        if mode = Saturate then xor32 e dst else min64 e dst
        e.Bind fin
        aluRI e W64 0 (Rm.R(ri RSP)) 16L

// ============================================================================
// Memory, atomics
// ============================================================================

let private load (e: E) (w: Width) (signed: bool) (dst: Reg) (m: Mem) =
    let rm = Rm.M m
    match w, signed with
    | W64, _ -> ins1 e 0 true 0x8B (ri dst) rm
    | W32, false -> ins1 e 0 false 0x8B (ri dst) rm
    | W32, true -> ins1 e 0 true 0x63 (ri dst) rm
    | W16, s -> ins2 e 0 true 0x0F (if s then 0xBF else 0xB7) (ri dst) rm
    | W8, s -> ins2 e 0 true 0x0F (if s then 0xBE else 0xB6) (ri dst) rm

let private store (e: E) (w: Width) (m: Mem) (src: Reg) =
    match w with
    | W8 -> insX1 e 0 false true false 0x88 (ri src) (Rm.M m)
    | _ -> ins1 e (wpfx w) (is64 w) 0x89 (ri src) (Rm.M m)

let private storeImm (e: E) (w: Width) (m: Mem) (imm: int64) =
    match w with
    | W8 ->
        ins1 e 0 false 0xC6 0 (Rm.M m)
        e.Byte(int imm)
    | W16 ->
        ins1 e 0x66 false 0xC7 0 (Rm.M m)
        e.I16(int imm)
    | W32 ->
        ins1 e 0 false 0xC7 0 (Rm.M m)
        e.I32(int imm)
    | W64 when fits32 imm ->
        ins1 e 0 true 0xC7 0 (Rm.M m)
        e.I32(int imm)
    | W64 ->
        let t = pickTemp (memRegs m)
        push e t
        movabs e t (uint64 imm)
        store e W64 (adj m 1) t
        pop e t

/// Zero-extend the low `w` bits of r in place (W8/W16/W32).
let private zext (e: E) (w: Width) (r: Reg) =
    match w with
    | W8 -> insX2 e 0 false false true 0x0F 0xB6 (ri r) (Rm.R(ri r))
    | W16 -> ins2 e 0 false 0x0F 0xB7 (ri r) (Rm.R(ri r))
    | W32 -> movRR e W32 r r
    | W64 -> ()

/// Memory-register op of width w with optional lock prefix; opcode for W8 / wider.
let private memRegOp1 (e: E) (lock: bool) (w: Width) (op8: int) (opW: int) (m: Mem) (reg: Reg) =
    let pfx1 = if lock then 0xF0 else 0
    let pfx2 = wpfx w
    insX1P2 e pfx1 pfx2 (is64 w) (w = W8) false (if w = W8 then op8 else opW) (ri reg) (Rm.M m)

let private memRegOp2 (e: E) (lock: bool) (w: Width) (op8_1: int) (op8_2: int) (opW_1: int) (opW_2: int) (m: Mem) (reg: Reg) =
    let pfx1 = if lock then 0xF0 else 0
    let pfx2 = wpfx w
    if w = W8 then insX2P2 e pfx1 pfx2 false true false op8_1 op8_2 (ri reg) (Rm.M m)
    else insX2P2 e pfx1 pfx2 (is64 w) false false opW_1 opW_2 (ri reg) (Rm.M m)

let private xchgMem e w m r = memRegOp1 e false w 0x86 0x87 m r
let private xaddMem e w m r = memRegOp2 e true w 0x0F 0xC0 0x0F 0xC1 m r
let private cmpxchgMem e w m r = memRegOp2 e true w 0x0F 0xB0 0x0F 0xB1 m r

let private renameMem (f: Reg -> Reg) (m: Mem) =
    { m with Base = f m.Base; Index = (match m.Index with ValueSome i -> ValueSome(f i) | ValueNone -> ValueNone) }

let private atomicRmw (e: E) (op: AtomicOp) (w: Width) (old: Reg) (m: Mem) (src: Reg) =
    if old = src || List.contains old (memRegs m) then
        invalidArg "old" "X64Masm.AtomicRmw: old may not alias src or the address registers"
    match op with
    | AAdd | ASub | AXchg ->
        mov64 e old src
        if op = ASub then ins1 e 0 true 0xF7 3 (Rm.R(ri old)) // neg
        if op = AXchg then xchgMem e w m old else xaddMem e w m old
        if w = W8 || w = W16 then zext e w old
    | AAnd | ANand | AOr | AXor ->
        // cmpxchg loop with RAX as the working "old" register: swap RAX into
        // `old` (keeping RAX's value there), rename, and swap back at the end.
        let f r = if old <> RAX && r = RAX then old else r
        if old <> RAX then xchgRR e RAX old
        let src' = f src
        let m' = renameMem f m
        let t = pickTemp ([ RAX; old; src' ] @ memRegs m')
        push e t
        let m'' = adj m' 1
        load e w false RAX m''
        let loop = e.NewLabel()
        e.Bind loop
        mov64 e t RAX
        let opc = match op with AAnd | ANand -> 0x21 | AOr -> 0x09 | _ -> 0x31
        aluRR e (if w = W64 then W64 else W32) opc t src'
        if op = ANand then
            ins1 e 0 (w = W64) 0xF7 2 (Rm.R(ri t)) // not t
        cmpxchgMem e w m'' t
        e.Jcc8(0x5, loop)
        pop e t
        if w = W8 || w = W16 then zext e w RAX
        if old <> RAX then xchgRR e RAX old
    | AMax | AMin | AUMax | AUMin ->
        let isSigned = op = AMax || op = AMin
        let f r = if old <> RAX && r = RAX then old else r
        if old <> RAX then xchgRR e RAX old
        let src' = f src
        let m' = renameMem f m
        let t = pickTemp ([ RAX; old; src' ] @ memRegs m')
        let t2 = pickTemp ([ RAX; old; src'; t ] @ memRegs m')
        push e t
        push e t2
        let m'' = adj m' 2
        load e w false RAX m''
        let loop = e.NewLabel()
        e.Bind loop
        let extInto dst s =
            if isSigned then
                match w with
                | W8 -> insX2 e 0 true false true 0x0F 0xBE (ri dst) (Rm.R(ri s))
                | W16 -> ins2 e 0 true 0x0F 0xBF (ri dst) (Rm.R(ri s))
                | W32 -> ins1 e 0 true 0x63 (ri dst) (Rm.R(ri s))
                | W64 -> if dst <> s then mov64 e dst s
            else
                if dst <> s then mov64 e dst s
                zext e w dst
        extInto t RAX
        extInto t2 src'
        // cmp t, t2 (64-bit)
        ins1 e 0 true 0x39 (ri t2) (Rm.R(ri t))
        // cmovcc t, t2: replace t with t2 when t2 wins
        let cc =
            match op with
            | AMax -> 0xC   // jl: old < src -> src wins
            | AMin -> 0xF   // jg: old > src -> src wins
            | AUMax -> 0x2  // jb: old <_u src -> src wins
            | _ -> 0x7      // ja: old >_u src -> src wins
        ins2 e 0 true 0x0F (0x40 + cc) (ri t) (Rm.R(ri t2))
        cmpxchgMem e w m'' t
        e.Jcc8(0x5, loop)
        pop e t2
        pop e t
        if w = W8 || w = W16 then zext e w RAX
        if old <> RAX then xchgRR e RAX old

let private compareExchange (e: E) (w: Width) (old: Reg) (m: Mem) (expected: Reg) (desired: Reg) =
    if List.contains old (memRegs m) then
        invalidArg "old" "X64Masm.CompareExchange: old may not alias the address registers"
    let f r =
        if old = RAX then r
        elif r = RAX then old
        elif r = old then RAX
        else r
    if old <> RAX then xchgRR e RAX old
    let exp' = f expected
    let des' = f desired
    let m' = renameMem f m
    let t, des'', m'' =
        if des' = RAX then
            let t = pickTemp ([ RAX; old; exp' ] @ memRegs m')
            push e t
            mov64 e t RAX
            Some t, t, adj m' 1
        else None, des', m'
    if exp' <> RAX then mov64 e RAX exp'
    cmpxchgMem e w m'' des''
    match t with
    | Some t -> pop e t
    | None -> ()
    zext e w RAX
    if old <> RAX then xchgRR e RAX old

/// Parallel move into fixed registers (any aliasing), via the stack.
let private parallelMove (e: E) (moves: (Reg * Reg) list) =
    let needed = moves |> List.filter (fun (t, s) -> t <> s)
    for (_, s) in needed do push e s
    for (t, _) in List.rev needed do pop e t

// ============================================================================
// Sites
// ============================================================================

let private siteIndex (codeOffset: int) (site: Site) = codeOffset + site.Pos

let private relFor (site: Site) (siteAddr: int64) (targetAddr: int64) =
    match site.Kind with
    | ShortBranch | TinyBranch -> targetAddr - (siteAddr + 1L)
    | LongBranch | AddressOf -> targetAddr - (siteAddr + 4L)
    | Imm64 -> 0L

let private reaches (site: Site) (siteAddr: int64) (targetAddr: int64) =
    let rel = relFor site siteAddr targetAddr
    match site.Kind with
    | ShortBranch | TinyBranch -> fits8 rel
    | LongBranch | AddressOf -> fits32 rel
    | Imm64 -> true

// Inline the callback so each instruction doesn't allocate a capture object.
let private mov e w dst src =
    if (dst = RSP || src = RSP) && w <> W64 then invalidArg "w" "X64Masm.Mov: SP moves are W64"
    match w with
    | W64 | W32 -> movRR e w dst src
    | W16 -> ins2 e 0 false 0x0F 0xB7 (ri dst) (Rm.R(ri src))
    | W8 -> insX2 e 0 false false true 0x0F 0xB6 (ri dst) (Rm.R(ri src))

let private lea e dst mem = ins1 e 0 true 0x8D (ri dst) (Rm.M mem)

// Asm can consume a complete sequence before the next instruction reuses E.
let inline private append buf (f: E -> unit) =
    let e = E.Scratch()
    f e
    e.AppendTo buf

let internal emitMov buf w dst src = append buf (fun e -> mov e w dst src)
let internal emitMovImm buf w dst imm = append buf (fun e -> movImm e w dst imm)
let internal emitLoad buf w signed dst mem = append buf (fun e -> load e w signed dst mem)
let internal emitStore buf w mem src = append buf (fun e -> store e w mem src)
let internal emitStoreImm buf w mem imm = append buf (fun e -> storeImm e w mem imm)
let internal emitLea buf dst mem = append buf (fun e -> lea e dst mem)
let internal emitAlu buf op w dst a b = append buf (fun e -> alu e false op w dst a b)

let inline private bytesOf (f: E -> unit) =
    let e = E.Scratch()
    f e
    e.ToArray()

/// BMI1 `ANDN dst, invertedSrc, otherSrc` (`dst = (~invertedSrc) & otherSrc`),
/// with safe baseline x86_64 `mov + not + and` fallback when `Target.x64Bmi1Enabled = false`.
let andn (w: Width) (dst: Reg) (invertedSrc: Reg) (otherSrc: Reg) : byte[] =
    bytesOf (fun e ->
        checkIntWidth w
        noSp "Andn" [ dst; invertedSrc; otherSrc ]
        let w64 = is64 w
        if Js.Asm.Target.x64Bmi1Enabled then
            vex3RR e w64 2 0 (ri invertedSrc) 0xF2 (ri dst) (ri otherSrc)
        else
            if dst = otherSrc && dst <> invertedSrc then
                let t = pickTemp [ dst; invertedSrc ]
                push e t
                movRR e w t invertedSrc
                ins1 e 0 w64 0xF7 2 (Rm.R(ri t)) // not t
                aluRR e w 0x21 dst t             // and dst, t
                pop e t
            else
                if dst <> invertedSrc then movRR e w dst invertedSrc
                ins1 e 0 w64 0xF7 2 (Rm.R(ri dst)) // not dst
                aluRR e w 0x21 dst otherSrc)       // and dst, otherSrc

let inline private withSite (kind: SiteKind) (fieldLen: int) (f: E -> unit) =
    let e = E.Scratch()
    f e
    let bs = e.ToArray()
    bs, { Kind = kind; Pos = bs.Length - fieldLen }

let private jccSite (e: E) (long: bool) (cc: int) =
    if long then
        e.Byte 0x0F
        e.Byte(0x80 + cc)
        e.I32 0
    else
        e.Byte(0x70 + cc)
        e.Byte 0

let private jmpSite (e: E) (long: bool) =
    if long then
        e.Byte 0xE9
        e.I32 0
    else
        e.Byte 0xEB
        e.Byte 0

/// Carry-chain ALU operation (ADD/SUB/ADC/SBB) preserving CF before the
/// arithmetic instruction and leaving CF set by it afterwards.
let private carryAlu (e: E) (opc: int) (ext: int) (commut: bool) (w: Width) (dst: Reg) (a: Reg) (b: Operand) =
    checkIntWidth w
    noSp "CarryAlu" [ dst; a ]
    let w64 = is64 w
    match b with
    | Rg r ->
        noSp "CarryAlu" [ r ]
        if dst = a then aluRR e w opc dst r
        elif dst = r && commut then aluRR e w opc dst a
        elif dst = r then
            let t = pickTemp [ dst; a; r ]
            push e t
            movRR e w t a
            aluRR e w opc t r
            movRR e w dst t
            pop e t
        else
            movRR e w dst a
            aluRR e w opc dst r
    | Imm i ->
        if not (w64 && not (fits32 i)) then
            if dst <> a then movRR e w dst a
            aluRI e w ext (Rm.R(ri dst)) i
        else
            let t = pickTemp [ dst; a ]
            push e t
            movabs e t (uint64 i)
            if dst <> a then movRR e w dst a
            aluRR e w opc dst t
            pop e t

/// 128-bit SSE2 vector helpers (VReg 0..15 -> XMM0..XMM15).
let private movdqa (e: E) (dst: VReg) (src: VReg) =
    if dst <> src then sse e 0x66 false 0x6F (int dst) (Rm.R(int src))

let private vbinCommut (e: E) (opc: int) (dst: VReg) (a: VReg) (b: VReg) =
    if dst = a then sse e 0x66 false opc (int dst) (Rm.R(int b))
    elif dst = b then sse e 0x66 false opc (int dst) (Rm.R(int a))
    else
        movdqa e dst a
        sse e 0x66 false opc (int dst) (Rm.R(int b))

let private vbinNonCommut (e: E) (opc: int) (dst: VReg) (a: VReg) (b: VReg) =
    if dst = a then sse e 0x66 false opc (int dst) (Rm.R(int b))
    elif dst = b then
        let t = [ 0 .. 15 ] |> List.find (fun x -> x <> int dst && x <> int a) |> enum<VReg>
        aluRI e W64 5 (Rm.R(ri RSP)) 16L
        sse e 0xF3 false 0x7F (int t) (Rm.M(Mem.at RSP 0)) // movdqu [rsp], t
        movdqa e t a
        sse e 0x66 false opc (int t) (Rm.R(int b))
        movdqa e dst t
        sse e 0xF3 false 0x6F (int t) (Rm.M(Mem.at RSP 0)) // movdqu t, [rsp]
        aluRI e W64 0 (Rm.R(ri RSP)) 16L
    else
        movdqa e dst a
        sse e 0x66 false opc (int dst) (Rm.R(int b))

let private vshift (e: E) (ext: int) (lane: VLane) (dst: VReg) (src: VReg) (count: int) =
    if count < 0 then invalidArg "count" (sprintf "X64Masm vector shift count must be non-negative: %d" count)
    let laneBits, opc =
        match lane with
        | V16x8 -> 16, 0x71
        | V32x4 -> 32, 0x72
        | V64x2 -> 64, 0x73
    if count >= laneBits then
        sse e 0x66 false 0xEF (int dst) (Rm.R(int dst)) // pxor dst, dst
    else
        movdqa e dst src
        if count > 0 then
            sse e 0x66 false opc ext (Rm.R(int dst))
            e.Byte count

let private vrotl32 (e: E) (dst: VReg) (src: VReg) (count: int) =
    let c = count &&& 31
    if c = 0 then movdqa e dst src
    else
        let t = [ 0 .. 15 ] |> List.find (fun x -> x <> int dst && x <> int src) |> enum<VReg>
        aluRI e W64 5 (Rm.R(ri RSP)) 16L
        sse e 0xF3 false 0x7F (int t) (Rm.M(Mem.at RSP 0)) // movdqu [rsp], t
        movdqa e t src
        movdqa e dst src
        sse e 0x66 false 0x72 6 (Rm.R(int dst)) // pslld dst, c
        e.Byte c
        sse e 0x66 false 0x72 2 (Rm.R(int t))   // psrld t, 32-c
        e.Byte(32 - c)
        sse e 0x66 false 0xEB (int dst) (Rm.R(int t)) // por dst, t
        sse e 0xF3 false 0x6F (int t) (Rm.M(Mem.at RSP 0)) // movdqu t, [rsp]
        aluRI e W64 0 (Rm.R(ri RSP)) 16L

/// Throws when the host is x64 but lacks the instructions this backend emits.
let private checkCpuBaseline =
#if RBT
    ()
#else
    lazy
        (if not (Js.Asm.Target.hasExternalRuntime ()) && Js.Asm.Target.host = Js.Asm.Target.X64 then
            let missing =
                [ if not System.Runtime.Intrinsics.X86.Lzcnt.IsSupported then "LZCNT"
                  if not System.Runtime.Intrinsics.X86.Bmi1.IsSupported then "BMI1"
                  if not System.Runtime.Intrinsics.X86.Popcnt.IsSupported then "POPCNT"
                  if not System.Runtime.Intrinsics.X86.Sse41.IsSupported then "SSE4.1" ]
            if not missing.IsEmpty then
                failwithf "x64 backend requires LZCNT, BMI1, POPCNT, SSE4.1; this CPU lacks %s" (String.concat ", " missing))
#endif

type X64Masm() =
#if !RBT
    do checkCpuBaseline.Force()
#endif
    interface IMasm with
        member _.Name = "x64"

        // ---- moves ----
        member _.Mov(w, dst, src) = bytesOf (fun e -> mov e w dst src)
        member _.MovImm(w, dst, imm) = bytesOf (fun e -> movImm e w dst imm)
        member _.MovImm64Fixed(dst, imm) =
            let bs = bytesOf (fun e -> movabs e dst imm)
            bs, { Kind = Imm64; Pos = 0 }

        // ---- memory ----
        member _.Load(w, signed, dst, mem) = bytesOf (fun e -> load e w signed dst mem)
        member _.Store(w, mem, src) = bytesOf (fun e -> store e w mem src)
        member _.StoreImm(w, mem, imm) = bytesOf (fun e -> storeImm e w mem imm)
        member _.Lea(dst, mem) = bytesOf (fun e -> lea e dst mem)
        member _.AluMem(op, w, mem, b) =
            bytesOf (fun e ->
                let opc, ext = aluOpInfo op
                match b with
                | Rg r -> memRegOp1 e false w (opc - 1) opc mem r
                | Imm i when w = W64 && not (fits32 i) ->
                    let t = pickTemp (memRegs mem)
                    push e t
                    movabs e t (uint64 i)
                    memRegOp1 e false w (opc - 1) opc (adj mem 1) t
                    pop e t
                | Imm i -> aluRI e w ext (Rm.M mem) i)

        // ---- integer arithmetic ----
        member _.Alu(op, w, dst, a, b) = bytesOf (fun e -> alu e false op w dst a b)
        member _.Unary(op, w, dst, src) =
            bytesOf (fun e ->
                noSp "Unary" [ dst; src ]
                let w64 = is64 w
                let bitCount (opc: int) =
                    checkIntWidth w
                    ins2 e 0xF3 w64 0x0F opc (ri dst) (Rm.R(ri src))
                match op with
                | Neg | Not ->
                    checkIntWidth w
                    if dst <> src then movRR e w dst src
                    ins1 e 0 w64 0xF7 (if op = Neg then 3 else 2) (Rm.R(ri dst))
                | Clz ->
                    checkIntWidth w
                    if Js.Asm.Target.x64LzcntEnabled then
                        bitCount 0xBD // lzcnt
                    else
                        // Safe baseline x86_64 fallback: bsr + xor (bits-1), with 0 -> bits
                        let bits = Width.bits w
                        let zeroLbl = e.NewLabel()
                        let doneLbl = e.NewLabel()
                        ins2 e 0 w64 0x0F 0xBD (ri dst) (Rm.R(ri src)) // bsr dst, src (sets ZF=1 iff src==0)
                        e.Jcc8(0x4, zeroLbl) // je zeroLbl
                        aluRI e w 6 (Rm.R(ri dst)) (int64 (bits - 1))  // xor dst, (bits - 1)
                        e.Jmp8 doneLbl
                        e.Bind zeroLbl
                        movImm e w dst (int64 bits)
                        e.Bind doneLbl
                | Ctz ->
                    checkIntWidth w
                    if Js.Asm.Target.x64Bmi1Enabled then
                        bitCount 0xBC // tzcnt
                    else
                        // Safe baseline x86_64 fallback: bsf, with 0 -> bits
                        let bits = Width.bits w
                        let zeroLbl = e.NewLabel()
                        let doneLbl = e.NewLabel()
                        ins2 e 0 w64 0x0F 0xBC (ri dst) (Rm.R(ri src)) // bsf dst, src
                        e.Jcc8(0x4, zeroLbl)
                        e.Jmp8 doneLbl
                        e.Bind zeroLbl
                        movImm e w dst (int64 bits)
                        e.Bind doneLbl
                | Popcnt -> bitCount 0xB8
                | Bswap ->
                    match w with
                    | W64 | W32 ->
                        if dst <> src || w = W32 then movRR e w dst src
                        rex e w64 false false (ri dst >= 8) false
                        e.Byte 0x0F
                        e.Byte(0xC8 + (ri dst &&& 7))
                    | W16 ->
                        movRR e W32 dst src
                        ins1 e 0x66 false 0xC1 0 (Rm.R(ri dst)) // rol dst16, 8
                        e.Byte 8
                        ins2 e 0 false 0x0F 0xB7 (ri dst) (Rm.R(ri dst))
                    | W8 -> insX2 e 0 false false true 0x0F 0xB6 (ri dst) (Rm.R(ri src)))
        member _.MulHigh(signed, dst, a, b) =
            bytesOf (fun e ->
                noSp "MulHigh" [ dst; a; b ]
                let a, b = if b = RAX then b, a else a, b
                let saveRax = dst <> RAX
                let saveRdx = dst <> RDX
                if saveRax then push e RAX
                if saveRdx then push e RDX
                if a <> RAX then mov64 e RAX a
                ins1 e 0 true 0xF7 (if signed then 5 else 4) (Rm.R(ri b))
                if dst <> RDX then mov64 e dst RDX
                if saveRdx then pop e RDX
                if saveRax then pop e RAX)
        member _.DivRem(signed, w, quot, rem, a, b) =
            bytesOf (fun e ->
                checkIntWidth w
                let outs = [ yield! Option.ofValueOption quot |> Option.toList; yield! Option.ofValueOption rem |> Option.toList ]
                noSp "DivRem" (a :: b :: outs)
                (match quot, rem with
                 | ValueSome q, ValueSome r when q = r -> invalidArg "rem" "X64Masm.DivRem: quot and rem must differ"
                 | _ -> ())
                let saveT, d =
                    if b <> RAX && b <> RDX then None, b
                    else
                        let t = pickTemp ([ RAX; RDX; a; b ] @ outs)
                        Some t, t
                match saveT with
                | Some t ->
                    push e t
                    mov64 e t b
                | None -> ()
                let saveRax = not (List.contains RAX outs)
                let saveRdx = not (List.contains RDX outs)
                if saveRax then push e RAX
                if saveRdx then push e RDX
                if a <> RAX then mov64 e RAX a
                if signed then
                    if w = W64 then (e.Byte 0x48; e.Byte 0x99) else e.Byte 0x99 // cqo / cdq
                else xor32 e RDX
                ins1 e 0 (w = W64) 0xF7 (if signed then 7 else 6) (Rm.R(ri d))
                // RAX = quotient, RDX = remainder -> quot, rem
                match quot, rem with
                | ValueSome q, ValueSome r when q = RDX && r = RAX -> xchgRR e RAX RDX
                | ValueSome q, _ when q = RDX ->
                    (match rem with ValueSome r -> mov64 e r RDX | ValueNone -> ())
                    mov64 e RDX RAX
                | _ ->
                    (match quot with ValueSome q when q <> RAX -> mov64 e q RAX | _ -> ())
                    (match rem with ValueSome r when r <> RDX -> mov64 e r RDX | _ -> ())
                if saveRdx then pop e RDX
                if saveRax then pop e RAX
                match saveT with
                | Some t -> pop e t
                | None -> ())
        member _.Extend(signed, from, dst, src) =
            bytesOf (fun e ->
                noSp "Extend" [ dst; src ]
                match from with
                | W8 -> insX2 e 0 true false true 0x0F (if signed then 0xBE else 0xB6) (ri dst) (Rm.R(ri src))
                | W16 -> ins2 e 0 true 0x0F (if signed then 0xBF else 0xB7) (ri dst) (Rm.R(ri src))
                | W32 ->
                    if signed then ins1 e 0 true 0x63 (ri dst) (Rm.R(ri src))
                    else movRR e W32 dst src
                | W64 -> mov64 e dst src)

        // ---- multi-limb carry-chain arithmetic ----
        member _.AddFlags(w, dst, a, b) = bytesOf (fun e -> carryAlu e 0x01 0 true w dst a b)
        member _.SubFlags(w, dst, a, b) = bytesOf (fun e -> carryAlu e 0x29 5 false w dst a b)
        member _.Adc(w, dst, a, b) = bytesOf (fun e -> carryAlu e 0x11 2 true w dst a b)
        member _.Sbb(w, dst, a, b) = bytesOf (fun e -> carryAlu e 0x19 3 false w dst a b)
        member _.CarryToReg(dst) =
            bytesOf (fun e ->
                noSp "CarryToReg" [ dst ]
                setcc e 0x2 dst
                movzx8 e dst dst)
        member _.BorrowToReg(dst) =
            bytesOf (fun e ->
                noSp "BorrowToReg" [ dst ]
                setcc e 0x2 dst
                movzx8 e dst dst)

        // ---- 128-bit SIMD vectors (SSE2) ----
        member _.VMov(dst, src) = bytesOf (fun e -> movdqa e dst src)
        member _.VLoad(dst, mem) = bytesOf (fun e -> sse e 0xF3 false 0x6F (int dst) (Rm.M mem))
        member _.VStore(mem, src) = bytesOf (fun e -> sse e 0xF3 false 0x7F (int src) (Rm.M mem))
        member _.VXor(dst, a, b) = bytesOf (fun e -> vbinCommut e 0xEF dst a b)
        member _.VAnd(dst, a, b) = bytesOf (fun e -> vbinCommut e 0xDB dst a b)
        member _.VOr(dst, a, b) = bytesOf (fun e -> vbinCommut e 0xEB dst a b)
        member _.VAdd32(dst, a, b) = bytesOf (fun e -> vbinCommut e 0xFE dst a b)
        member _.VAdd64(dst, a, b) = bytesOf (fun e -> vbinCommut e 0xD4 dst a b)
        member _.VSub32(dst, a, b) = bytesOf (fun e -> vbinNonCommut e 0xFA dst a b)
        member _.VSub64(dst, a, b) = bytesOf (fun e -> vbinNonCommut e 0xFB dst a b)
        member _.VShl(lane, dst, src, count) = bytesOf (fun e -> vshift e 6 lane dst src count)
        member _.VShr(lane, dst, src, count) = bytesOf (fun e -> vshift e 2 lane dst src count)
        member _.VRotl32(dst, src, count) = bytesOf (fun e -> vrotl32 e dst src count)

        // ---- conditions ----
        member _.SetCond(cond, dst) =
            bytesOf (fun e ->
                match Cond.normalize cond with
                | CFloat _ ->
                    xor32 e dst
                    match condTest e cond with
                    | CC.Simple c -> setcc e c dst
                    | CC.FEq ->
                        let skip = e.NewLabel()
                        e.Jcc8(0xA, skip)
                        setcc e 0x4 dst
                        e.Bind skip
                    | CC.FNe ->
                        let skip = e.NewLabel()
                        setcc e 0x5 dst
                        e.Jcc8(0xB, skip)
                        movImm e W32 dst 1L
                        e.Bind skip
                | _ ->
                    match condTest e cond with
                    | CC.Simple c ->
                        setcc e c dst
                        movzx8 e dst dst
                    | _ -> failwith "unreachable")
        member _.Select(cond, w, dst, ifTrue, ifFalse) =
            bytesOf (fun e ->
                checkIntWidth w
                let cc = condTest e cond
                match cc with
                | CC.Simple c ->
                    let cmov cc' d s = ins2 e 0 (is64 w) 0x0F (0x40 + cc') (ri d) (Rm.R(ri s))
                    if ifTrue = ifFalse then movRR e w dst ifTrue
                    elif dst = ifFalse then cmov c dst ifTrue
                    elif dst = ifTrue then cmov (c ^^^ 1) dst ifFalse
                    else
                        movRR e w dst ifFalse
                        cmov c dst ifTrue
                | _ ->
                    let l = e.NewLabel()
                    if dst = ifTrue then
                        jumpIf e cc l
                        movRR e w dst ifFalse
                        e.Bind l
                        if w = W32 then movRR e W32 dst dst
                    else
                        if dst <> ifFalse then movRR e w dst ifFalse
                        jumpIfNot e cc l
                        movRR e w dst ifTrue
                        e.Bind l
                        if w = W32 && dst = ifFalse then movRR e W32 dst dst)

        // ---- floating point ----
        member _.FMov(p, dst, src) = bytesOf (fun e -> movaps e dst src)
        member _.FLoad(p, dst, mem) = bytesOf (fun e -> sse e (scalarPfx p) false 0x10 (int dst) (Rm.M mem))
        member _.FStore(p, mem, src) = bytesOf (fun e -> sse e (scalarPfx p) false 0x11 (int src) (Rm.M mem))
        member _.FBin(op, p, dst, a, b) = bytesOf (fun e -> fbin e op p dst a b)
        member _.FUnary(op, p, dst, src) = bytesOf (fun e -> funary e op p dst src)
        member _.FConvert(toPrec, dst, src) =
            bytesOf (fun e -> sse e (if toPrec = Double then 0xF3 else 0xF2) false 0x5A (int dst) (Rm.R(int src)))
        member _.IntToFloat(signed, w, p, dst, src) = bytesOf (fun e -> noSp "IntToFloat" [ src ]; intToFloat e signed w p dst src)
        member _.FloatToInt(mode, signed, w, p, dst, src) =
            bytesOf (fun e -> noSp "FloatToInt" [ dst ]; floatToInt e mode signed w p dst src)
        member _.FBitsToReg(p, dst, src) = bytesOf (fun e -> movqToGpr e p dst src)
        member _.RegToFBits(p, dst, src) = bytesOf (fun e -> movqToXmm e p dst src)

        // ---- atomics ----
        member _.AtomicLoad(w, dst, mem) = bytesOf (fun e -> load e w false dst mem)
        member _.AtomicStore(w, mem, src) =
            bytesOf (fun e ->
                noSp "AtomicStore" [ src ]
                push e src
                xchgMem e w (adj mem 1) src
                pop e src)
        member _.AtomicRmw(op, w, old, mem, src) =
            bytesOf (fun e -> noSp "AtomicRmw" [ old; src ]; atomicRmw e op w old mem src)
        member _.CompareExchange(w, old, mem, expected, desired) =
            bytesOf (fun e -> noSp "CompareExchange" [ old; expected; desired ]; compareExchange e w old mem expected desired)
        member _.Fence() = [| 0x0Fuy; 0xAEuy; 0xF0uy |]

        // ---- stack and frames ----
        member _.Push(regs) = bytesOf (fun e -> for r in regs do push e r)
        member _.PushOps(ops) =
            bytesOf (fun e ->
                for op in ops do
                    match op with
                    | Rg r -> push e r
                    | Imm i when fits8 i ->
                        e.Byte 0x6A
                        e.Byte(int i)
                    | Imm i when fits32 i ->
                        e.Byte 0x68
                        e.I32(int i)
                    | Imm i ->
                        // push imm32(lo) ; mov dword [rsp+4], hi32
                        e.Byte 0x68
                        e.I32(int (uint32 i))
                        ins1 e 0 false 0xC7 0 (Rm.M(Mem.at RSP 4))
                        e.I32(int (i >>> 32)))
        member _.Pop(regs) = bytesOf (fun e -> for r in List.rev regs do pop e r)
        member _.AdjustSp(delta) =
            bytesOf (fun e ->
                if delta % 8 <> 0 then invalidArg "delta" (sprintf "X64Masm.AdjustSp: %d is not a multiple of 8" delta)
                if delta > 0 then aluRI e W64 0 (Rm.R(ri RSP)) (int64 delta)
                elif delta < 0 then aluRI e W64 5 (Rm.R(ri RSP)) (int64 (-delta)))
        member _.AlignSp() = bytesOf (fun e -> aluRI e W64 4 (Rm.R(ri RSP)) -16L)
        member _.EnterFrame() = bytesOf (fun e -> push e RBP; mov64 e RBP RSP)
        member _.LeaveFrame() = bytesOf (fun e -> mov64 e RSP RBP; pop e RBP)

        // ---- control flow ----
        member _.CallReg(target) = bytesOf (fun e -> ins1 e 0 false 0xFF 2 (Rm.R(ri target)))
        member _.JumpReg(target) = bytesOf (fun e -> ins1 e 0 false 0xFF 4 (Rm.R(ri target)))
        member _.Ret() = [| 0xC3uy |]
        member _.Branch(cond, long) =
            let fieldLen = if long then 4 else 1
            let kind = if long then LongBranch else ShortBranch
            withSite kind fieldLen (fun e ->
                match condTest e cond with
                | CC.Simple c -> jccSite e long c
                | CC.FEq ->
                    let skip = e.NewLabel()
                    e.Jcc8(0xA, skip)
                    jccSite e long 0x4
                    e.Bind skip
                | CC.FNe ->
                    // jp taken; je skip; taken: jmp target; skip:  (one site)
                    let taken = e.NewLabel()
                    let skip = e.NewLabel()
                    e.Jcc8(0xA, taken)
                    e.Jcc8(0x4, skip)
                    e.Bind taken
                    jmpSite e long
                    e.Bind skip)
        member _.Jump(long) = withSite (if long then LongBranch else ShortBranch) (if long then 4 else 1) (fun e -> jmpSite e long)
        member _.CallRel() = [| 0xE8uy; 0uy; 0uy; 0uy; 0uy |], { Kind = LongBranch; Pos = 1 }
        member _.CallAbs() =
            // call [rip+2]; jmp +8; dq target
            [| 0xFFuy; 0x15uy; 2uy; 0uy; 0uy; 0uy; 0xEBuy; 8uy; 0uy; 0uy; 0uy; 0uy; 0uy; 0uy; 0uy; 0uy |], { Kind = Imm64; Pos = 6 }
        member _.JumpAbs() =
            // jmp [rip+0]; dq target
            [| 0xFFuy; 0x25uy; 0uy; 0uy; 0uy; 0uy; 0uy; 0uy; 0uy; 0uy; 0uy; 0uy; 0uy; 0uy |], { Kind = Imm64; Pos = 4 }
        member _.LeaRel(dst) =
            let bs = bytesOf (fun e -> ins1 e 0 true 0x8D (ri dst) (Rm.M(Mem.at RBP 0)))
            // mod=00 rm=101 is RIP-relative: rewrite the ModRM and append disp32.
            let r = ri dst
            let bs = [| bs.[0]; 0x8Duy; byte (((r &&& 7) <<< 3) ||| 5); 0uy; 0uy; 0uy; 0uy |]
            bs, { Kind = AddressOf; Pos = 3 }
        member _.PatchSite(code, codeOffset, site, siteAddr, targetAddr) =
            let i = siteIndex codeOffset site
            match site.Kind with
            | Imm64 ->
#if RBT
                let v = uint64 targetAddr
                for k = 0 to 7 do
                    code.[i + 2 + k] <- byte (v >>> (k * 8))
#else
                BinaryPrimitives.WriteUInt64LittleEndian(code.AsSpan(i + 2, 8), uint64 targetAddr)
#endif
            | ShortBranch | TinyBranch ->
                let rel = relFor site siteAddr targetAddr
                if not (fits8 rel) then failwithf "X64Masm.PatchSite: short branch at 0x%X cannot reach 0x%X (%d)" siteAddr targetAddr rel
                code.[i] <- byte (sbyte rel)
            | LongBranch | AddressOf ->
                let rel = relFor site siteAddr targetAddr
                if not (fits32 rel) then failwithf "X64Masm.PatchSite: rel32 site at 0x%X cannot reach 0x%X" siteAddr targetAddr
#if RBT
                let v = int rel
                code.[i] <- byte v
                code.[i + 1] <- byte (v >>> 8)
                code.[i + 2] <- byte (v >>> 16)
                code.[i + 3] <- byte (v >>> 24)
#else
                BinaryPrimitives.WriteInt32LittleEndian(code.AsSpan(i, 4), int rel)
#endif
        member _.ReadSite(code, codeOffset, site, siteAddr) =
            let i = siteIndex codeOffset site
            match site.Kind with
            | Imm64 ->
#if RBT
                let mutable v = 0UL
                for k = 0 to 7 do
                    v <- v ||| (uint64 code.[i + 2 + k] <<< (k * 8))
                int64 v
#else
                int64 (BinaryPrimitives.ReadUInt64LittleEndian(ReadOnlySpan(code, i + 2, 8)))
#endif
            | ShortBranch | TinyBranch -> siteAddr + 1L + int64 (sbyte code.[i])
            | LongBranch | AddressOf ->
#if RBT
                let v =
                    int (
                        uint32 code.[i]
                        ||| (uint32 code.[i + 1] <<< 8)
                        ||| (uint32 code.[i + 2] <<< 16)
                        ||| (uint32 code.[i + 3] <<< 24)
                    )
                siteAddr + 4L + int64 v
#else
                siteAddr + 4L + int64 (BinaryPrimitives.ReadInt32LittleEndian(ReadOnlySpan(code, i, 4)))
#endif
        member _.SiteReaches(site, siteAddr, targetAddr) = reaches site siteAddr targetAddr
        member _.ShortReach = 127
        member _.LongReach = int64 Int32.MaxValue
        member _.LeaReach = int64 Int32.MaxValue

        // ---- misc ----
        member _.Trap(code) = [| 0x0Fuy; 0x0Buy |]
        member _.Breakpoint() = [| 0xCCuy |]
        member _.Nops(bytes) = Array.create bytes 0x90uy
        member _.InstrAlign = 1
        member _.SpinHint() = [| 0xF3uy; 0x90uy |]
        member _.ReadCycleCounter(dst) =
            bytesOf (fun e ->
                noSp "ReadCycleCounter" [ dst ]
                let saveRax = dst <> RAX
                let saveRdx = dst <> RDX
                if saveRax then push e RAX
                if saveRdx then push e RDX
                e.Byte 0x0F
                e.Byte 0x31 // rdtsc
                ins1 e 0 true 0xC1 4 (Rm.R(ri RDX)) // shl rdx, 32
                e.Byte 32
                let res, other = if dst = RAX then RAX, RDX else RDX, RAX
                aluRR e W64 0x09 res other
                if dst <> res then mov64 e dst res
                if saveRdx then pop e RDX
                if saveRax then pop e RAX)
        member _.CopyBytes(dstPtr, srcPtr, count) =
            bytesOf (fun e ->
                let ops = [ dstPtr; srcPtr; count ]
                noSp "CopyBytes" ops
                let saves = [ RDI; RSI; RCX ] |> List.filter (fun r -> not (List.contains r ops))
                for r in saves do push e r
                parallelMove e [ RDI, dstPtr; RSI, srcPtr; RCX, count ]
                e.Byte 0xF3
                e.Byte 0xA4 // rep movsb
                for r in List.rev saves do pop e r)
        member _.FillBytes(dstPtr, value, count) =
            bytesOf (fun e ->
                noSp "FillBytes" [ dstPtr; value; count ]
                let clobberable = [ dstPtr; count ]
                let saves =
                    [ RDI; RAX; RCX ]
                    |> List.filter (fun r -> not (List.contains r clobberable) && not (r = RAX && value = RAX))
                for r in saves do push e r
                parallelMove e [ RDI, dstPtr; RAX, value; RCX, count ]
                e.Byte 0xF3
                e.Byte 0xAA // rep stosb
                for r in List.rev saves do pop e r)

/// Ordered atomic load on x86-64 (TSO guarantees Acquire/SeqCst with plain aligned mov).
let atomicLoadOrdered (_order: MemOrder) (w: Width) (dst: Reg) (mem: Mem) : byte[] =
    bytesOf (fun e -> load e w false dst mem)

/// Ordered atomic store on x86-64: Relaxed/Release use plain mov; SeqCst uses locked xchg.
let atomicStoreOrdered (order: MemOrder) (w: Width) (mem: Mem) (src: Reg) : byte[] =
    match order with
    | SeqCst ->
        bytesOf (fun e ->
            noSp "AtomicStore" [ src ]
            push e src
            xchgMem e w (adj mem 1) src
            pop e src)
    | _ ->
        bytesOf (fun e -> store e w mem src)

/// Ordered memory fence on x86-64: SeqCst emits mfence; weaker orders are compiler-only barriers under TSO.
let fenceOrdered (order: MemOrder) : byte[] =
    match order with
    | SeqCst -> [| 0x0Fuy; 0xAEuy; 0xF0uy |]
    | _ -> [||]

/// Emit `mov dst, qword ptr fs:[0]` to read the x86-64 Linux thread pointer base.
let loadFsZero (dst: Reg) : byte[] =
    noSp "loadFsZero" [ dst ]
    let r = ri dst
    let rex = if r >= 8 then 0x4Cuy else 0x48uy
    let modrm = byte (((r &&& 7) <<< 3) ||| 0x04)
    [| 0x64uy; rex; 0x8Buy; modrm; 0x25uy; 0x00uy; 0x00uy; 0x00uy; 0x00uy |]

/// Emit fixed 7-byte `add dst, imm32` with patch site at offset 3 (for R_X86_64_TPOFF32 TLS offsets).
let addImm32Fixed (dst: Reg) (imm32: int32) : byte[] * Site =
    noSp "addImm32Fixed" [ dst ]
    let r = ri dst
    let rex = if r >= 8 then 0x49uy else 0x48uy
    let modrm = byte (0xC0 ||| (r &&& 7))
    let bytes =
        [| rex; 0x81uy; modrm
           byte (imm32 &&& 0xFF)
           byte ((imm32 >>> 8) &&& 0xFF)
           byte ((imm32 >>> 16) &&& 0xFF)
           byte ((imm32 >>> 24) &&& 0xFF) |]
    bytes, { Kind = AddressOf; Pos = 3 }

let instance = X64Masm() :> IMasm
