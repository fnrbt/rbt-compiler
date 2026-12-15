/// Scalar integer opcode family for the direct (baseline) Wasm emitter.
///
/// Owns the integer-only instructions: `i32`/`i64` equality, ordering,
/// `clz`/`ctz`/`popcnt`, add/sub/mul/div/rem, and/or/xor, shifts and rotates,
/// `i32.wrap_i64`, `i64.extend_i32_s`/`_u`, and the sign-extension family
/// (`i32.extend8_s`/`16_s`, `i64.extend8_s`/`16_s`/`32_s`). Int<->float
/// conversions and reinterpret are the float family's; constants, locals,
/// memory, `select`, control and calls are the baseline emitter's.
///
/// `classify` is the pure stack effect used for admission and dead-code
/// scanning; `emit` applies exactly that effect. Both understand the same
/// instruction set, so an instruction is either claimed by both or neither.
///
/// Operand slots are the shared 8-byte raw words (`BaselineCore.loadRaw*` /
/// `storeRaw*`): an `i32` result lives in the low 32 bits and every 32-bit
/// operation uses a 32-bit move or ALU form, so the upper half never becomes a
/// logical value; an `i64` uses the whole word.
///
/// Wasm semantics, not an approximation:
///   * `div_s` traps on a zero divisor and on the signed pair
///     `minimum / -1`; `rem_s` traps only on zero and yields 0 for that pair.
///     Both are checked explicitly before `Masm.divRem` (whose behaviour on
///     those inputs is undefined). `div_u` / `rem_u` trap on zero only.
///   * shifts and rotates let the hardware mask the count (mod 32 / mod 64),
///     exactly the specification's `k mod N`.
///   * `clz`/`ctz` return the width for a zero operand and `popcnt` counts
///     bits (`Masm.unary`, which defines exactly those results).
///   * comparisons leave an `i32` 0/1; `wrap` and sign-extension keep exactly
///     the bits named.
module WasmEngine.BaselineInteger

open System
open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface
open WasmEngine.Ast
open WasmEngine.BaselineCore
open WasmEngine.WasmConvention

// ============================================================================
// Classification
// ============================================================================

let private binary result =
    { Pops = 2; Pushes = 1; Result = ValueSome result }

let private unary result =
    { Pops = 1; Pushes = 1; Result = ValueSome result }

/// Stack effect of one scalar integer instruction, or ValueNone when the
/// instruction belongs to another family.
let classify (instr: Instr) : OpInfo voption =
    match instr with
    | I32Eqz -> ValueSome (unary I32)
    | I32Eq | I32Ne | I32LtS | I32LtU | I32GtS | I32GtU | I32LeS | I32LeU | I32GeS | I32GeU ->
        ValueSome (binary I32)
    | I64Eqz -> ValueSome (unary I32)
    | I64Eq | I64Ne | I64LtS | I64LtU | I64GtS | I64GtU | I64LeS | I64LeU | I64GeS | I64GeU ->
        ValueSome (binary I32)

    | I32Clz | I32Ctz | I32Popcnt -> ValueSome (unary I32)
    | I64Clz | I64Ctz | I64Popcnt -> ValueSome (unary I64)

    | I32Add | I32Sub | I32Mul | I32DivS | I32DivU | I32RemS | I32RemU | I32And | I32Or | I32Xor ->
        ValueSome (binary I32)
    | I64Add | I64Sub | I64Mul | I64DivS | I64DivU | I64RemS | I64RemU | I64And | I64Or | I64Xor ->
        ValueSome (binary I64)

    | I32Shl | I32ShrS | I32ShrU | I32Rotl | I32Rotr -> ValueSome (binary I32)
    | I64Shl | I64ShrS | I64ShrU | I64Rotl | I64Rotr -> ValueSome (binary I64)

    | I32Extend8S | I32Extend16S -> ValueSome (unary I32)
    | I64Extend8S | I64Extend16S | I64Extend32S -> ValueSome (unary I64)

    | I32WrapI64 -> ValueSome (unary I32)
    | I64ExtendI32S | I64ExtendI32U -> ValueSome (unary I64)

    | _ -> ValueNone

// ============================================================================
// Emission
// ============================================================================

let private emitE (ctx: EmitContext) (bytes: byte[]) = ctx.Chunk.Emit bytes

let private wOf (width: int) = if width = 8 then W64 else W32

/// A branch target local to one instruction. The byte position at the start of
/// the instruction is unique within the body, so position-derived names cannot
/// collide with another instruction or with the emitter's own labels.
let private localLabel (basePosition: int) (suffix: string) =
    sprintf "bi_%d_%s" basePosition suffix

/// Division or remainder: `result` = dividend, `scratch1` = divisor, result in
/// `result`. Zero divisors trap; MIN / -1 traps for div_s and yields 0 for rem_s.
let private emitDivRem (ctx: EmitContext) (basePosition: int) (width: int) (signed: bool) (remainder: bool) =
    let w = wOf width
    let doneLabel = localLabel basePosition "div_done"
    let okLabel = localLabel basePosition "div_ok"
    trapIf ctx (CCmp(Eq, w, scratch1, Imm 0L)) Traps.DivideByZero
    if signed then
        let minimum = if width = 8 then Int64.MinValue else int64 (uint32 0x80000000u)
        // A W32 compare looks only at the low 32 bits of both operands.
        ctx.Chunk.Branch(CCmp(Ne, w, scratch1, Imm -1L), okLabel)
        if remainder then
            ctx.Chunk.Branch(CCmp(Ne, w, result, Imm minimum), okLabel)
            emitE ctx (Masm.movImm W32 result 0L)   // minimum % -1 == 0
            ctx.Chunk.Jump doneLabel
        else
            trapIf ctx (CCmp(Eq, w, result, Imm minimum)) Traps.IntegerOverflow
    ctx.Chunk.Label okLabel
    let quot, rem = if remainder then ValueNone, ValueSome result else ValueSome result, ValueNone
    emitE ctx (Masm.divRem signed w quot rem result scratch1)
    ctx.Chunk.Label doneLabel

let private cmpOf (instr: Instr) =
    match instr with
    | I32Eq | I64Eq -> Eq
    | I32Ne | I64Ne -> Ne
    | I32LtS | I64LtS -> Lt
    | I32LtU | I64LtU -> LtU
    | I32GtS | I64GtS -> Gt
    | I32GtU | I64GtU -> GtU
    | I32LeS | I64LeS -> Le
    | I32LeU | I64LeU -> LeU
    | I32GeS | I64GeS -> Ge
    | I32GeU | I64GeU -> GeU
    | _ -> failwith "unreachable comparison"

/// Finish a binary instruction: push `result` to the virtual operand stack as
/// `t` and pop two operands.
let private finishBinary (ctx: EmitContext) (t: ValType) =
    popN ctx 2
    pushResult ctx t

/// Finish a unary instruction: replace top operand with `result` as `t`.
let private finishUnary (ctx: EmitContext) (t: ValType) =
    popN ctx 1
    pushResult ctx t

let private loadW (ctx: EmitContext) (width: int) (reg: Reg) (slot: int) =
    if width = 4 then loadRaw32 ctx reg slot else loadRaw ctx reg slot

/// The second operand of a binary operation: an immediate when the top slot is
/// a constant, its pool register when cached, else loaded into `scratch1`.
let private operandB (ctx: EmitContext) (width: int) : Operand =
    let b = ctx.Depth - 1
    match ctx.Locs.[b] with
    | Const32 c when width = 4 -> Imm(int64 c)
    | Const64 v when width = 8 -> Imm(int64 v)
    | InGp r -> Rg r
    | _ ->
        loadW ctx width scratch1 b
        Rg scratch1

/// Two-operand compare as a fused condition: `scratch2` = a, b per `operandB`.
let compareCond (ctx: EmitContext) (width: int) (cmp: Cmp) : Cond =
    let b = operandB ctx width
    loadW ctx width scratch2 (ctx.Depth - 2)
    CCmp(cmp, wOf width, scratch2, b)

/// `eqz` / `x != 0` on the top slot as a fused condition (`zero` = eqz).
let zeroCond (ctx: EmitContext) (width: int) (zero: bool) : Cond =
    let s = ctx.Depth - 1
    let reg =
        match ctx.Locs.[s] with
        | InGp r -> r
        | _ ->
            loadW ctx width scratch2 s
            scratch2
    CTest(zero, wOf width, reg, Rg reg)

let private emitAlu (ctx: EmitContext) (width: int) (op: AluOp) =
    let t = if width = 8 then I64 else I32
    let b = operandB ctx width
    loadW ctx width result (ctx.Depth - 2)
    match op, b with
    | (Add | Sub | Or | Xor | Shl | Shr | Sar | Rol | Ror), Imm 0L -> ()
    | _ -> emitE ctx (Masm.alu op (wOf width) result result b)
    finishBinary ctx t

let private emitUnaryOp (ctx: EmitContext) (width: int) (op: UnaryOp) =
    loadW ctx width result (ctx.Depth - 1)
    emitE ctx (Masm.unary op (wOf width) result result)
    finishUnary ctx (if width = 8 then I64 else I32)

/// Sign-extend the low `from` bits; an i32 result keeps its upper half zero.
let private emitSignExtend (ctx: EmitContext) (width: int) (from: Width) =
    loadW ctx width result (ctx.Depth - 1)
    emitE ctx (Masm.extend true from result result)
    if width = 4 then emitE ctx (Masm.mov W32 result result)
    finishUnary ctx (if width = 8 then I64 else I32)

/// Emit one instruction if it belongs to this family. Returns false and leaves
/// the context untouched otherwise; on true it applies exactly the declared
/// stack effect and leaves `Types` correct.
let emit (ctx: EmitContext) (instr: Instr) : bool =
    let basePosition = ctx.Chunk.Position
    match instr with
    // ---- comparisons (i32 result) ----
    | I32Eqz | I64Eqz ->
        let width = if instr = I32Eqz then 4 else 8
        match ctx.Locs.[ctx.Depth - 1] with
        | Const32 c when width = 4 -> emitE ctx (Masm.movImm W32 result (if c = 0u then 1L else 0L))
        | Const64 v when width = 8 -> emitE ctx (Masm.movImm W32 result (if v = 0UL then 1L else 0L))
        | _ -> emitE ctx (Masm.setCond (zeroCond ctx width true) result)
        finishUnary ctx I32
        true
    | I32Eq | I32Ne | I32LtS | I32LtU | I32GtS | I32GtU | I32LeS | I32LeU | I32GeS | I32GeU ->
        emitE ctx (Masm.setCond (compareCond ctx 4 (cmpOf instr)) result)
        finishBinary ctx I32
        true
    | I64Eq | I64Ne | I64LtS | I64LtU | I64GtS | I64GtU | I64LeS | I64LeU | I64GeS | I64GeU ->
        emitE ctx (Masm.setCond (compareCond ctx 8 (cmpOf instr)) result)
        finishBinary ctx I32
        true

    // ---- counts / sign extension ----
    | I32Clz -> emitUnaryOp ctx 4 Clz; true
    | I32Ctz -> emitUnaryOp ctx 4 Ctz; true
    | I32Popcnt -> emitUnaryOp ctx 4 Popcnt; true
    | I64Clz -> emitUnaryOp ctx 8 Clz; true
    | I64Ctz -> emitUnaryOp ctx 8 Ctz; true
    | I64Popcnt -> emitUnaryOp ctx 8 Popcnt; true
    | I32Extend8S -> emitSignExtend ctx 4 W8; true
    | I32Extend16S -> emitSignExtend ctx 4 W16; true
    | I64Extend8S -> emitSignExtend ctx 8 W8; true
    | I64Extend16S -> emitSignExtend ctx 8 W16; true
    | I64Extend32S -> emitSignExtend ctx 8 W32; true

    // ---- conversions ----
    | I32WrapI64 ->
        loadRaw32 ctx result (ctx.Depth - 1); finishUnary ctx I32; true
    | I64ExtendI32S ->
        loadRaw32 ctx result (ctx.Depth - 1)
        emitE ctx (Masm.extend true W32 result result)
        finishUnary ctx I64; true
    | I64ExtendI32U ->
        loadRaw32 ctx result (ctx.Depth - 1); finishUnary ctx I64; true

    // ---- arithmetic / bitwise / shifts (counts are taken mod width) ----
    | I32Add -> emitAlu ctx 4 Add; true
    | I32Sub -> emitAlu ctx 4 Sub; true
    | I32Mul -> emitAlu ctx 4 Mul; true
    | I32And -> emitAlu ctx 4 And; true
    | I32Or -> emitAlu ctx 4 Or; true
    | I32Xor -> emitAlu ctx 4 Xor; true
    | I32Shl -> emitAlu ctx 4 Shl; true
    | I32ShrS -> emitAlu ctx 4 Sar; true
    | I32ShrU -> emitAlu ctx 4 Shr; true
    | I32Rotl -> emitAlu ctx 4 Rol; true
    | I32Rotr -> emitAlu ctx 4 Ror; true
    | I64Add -> emitAlu ctx 8 Add; true
    | I64Sub -> emitAlu ctx 8 Sub; true
    | I64Mul -> emitAlu ctx 8 Mul; true
    | I64And -> emitAlu ctx 8 And; true
    | I64Or -> emitAlu ctx 8 Or; true
    | I64Xor -> emitAlu ctx 8 Xor; true
    | I64Shl -> emitAlu ctx 8 Shl; true
    | I64ShrS -> emitAlu ctx 8 Sar; true
    | I64ShrU -> emitAlu ctx 8 Shr; true
    | I64Rotl -> emitAlu ctx 8 Rol; true
    | I64Rotr -> emitAlu ctx 8 Ror; true

    | I32DivS | I32DivU | I32RemS | I32RemU | I64DivS | I64DivU | I64RemS | I64RemU ->
        let width, signed, remainder =
            match instr with
            | I32DivS -> 4, true, false
            | I32DivU -> 4, false, false
            | I32RemS -> 4, true, true
            | I32RemU -> 4, false, true
            | I64DivS -> 8, true, false
            | I64DivU -> 8, false, false
            | I64RemS -> 8, true, true
            | _ -> 8, false, true
        loadW ctx width scratch1 (ctx.Depth - 1)
        loadW ctx width result (ctx.Depth - 2)
        emitDivRem ctx basePosition width signed remainder
        finishBinary ctx (if width = 8 then I64 else I32)
        true

    | _ -> false
