/// Bounded direct baseline lowering for the Wasm floating-point families.
///
/// This helper owns every instruction whose operands or result are f32/f64:
/// constants, unary and binary arithmetic, comparisons (producing an i32 0/1),
/// rounding, square root, min/max/copysign, every int<->float conversion
/// (with the trapping narrowing conversions), and the four reinterpretation
/// instructions.
///
/// Values live as raw IEEE bits in the shared 8-byte operand slots: f32 in the
/// low 32 bits, f64 in all 64. f32 arithmetic uses `Single` and f64 `Double`
/// operations, so an i32 high half is never treated as a float and vice versa.
/// The emitters only use `result`, `scratch1`, `scratch4`, `fscratch0` and
/// `fscratch1` (WasmConvention) as scratch and never touch the instance.
///
/// Semantics follow the WebAssembly core specification, stated explicitly:
///   * abs/neg/copysign are sign-bit operations on the raw bits (payloads,
///     including signaling NaNs, are preserved);
///   * comparisons are fused `CFloat` conditions: false on unordered inputs
///     except `ne`, which is true (the `FCmp` definition);
///   * `min`/`max` are `FMin`/`FMax`, which the machine model defines with
///     exactly the Wasm semantics (NaN-propagating, -0 < +0);
///   * ceil/floor/trunc/nearest are `FUnary` roundings (nearest = ties-to-even);
///   * trapping float->int conversions test NaN first (invalid conversion
///     trap) and then the exact destination range in the float domain
///     (integer overflow trap); only an in-range value reaches the machine
///     conversion. The `trunc_sat` forms are `TruncMode.Saturate`.
///
/// The interface is frozen: `classify` reports the stack effect, `emit` applies
/// exactly that effect and returns false without touching the context for any
/// instruction this file does not own.
module WasmEngine.BaselineFloat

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

let private effect pops pushes result =
    ValueSome { Pops = pops; Pushes = pushes; Result = ValueSome result }

/// Stack effect of every instruction this file owns, or ValueNone. Used both
/// for the live walk and for dead-code scanning, so it must agree with `emit`.
let classify (instr: Instr) : OpInfo voption =
    match instr with
    | F32Const _ -> effect 0 1 F32
    | F64Const _ -> effect 0 1 F64
    | F32Abs | F32Neg | F32Ceil | F32Floor | F32Trunc | F32Nearest | F32Sqrt -> effect 1 1 F32
    | F64Abs | F64Neg | F64Ceil | F64Floor | F64Trunc | F64Nearest | F64Sqrt -> effect 1 1 F64
    | F32Add | F32Sub | F32Mul | F32Div | F32Min | F32Max | F32Copysign -> effect 2 1 F32
    | F64Add | F64Sub | F64Mul | F64Div | F64Min | F64Max | F64Copysign -> effect 2 1 F64
    | F32Eq | F32Ne | F32Lt | F32Gt | F32Le | F32Ge -> effect 2 1 I32
    | F64Eq | F64Ne | F64Lt | F64Gt | F64Le | F64Ge -> effect 2 1 I32
    | I32TruncF32S | I32TruncF32U | I32TruncF64S | I32TruncF64U -> effect 1 1 I32
    | I64TruncF32S | I64TruncF32U | I64TruncF64S | I64TruncF64U -> effect 1 1 I64
    | I32TruncSatF32S | I32TruncSatF32U | I32TruncSatF64S | I32TruncSatF64U -> effect 1 1 I32
    | I64TruncSatF32S | I64TruncSatF32U | I64TruncSatF64S | I64TruncSatF64U -> effect 1 1 I64
    | F32ConvertI32S | F32ConvertI32U | F32ConvertI64S | F32ConvertI64U -> effect 1 1 F32
    | F64ConvertI32S | F64ConvertI32U | F64ConvertI64S | F64ConvertI64U -> effect 1 1 F64
    | F32DemoteF64 -> effect 1 1 F32
    | F64PromoteF32 -> effect 1 1 F64
    | I32ReinterpretF32 -> effect 1 1 I32
    | I64ReinterpretF64 -> effect 1 1 I64
    | F32ReinterpretI32 -> effect 1 1 F32
    | F64ReinterpretI64 -> effect 1 1 F64
    | _ -> ValueNone

// ============================================================================
// Small helpers
// ============================================================================

let private slotOf (ctx: EmitContext) (back: int) = ctx.Depth - back

let private typeOf (isF64: bool) = if isF64 then F64 else F32

/// fdst := the float constant `value` of precision `p` (through `scratch4`).
let private loadFConst (ctx: EmitContext) (p: Prec) (dst: FReg) (value: float) =
    match p with
    | Single ->
        ctx.Chunk.Emit(Masm.movImm W32 scratch4 (int64 (BitConverter.SingleToUInt32Bits(float32 value))))
    | Double ->
        ctx.Chunk.Emit(Masm.movImm W64 scratch4 (BitConverter.DoubleToInt64Bits value))
    ctx.Chunk.Emit(Masm.regToFBits p dst scratch4)

/// The right operand of a float binary operation: its pool register when
/// cached, else loaded into `fscratch1`.
let private rhs (ctx: EmitContext) (slot: int) (isF64: bool) : FReg =
    match ctx.Locs.[slot] with
    | InFp x -> x
    | _ ->
        loadToFp ctx fscratch1 slot isF64
        fscratch1

/// Replace `pops` operands with `fscratch0` as a float of the given precision.
let private finishF (ctx: EmitContext) (pops: int) (isF64: bool) =
    popN ctx pops
    pushFResult ctx (typeOf isF64)

let private finishGp (ctx: EmitContext) (pops: int) (t: ValType) =
    popN ctx pops
    pushResult ctx t

// ============================================================================
// Unary arithmetic
// ============================================================================

let private emitUnary (ctx: EmitContext) (instr: Instr) =
    let slot = slotOf ctx 1
    let bitOp (isF64: bool) (op: AluOp) (mask: uint64) =
        let w = widthBits isF64
        if isF64 then loadRaw ctx result slot else loadRaw32 ctx result slot
        ctx.Chunk.Emit(Masm.alu op w result result (Imm(int64 mask)))
        finishGp ctx 1 (typeOf isF64)
    let round (isF64: bool) (op: FUnaryOp) =
        loadToFp ctx fscratch0 slot isF64
        ctx.Chunk.Emit(Masm.fUnary op (precOf isF64) fscratch0 fscratch0)
        finishF ctx 1 isF64
    match instr with
    // Sign-bit operations keep every payload bit, including a signaling NaN's.
    | F32Abs -> bitOp false And 0x7fffffffUL
    | F32Neg -> bitOp false Xor 0x80000000UL
    | F64Abs -> bitOp true And 0x7fffffffffffffffUL
    | F64Neg -> bitOp true Xor 0x8000000000000000UL
    | F32Sqrt -> round false FSqrt
    | F64Sqrt -> round true FSqrt
    | F32Ceil -> round false FCeil
    | F32Floor -> round false FFloor
    | F32Trunc -> round false FTrunc
    | F32Nearest -> round false FRoundNearestEven
    | F64Ceil -> round true FCeil
    | F64Floor -> round true FFloor
    | F64Trunc -> round true FTrunc
    | F64Nearest -> round true FRoundNearestEven
    | _ -> failwith "unreachable float unary"

// ============================================================================
// Binary arithmetic
// ============================================================================

let private emitBinary (ctx: EmitContext) (instr: Instr) =
    let aSlot = slotOf ctx 2
    let bSlot = slotOf ctx 1
    let isF64 =
        match instr with
        | F64Add | F64Sub | F64Mul | F64Div | F64Min | F64Max | F64Copysign -> true
        | _ -> false
    match instr with
    | F32Copysign | F64Copysign ->
        // (a & magnitudeMask) | (b & signMask), on the raw bits.
        let w = widthBits isF64
        let sign = if isF64 then Int64.MinValue else 0x80000000L
        let magnitude = if isF64 then Int64.MaxValue else 0x7fffffffL
        if isF64 then
            loadRaw ctx result aSlot
            loadRaw ctx scratch1 bSlot
        else
            loadRaw32 ctx result aSlot
            loadRaw32 ctx scratch1 bSlot
        ctx.Chunk.Emit(Masm.alu And w result result (Imm magnitude))
        ctx.Chunk.Emit(Masm.alu And w scratch1 scratch1 (Imm sign))
        ctx.Chunk.Emit(Masm.alu Or w result result (Rg scratch1))
        finishGp ctx 2 (typeOf isF64)
    | _ ->
        let op =
            match instr with
            | F32Add | F64Add -> FAdd
            | F32Sub | F64Sub -> FSub
            | F32Mul | F64Mul -> FMul
            | F32Div | F64Div -> FDiv
            | F32Min | F64Min -> FMin
            | _ -> FMax
        let b = rhs ctx bSlot isF64
        loadToFp ctx fscratch0 aSlot isF64
        ctx.Chunk.Emit(Masm.fBin op (precOf isF64) fscratch0 fscratch0 b)
        finishF ctx 2 isF64

// ============================================================================
// Comparisons
// ============================================================================

let private emitCompare (ctx: EmitContext) (instr: Instr) =
    let isF64 =
        match instr with
        | F64Eq | F64Ne | F64Lt | F64Gt | F64Le | F64Ge -> true
        | _ -> false
    let cmp =
        match instr with
        | F32Eq | F64Eq -> FEq
        | F32Ne | F64Ne -> FNe
        | F32Lt | F64Lt -> FLt
        | F32Le | F64Le -> FLe
        | F32Gt | F64Gt -> FGt
        | _ -> FGe
    let b = rhs ctx (slotOf ctx 1) isF64
    loadToFp ctx fscratch0 (slotOf ctx 2) isF64
    ctx.Chunk.Emit(Masm.setCond (CFloat(cmp, precOf isF64, fscratch0, b)) result)
    finishGp ctx 2 I32

// ============================================================================
// Conversions: float -> integer
// ============================================================================

/// Trapping truncation. NaN is an invalid conversion; a value whose truncation
/// is outside the destination range is an integer overflow. `low` is the
/// lowest valid input when `lowInclusive`, else the greatest invalid one;
/// `high` (exclusive) is always a power of two.
let private emitTruncTrapping (ctx: EmitContext) (isF64: bool) (signed: bool) (to64: bool) =
    let p = precOf isF64
    let bits = if to64 then 64 else 32
    let low, lowInclusive =
        if not signed then -1.0, false
        elif bits = 32 && isF64 then -2147483649.0, false
        else -(2.0 ** float (bits - 1)), true
    let high = if signed then 2.0 ** float (bits - 1) else 2.0 ** float bits
    loadToFp ctx fscratch0 (slotOf ctx 1) isF64
    trapIf ctx (CFloat(FUnordered, p, fscratch0, fscratch0)) Traps.InvalidConversion
    loadFConst ctx p fscratch1 low
    trapIf ctx (CFloat((if lowInclusive then FLt else FLe), p, fscratch0, fscratch1)) Traps.IntegerOverflow
    loadFConst ctx p fscratch1 high
    trapIf ctx (CFloat(FGe, p, fscratch0, fscratch1)) Traps.IntegerOverflow
    ctx.Chunk.Emit(Masm.floatToInt Saturate signed (widthBits to64) p result fscratch0)
    finishGp ctx 1 (if to64 then I64 else I32)

/// `trunc_sat`: NaN -> 0, out of range clamps (TruncMode.Saturate).
let private emitTruncSat (ctx: EmitContext) (isF64: bool) (signed: bool) (to64: bool) =
    loadToFp ctx fscratch0 (slotOf ctx 1) isF64
    ctx.Chunk.Emit(Masm.floatToInt Saturate signed (widthBits to64) (precOf isF64) result fscratch0)
    finishGp ctx 1 (if to64 then I64 else I32)

// ============================================================================
// Conversions: integer -> float, promote / demote, reinterpretation
// ============================================================================

let private intToFloat (ctx: EmitContext) (signed: bool) (from64: bool) (isF64: bool) =
    if from64 then loadRaw ctx result (slotOf ctx 1) else loadRaw32 ctx result (slotOf ctx 1)
    ctx.Chunk.Emit(Masm.intToFloat signed (widthBits from64) (precOf isF64) fscratch0 result)
    finishF ctx 1 isF64

let private emitConvert (ctx: EmitContext) (instr: Instr) =
    match instr with
    | I32TruncF32S -> emitTruncTrapping ctx false true false
    | I32TruncF32U -> emitTruncTrapping ctx false false false
    | I32TruncF64S -> emitTruncTrapping ctx true true false
    | I32TruncF64U -> emitTruncTrapping ctx true false false
    | I64TruncF32S -> emitTruncTrapping ctx false true true
    | I64TruncF32U -> emitTruncTrapping ctx false false true
    | I64TruncF64S -> emitTruncTrapping ctx true true true
    | I64TruncF64U -> emitTruncTrapping ctx true false true
    | I32TruncSatF32S -> emitTruncSat ctx false true false
    | I32TruncSatF32U -> emitTruncSat ctx false false false
    | I32TruncSatF64S -> emitTruncSat ctx true true false
    | I32TruncSatF64U -> emitTruncSat ctx true false false
    | I64TruncSatF32S -> emitTruncSat ctx false true true
    | I64TruncSatF32U -> emitTruncSat ctx false false true
    | I64TruncSatF64S -> emitTruncSat ctx true true true
    | I64TruncSatF64U -> emitTruncSat ctx true false true
    | F32ConvertI32S -> intToFloat ctx true false false
    | F32ConvertI32U -> intToFloat ctx false false false
    | F32ConvertI64S -> intToFloat ctx true true false
    | F32ConvertI64U -> intToFloat ctx false true false
    | F64ConvertI32S -> intToFloat ctx true false true
    | F64ConvertI32U -> intToFloat ctx false false true
    | F64ConvertI64S -> intToFloat ctx true true true
    | F64ConvertI64U -> intToFloat ctx false true true
    | F64PromoteF32 ->
        loadToFp ctx fscratch0 (slotOf ctx 1) false
        ctx.Chunk.Emit(Masm.fConvert Double fscratch0 fscratch0)
        finishF ctx 1 true
    | F32DemoteF64 ->
        loadToFp ctx fscratch0 (slotOf ctx 1) true
        ctx.Chunk.Emit(Masm.fConvert Single fscratch0 fscratch0)
        finishF ctx 1 false
    // Reinterpretation changes only the static type: the bits keep their location.
    | I32ReinterpretF32 | I64ReinterpretF64 | F32ReinterpretI32 | F64ReinterpretI64 ->
        let target =
            match instr with
            | I32ReinterpretF32 -> I32
            | I64ReinterpretF64 -> I64
            | F32ReinterpretI32 -> F32
            | _ -> F64
        reinterpretTop ctx target
    | _ -> failwith "unreachable conversion"

// ============================================================================
// Entry point
// ============================================================================

/// Apply exactly the stack effect `classify` reports. Returns false without
/// touching the context for any instruction this file does not own.
let emit (ctx: EmitContext) (instr: Instr) : bool =
    match instr with
    | F32Const value ->
        pushConst32 ctx F32 (BitConverter.SingleToUInt32Bits value)
        true
    | F64Const value ->
        pushConst64 ctx F64 (BitConverter.DoubleToUInt64Bits value)
        true
    | F32Abs | F32Neg | F32Ceil | F32Floor | F32Trunc | F32Nearest | F32Sqrt
    | F64Abs | F64Neg | F64Ceil | F64Floor | F64Trunc | F64Nearest | F64Sqrt ->
        emitUnary ctx instr
        true
    | F32Add | F32Sub | F32Mul | F32Div | F32Min | F32Max | F32Copysign
    | F64Add | F64Sub | F64Mul | F64Div | F64Min | F64Max | F64Copysign ->
        emitBinary ctx instr
        true
    | F32Eq | F32Ne | F32Lt | F32Gt | F32Le | F32Ge
    | F64Eq | F64Ne | F64Lt | F64Gt | F64Le | F64Ge ->
        emitCompare ctx instr
        true
    | I32TruncF32S | I32TruncF32U | I32TruncF64S | I32TruncF64U
    | I64TruncF32S | I64TruncF32U | I64TruncF64S | I64TruncF64U
    | I32TruncSatF32S | I32TruncSatF32U | I32TruncSatF64S | I32TruncSatF64U
    | I64TruncSatF32S | I64TruncSatF32U | I64TruncSatF64S | I64TruncSatF64U
    | F32ConvertI32S | F32ConvertI32U | F32ConvertI64S | F32ConvertI64U
    | F64ConvertI32S | F64ConvertI32U | F64ConvertI64S | F64ConvertI64U
    | F32DemoteF64 | F64PromoteF32
    | I32ReinterpretF32 | I64ReinterpretF64 | F32ReinterpretI32 | F64ReinterpretI64 ->
        emitConvert ctx instr
        true
    | _ -> false
