/// Scalar integer opcode family for the direct (baseline) x64 Wasm emitter.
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
///     `minimum / -1`; `rem_s` traps only on zero and yields 0 for that pair
///     (x86 `idiv` would fault there, so it is recognised first). `div_u` /
///     `rem_u` trap on zero only.
///   * shifts and rotates let the hardware mask the count (mod 32 / mod 64),
///     exactly the specification's `k mod N`.
///   * `clz`/`ctz` return the width for a zero operand; `popcnt` is a
///     branch-free SWAR sequence, correct without SSE4.2.
///   * comparisons leave an `i32` 0/1; `wrap` and sign-extension keep exactly
///     the bits named.
module WasmEngine.BaselineInteger

open Js.Asm.Encoding
open Js.Asm.X64Codec
open WasmEngine.Ast
open WasmEngine.BaselineCore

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

/// reg-reg MOV r32, r32 (no REX.W), for a copy that must ignore the upper half.
let private movRegReg32 (dst: Reg) (src: Reg) : byte[] =
    if Reg.rexBit src = 1 || Reg.rexBit dst = 1 then
        [| rex 0 (Reg.rexBit src) 0 (Reg.rexBit dst); 0x89uy; modrm 0b11 (Reg.low3 src) (Reg.low3 dst) |]
    else
        [| 0x89uy; modrm 0b11 (Reg.low3 src) (Reg.low3 dst) |]

/// DIV r32 (F7 /6, no REX.W). The codec exports only the 64-bit form.
let private divReg32 (divisor: Reg) : byte[] =
    if Reg.rexBit divisor = 1 then
        [| rex 0 0 0 1; 0xF7uy; modrm 0b11 6 (Reg.low3 divisor) |]
    else
        [| 0xF7uy; modrm 0b11 6 (Reg.low3 divisor) |]

let private movImm64 (ctx: EmitContext) (reg: Reg) (value: uint64) =
    ctx.Chunk.Emit(X64.movImm64 reg value)

/// A branch target local to one instruction. The byte position at the start of
/// the instruction is unique within the body, so position-derived names cannot
/// collide with another instruction or with the emitter's own labels.
let private localLabel (ctx: EmitContext) (basePosition: int) (suffix: string) =
    sprintf "bi_%d_%s" basePosition suffix

let private jumpIf (ctx: EmitContext) (encoding: byte[]) (label: string) =
    ctx.Chunk.Jump(encoding, label)

/// Software `popcnt` (SWAR) of the low 32 bits of RAX; count ends in EAX.
let private emitPopcnt32 (ctx: EmitContext) =
    emitE ctx (movRegReg32 Reg.RCX Reg.RAX)
    emitE ctx (shrRegImm8_32 Reg.RAX 1uy)
    emitE ctx (andImm32 Reg.RAX 0x55555555)
    emitE ctx (subRegReg32 Reg.RCX Reg.RAX)
    emitE ctx (movRegReg32 Reg.RAX Reg.RCX)
    emitE ctx (andImm32 Reg.RCX 0x33333333)
    emitE ctx (shrRegImm8_32 Reg.RAX 2uy)
    emitE ctx (andImm32 Reg.RAX 0x33333333)
    emitE ctx (X64.addRegReg32 Reg.RAX Reg.RCX)
    emitE ctx (movRegReg32 Reg.RCX Reg.RAX)
    emitE ctx (shrRegImm8_32 Reg.RCX 4uy)
    emitE ctx (X64.addRegReg32 Reg.RAX Reg.RCX)
    emitE ctx (andImm32 Reg.RAX 0x0F0F0F0F)
    emitE ctx (X64.movImm32 Reg.RCX 0x01010101u)
    emitE ctx (imulRegReg32 Reg.RAX Reg.RCX)
    emitE ctx (shrRegImm8_32 Reg.RAX 24uy)

/// Software `popcnt` (SWAR) of RAX; count ends in RAX.
let private emitPopcnt64 (ctx: EmitContext) =
    emitE ctx (X64.movRegReg Reg.RCX Reg.RAX)
    emitE ctx (X64.shrImm Reg.RAX 1)
    movImm64 ctx Reg.R10 0x5555555555555555UL
    emitE ctx (andRegReg Reg.RAX Reg.R10)
    emitE ctx (X64.subRegReg Reg.RCX Reg.RAX)
    emitE ctx (X64.movRegReg Reg.RAX Reg.RCX)
    movImm64 ctx Reg.R10 0x3333333333333333UL
    emitE ctx (andRegReg Reg.RCX Reg.R10)
    emitE ctx (X64.shrImm Reg.RAX 2)
    emitE ctx (andRegReg Reg.RAX Reg.R10)
    emitE ctx (X64.addRegReg Reg.RAX Reg.RCX)
    emitE ctx (X64.movRegReg Reg.RCX Reg.RAX)
    emitE ctx (X64.shrImm Reg.RCX 4)
    emitE ctx (X64.addRegReg Reg.RAX Reg.RCX)
    movImm64 ctx Reg.R10 0x0F0F0F0F0F0F0F0FUL
    emitE ctx (andRegReg Reg.RAX Reg.R10)
    movImm64 ctx Reg.R10 0x0101010101010101UL
    emitE ctx (X64.imulRegReg Reg.RAX Reg.R10)
    emitE ctx (X64.shrImm Reg.RAX 56)

/// `clz`/`ctz` of a 32-bit operand in EAX; zero yields 32.
let private emitCountZeros32 (ctx: EmitContext) (basePosition: int) (leading: bool) =
    let zeroLabel = localLabel ctx basePosition "count_zero"
    let doneLabel = localLabel ctx basePosition "count_done"
    emitE ctx (testRegReg Reg.RAX Reg.RAX)
    jumpIf ctx (X64.jeRel32 0) zeroLabel
    if leading then
        emitE ctx (bsrRegReg32 Reg.RAX Reg.RAX)
        emitE ctx (X64.movImm32 Reg.RCX 31u)
        emitE ctx (subRegReg32 Reg.RCX Reg.RAX)
        emitE ctx (movRegReg32 Reg.RAX Reg.RCX)
    else
        emitE ctx (bsfRegReg32 Reg.RAX Reg.RAX)
    jumpIf ctx (X64.jmpRel32 0) doneLabel
    ctx.Chunk.Label zeroLabel
    emitE ctx (X64.movImm32 Reg.RAX 32u)
    ctx.Chunk.Label doneLabel

/// `clz`/`ctz` of RAX; zero yields 64.
let private emitCountZeros64 (ctx: EmitContext) (basePosition: int) (leading: bool) =
    let zeroLabel = localLabel ctx basePosition "count64_zero"
    let doneLabel = localLabel ctx basePosition "count64_done"
    emitE ctx (testRegReg Reg.RAX Reg.RAX)
    jumpIf ctx (X64.jeRel32 0) zeroLabel
    if leading then
        emitE ctx (bsrRegReg Reg.RAX Reg.RAX)
        emitE ctx (X64.movImm32 Reg.RCX 63u)
        emitE ctx (X64.subRegReg Reg.RCX Reg.RAX)
        emitE ctx (X64.movRegReg Reg.RAX Reg.RCX)
    else
        emitE ctx (bsfRegReg Reg.RAX Reg.RAX)
    jumpIf ctx (X64.jmpRel32 0) doneLabel
    ctx.Chunk.Label zeroLabel
    emitE ctx (X64.movImm32 Reg.RAX 64u)
    ctx.Chunk.Label doneLabel

/// i32 signed/unsigned division or remainder: RAX = dividend, RCX = divisor,
/// result in RAX, control reaching the shared `done` label.
let private emitI32DivRem (ctx: EmitContext) (basePosition: int) (signed: bool) (remainder: bool) =
    let zeroLabel = localLabel ctx basePosition "div_zero"
    let overflowLabel = localLabel ctx basePosition "div_overflow"
    let okLabel = localLabel ctx basePosition "div_ok"
    let doneLabel = localLabel ctx basePosition "div_done"
    emitE ctx (testRegReg Reg.RCX Reg.RCX)
    jumpIf ctx (X64.jeRel32 0) zeroLabel
    if signed then
        // 0x80000000 in a register so the compare is 32-bit; a sign-extended
        // imm32 compare would compare against -2^31 in 64 bits.
        emitE ctx (X64.movImm32 Reg.R11 0x80000000u)
        emitE ctx (cmpRegReg32 Reg.RAX Reg.R11)
        jumpIf ctx (X64.jneRel32 0) okLabel
        // 0xFFFFFFFF in a register: a 64-bit imm32 compare against -1 would
        // sign-extend and miss the zero-extended 32-bit divisor.
        emitE ctx (X64.movImm32 Reg.R11 0xFFFFFFFFu)
        emitE ctx (cmpRegReg32 Reg.RCX Reg.R11)
        if remainder then
            jumpIf ctx (X64.jneRel32 0) okLabel
            emitE ctx (xorRegReg32 Reg.RAX Reg.RAX)   // minimum % -1 == 0
            jumpIf ctx (X64.jmpRel32 0) doneLabel
        else
            jumpIf ctx (X64.jeRel32 0) overflowLabel
    ctx.Chunk.Label okLabel
    if signed then
        emitE ctx (cdq ())
        emitE ctx (idivReg32 Reg.RCX)
    else
        emitE ctx (X64.xorRegReg Reg.RDX Reg.RDX)
        emitE ctx (divReg32 Reg.RCX)
    if remainder then emitE ctx (movRegReg32 Reg.RAX Reg.RDX)
    jumpIf ctx (X64.jmpRel32 0) doneLabel
    ctx.Chunk.Label zeroLabel
    trap ctx Traps.DivideByZero
    if signed && not remainder then
        ctx.Chunk.Label overflowLabel
        trap ctx Traps.IntegerOverflow
    ctx.Chunk.Label doneLabel

/// i64 division or remainder: RAX = dividend, RCX = divisor, result in RAX.
let private emitI64DivRem (ctx: EmitContext) (basePosition: int) (signed: bool) (remainder: bool) =
    let zeroLabel = localLabel ctx basePosition "div64_zero"
    let overflowLabel = localLabel ctx basePosition "div64_overflow"
    let okLabel = localLabel ctx basePosition "div64_ok"
    let doneLabel = localLabel ctx basePosition "div64_done"
    emitE ctx (testRegReg Reg.RCX Reg.RCX)
    jumpIf ctx (X64.jeRel32 0) zeroLabel
    if signed then
        movImm64 ctx Reg.R11 0x8000000000000000UL
        emitE ctx (X64.cmpRegReg Reg.RAX Reg.R11)
        jumpIf ctx (X64.jneRel32 0) okLabel
        emitE ctx (X64.cmpImm32 Reg.RCX -1)
        if remainder then
            jumpIf ctx (X64.jneRel32 0) okLabel
            emitE ctx (X64.xorRegReg Reg.RAX Reg.RAX)
            jumpIf ctx (X64.jmpRel32 0) doneLabel
        else
            jumpIf ctx (X64.jeRel32 0) overflowLabel
    ctx.Chunk.Label okLabel
    if signed then
        emitE ctx (cqo ())
        emitE ctx (idivReg Reg.RCX)
    else
        emitE ctx (X64.xorRegReg Reg.RDX Reg.RDX)
        emitE ctx (divReg Reg.RCX)
    if remainder then emitE ctx (X64.movRegReg Reg.RAX Reg.RDX)
    jumpIf ctx (X64.jmpRel32 0) doneLabel
    ctx.Chunk.Label zeroLabel
    trap ctx Traps.DivideByZero
    if signed && not remainder then
        ctx.Chunk.Label overflowLabel
        trap ctx Traps.IntegerOverflow
    ctx.Chunk.Label doneLabel

let private conditionCode (instr: Instr) (dst: Reg) : byte[] =
    match instr with
    | I32Eq | I64Eq -> sete dst
    | I32Ne | I64Ne -> setne dst
    | I32LtS | I64LtS -> setl dst
    | I32LtU | I64LtU -> setb dst
    | I32GtS | I64GtS -> setg dst
    | I32GtU | I64GtU -> seta dst
    | I32LeS | I64LeS -> setle dst
    | I32LeU | I64LeU -> setbe dst
    | I32GeS | I64GeS -> setge dst
    | I32GeU | I64GeU -> setae dst
    | _ -> failwith "unreachable comparison"

/// Finish a binary instruction: push RAX to the virtual operand stack as
/// `result` and pop two operands.
let private finishBinary (ctx: EmitContext) (result: ValType) =
    popN ctx 2
    pushRax ctx result

/// Finish a unary instruction: replace top operand with RAX as `result`.
let private finishUnary (ctx: EmitContext) (result: ValType) =
    popN ctx 1
    pushRax ctx result

/// Load the two operands of a binary instruction: RAX = lower (a), RCX = top (b).
let private loadBinary (ctx: EmitContext) (width: int) =
    let b = ctx.Depth - 1
    let a = ctx.Depth - 2
    if width = 4 then
        loadRaw32 ctx Reg.RCX b
        loadRaw32 ctx Reg.RAX a
    else
        loadRaw ctx Reg.RCX b
        loadRaw ctx Reg.RAX a

let private emitI32Alu (ctx: EmitContext) (immExt: int) (regOp: Reg -> Reg -> byte[]) =
    let a = ctx.Depth - 2
    let b = ctx.Depth - 1
    match ctx.Locs.[b] with
    | Const32 c ->
        loadRaw32 ctx Reg.RAX a
        if immExt = 0 || immExt = 5 then
            if c <> 0u then emitE ctx (aluImm32 immExt Reg.RAX (int32 c))
        elif immExt = 1 || immExt = 6 then
            if c <> 0u then emitE ctx (aluImm32 immExt Reg.RAX (int32 c))
        else
            emitE ctx (aluImm32 immExt Reg.RAX (int32 c))
    | InGp r ->
        loadRaw32 ctx Reg.RAX a
        emitE ctx (regOp Reg.RAX r)
    | _ ->
        loadBinary ctx 4
        emitE ctx (regOp Reg.RAX Reg.RCX)
    finishBinary ctx I32

let private emitI64Alu (ctx: EmitContext) (immExt: int) (regOp: Reg -> Reg -> byte[]) =
    let a = ctx.Depth - 2
    let b = ctx.Depth - 1
    match ctx.Locs.[b] with
    | Const64 v when int64 (int32 v) = int64 v ->
        loadRaw ctx Reg.RAX a
        if (immExt = 0 || immExt = 5 || immExt = 1 || immExt = 6) && v = 0UL then ()
        else emitE ctx (aluImm64 immExt Reg.RAX (int32 v))
    | InGp r ->
        loadRaw ctx Reg.RAX a
        emitE ctx (regOp Reg.RAX r)
    | _ ->
        loadBinary ctx 8
        emitE ctx (regOp Reg.RAX Reg.RCX)
    finishBinary ctx I64

/// Emit one instruction if it belongs to this family. Returns false and leaves
/// the context untouched otherwise; on true it applies exactly the declared
/// stack effect and leaves `Types` correct.
let emit (ctx: EmitContext) (instr: Instr) : bool =
    let basePosition = ctx.Chunk.Position
    match instr with
    // ---- comparisons (i32 result) ----
    | I32Eqz ->
        match ctx.Locs.[ctx.Depth - 1] with
        | Const32 c -> emitE ctx (X64.movImm32 Reg.RAX (if c = 0u then 1u else 0u))
        | _ ->
            loadRaw32 ctx Reg.RCX (ctx.Depth - 1)
            emitE ctx (X64.xorRegReg Reg.RAX Reg.RAX)      // zero the result register
            emitE ctx (testRegReg Reg.RCX Reg.RCX)         // then set flags from the operand
            emitE ctx (sete Reg.RAX)
        finishUnary ctx I32
        true
    | I64Eqz ->
        match ctx.Locs.[ctx.Depth - 1] with
        | Const64 v -> emitE ctx (X64.movImm32 Reg.RAX (if v = 0UL then 1u else 0u))
        | _ ->
            loadRaw ctx Reg.RCX (ctx.Depth - 1)
            emitE ctx (X64.xorRegReg Reg.RAX Reg.RAX)
            emitE ctx (testRegReg Reg.RCX Reg.RCX)
            emitE ctx (sete Reg.RAX)
        finishUnary ctx I32
        true
    | I32Eq | I32Ne | I32LtS | I32LtU | I32GtS | I32GtU | I32LeS | I32LeU | I32GeS | I32GeU ->
        let a = ctx.Depth - 2
        let b = ctx.Depth - 1
        match ctx.Locs.[b] with
        | Const32 c ->
            loadRaw32 ctx Reg.RDX a
            emitE ctx (X64.xorRegReg Reg.RAX Reg.RAX)
            emitE ctx (aluImm32 7 Reg.RDX (int32 c))
        | InGp r ->
            loadRaw32 ctx Reg.RDX a
            emitE ctx (X64.xorRegReg Reg.RAX Reg.RAX)
            emitE ctx (cmpRegReg32 Reg.RDX r)
        | _ ->
            loadRaw32 ctx Reg.RCX b
            loadRaw32 ctx Reg.RDX a
            emitE ctx (X64.xorRegReg Reg.RAX Reg.RAX)     // clear result before flags
            emitE ctx (cmpRegReg32 Reg.RDX Reg.RCX)
        emitE ctx (conditionCode instr Reg.RAX)
        finishBinary ctx I32
        true
    | I64Eq | I64Ne | I64LtS | I64LtU | I64GtS | I64GtU | I64LeS | I64LeU | I64GeS | I64GeU ->
        let a = ctx.Depth - 2
        let b = ctx.Depth - 1
        match ctx.Locs.[b] with
        | Const64 v when int64 (int32 v) = int64 v ->
            loadRaw ctx Reg.RDX a
            emitE ctx (X64.xorRegReg Reg.RAX Reg.RAX)
            emitE ctx (aluImm64 7 Reg.RDX (int32 v))
        | InGp r ->
            loadRaw ctx Reg.RDX a
            emitE ctx (X64.xorRegReg Reg.RAX Reg.RAX)
            emitE ctx (X64.cmpRegReg Reg.RDX r)
        | _ ->
            loadRaw ctx Reg.RCX b
            loadRaw ctx Reg.RDX a
            emitE ctx (X64.xorRegReg Reg.RAX Reg.RAX)
            emitE ctx (X64.cmpRegReg Reg.RDX Reg.RCX)
        emitE ctx (conditionCode instr Reg.RAX)
        finishBinary ctx I32
        true

    // ---- i32 count / sign extension ----
    | I32Clz ->
        loadRaw32 ctx Reg.RAX (ctx.Depth - 1); emitCountZeros32 ctx basePosition true; finishUnary ctx I32; true
    | I32Ctz ->
        loadRaw32 ctx Reg.RAX (ctx.Depth - 1); emitCountZeros32 ctx basePosition false; finishUnary ctx I32; true
    | I32Popcnt ->
        loadRaw32 ctx Reg.RAX (ctx.Depth - 1); emitPopcnt32 ctx; finishUnary ctx I32; true
    | I32Extend8S ->
        loadRaw32 ctx Reg.RAX (ctx.Depth - 1)
        emitE ctx (shlRegImm8_32 Reg.RAX 24uy); emitE ctx (sarRegImm8_32 Reg.RAX 24uy)
        finishUnary ctx I32; true
    | I32Extend16S ->
        loadRaw32 ctx Reg.RAX (ctx.Depth - 1)
        emitE ctx (shlRegImm8_32 Reg.RAX 16uy); emitE ctx (sarRegImm8_32 Reg.RAX 16uy)
        finishUnary ctx I32; true

    // ---- i64 count / sign extension ----
    | I64Clz ->
        loadRaw ctx Reg.RAX (ctx.Depth - 1); emitCountZeros64 ctx basePosition true; finishUnary ctx I64; true
    | I64Ctz ->
        loadRaw ctx Reg.RAX (ctx.Depth - 1); emitCountZeros64 ctx basePosition false; finishUnary ctx I64; true
    | I64Popcnt ->
        loadRaw ctx Reg.RAX (ctx.Depth - 1); emitPopcnt64 ctx; finishUnary ctx I64; true
    | I64Extend8S ->
        loadRaw ctx Reg.RAX (ctx.Depth - 1)
        emitE ctx (X64.shlImm Reg.RAX 56); emitE ctx (X64.sarImm Reg.RAX 56)
        finishUnary ctx I64; true
    | I64Extend16S ->
        loadRaw ctx Reg.RAX (ctx.Depth - 1)
        emitE ctx (X64.shlImm Reg.RAX 48); emitE ctx (X64.sarImm Reg.RAX 48)
        finishUnary ctx I64; true
    | I64Extend32S ->
        loadRaw ctx Reg.RAX (ctx.Depth - 1)
        emitE ctx (X64.shlImm Reg.RAX 32); emitE ctx (X64.sarImm Reg.RAX 32)
        finishUnary ctx I64; true

    // ---- conversions ----
    | I32WrapI64 ->
        loadRaw32 ctx Reg.RAX (ctx.Depth - 1); finishUnary ctx I32; true
    | I64ExtendI32S ->
        loadRaw32 ctx Reg.RAX (ctx.Depth - 1); emitE ctx (X64.movsxd Reg.RAX); finishUnary ctx I64; true
    | I64ExtendI32U ->
        loadRaw32 ctx Reg.RAX (ctx.Depth - 1); finishUnary ctx I64; true

    // ---- i32 arithmetic / bitwise ----
    | I32Add -> emitI32Alu ctx 0 X64.addRegReg32; true
    | I32Sub -> emitI32Alu ctx 5 subRegReg32; true
    | I32Mul ->
        match ctx.Locs.[ctx.Depth - 1] with
        | InGp r -> loadRaw32 ctx Reg.RAX (ctx.Depth - 2); emitE ctx (imulRegReg32 Reg.RAX r)
        | _ -> loadBinary ctx 4; emitE ctx (imulRegReg32 Reg.RAX Reg.RCX)
        finishBinary ctx I32; true
    | I32And -> emitI32Alu ctx 4 andRegReg32; true
    | I32Or -> emitI32Alu ctx 1 orRegReg32; true
    | I32Xor -> emitI32Alu ctx 6 xorRegReg32; true
    | I32DivS ->
        loadBinary ctx 4; emitI32DivRem ctx basePosition true false; finishBinary ctx I32; true
    | I32DivU ->
        loadBinary ctx 4; emitI32DivRem ctx basePosition false false; finishBinary ctx I32; true
    | I32RemS ->
        loadBinary ctx 4; emitI32DivRem ctx basePosition true true; finishBinary ctx I32; true
    | I32RemU ->
        loadBinary ctx 4; emitI32DivRem ctx basePosition false true; finishBinary ctx I32; true

    // ---- i32 shifts / rotates (count masked mod 32) ----
    | I32Shl ->
        match ctx.Locs.[ctx.Depth - 1] with
        | Const32 c ->
            loadRaw32 ctx Reg.RAX (ctx.Depth - 2)
            let sh = byte (c &&& 31u)
            if sh <> 0uy then emitE ctx (shlRegImm8_32 Reg.RAX sh)
        | _ -> loadBinary ctx 4; emitE ctx (shlRegCl32 Reg.RAX)
        finishBinary ctx I32; true
    | I32ShrS ->
        match ctx.Locs.[ctx.Depth - 1] with
        | Const32 c ->
            loadRaw32 ctx Reg.RAX (ctx.Depth - 2)
            let sh = byte (c &&& 31u)
            if sh <> 0uy then emitE ctx (sarRegImm8_32 Reg.RAX sh)
        | _ -> loadBinary ctx 4; emitE ctx (sarRegCl32 Reg.RAX)
        finishBinary ctx I32; true
    | I32ShrU ->
        match ctx.Locs.[ctx.Depth - 1] with
        | Const32 c ->
            loadRaw32 ctx Reg.RAX (ctx.Depth - 2)
            let sh = byte (c &&& 31u)
            if sh <> 0uy then emitE ctx (shrRegImm8_32 Reg.RAX sh)
        | _ -> loadBinary ctx 4; emitE ctx (shrRegCl32 Reg.RAX)
        finishBinary ctx I32; true
    | I32Rotl ->
        loadBinary ctx 4; emitE ctx (rolRegCl32 Reg.RAX); finishBinary ctx I32; true
    | I32Rotr ->
        loadBinary ctx 4; emitE ctx (rorRegCl32 Reg.RAX); finishBinary ctx I32; true

    // ---- i64 arithmetic / bitwise ----
    | I64Add -> emitI64Alu ctx 0 X64.addRegReg; true
    | I64Sub -> emitI64Alu ctx 5 X64.subRegReg; true
    | I64Mul ->
        match ctx.Locs.[ctx.Depth - 1] with
        | InGp r -> loadRaw ctx Reg.RAX (ctx.Depth - 2); emitE ctx (X64.imulRegReg Reg.RAX r)
        | _ -> loadBinary ctx 8; emitE ctx (X64.imulRegReg Reg.RAX Reg.RCX)
        finishBinary ctx I64; true
    | I64And -> emitI64Alu ctx 4 andRegReg; true
    | I64Or -> emitI64Alu ctx 1 orRegReg; true
    | I64Xor -> emitI64Alu ctx 6 xorRegReg; true
    | I64DivS ->
        loadBinary ctx 8; emitI64DivRem ctx basePosition true false; finishBinary ctx I64; true
    | I64DivU ->
        loadBinary ctx 8; emitI64DivRem ctx basePosition false false; finishBinary ctx I64; true
    | I64RemS ->
        loadBinary ctx 8; emitI64DivRem ctx basePosition true true; finishBinary ctx I64; true
    | I64RemU ->
        loadBinary ctx 8; emitI64DivRem ctx basePosition false true; finishBinary ctx I64; true

    // ---- i64 shifts / rotates (count masked mod 64) ----
    | I64Shl ->
        match ctx.Locs.[ctx.Depth - 1] with
        | Const64 v ->
            loadRaw ctx Reg.RAX (ctx.Depth - 2)
            let sh = int (v &&& 63UL)
            if sh <> 0 then emitE ctx (X64.shlImm Reg.RAX sh)
        | _ -> loadBinary ctx 8; emitE ctx (shlRegCl Reg.RAX)
        finishBinary ctx I64; true
    | I64ShrS ->
        match ctx.Locs.[ctx.Depth - 1] with
        | Const64 v ->
            loadRaw ctx Reg.RAX (ctx.Depth - 2)
            let sh = int (v &&& 63UL)
            if sh <> 0 then emitE ctx (X64.sarImm Reg.RAX sh)
        | _ -> loadBinary ctx 8; emitE ctx (sarRegCl Reg.RAX)
        finishBinary ctx I64; true
    | I64ShrU ->
        match ctx.Locs.[ctx.Depth - 1] with
        | Const64 v ->
            loadRaw ctx Reg.RAX (ctx.Depth - 2)
            let sh = int (v &&& 63UL)
            if sh <> 0 then emitE ctx (X64.shrImm Reg.RAX sh)
        | _ -> loadBinary ctx 8; emitE ctx (shrRegCl Reg.RAX)
        finishBinary ctx I64; true
    | I64Rotl ->
        loadBinary ctx 8; emitE ctx (rolRegCl Reg.RAX); finishBinary ctx I64; true
    | I64Rotr ->
        loadBinary ctx 8; emitE ctx (rorRegCl Reg.RAX); finishBinary ctx I64; true

    | _ -> false
