/// Linear-memory load/store classification and x64 emission for the direct
/// (baseline) Wasm emitter.
///
/// This helper owns only the width/signedness assembly of an access. The
/// checked address rule lives in Baseline (`ctx.Memory.CheckedBase`): it reads
/// the u32 address operand at the given slot, adds the full unsigned static
/// offset, proves `address + offset + width <= current length` in 64 bits,
/// scales the logical address by four for an exported tagged backing, and
/// leaves R11 = the byte to access (with the tag scale applied) and RAX = the
/// scaled logical address, jumping to the shared `trapOutOfBounds` stub on
/// failure. This module never recomputes bounds or a base pointer.
///
/// Values are raw bits in 8-byte operand slots: i32/f32 use the low 32 bits
/// (i32 results are canonical, upper half clear), i64/f64 use all 64. Native
/// private memory is addressed directly. An exported memory stores one 32-bit
/// Smi slot `(byte << 3) | 1` per logical byte, so a tagged access decodes or
/// encodes each byte through its own slot; this keeps unaligned and
/// overlapping accesses in byte order and never reads a neighbour. Narrow
/// loads widen by their wasm signedness (i64.load32_s is a MOVSXD); stores
/// truncate, writing the high byte first.
module WasmEngine.BaselineMemory

open Js.Asm.Encoding
open Js.Asm.X64Codec
open WasmEngine.Ast
open WasmEngine.BaselineCore

/// MOVSXD r64, r/m32 at [base], no displacement (REX.W 63 /r). Used for
/// `i64.load32_s`, whose widening to 64 bits a 32-bit move cannot express.
let private movsxdRegMem (dst: Reg) (baseReg: Reg) =
    let rexByte =
        0x48uy
        ||| (if int dst >= 8 then 0x04uy else 0uy)
        ||| (if int baseReg >= 8 then 0x01uy else 0uy)
    let rm = Reg.low3 baseReg
    if rm = 4 then
        // RSP/R12 has no [base] form; an empty SIB byte keeps base=rm.
        [| rexByte; 0x63uy; modrm 0b00 (Reg.low3 dst) 4; 0x24uy |]
    elif rm = 5 then
        // RBP/R13 with mod=00 encodes RIP-relative; force a zero displacement.
        [| rexByte; 0x63uy; modrm 0b01 (Reg.low3 dst) rm; 0uy |]
    else
        [| rexByte; 0x63uy; modrm 0b00 (Reg.low3 dst) rm |]

/// MOVSX/MOVZX r32, r/m8|r/m16 at [base] (no REX.W). Writing the 32-bit
/// destination clears the architectural upper half, so an i32 result leaves
/// RAX canonical even when the loaded byte or word is negative.
let private extendRegMem32 (opcode: byte) (dst: Reg) (baseReg: Reg) =
    let rexByte =
        if int dst >= 8 || int baseReg >= 8 then
            0x40uy
            ||| (if int dst >= 8 then 0x04uy else 0uy)
            ||| (if int baseReg >= 8 then 0x01uy else 0uy)
        else 0uy
    let prefix = if rexByte <> 0uy then [| rexByte |] else [||]
    let rm = Reg.low3 baseReg
    let modrmSib =
        if rm = 4 then [| modrm 0b00 (Reg.low3 dst) 4; 0x24uy |]
        elif rm = 5 then [| modrm 0b01 (Reg.low3 dst) rm; 0uy |]
        else [| modrm 0b00 (Reg.low3 dst) rm |]
    Array.concat [prefix; [| 0x0Fuy; opcode |]; modrmSib]

let private movsxRegMemByte32 (dst: Reg) (baseReg: Reg) = extendRegMem32 0xBEuy dst baseReg
let private movzxRegMemByte32 (dst: Reg) (baseReg: Reg) = extendRegMem32 0xB6uy dst baseReg
let private movsxRegMemWord32 (dst: Reg) (baseReg: Reg) = extendRegMem32 0xBFuy dst baseReg
let private movzxRegMemWord32 (dst: Reg) (baseReg: Reg) = extendRegMem32 0xB7uy dst baseReg

/// One memory instruction's shape.
type private MemOp =
    | Load of width: int * signed: bool * result: ValType
    | Store of width: int

/// The access an admitted load/store names. `ValueNone` for anything this
/// helper does not own (control, locals, memory.size/grow, ...).
let private parse (instr: Instr) : (MemArg * MemOp) voption =
    match instr with
    | I32Load m -> ValueSome (m, Load (4, false, I32))
    | I32Load8S m -> ValueSome (m, Load (1, true, I32))
    | I32Load8U m -> ValueSome (m, Load (1, false, I32))
    | I32Load16S m -> ValueSome (m, Load (2, true, I32))
    | I32Load16U m -> ValueSome (m, Load (2, false, I32))
    | I64Load m -> ValueSome (m, Load (8, false, I64))
    | I64Load8S m -> ValueSome (m, Load (1, true, I64))
    | I64Load8U m -> ValueSome (m, Load (1, false, I64))
    | I64Load16S m -> ValueSome (m, Load (2, true, I64))
    | I64Load16U m -> ValueSome (m, Load (2, false, I64))
    | I64Load32S m -> ValueSome (m, Load (4, true, I64))
    | I64Load32U m -> ValueSome (m, Load (4, false, I64))
    | F32Load m -> ValueSome (m, Load (4, false, F32))
    | F64Load m -> ValueSome (m, Load (8, false, F64))
    | I32Store m -> ValueSome (m, Store 4)
    | I32Store8 m -> ValueSome (m, Store 1)
    | I32Store16 m -> ValueSome (m, Store 2)
    | I64Store m -> ValueSome (m, Store 8)
    | I64Store8 m -> ValueSome (m, Store 1)
    | I64Store16 m -> ValueSome (m, Store 2)
    | I64Store32 m -> ValueSome (m, Store 4)
    | F32Store m -> ValueSome (m, Store 4)
    | F64Store m -> ValueSome (m, Store 8)
    | _ -> ValueNone

/// Pure stack effect for dead-code scanning and admission. `Result` is the
/// type the value is pushed as.
let classify (instr: Instr) : OpInfo voption =
    match parse instr with
    | ValueSome (_, Load (_, _, result)) ->
        ValueSome { Pops = 1; Pushes = 1; Result = ValueSome result }
    | ValueSome (_, Store _) ->
        ValueSome { Pops = 2; Pushes = 0; Result = ValueNone }
    | ValueNone -> ValueNone

/// Native (private) bytes: one move of the requested width. An i32 result uses
/// the 32-bit MOVSX/MOVZX form so RAX's upper half is architecturally zero even
/// for a negative narrow load; a 64-bit result (i64/f64, and i64.load32_s)
/// widens in RAX by its signedness.
let private nativeLoad (ctx: EmitContext) (width: int) (signed: bool) (result: ValType) =
    let emit = ctx.Chunk.Emit
    if result = I32 then
        match width, signed with
        | 4, _ -> emit (movReg32Mem Reg.RAX Reg.R11)
        | 2, true -> emit (movsxRegMemWord32 Reg.RAX Reg.R11)
        | 2, false -> emit (movzxRegMemWord32 Reg.RAX Reg.R11)
        | 1, true -> emit (movsxRegMemByte32 Reg.RAX Reg.R11)
        | 1, false -> emit (movzxRegMemByte32 Reg.RAX Reg.R11)
        | _ -> invalidArg "width" "unreachable i32 memory width"
    else
        match width, signed with
        | 8, _ -> emit (movRegMem Reg.RAX Reg.R11)
        | 4, true -> emit (movsxdRegMem Reg.RAX Reg.R11)
        | 4, false -> emit (movReg32Mem Reg.RAX Reg.R11)
        | 2, true -> emit (movsxRegMemWord Reg.RAX Reg.R11)
        | 2, false -> emit (movzxRegMemWord Reg.RAX Reg.R11)
        | 1, true -> emit (movsxRegMemByte Reg.RAX Reg.R11)
        | 1, false -> emit (movzxRegMemByte Reg.RAX Reg.R11)
        | _ -> invalidArg "width" "unreachable memory width"

/// Native (private) store: write the low `width` bytes of RDX.
let private nativeStore (ctx: EmitContext) (width: int) =
    let emit = ctx.Chunk.Emit
    match width with
    | 8 -> emit (movMemReg Reg.R11 Reg.RDX)
    | 4 -> emit (movMemReg32 Reg.R11 Reg.RDX)
    | 2 -> emit (movMemReg16 Reg.R11 Reg.RDX)
    | 1 -> emit (movMemReg8 Reg.R11 Reg.RDX)
    | _ -> invalidArg "width" "unreachable memory width"

/// Tagged load: low byte first, four bytes per Smi slot. 64-bit shifts keep
/// bytes 4..7 meaningful (a 32-bit shift by 32 is a no-op under x86's count
/// mask); a signed narrow load then sign-extends within its width.
let private taggedLoad (ctx: EmitContext) (width: int) (signed: bool) (result: ValType) =
    let emit = ctx.Chunk.Emit
    emit (mov32RegMemDisp32 Reg.RAX Reg.R11 0)
    emit (X64.shrImm Reg.RAX 3)
    for i in 1 .. width - 1 do
        emit (mov32RegMemDisp32 Reg.RCX Reg.R11 (int32 (i * 4)))
        emit (X64.shrImm Reg.RCX 3)
        emit (X64.shlImm Reg.RCX (i * 8))
        emit (orRegReg Reg.RAX Reg.RCX)
    if signed && width < 8 then
        if result = I32 then
            // 32-bit shifts keep RAX's upper half zero for a canonical i32.
            let shift = 32 - 8 * width
            emit (shlRegImm8_32 Reg.RAX (byte shift))
            emit (sarRegImm8_32 Reg.RAX (byte shift))
        else
            let shift = 64 - 8 * width
            emit (X64.shlImm Reg.RAX shift)
            emit (X64.sarImm Reg.RAX shift)

/// Tagged store: high byte first so a partial overwrite of the assembly
/// register cannot damage a byte not yet written. Each byte is one Smi slot
/// `(byte << 3) | 1`; untaken neighbour slots are left untouched.
let private taggedStore (ctx: EmitContext) (width: int) =
    let emit = ctx.Chunk.Emit
    for i in width - 1 .. -1 .. 0 do
        emit (X64.movRegReg Reg.RAX Reg.RDX)
        if i <> 0 then emit (X64.shrImm Reg.RAX (i * 8))
        emit (andImm32 Reg.RAX 255)
        emit (X64.shlImm Reg.RAX 3)
        emit (X64.orImm32 Reg.RAX 1)
        emit (movMemDisp32Reg32 Reg.R11 (int32 (i * 4)) Reg.RAX)

/// Emit one load/store. Returns false (context untouched) for instructions
/// this helper does not own; otherwise applies exactly the classified pops and
/// pushes and records the result type.
let emit (ctx: EmitContext) (instr: Instr) : bool =
    match parse instr with
    | ValueNone -> false
    | ValueSome (memArg, Load (width, signed, result)) ->
        // The address is the top operand and its slot is reused for the value.
        ctx.Memory.CheckedBase memArg (ctx.Depth - 1) width
        if ctx.Memory.Tagged then taggedLoad ctx width signed result
        else nativeLoad ctx width signed result
        popN ctx 1
        pushRax ctx result
        true
    | ValueSome (memArg, Store width) ->
        // Value on top, address below it. Read the value first: the address
        // computation and bound proof need no value register, and the store
        // happens only after `width` bytes are proven in bounds.
        loadValue ctx Reg.RDX (ctx.Depth - 1)
        ctx.Memory.CheckedBase memArg (ctx.Depth - 2) width
        if ctx.Memory.Tagged then taggedStore ctx width
        else nativeStore ctx width
        popN ctx 2
        true
