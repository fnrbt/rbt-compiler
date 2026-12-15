/// Linear-memory load/store classification and x64 emission for the direct
/// (baseline) Wasm emitter.
///
/// This helper owns only the width/signedness assembly of an access. The
/// checked address rule lives in Baseline (`ctx.Memory.CheckedBase`): it reads
/// the u32 address operand at the given slot, adds the full unsigned static
/// offset, proves `address + offset + width <= current length` in 64 bits,
/// scales the logical address by four for an exported tagged backing, and
/// leaves the byte address in RAX for tagged memory or R11 for private memory,
/// jumping to the shared `trapOutOfBounds` stub on failure. This module never
/// recomputes bounds or a base pointer.
///
/// Values are raw bits in 8-byte operand slots: i32/f32 use the low 32 bits
/// (i32 results are canonical, upper half clear), i64/f64 use all 64. Native
/// private memory is addressed directly. An exported memory stores one 32-bit
/// Smi slot `(byte << 3) | 1` per logical byte. Shared tagged tails preserve
/// byte order and leave neighbouring slots untouched. Narrow loads widen by
/// their wasm signedness (i64.load32_s is a MOVSXD); stores truncate.
module WasmEngine.BaselineMemory

open System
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
    | ValueNone ->
        match instr with
        | MemoryCopy | MemoryFill | MemoryInit _ ->
            ValueSome { Pops = 3; Pushes = 0; Result = ValueNone }
        | DataDrop _ ->
            ValueSome { Pops = 0; Pushes = 0; Result = ValueNone }
        | _ -> ValueNone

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

/// The shared tail decodes the checked tagged address in RAX into raw bits.
/// Widen signed narrow results after decoding, preserving canonical i32s.
let private taggedLoad (ctx: EmitContext) (width: int) (signed: bool) (result: ValType) =
    let emit = ctx.Chunk.Emit
    emit (WasmEngine.WasmPack.taggedLoadTail width)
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

/// The shared tail encodes the low bytes of RDX at the checked address in RAX.
let private taggedStore (ctx: EmitContext) (width: int) =
    ctx.Chunk.Emit (WasmEngine.WasmPack.taggedStoreTail width)

let private emitBulkBridgeCall (ctx: EmitContext) (op: int64) (dataIdx: int) (hasOperands: bool) =
    let chunk = ctx.Chunk
    flushAll ctx
    let opAndIdx = op ||| (int64 (uint32 dataIdx) <<< 32)
    if hasOperands then
        loadRaw32 ctx Reg.R10 (ctx.Depth - 3)
        loadRaw32 ctx Reg.R11 (ctx.Depth - 2)
        chunk.Emit(X64.shlImm Reg.R11 32)
        chunk.Emit(orRegReg Reg.R10 Reg.R11)
        loadRaw32 ctx Reg.R11 (ctx.Depth - 1)
        popN ctx 3
    if OperatingSystem.IsWindows() then
        chunk.Emit(X64.movRegReg Reg.RCX ctx.Instance)
        chunk.Emit(X64.movImm64 Reg.RDX (uint64 opAndIdx))
        if hasOperands then
            chunk.Emit(X64.movRegReg Reg.R8 Reg.R10)
            chunk.Emit(X64.movRegReg Reg.R9 Reg.R11)
        else
            chunk.Emit(xorRegReg32 Reg.R8 Reg.R8)
            chunk.Emit(xorRegReg32 Reg.R9 Reg.R9)
    else
        chunk.Emit(X64.movRegReg Reg.RDI ctx.Instance)
        chunk.Emit(X64.movImm64 Reg.RSI (uint64 opAndIdx))
        if hasOperands then
            chunk.Emit(X64.movRegReg Reg.RDX Reg.R10)
            chunk.Emit(X64.movRegReg Reg.RCX Reg.R11)
        else
            chunk.Emit(xorRegReg32 Reg.RDX Reg.RDX)
            chunk.Emit(xorRegReg32 Reg.RCX Reg.RCX)
    chunk.Emit(movRegMemDisp32 Reg.RAX ctx.Instance (int32 WasmEngine.ToIR.InstanceLayout.BulkBridgeOffset))
    chunk.Emit(X64.movRegReg Reg.R10 Reg.RSP)
    chunk.Emit(andImmBest Reg.RSP -16)
    chunk.Emit(X64.subImmBest Reg.RSP 8)
    chunk.Emit(X64.push Reg.R10)
    if OperatingSystem.IsWindows() then
        chunk.Emit(X64.subImmBest Reg.RSP 32)
    chunk.Emit(X64.callReg Reg.RAX)
    if OperatingSystem.IsWindows() then
        chunk.Emit(X64.addImmBest Reg.RSP 32)
    chunk.Emit(X64.pop Reg.RSP)
    if hasOperands then
        chunk.Emit(testRegReg Reg.RAX Reg.RAX)
        chunk.Jump(X64.jneRel32 0, Traps.OutOfBounds)

/// Emit one load/store or bulk memory instruction. Returns false (context
/// untouched) for instructions this helper does not own; otherwise applies
/// exactly the classified pops and pushes and records the result type.
let emit (ctx: EmitContext) (instr: Instr) : bool =
    match parse instr with
    | ValueNone ->
        match instr with
        | MemoryCopy ->
            emitBulkBridgeCall ctx 0L 0 true
            true
        | MemoryFill ->
            emitBulkBridgeCall ctx 1L 0 true
            true
        | MemoryInit dataIdx ->
            emitBulkBridgeCall ctx 2L dataIdx true
            true
        | DataDrop dataIdx ->
            emitBulkBridgeCall ctx 3L dataIdx false
            true
        | _ -> false
    | ValueSome (memArg, Load (width, signed, result)) ->
        if not ctx.Memory.Tagged && (result = F32 || result = F64) then
            ctx.Memory.CheckedBase memArg (ctx.Depth - 1) width
            ctx.Chunk.Emit(if result = F64 then movsdXmmMemReg Xmm.Xmm0 Reg.R11 else movssXmmMemReg Xmm.Xmm0 Reg.R11)
            popN ctx 1
            pushXmm0 ctx result
        else
            // The address is the top operand and its slot is reused for the value.
            ctx.Memory.CheckedBase memArg (ctx.Depth - 1) width
            if ctx.Memory.Tagged then taggedLoad ctx width signed result
            else nativeLoad ctx width signed result
            popN ctx 1
            pushRax ctx result
        true
    | ValueSome (memArg, Store width) ->
        let valType = ctx.Types.[ctx.Depth - 1]
        if not ctx.Memory.Tagged && (valType = F32 || valType = F64) then
            loadToXmm ctx Xmm.Xmm0 (ctx.Depth - 1) (width = 8)
            ctx.Memory.CheckedBase memArg (ctx.Depth - 2) width
            ctx.Chunk.Emit(if width = 8 then movsdMemRegXmm Reg.R11 Xmm.Xmm0 else movssMemRegXmm Reg.R11 Xmm.Xmm0)
        else
            // Value on top, address below it. Read the value first: the address
            // computation and bound proof need no value register, and the store
            // happens only after `width` bytes are proven in bounds.
            loadValue ctx Reg.RDX (ctx.Depth - 1)
            ctx.Memory.CheckedBase memArg (ctx.Depth - 2) width
            if ctx.Memory.Tagged then taggedStore ctx width
            else nativeStore ctx width
        popN ctx 2
        true
