/// Linear-memory load/store classification and emission for the direct
/// (baseline) Wasm emitter.
///
/// This helper owns only the width/signedness assembly of an access. The
/// checked address rule lives in Baseline (`ctx.Memory.CheckedBase`): it reads
/// the u32 address operand at the given slot, adds the full unsigned static
/// offset, proves `address + offset + width <= current length` in 64 bits,
/// scales the logical address by four for an exported tagged backing, and
/// leaves the physical address in `BaselineCore.addressReg`,
/// jumping to the shared `trapOutOfBounds` stub on failure. This module never
/// recomputes bounds or a base pointer.
///
/// Values are raw bits in 8-byte operand slots: i32/f32 use the low 32 bits
/// (i32 results are canonical, upper half clear), i64/f64 use all 64. Native
/// private memory is addressed directly. An exported memory stores one 32-bit
/// Smi slot `(byte << 3) | 1` per logical byte. Shared tagged tails preserve
/// byte order and leave neighbouring slots untouched. Narrow loads widen by
/// their wasm signedness; stores truncate.
module WasmEngine.BaselineMemory

open System
open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface
open WasmEngine.Ast
open WasmEngine.BaselineCore
open WasmEngine.WasmConvention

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

/// One access of `width` bytes at [addressReg]: narrow loads extend by their
/// wasm signedness (an i32 result is re-canonicalised by `pushResult`'s W32
/// move); stores write the low `width` bytes of `scratch2`.
let private widthOfBytes (width: int) =
    match width with
    | 1 -> W8
    | 2 -> W16
    | 4 -> W32
    | 8 -> W64
    | _ -> invalidArg "width" "unreachable memory width"

let private nativeLoad (ctx: EmitContext) (width: int) (signed: bool) =
    ctx.Chunk.Emit(Masm.load (widthOfBytes width) signed result (Mem.at addressReg 0))

let private nativeStore (ctx: EmitContext) (width: int) =
    ctx.Chunk.Emit(Masm.store (widthOfBytes width) (Mem.at addressReg 0) scratch2)

/// Exported (tagged) memory: one Smi slot per logical byte (WasmPack owns the
/// encoding). Signed narrow results are sign-extended after decoding.
let private taggedLoad (ctx: EmitContext) (width: int) (signed: bool) =
    ctx.Chunk.Emit(WasmEngine.WasmPack.taggedLoadBytes width addressReg result scratch1)
    if signed && width < 8 then
        ctx.Chunk.Emit(Masm.extend true (widthOfBytes width) result result)

let private taggedStore (ctx: EmitContext) (width: int) =
    ctx.Chunk.Emit(WasmEngine.WasmPack.taggedStoreBytes width addressReg scratch2 scratch1)

/// memory.copy / fill / init and data.drop through the instance's bulk bridge:
/// bridge(instance, op | dataIdx << 32, dst | src << 32, len) -> 0 or a trap.
let private emitBulkBridgeCall (ctx: EmitContext) (op: int64) (dataIdx: int) (hasOperands: bool) =
    let chunk = ctx.Chunk
    flushAll ctx
    let opAndIdx = op ||| (int64 (uint32 dataIdx) <<< 32)
    if hasOperands then
        loadRaw32 ctx scratch3 (ctx.Depth - 3)
        loadRaw32 ctx scratch4 (ctx.Depth - 2)
        chunk.Emit(Masm.alu Shl W64 scratch4 scratch4 (Imm 32L))
        chunk.Emit(Masm.alu Or W64 scratch3 scratch3 (Rg scratch4))
        loadRaw32 ctx scratch4 (ctx.Depth - 1)
        popN ctx 3
    else
        chunk.Emit(Masm.movImm W64 scratch3 0L)
        chunk.Emit(Masm.movImm W64 scratch4 0L)
    // scratch3/scratch4 are never argument registers; the pools are flushed.
    chunk.Emit(moveToArg 0 ctx.Instance)
    chunk.Emit(Masm.movImm W64 (Abi.arg 1) opAndIdx)
    chunk.Emit(moveToArg 2 scratch3)
    chunk.Emit(moveToArg 3 scratch4)
    chunk.Emit(Masm.load W64 false result (Mem.at ctx.Instance WasmEngine.ToIR.InstanceLayout.BulkBridgeOffset))
    chunk.Emit(nativeCallInFrame result ctx.SpBelowFp)
    if hasOperands then
        trapIf ctx (CTest(false, W64, Abi.ret (), Rg(Abi.ret ()))) Traps.OutOfBounds

/// Emit one load/store or bulk memory instruction. Returns false (context
/// untouched) for instructions this helper does not own; otherwise applies
/// exactly the classified pops and pushes and records the result type.
let emit (ctx: EmitContext) (instr: Instr) : bool =
    match parse instr with
    | ValueNone ->
        match instr with
        | MemoryCopy -> emitBulkBridgeCall ctx 0L 0 true; true
        | MemoryFill -> emitBulkBridgeCall ctx 1L 0 true; true
        | MemoryInit dataIdx -> emitBulkBridgeCall ctx 2L dataIdx true; true
        | DataDrop dataIdx -> emitBulkBridgeCall ctx 3L dataIdx false; true
        | _ -> false
    | ValueSome (memArg, Load (width, signed, valType)) ->
        // The address is the top operand and its slot is reused for the value.
        ctx.Memory.CheckedBase memArg (ctx.Depth - 1) width
        if not ctx.Memory.Tagged && (valType = F32 || valType = F64) then
            ctx.Chunk.Emit(Masm.fLoad (precOf (valType = F64)) fscratch0 (Mem.at addressReg 0))
            popN ctx 1
            pushFResult ctx valType
        else
            if ctx.Memory.Tagged then taggedLoad ctx width signed
            else nativeLoad ctx width signed
            popN ctx 1
            pushResult ctx valType
        true
    | ValueSome (memArg, Store width) ->
        let valType = ctx.Types.[ctx.Depth - 1]
        if not ctx.Memory.Tagged && (valType = F32 || valType = F64) then
            loadToFp ctx fscratch1 (ctx.Depth - 1) (width = 8)
            ctx.Memory.CheckedBase memArg (ctx.Depth - 2) width
            ctx.Chunk.Emit(Masm.fStore (precOf (width = 8)) (Mem.at addressReg 0) fscratch1)
        else
            // Value on top, address below it. Read the value first: the address
            // computation and bound proof need no value register, and the store
            // happens only after `width` bytes are proven in bounds.
            loadValue ctx scratch2 (ctx.Depth - 1)
            ctx.Memory.CheckedBase memArg (ctx.Depth - 2) width
            if ctx.Memory.Tagged then taggedStore ctx width
            else nativeStore ctx width
        popN ctx 2
        true
