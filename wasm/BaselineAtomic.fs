/// Atomic (0xFE) instruction classification and emission for the direct
/// (baseline) Wasm emitter. Every access is a sequentially consistent Masm
/// atomic (AtomicLoad / AtomicStore / AtomicRmw / CompareExchange / Fence);
/// narrow results are zero-extended (`Masm.atomic*` load/return the old value
/// zero-extended to the register).
module WasmEngine.BaselineAtomic

open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface
open WasmEngine.Ast
open WasmEngine.BaselineCore
open WasmEngine.WasmConvention

/// Static operand-stack effect of one 0xFE instruction, or ValueNone.
let classify (instr: Instr) : OpInfo voption =
    match instr with
    | AtomicFence -> ValueSome { Pops = 0; Pushes = 0; Result = ValueNone }
    | MemoryAtomicNotify _ -> ValueSome { Pops = 2; Pushes = 1; Result = ValueSome I32 }
    | MemoryAtomicWait32 _ | MemoryAtomicWait64 _ -> ValueSome { Pops = 3; Pushes = 1; Result = ValueSome I32 }
    | I32AtomicLoad _ | I32AtomicLoad8U _ | I32AtomicLoad16U _ ->
        ValueSome { Pops = 1; Pushes = 1; Result = ValueSome I32 }
    | I64AtomicLoad _ | I64AtomicLoad8U _ | I64AtomicLoad16U _ | I64AtomicLoad32U _ ->
        ValueSome { Pops = 1; Pushes = 1; Result = ValueSome I64 }
    | I32AtomicStore _ | I32AtomicStore8 _ | I32AtomicStore16 _
    | I64AtomicStore _ | I64AtomicStore8 _ | I64AtomicStore16 _ | I64AtomicStore32 _ ->
        ValueSome { Pops = 2; Pushes = 0; Result = ValueNone }
    | AtomicRmw(_, vt, _, _) -> ValueSome { Pops = 2; Pushes = 1; Result = ValueSome vt }
    | AtomicCmpXchg(vt, _, _) -> ValueSome { Pops = 3; Pushes = 1; Result = ValueSome vt }
    | _ -> ValueNone

/// Whether an admitted 0xFE instruction touches linear memory.
let usesMemory = function
    | AtomicFence -> false
    | instr -> (classify instr).IsSome

let private widthOfBytes (width: int) =
    match width with
    | 1 -> W8
    | 2 -> W16
    | 4 -> W32
    | _ -> W64

let private at = Mem.at addressReg 0

/// atomic bridge(op, address, arg1, arg2): op 0 = notify(count in arg1),
/// 1 = wait32(expected, timeout), 2 = wait64(expected, timeout). The address
/// is in `addressReg`, arg1 in `scratch2`, arg2 in `scratch1`. Pools are
/// flushed by the caller.
let private emitAtomicBridgeCall (ctx: EmitContext) (op: int32) =
    let chunk = ctx.Chunk
    // Stage everything outside the argument registers first.
    chunk.Emit(Masm.mov W64 scratch3 scratch2)
    if op = 0 then chunk.Emit(Masm.movImm W64 scratch1 0L)
    chunk.Emit(Masm.mov W64 result scratch1)
    chunk.Emit(Masm.movImm W32 (Abi.arg 0) (int64 op))
    chunk.Emit(moveToArg 1 addressReg)
    chunk.Emit(moveToArg 2 scratch3)
    chunk.Emit(moveToArg 3 result)
    chunk.Emit(Masm.load W64 false scratch3 (Mem.at ctx.Instance WasmEngine.ToIR.InstanceLayout.AtomicBridgeOffset))
    chunk.Emit(nativeCallInFrame scratch3 ctx.SpBelowFp)
    chunk.Emit(nativeResultToResult ())

let private emitRmw (ctx: EmitContext) (op: AtomicRmwOp) (vt: ValType) (width: int) (memArg: MemArg) =
    let w = widthOfBytes width
    if width = 8 then loadRaw ctx scratch2 (ctx.Depth - 1)
    else loadRaw32 ctx scratch2 (ctx.Depth - 1)
    ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 2) width
    let aop =
        match op with
        | AtomicRmwOp.Add -> AAdd
        | AtomicRmwOp.Sub -> ASub
        | AtomicRmwOp.And -> AAnd
        | AtomicRmwOp.Or -> AOr
        | AtomicRmwOp.Xor -> AXor
        | _ -> AXchg
    ctx.Chunk.Emit(Masm.atomicRmw aop w result at scratch2)
    popN ctx 2
    pushResult ctx vt

let private atomicLoad (ctx: EmitContext) (width: int) (t: ValType) (memArg: MemArg) =
    ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 1) width
    ctx.Chunk.Emit(Masm.atomicLoad (widthOfBytes width) result at)
    popN ctx 1
    pushResult ctx t

let private atomicStore (ctx: EmitContext) (width: int) (memArg: MemArg) =
    if width = 8 then loadRaw ctx scratch2 (ctx.Depth - 1)
    else loadRaw32 ctx scratch2 (ctx.Depth - 1)
    ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 2) width
    ctx.Chunk.Emit(Masm.atomicStore (widthOfBytes width) at scratch2)
    popN ctx 2

/// Emit one 0xFE atomic instruction. Returns false (context untouched) for
/// instructions owned by other families.
let emit (ctx: EmitContext) (instr: Instr) : bool =
    match instr with
    | AtomicFence ->
        ctx.Chunk.Emit(Masm.fence ())
        true
    | I32AtomicLoad memArg -> atomicLoad ctx 4 I32 memArg; true
    | I64AtomicLoad memArg -> atomicLoad ctx 8 I64 memArg; true
    | I32AtomicLoad8U memArg -> atomicLoad ctx 1 I32 memArg; true
    | I32AtomicLoad16U memArg -> atomicLoad ctx 2 I32 memArg; true
    | I64AtomicLoad8U memArg -> atomicLoad ctx 1 I64 memArg; true
    | I64AtomicLoad16U memArg -> atomicLoad ctx 2 I64 memArg; true
    | I64AtomicLoad32U memArg -> atomicLoad ctx 4 I64 memArg; true
    | I32AtomicStore memArg | I64AtomicStore32 memArg -> atomicStore ctx 4 memArg; true
    | I64AtomicStore memArg -> atomicStore ctx 8 memArg; true
    | I32AtomicStore8 memArg | I64AtomicStore8 memArg -> atomicStore ctx 1 memArg; true
    | I32AtomicStore16 memArg | I64AtomicStore16 memArg -> atomicStore ctx 2 memArg; true
    | AtomicRmw(op, vt, width, memArg) ->
        emitRmw ctx op vt width memArg
        true
    | AtomicCmpXchg(vt, width, memArg) ->
        let w = widthOfBytes width
        // replacement -> scratch2, expected -> scratch3 (before the checked
        // base, which clobbers result and scratch1).
        if width = 8 then
            loadRaw ctx scratch2 (ctx.Depth - 1)
            loadRaw ctx scratch3 (ctx.Depth - 2)
        else
            loadRaw32 ctx scratch2 (ctx.Depth - 1)
            loadRaw32 ctx scratch3 (ctx.Depth - 2)
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 3) width
        // Only the low `width` bytes of expected take part in the compare.
        if width < 8 then ctx.Chunk.Emit(Masm.extend false w scratch3 scratch3)
        ctx.Chunk.Emit(Masm.compareExchange w result at scratch3 scratch2)
        popN ctx 3
        pushResult ctx vt
        true
    | MemoryAtomicNotify memArg ->
        flushAll ctx
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 2) 4
        if not ctx.Memory.IsShared then
            popN ctx 2
            pushConst32 ctx I32 0u
        else
            loadRaw32 ctx scratch2 (ctx.Depth - 1)
            emitAtomicBridgeCall ctx 0
            popN ctx 2
            pushResult ctx I32
        true
    | MemoryAtomicWait32 memArg | MemoryAtomicWait64 memArg ->
        let is64 = (match instr with MemoryAtomicWait64 _ -> true | _ -> false)
        flushAll ctx
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 3) (if is64 then 8 else 4)
        if not ctx.Memory.IsShared then
            trap ctx Traps.ExpectedSharedMemory
            popN ctx 3
            pushConst32 ctx I32 0u
        else
            if is64 then loadRaw ctx scratch2 (ctx.Depth - 2)
            else loadRaw32 ctx scratch2 (ctx.Depth - 2)
            loadRaw ctx scratch1 (ctx.Depth - 1)
            emitAtomicBridgeCall ctx (if is64 then 2 else 1)
            popN ctx 3
            pushResult ctx I32
        true
    | _ -> false
