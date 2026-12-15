/// Atomic (0xFE) instruction classification and x64 emission for the direct
/// (baseline) Wasm emitter.
module WasmEngine.BaselineAtomic

open Js.Asm.Encoding
open Js.Asm.X64Codec
open WasmEngine.Ast
open WasmEngine.BaselineCore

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

let private loadPhysToRax (chunk: Chunk) (width: int) (baseReg: Reg) =
    match width with
    | 1 -> chunk.Emit(movzxRegMemByte Reg.RAX baseReg)
    | 2 -> chunk.Emit(movzxRegMemWord Reg.RAX baseReg)
    | 4 -> chunk.Emit(movReg32Mem Reg.RAX baseReg)
    | _ -> chunk.Emit(movRegMem Reg.RAX baseReg)

let private zeroExtendRax (chunk: Chunk) (width: int) =
    match width with
    | 1 -> chunk.Emit [| 0x0Fuy; 0xB6uy; 0xC0uy |]
    | 2 -> chunk.Emit [| 0x0Fuy; 0xB7uy; 0xC0uy |]
    | _ -> ()

let private emitAtomicBridgeCall (ctx: EmitContext) (op: int32) =
    let chunk = ctx.Chunk
    chunk.Emit(X64.movRegReg Reg.RSI Reg.R11)
    if op = 0 then
        chunk.Emit(xorRegReg32 Reg.RDI Reg.RDI)
        chunk.Emit(xorRegReg32 Reg.RCX Reg.RCX)
    else
        chunk.Emit(X64.movImm32 Reg.RDI (uint32 op))
    chunk.Emit(movRegMemDisp8 Reg.RAX ctx.Instance (int8 WasmEngine.ToIR.InstanceLayout.AtomicBridgeOffset))
    chunk.Emit(X64.movRegReg Reg.R10 Reg.RSP)
    chunk.Emit(andImmBest Reg.RSP -16)
    chunk.Emit(X64.subImmBest Reg.RSP 8)
    chunk.Emit(X64.push Reg.R10)
    chunk.Emit(X64.callReg Reg.RAX)
    chunk.Emit(X64.pop Reg.RSP)

let private emitRmw (ctx: EmitContext) (op: AtomicRmwOp) (vt: ValType) (width: int) (memArg: MemArg) =
    let chunk = ctx.Chunk
    if width = 8 then loadRaw ctx Reg.RDX (ctx.Depth - 1)
    else loadRaw32 ctx Reg.RDX (ctx.Depth - 1)
    ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 2) width
    match op with
    | AtomicRmwOp.Xchg ->
        chunk.Emit(if width = 8 then X64.movRegReg Reg.RAX Reg.RDX else movRegReg32 Reg.RAX Reg.RDX)
        chunk.Emit(xchgMemReg width Reg.R11 Reg.RAX)
        zeroExtendRax chunk width
    | AtomicRmwOp.Add ->
        chunk.Emit(if width = 8 then X64.movRegReg Reg.RAX Reg.RDX else movRegReg32 Reg.RAX Reg.RDX)
        chunk.Emit(lockXaddMemReg width Reg.R11 Reg.RAX)
        zeroExtendRax chunk width
    | AtomicRmwOp.Sub ->
        chunk.Emit(if width = 8 then X64.movRegReg Reg.RAX Reg.RDX else movRegReg32 Reg.RAX Reg.RDX)
        chunk.Emit(if width = 8 then [| 0x48uy; 0xF7uy; 0xD8uy |] else [| 0xF7uy; 0xD8uy |])
        chunk.Emit(lockXaddMemReg width Reg.R11 Reg.RAX)
        zeroExtendRax chunk width
    | AtomicRmwOp.And | AtomicRmwOp.Or | AtomicRmwOp.Xor ->
        let opByte =
            match op with
            | AtomicRmwOp.And -> 0x21uy
            | AtomicRmwOp.Or -> 0x09uy
            | _ -> 0x31uy
        let loopLabel = sprintf "atomic_cas_%d" chunk.Position
        loadPhysToRax chunk width Reg.R11
        chunk.Label loopLabel
        chunk.Emit(X64.movRegReg Reg.RCX Reg.RAX)
        chunk.Emit [| 0x48uy; opByte; 0xD1uy |] // op rcx, rdx
        chunk.Emit(lockCmpxchgMemReg width Reg.R11 Reg.RCX)
        chunk.Jump(X64.jneRel32 0, loopLabel)
        zeroExtendRax chunk width
    popN ctx 2
    pushRax ctx vt

/// Emit one 0xFE atomic instruction. Returns false (context untouched) for
/// instructions owned by other families.
let emit (ctx: EmitContext) (instr: Instr) : bool =
    match instr with
    | AtomicFence ->
        ctx.Chunk.Emit(mfence ())
        true
    | I32AtomicLoad memArg ->
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 1) 4
        loadPhysToRax ctx.Chunk 4 Reg.R11
        popN ctx 1; pushRax ctx I32; true
    | I64AtomicLoad memArg ->
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 1) 8
        loadPhysToRax ctx.Chunk 8 Reg.R11
        popN ctx 1; pushRax ctx I64; true
    | I32AtomicLoad8U memArg ->
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 1) 1
        loadPhysToRax ctx.Chunk 1 Reg.R11
        popN ctx 1; pushRax ctx I32; true
    | I32AtomicLoad16U memArg ->
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 1) 2
        loadPhysToRax ctx.Chunk 2 Reg.R11
        popN ctx 1; pushRax ctx I32; true
    | I64AtomicLoad8U memArg ->
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 1) 1
        loadPhysToRax ctx.Chunk 1 Reg.R11
        popN ctx 1; pushRax ctx I64; true
    | I64AtomicLoad16U memArg ->
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 1) 2
        loadPhysToRax ctx.Chunk 2 Reg.R11
        popN ctx 1; pushRax ctx I64; true
    | I64AtomicLoad32U memArg ->
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 1) 4
        loadPhysToRax ctx.Chunk 4 Reg.R11
        popN ctx 1; pushRax ctx I64; true
    | I32AtomicStore memArg | I64AtomicStore32 memArg ->
        loadRaw32 ctx Reg.RDX (ctx.Depth - 1)
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 2) 4
        ctx.Chunk.Emit(xchgMemReg 4 Reg.R11 Reg.RDX)
        popN ctx 2; true
    | I64AtomicStore memArg ->
        loadRaw ctx Reg.RDX (ctx.Depth - 1)
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 2) 8
        ctx.Chunk.Emit(xchgMemReg 8 Reg.R11 Reg.RDX)
        popN ctx 2; true
    | I32AtomicStore8 memArg | I64AtomicStore8 memArg ->
        loadRaw32 ctx Reg.RDX (ctx.Depth - 1)
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 2) 1
        ctx.Chunk.Emit(xchgMemReg 1 Reg.R11 Reg.RDX)
        popN ctx 2; true
    | I32AtomicStore16 memArg | I64AtomicStore16 memArg ->
        loadRaw32 ctx Reg.RDX (ctx.Depth - 1)
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 2) 2
        ctx.Chunk.Emit(xchgMemReg 2 Reg.R11 Reg.RDX)
        popN ctx 2; true
    | AtomicRmw(op, vt, width, memArg) ->
        emitRmw ctx op vt width memArg
        true
    | AtomicCmpXchg(vt, width, memArg) ->
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 3) width
        if width = 8 then
            loadRaw ctx Reg.RDX (ctx.Depth - 1)
            loadRaw ctx Reg.RAX (ctx.Depth - 2)
        else
            loadRaw32 ctx Reg.RDX (ctx.Depth - 1)
            loadRaw32 ctx Reg.RAX (ctx.Depth - 2)
        ctx.Chunk.Emit(lockCmpxchgMemReg width Reg.R11 Reg.RDX)
        zeroExtendRax ctx.Chunk width
        popN ctx 3
        pushRax ctx vt
        true
    | MemoryAtomicNotify memArg ->
        flushAll ctx
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 2) 4
        if not ctx.Memory.IsShared then
            popN ctx 2
            pushConst32 ctx I32 0u
        else
            loadRaw32 ctx Reg.RDX (ctx.Depth - 1)
            emitAtomicBridgeCall ctx 0
            popN ctx 2
            pushRax ctx I32
        true
    | MemoryAtomicWait32 memArg ->
        flushAll ctx
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 3) 4
        if not ctx.Memory.IsShared then
            trap ctx Traps.ExpectedSharedMemory
            popN ctx 3
            pushConst32 ctx I32 0u
        else
            loadRaw32 ctx Reg.RDX (ctx.Depth - 2)
            loadRaw ctx Reg.RCX (ctx.Depth - 1)
            emitAtomicBridgeCall ctx 1
            popN ctx 3
            pushRax ctx I32
        true
    | MemoryAtomicWait64 memArg ->
        flushAll ctx
        ctx.Memory.CheckedAtomicBase memArg (ctx.Depth - 3) 8
        if not ctx.Memory.IsShared then
            trap ctx Traps.ExpectedSharedMemory
            popN ctx 3
            pushConst32 ctx I32 0u
        else
            loadRaw ctx Reg.RDX (ctx.Depth - 2)
            loadRaw ctx Reg.RCX (ctx.Depth - 1)
            emitAtomicBridgeCall ctx 2
            popN ctx 3
            pushRax ctx I32
        true
    | _ -> false
