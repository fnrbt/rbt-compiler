/// Shared primitives for the direct x64 Wasm baseline emitter and its
/// opcode-family helpers.
///
/// This module owns exactly two things: the tiny rel32 assembler every unit
/// uses, and the raw 64-bit operand-slot view (`EmitContext`) helpers emit
/// against. It knows nothing about any instruction family, any Wasm opcode
/// name, or the module it is compiling: a helper receives a context, reads
/// and writes raw slot words at explicit widths, and records the stack effect
/// it applied. Names below describe the *x64* operation, not a Wasm one.
///
/// Slot convention (identical to the checked tier's frame):
///   operand slot i   = [rbp - 16 - 8*i]      (8 bytes, low slot is the stack top)
///   parameter i      = [rbp + 40 + 8*i]
///   declared local j = [rbp - (16 + 8*maxDepth) - 8*j]
/// A value is raw bits. A 32-bit value occupies the low 32 bits; its upper
/// half is not part of the value, so every 32-bit operation uses 32-bit
/// moves (which zero-extend) and never interprets the upper half. A 64-bit
/// value uses all 64 bits.
module WasmEngine.BaselineCore

open System
open System.Collections.Generic
open System.Buffers.Binary
open Js.Asm.Encoding
open Js.Asm.X64Codec
open WasmEngine.Ast

// ============================================================================
// Assembler
// ============================================================================

/// A tiny rel32 assembler. All branches are intra-chunk; the resulting unit
/// contains no external relocation and therefore needs no adapter patches.
type Chunk() =
    let code = ResizeArray<byte>(256)
    let labels = Dictionary<string, int>(StringComparer.Ordinal)
    let mutable fixups: (int * string) list = []

    member _.Position = code.Count
    member _.Emit(bytes: byte[]) = code.AddRange bytes

    /// Fixed RBP-relative slot moves need no intermediate instruction array.
    member _.EmitSlot(reg: Reg, index: int, is64: bool, isLoad: bool) =
        let high = int reg >= 8
        if is64 then code.Add(if high then 0x4Cuy else 0x48uy)
        elif high then code.Add 0x44uy
        code.Add(if isLoad then 0x8Buy else 0x89uy)
        let disp = -16 - 8 * index
        if disp >= -128 && disp <= 127 then
            code.Add(modrm 0b01 (Reg.low3 reg) 5)
            code.Add(byte disp)
        else
            code.Add(modrm 0b10 (Reg.low3 reg) 5)
            code.Add(byte disp)
            code.Add(byte (disp >>> 8))
            code.Add(byte (disp >>> 16))
            code.Add(byte (disp >>> 24))

    member _.Label(name: string) =
        if labels.ContainsKey name then failwithf "Duplicate baseline label %s" name
        labels.[name] <- code.Count

    /// Emit a rel32 branch whose four displacement bytes are patched later.
    member _.Jump(encoding: byte[], target: string) =
        code.AddRange encoding
        fixups <- (code.Count - 4, target) :: fixups

    member _.Finish() =
        let bytes = code.ToArray()
        for position, target in fixups do
            match labels.TryGetValue target with
            | true, label ->
                let relative = label - (position + 4)
                BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(position, 4), int32 relative)
            | _ -> failwithf "Unresolved baseline label %s" target
        labels, bytes

// ============================================================================
// Value transport
// ============================================================================

/// Raw width in bytes of one stack word of a Wasm type. A float32 and an
/// i32 both occupy four bytes; a float64 and an i64 eight.
let widthOf (t: ValType) =
    match t with
    | I32 | F32 -> 4
    | I64 | F64 -> 8

let isFloat = function
    | F32 | F64 -> true
    | I32 | I64 -> false

/// Static operand-stack effect of one instruction. This is all the dead-code
/// scan needs; the emitter tracks concrete slot types separately.
[<Struct>]
type OpInfo =
    { Pops: int
      Pushes: int
      Result: ValType voption }

/// Fixed trap-stub labels. Baseline emits a stub for each name a body can
/// reach; helpers only ever jump to one of these names.
module Traps =
    [<Literal>]
    let OutOfBounds = "trapOutOfBounds"
    [<Literal>]
    let DivideByZero = "trapDivideByZero"
    [<Literal>]
    let IntegerOverflow = "trapOverflow"
    [<Literal>]
    let InvalidConversion = "trapInvalidConversion"

/// Linear-memory services supplied by the baseline emitter. `CheckedBase`
/// proves `u32 address + u32 static offset + width <= current length` in
/// 64-bit arithmetic, jumps to `Traps.OutOfBounds` when it does not, and on
/// success returns the first physical byte in RAX for tagged backing or R11
/// for private memory, preserving RDX (store value). `addressSlot` is absolute.
type MemoryContext =
    { Tagged: bool
      /// This module's checked page maximum (Validation.memoryMaxPages).
      MaxPages: int
      CheckedBase: MemArg -> int -> int -> unit }

/// Mutable per-body emission context. Operand slot types live here so a
/// helper can load or store a value at its natural width without re-deriving
/// the Wasm stack typing.
type EmitContext =
    { Chunk: Chunk
      /// Current operand-stack height. Slot i is [rbp - 16 - 8*i], and
      /// Types.[i] is the type of the value in that slot.
      mutable Depth: int
      Types: ValType[]
      /// The instance pointer register (RBX in a baseline body).
      Instance: Reg
      Memory: MemoryContext }

/// Operand slot `index` relative to RBP (8 bytes).
let slotOffset (index: int) = -16 - 8 * index

let loadRaw (ctx: EmitContext) (reg: Reg) (index: int) =
    ctx.Chunk.EmitSlot(reg, index, true, true)

let loadRaw32 (ctx: EmitContext) (reg: Reg) (index: int) =
    ctx.Chunk.EmitSlot(reg, index, false, true)

let storeRaw (ctx: EmitContext) (reg: Reg) (index: int) =
    ctx.Chunk.EmitSlot(reg, index, true, false)

let storeRaw32 (ctx: EmitContext) (reg: Reg) (index: int) =
    ctx.Chunk.EmitSlot(reg, index, false, false)

/// Width-aware slot load/store driven by the recorded slot type.
let loadValue (ctx: EmitContext) (reg: Reg) (index: int) =
    if widthOf ctx.Types.[index] = 4 then loadRaw32 ctx reg index
    else loadRaw ctx reg index

let storeValue (ctx: EmitContext) (reg: Reg) (index: int) =
    if widthOf ctx.Types.[index] = 4 then storeRaw32 ctx reg index
    else storeRaw ctx reg index

/// Store the result in RAX into the current top slot as type `t`.
let pushRax (ctx: EmitContext) (t: ValType) =
    ctx.Types.[ctx.Depth] <- t
    if widthOf t = 4 then storeRaw32 ctx Reg.RAX ctx.Depth
    else storeRaw ctx Reg.RAX ctx.Depth
    ctx.Depth <- ctx.Depth + 1

/// Push a type without storing a value (the producer already wrote the slot).
let pushType (ctx: EmitContext) (t: ValType) =
    ctx.Types.[ctx.Depth] <- t
    ctx.Depth <- ctx.Depth + 1

let popN (ctx: EmitContext) (count: int) =
    ctx.Depth <- ctx.Depth - count

/// Emit an unconditional jump to a fixed trap stub.
let trap (ctx: EmitContext) (label: string) =
    ctx.Chunk.Jump(X64.jmpRel32 0, label)
