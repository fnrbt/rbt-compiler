/// WebAssembly complete codec - Main API
module Wasm.Codec

open Js.BinStruct.TypedCodec
open System

// Import instruction type modules
open Wasm.Core
open Wasm.Extended
open Wasm.SIMD
open Wasm.Atomic

// ============================================================================
// Common Types
// ============================================================================

type WasmBuffer() =
    let buf = ResizeArray<byte>()
    member _.Emit(bytes: byte[]) = buf.AddRange(bytes)
    member _.ToArray() = buf.ToArray()
    member _.Length = buf.Count

type BlockType = Empty | I32 | I64 | F32 | F64 | TypeIdx of uint32

let blockTypeValue = function
    | Empty -> 0x40UL | I32 -> 0x7FUL | I64 -> 0x7EUL
    | F32 -> 0x7DUL | F64 -> 0x7CUL | TypeIdx idx -> uint64 idx

type RefType = FuncRef | ExternRef

let refTypeValue = function FuncRef -> 0x70UL | ExternRef -> 0x6FUL

// ============================================================================
// Helper Emitters - Control Flow
// ============================================================================

let emitUnreachable (code: WasmBuffer) = code.Emit(encode<Unreachable> { Opcode = 0UL })
let emitNop (code: WasmBuffer) = code.Emit(encode<Nop> { Opcode = 0UL })
let emitBlock (code: WasmBuffer) bt = code.Emit(encode<Block> { Opcode = 0UL; BlockType = blockTypeValue bt })
let emitLoop (code: WasmBuffer) bt = code.Emit(encode<Loop> { Opcode = 0UL; BlockType = blockTypeValue bt })
let emitIf (code: WasmBuffer) bt = code.Emit(encode<If> { Opcode = 0UL; BlockType = blockTypeValue bt })
let emitElse (code: WasmBuffer) = code.Emit(encode<Else> { Opcode = 0UL })
let emitEnd (code: WasmBuffer) = code.Emit(encode<End> { Opcode = 0UL })
let emitBr (code: WasmBuffer) idx = code.Emit(encode<Br> { Opcode = 0UL; LabelIdx = uint64 idx })
let emitBrIf (code: WasmBuffer) idx = code.Emit(encode<BrIf> { Opcode = 0UL; LabelIdx = uint64 idx })
let emitReturn (code: WasmBuffer) = code.Emit(encode<Return> { Opcode = 0UL })
let emitCall (code: WasmBuffer) idx = code.Emit(encode<Call> { Opcode = 0UL; FuncIdx = uint64 idx })

// ============================================================================
// Helper Emitters - Variables
// ============================================================================

let emitLocalGet (code: WasmBuffer) idx = code.Emit(encode<LocalGet> { Opcode = 0UL; LocalIdx = uint64 idx })
let emitLocalSet (code: WasmBuffer) idx = code.Emit(encode<LocalSet> { Opcode = 0UL; LocalIdx = uint64 idx })
let emitLocalTee (code: WasmBuffer) idx = code.Emit(encode<LocalTee> { Opcode = 0UL; LocalIdx = uint64 idx })
let emitGlobalGet (code: WasmBuffer) idx = code.Emit(encode<GlobalGet> { Opcode = 0UL; GlobalIdx = uint64 idx })
let emitGlobalSet (code: WasmBuffer) idx = code.Emit(encode<GlobalSet> { Opcode = 0UL; GlobalIdx = uint64 idx })

let emitDrop (code: WasmBuffer) = code.Emit(encode<Drop> { Opcode = 0UL })
let emitSelect (code: WasmBuffer) = code.Emit(encode<Select> { Opcode = 0UL })

// ============================================================================
// Helper Emitters - Memory
// ============================================================================

let emitI32Load (code: WasmBuffer) a o = code.Emit(encode<I32Load> { Opcode = 0UL; Align = uint64 a; Offset = uint64 o })
let emitI64Load (code: WasmBuffer) a o = code.Emit(encode<I64Load> { Opcode = 0UL; Align = uint64 a; Offset = uint64 o })
let emitF32Load (code: WasmBuffer) a o = code.Emit(encode<F32Load> { Opcode = 0UL; Align = uint64 a; Offset = uint64 o })
let emitF64Load (code: WasmBuffer) a o = code.Emit(encode<F64Load> { Opcode = 0UL; Align = uint64 a; Offset = uint64 o })
let emitI32Store (code: WasmBuffer) a o = code.Emit(encode<I32Store> { Opcode = 0UL; Align = uint64 a; Offset = uint64 o })
let emitI64Store (code: WasmBuffer) a o = code.Emit(encode<I64Store> { Opcode = 0UL; Align = uint64 a; Offset = uint64 o })
let emitF32Store (code: WasmBuffer) a o = code.Emit(encode<F32Store> { Opcode = 0UL; Align = uint64 a; Offset = uint64 o })
let emitF64Store (code: WasmBuffer) a o = code.Emit(encode<F64Store> { Opcode = 0UL; Align = uint64 a; Offset = uint64 o })

// ============================================================================
// Helper Emitters - Constants
// ============================================================================

let emitI32Const (code: WasmBuffer) v = code.Emit(encode<I32Const> { Opcode = 0UL; Value = uint64 (uint32 v) })
let emitI64Const (code: WasmBuffer) v = code.Emit(encode<I64Const> { Opcode = 0UL; Value = uint64 v })
let emitF32Const (code: WasmBuffer) v = code.Emit(encode<F32Const> { Opcode = 0UL; Value = uint64 (BitConverter.SingleToUInt32Bits v) })
let emitF64Const (code: WasmBuffer) v = code.Emit(encode<F64Const> { Opcode = 0UL; Value = BitConverter.DoubleToUInt64Bits v })

// ============================================================================
// Helper Emitters - i32 Operations
// ============================================================================

let emitI32Eqz (c: WasmBuffer) = c.Emit(encode<I32Eqz> { Opcode = 0UL })
let emitI32Eq (c: WasmBuffer) = c.Emit(encode<I32Eq> { Opcode = 0UL })
let emitI32Ne (c: WasmBuffer) = c.Emit(encode<I32Ne> { Opcode = 0UL })
let emitI32LtS (c: WasmBuffer) = c.Emit(encode<I32LtS> { Opcode = 0UL })
let emitI32LtU (c: WasmBuffer) = c.Emit(encode<I32LtU> { Opcode = 0UL })
let emitI32GtS (c: WasmBuffer) = c.Emit(encode<I32GtS> { Opcode = 0UL })
let emitI32GtU (c: WasmBuffer) = c.Emit(encode<I32GtU> { Opcode = 0UL })
let emitI32LeS (c: WasmBuffer) = c.Emit(encode<I32LeS> { Opcode = 0UL })
let emitI32LeU (c: WasmBuffer) = c.Emit(encode<I32LeU> { Opcode = 0UL })
let emitI32GeS (c: WasmBuffer) = c.Emit(encode<I32GeS> { Opcode = 0UL })
let emitI32GeU (c: WasmBuffer) = c.Emit(encode<I32GeU> { Opcode = 0UL })

let emitI32Add (c: WasmBuffer) = c.Emit(encode<I32Add> { Opcode = 0UL })
let emitI32Sub (c: WasmBuffer) = c.Emit(encode<I32Sub> { Opcode = 0UL })
let emitI32Mul (c: WasmBuffer) = c.Emit(encode<I32Mul> { Opcode = 0UL })
let emitI32DivS (c: WasmBuffer) = c.Emit(encode<I32DivS> { Opcode = 0UL })
let emitI32DivU (c: WasmBuffer) = c.Emit(encode<I32DivU> { Opcode = 0UL })
let emitI32And (c: WasmBuffer) = c.Emit(encode<I32And> { Opcode = 0UL })
let emitI32Or (c: WasmBuffer) = c.Emit(encode<I32Or> { Opcode = 0UL })
let emitI32Xor (c: WasmBuffer) = c.Emit(encode<I32Xor> { Opcode = 0UL })
let emitI32Shl (c: WasmBuffer) = c.Emit(encode<I32Shl> { Opcode = 0UL })
let emitI32ShrS (c: WasmBuffer) = c.Emit(encode<I32ShrS> { Opcode = 0UL })
let emitI32ShrU (c: WasmBuffer) = c.Emit(encode<I32ShrU> { Opcode = 0UL })

// i64, f32, f64 operations follow same pattern...
let emitI64Add (c: WasmBuffer) = c.Emit(encode<I64Add> { Opcode = 0UL })
let emitI64Sub (c: WasmBuffer) = c.Emit(encode<I64Sub> { Opcode = 0UL })
let emitI64Mul (c: WasmBuffer) = c.Emit(encode<I64Mul> { Opcode = 0UL })

let emitF32Add (c: WasmBuffer) = c.Emit(encode<F32Add> { Opcode = 0UL })
let emitF32Sub (c: WasmBuffer) = c.Emit(encode<F32Sub> { Opcode = 0UL })
let emitF32Mul (c: WasmBuffer) = c.Emit(encode<F32Mul> { Opcode = 0UL })
let emitF32Div (c: WasmBuffer) = c.Emit(encode<F32Div> { Opcode = 0UL })
let emitF32Sqrt (c: WasmBuffer) = c.Emit(encode<F32Sqrt> { Opcode = 0UL })

let emitF64Add (c: WasmBuffer) = c.Emit(encode<F64Add> { Opcode = 0UL })
let emitF64Sub (c: WasmBuffer) = c.Emit(encode<F64Sub> { Opcode = 0UL })
let emitF64Mul (c: WasmBuffer) = c.Emit(encode<F64Mul> { Opcode = 0UL })
let emitF64Div (c: WasmBuffer) = c.Emit(encode<F64Div> { Opcode = 0UL })

// ============================================================================
// Instruction Count
// ============================================================================

let getInstructionCount() =
    printfn "WebAssembly Instruction Coverage:"
    printfn "  Core instructions:     197 (complete)"
    printfn "  Extended (0xFC):       18 (complete)"
    printfn "  SIMD (0xFD):           20+ (key patterns)"
    printfn "  Atomic (0xFE):         12+ (key patterns)"
    printfn ""
    printfn "All instructions use TypedCodec framework"
