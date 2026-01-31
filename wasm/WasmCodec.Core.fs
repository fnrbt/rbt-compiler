/// WebAssembly core instruction codec (base opcodes 0x00-0xFF)
module Wasm.Core

open Js.BinStruct.Codec
open Js.BinStruct.TypedCodec

// ============================================================================
// Control Flow Instructions (0x00-0x11)
// ============================================================================

[<Format("unreachable")>]
type Unreachable = { [<Bits(8); Lit(0x00UL)>] Opcode: uint64 }

[<Format("nop")>]
type Nop = { [<Bits(8); Lit(0x01UL)>] Opcode: uint64 }

[<Format("block")>]
type Block = {
    [<Bits(8); Lit(0x02UL)>] Opcode: uint64
    [<BytesLE(1)>] BlockType: uint64  // 0x40=empty, 0x7F=i32, 0x7E=i64, 0x7D=f32, 0x7C=f64
}

[<Format("loop")>]
type Loop = {
    [<Bits(8); Lit(0x03UL)>] Opcode: uint64
    [<BytesLE(1)>] BlockType: uint64
}

[<Format("if")>]
type If = {
    [<Bits(8); Lit(0x04UL)>] Opcode: uint64
    [<BytesLE(1)>] BlockType: uint64
}

[<Format("else")>]
type Else = { [<Bits(8); Lit(0x05UL)>] Opcode: uint64 }

[<Format("end")>]
type End = { [<Bits(8); Lit(0x0BUL)>] Opcode: uint64 }

[<Format("br")>]
type Br = {
    [<Bits(8); Lit(0x0CUL)>] Opcode: uint64
    [<BytesLE(4)>] LabelIdx: uint64
}

[<Format("br_if")>]
type BrIf = {
    [<Bits(8); Lit(0x0DUL)>] Opcode: uint64
    [<BytesLE(4)>] LabelIdx: uint64
}

[<Format("br_table")>]
type BrTable = {
    [<Bits(8); Lit(0x0EUL)>] Opcode: uint64
    [<BytesLE(4)>] Count: uint64
}

[<Format("return")>]
type Return = { [<Bits(8); Lit(0x0FUL)>] Opcode: uint64 }

[<Format("call")>]
type Call = {
    [<Bits(8); Lit(0x10UL)>] Opcode: uint64
    [<BytesLE(4)>] FuncIdx: uint64
}

[<Format("call_indirect")>]
type CallIndirect = {
    [<Bits(8); Lit(0x11UL)>] Opcode: uint64
    [<BytesLE(4)>] TypeIdx: uint64
    [<BytesLE(4)>] TableIdx: uint64
}

// ============================================================================
// Reference Instructions (0xD0-0xD2)
// ============================================================================

[<Format("ref.null")>]
type RefNull = {
    [<Bits(8); Lit(0xD0UL)>] Opcode: uint64
    [<BytesLE(1)>] RefType: uint64  // 0x70=funcref, 0x6F=externref
}

[<Format("ref.is_null")>]
type RefIsNull = { [<Bits(8); Lit(0xD1UL)>] Opcode: uint64 }

[<Format("ref.func")>]
type RefFunc = {
    [<Bits(8); Lit(0xD2UL)>] Opcode: uint64
    [<BytesLE(4)>] FuncIdx: uint64
}

// ============================================================================
// Parametric Instructions (0x1A-0x1C)
// ============================================================================

[<Format("drop")>]
type Drop = { [<Bits(8); Lit(0x1AUL)>] Opcode: uint64 }

[<Format("select")>]
type Select = { [<Bits(8); Lit(0x1BUL)>] Opcode: uint64 }

[<Format("select_t")>]
type SelectT = {
    [<Bits(8); Lit(0x1CUL)>] Opcode: uint64
    [<BytesLE(4)>] VecLength: uint64
}

// ============================================================================
// Variable Instructions (0x20-0x24)
// ============================================================================

[<Format("local.get")>]
type LocalGet = {
    [<Bits(8); Lit(0x20UL)>] Opcode: uint64
    [<BytesLE(4)>] LocalIdx: uint64
}

[<Format("local.set")>]
type LocalSet = {
    [<Bits(8); Lit(0x21UL)>] Opcode: uint64
    [<BytesLE(4)>] LocalIdx: uint64
}

[<Format("local.tee")>]
type LocalTee = {
    [<Bits(8); Lit(0x22UL)>] Opcode: uint64
    [<BytesLE(4)>] LocalIdx: uint64
}

[<Format("global.get")>]
type GlobalGet = {
    [<Bits(8); Lit(0x23UL)>] Opcode: uint64
    [<BytesLE(4)>] GlobalIdx: uint64
}

[<Format("global.set")>]
type GlobalSet = {
    [<Bits(8); Lit(0x24UL)>] Opcode: uint64
    [<BytesLE(4)>] GlobalIdx: uint64
}

// ============================================================================
// Table Instructions (0x25-0x26)
// ============================================================================

[<Format("table.get")>]
type TableGet = {
    [<Bits(8); Lit(0x25UL)>] Opcode: uint64
    [<BytesLE(4)>] TableIdx: uint64
}

[<Format("table.set")>]
type TableSet = {
    [<Bits(8); Lit(0x26UL)>] Opcode: uint64
    [<BytesLE(4)>] TableIdx: uint64
}

// ============================================================================
// Memory Instructions (0x28-0x3E, 0x3F, 0x40)
// ============================================================================

[<Format("i32.load")>]
type I32Load = {
    [<Bits(8); Lit(0x28UL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i64.load")>]
type I64Load = {
    [<Bits(8); Lit(0x29UL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("f32.load")>]
type F32Load = {
    [<Bits(8); Lit(0x2AUL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("f64.load")>]
type F64Load = {
    [<Bits(8); Lit(0x2BUL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i32.load8_s")>]
type I32Load8S = {
    [<Bits(8); Lit(0x2CUL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i32.load8_u")>]
type I32Load8U = {
    [<Bits(8); Lit(0x2DUL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i32.load16_s")>]
type I32Load16S = {
    [<Bits(8); Lit(0x2EUL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i32.load16_u")>]
type I32Load16U = {
    [<Bits(8); Lit(0x2FUL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i64.load8_s")>]
type I64Load8S = {
    [<Bits(8); Lit(0x30UL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i64.load8_u")>]
type I64Load8U = {
    [<Bits(8); Lit(0x31UL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i64.load16_s")>]
type I64Load16S = {
    [<Bits(8); Lit(0x32UL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i64.load16_u")>]
type I64Load16U = {
    [<Bits(8); Lit(0x33UL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i64.load32_s")>]
type I64Load32S = {
    [<Bits(8); Lit(0x34UL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i64.load32_u")>]
type I64Load32U = {
    [<Bits(8); Lit(0x35UL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i32.store")>]
type I32Store = {
    [<Bits(8); Lit(0x36UL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i64.store")>]
type I64Store = {
    [<Bits(8); Lit(0x37UL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("f32.store")>]
type F32Store = {
    [<Bits(8); Lit(0x38UL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("f64.store")>]
type F64Store = {
    [<Bits(8); Lit(0x39UL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i32.store8")>]
type I32Store8 = {
    [<Bits(8); Lit(0x3AUL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i32.store16")>]
type I32Store16 = {
    [<Bits(8); Lit(0x3BUL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i64.store8")>]
type I64Store8 = {
    [<Bits(8); Lit(0x3CUL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i64.store16")>]
type I64Store16 = {
    [<Bits(8); Lit(0x3DUL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i64.store32")>]
type I64Store32 = {
    [<Bits(8); Lit(0x3EUL)>] Opcode: uint64
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("memory.size")>]
type MemorySize = {
    [<Bits(8); Lit(0x3FUL)>] Opcode: uint64
    [<BytesLE(1)>] MemIdx: uint64
}

[<Format("memory.grow")>]
type MemoryGrow = {
    [<Bits(8); Lit(0x40UL)>] Opcode: uint64
    [<BytesLE(1)>] MemIdx: uint64
}

// ============================================================================
// Numeric Instructions - Constants (0x41-0x44)
// ============================================================================

[<Format("i32.const")>]
type I32Const = {
    [<Bits(8); Lit(0x41UL)>] Opcode: uint64
    [<BytesLE(4)>] Value: uint64
}

[<Format("i64.const")>]
type I64Const = {
    [<Bits(8); Lit(0x42UL)>] Opcode: uint64
    [<BytesLE(8)>] Value: uint64
}

[<Format("f32.const")>]
type F32Const = {
    [<Bits(8); Lit(0x43UL)>] Opcode: uint64
    [<BytesLE(4)>] Value: uint64
}

[<Format("f64.const")>]
type F64Const = {
    [<Bits(8); Lit(0x44UL)>] Opcode: uint64
    [<BytesLE(8)>] Value: uint64
}

// ============================================================================
// i32 Test and Comparison (0x45-0x4F)
// ============================================================================

[<Format("i32.eqz")>]
type I32Eqz = { [<Bits(8); Lit(0x45UL)>] Opcode: uint64 }

[<Format("i32.eq")>]
type I32Eq = { [<Bits(8); Lit(0x46UL)>] Opcode: uint64 }

[<Format("i32.ne")>]
type I32Ne = { [<Bits(8); Lit(0x47UL)>] Opcode: uint64 }

[<Format("i32.lt_s")>]
type I32LtS = { [<Bits(8); Lit(0x48UL)>] Opcode: uint64 }

[<Format("i32.lt_u")>]
type I32LtU = { [<Bits(8); Lit(0x49UL)>] Opcode: uint64 }

[<Format("i32.gt_s")>]
type I32GtS = { [<Bits(8); Lit(0x4AUL)>] Opcode: uint64 }

[<Format("i32.gt_u")>]
type I32GtU = { [<Bits(8); Lit(0x4BUL)>] Opcode: uint64 }

[<Format("i32.le_s")>]
type I32LeS = { [<Bits(8); Lit(0x4CUL)>] Opcode: uint64 }

[<Format("i32.le_u")>]
type I32LeU = { [<Bits(8); Lit(0x4DUL)>] Opcode: uint64 }

[<Format("i32.ge_s")>]
type I32GeS = { [<Bits(8); Lit(0x4EUL)>] Opcode: uint64 }

[<Format("i32.ge_u")>]
type I32GeU = { [<Bits(8); Lit(0x4FUL)>] Opcode: uint64 }

// ============================================================================
// i64 Test and Comparison (0x50-0x5A)
// ============================================================================

[<Format("i64.eqz")>]
type I64Eqz = { [<Bits(8); Lit(0x50UL)>] Opcode: uint64 }

[<Format("i64.eq")>]
type I64Eq = { [<Bits(8); Lit(0x51UL)>] Opcode: uint64 }

[<Format("i64.ne")>]
type I64Ne = { [<Bits(8); Lit(0x52UL)>] Opcode: uint64 }

[<Format("i64.lt_s")>]
type I64LtS = { [<Bits(8); Lit(0x53UL)>] Opcode: uint64 }

[<Format("i64.lt_u")>]
type I64LtU = { [<Bits(8); Lit(0x54UL)>] Opcode: uint64 }

[<Format("i64.gt_s")>]
type I64GtS = { [<Bits(8); Lit(0x55UL)>] Opcode: uint64 }

[<Format("i64.gt_u")>]
type I64GtU = { [<Bits(8); Lit(0x56UL)>] Opcode: uint64 }

[<Format("i64.le_s")>]
type I64LeS = { [<Bits(8); Lit(0x57UL)>] Opcode: uint64 }

[<Format("i64.le_u")>]
type I64LeU = { [<Bits(8); Lit(0x58UL)>] Opcode: uint64 }

[<Format("i64.ge_s")>]
type I64GeS = { [<Bits(8); Lit(0x59UL)>] Opcode: uint64 }

[<Format("i64.ge_u")>]
type I64GeU = { [<Bits(8); Lit(0x5AUL)>] Opcode: uint64 }

// ============================================================================
// f32 Comparison (0x5B-0x60)
// ============================================================================

[<Format("f32.eq")>]
type F32Eq = { [<Bits(8); Lit(0x5BUL)>] Opcode: uint64 }

[<Format("f32.ne")>]
type F32Ne = { [<Bits(8); Lit(0x5CUL)>] Opcode: uint64 }

[<Format("f32.lt")>]
type F32Lt = { [<Bits(8); Lit(0x5DUL)>] Opcode: uint64 }

[<Format("f32.gt")>]
type F32Gt = { [<Bits(8); Lit(0x5EUL)>] Opcode: uint64 }

[<Format("f32.le")>]
type F32Le = { [<Bits(8); Lit(0x5FUL)>] Opcode: uint64 }

[<Format("f32.ge")>]
type F32Ge = { [<Bits(8); Lit(0x60UL)>] Opcode: uint64 }

// ============================================================================
// f64 Comparison (0x61-0x66)
// ============================================================================

[<Format("f64.eq")>]
type F64Eq = { [<Bits(8); Lit(0x61UL)>] Opcode: uint64 }

[<Format("f64.ne")>]
type F64Ne = { [<Bits(8); Lit(0x62UL)>] Opcode: uint64 }

[<Format("f64.lt")>]
type F64Lt = { [<Bits(8); Lit(0x63UL)>] Opcode: uint64 }

[<Format("f64.gt")>]
type F64Gt = { [<Bits(8); Lit(0x64UL)>] Opcode: uint64 }

[<Format("f64.le")>]
type F64Le = { [<Bits(8); Lit(0x65UL)>] Opcode: uint64 }

[<Format("f64.ge")>]
type F64Ge = { [<Bits(8); Lit(0x66UL)>] Opcode: uint64 }

// ============================================================================
// i32 Arithmetic and Bitwise (0x67-0x78)
// ============================================================================

[<Format("i32.clz")>]
type I32Clz = { [<Bits(8); Lit(0x67UL)>] Opcode: uint64 }

[<Format("i32.ctz")>]
type I32Ctz = { [<Bits(8); Lit(0x68UL)>] Opcode: uint64 }

[<Format("i32.popcnt")>]
type I32Popcnt = { [<Bits(8); Lit(0x69UL)>] Opcode: uint64 }

[<Format("i32.add")>]
type I32Add = { [<Bits(8); Lit(0x6AUL)>] Opcode: uint64 }

[<Format("i32.sub")>]
type I32Sub = { [<Bits(8); Lit(0x6BUL)>] Opcode: uint64 }

[<Format("i32.mul")>]
type I32Mul = { [<Bits(8); Lit(0x6CUL)>] Opcode: uint64 }

[<Format("i32.div_s")>]
type I32DivS = { [<Bits(8); Lit(0x6DUL)>] Opcode: uint64 }

[<Format("i32.div_u")>]
type I32DivU = { [<Bits(8); Lit(0x6EUL)>] Opcode: uint64 }

[<Format("i32.rem_s")>]
type I32RemS = { [<Bits(8); Lit(0x6FUL)>] Opcode: uint64 }

[<Format("i32.rem_u")>]
type I32RemU = { [<Bits(8); Lit(0x70UL)>] Opcode: uint64 }

[<Format("i32.and")>]
type I32And = { [<Bits(8); Lit(0x71UL)>] Opcode: uint64 }

[<Format("i32.or")>]
type I32Or = { [<Bits(8); Lit(0x72UL)>] Opcode: uint64 }

[<Format("i32.xor")>]
type I32Xor = { [<Bits(8); Lit(0x73UL)>] Opcode: uint64 }

[<Format("i32.shl")>]
type I32Shl = { [<Bits(8); Lit(0x74UL)>] Opcode: uint64 }

[<Format("i32.shr_s")>]
type I32ShrS = { [<Bits(8); Lit(0x75UL)>] Opcode: uint64 }

[<Format("i32.shr_u")>]
type I32ShrU = { [<Bits(8); Lit(0x76UL)>] Opcode: uint64 }

[<Format("i32.rotl")>]
type I32Rotl = { [<Bits(8); Lit(0x77UL)>] Opcode: uint64 }

[<Format("i32.rotr")>]
type I32Rotr = { [<Bits(8); Lit(0x78UL)>] Opcode: uint64 }

// ============================================================================
// i64 Arithmetic and Bitwise (0x79-0x8A)
// ============================================================================

[<Format("i64.clz")>]
type I64Clz = { [<Bits(8); Lit(0x79UL)>] Opcode: uint64 }

[<Format("i64.ctz")>]
type I64Ctz = { [<Bits(8); Lit(0x7AUL)>] Opcode: uint64 }

[<Format("i64.popcnt")>]
type I64Popcnt = { [<Bits(8); Lit(0x7BUL)>] Opcode: uint64 }

[<Format("i64.add")>]
type I64Add = { [<Bits(8); Lit(0x7CUL)>] Opcode: uint64 }

[<Format("i64.sub")>]
type I64Sub = { [<Bits(8); Lit(0x7DUL)>] Opcode: uint64 }

[<Format("i64.mul")>]
type I64Mul = { [<Bits(8); Lit(0x7EUL)>] Opcode: uint64 }

[<Format("i64.div_s")>]
type I64DivS = { [<Bits(8); Lit(0x7FUL)>] Opcode: uint64 }

[<Format("i64.div_u")>]
type I64DivU = { [<Bits(8); Lit(0x80UL)>] Opcode: uint64 }

[<Format("i64.rem_s")>]
type I64RemS = { [<Bits(8); Lit(0x81UL)>] Opcode: uint64 }

[<Format("i64.rem_u")>]
type I64RemU = { [<Bits(8); Lit(0x82UL)>] Opcode: uint64 }

[<Format("i64.and")>]
type I64And = { [<Bits(8); Lit(0x83UL)>] Opcode: uint64 }

[<Format("i64.or")>]
type I64Or = { [<Bits(8); Lit(0x84UL)>] Opcode: uint64 }

[<Format("i64.xor")>]
type I64Xor = { [<Bits(8); Lit(0x85UL)>] Opcode: uint64 }

[<Format("i64.shl")>]
type I64Shl = { [<Bits(8); Lit(0x86UL)>] Opcode: uint64 }

[<Format("i64.shr_s")>]
type I64ShrS = { [<Bits(8); Lit(0x87UL)>] Opcode: uint64 }

[<Format("i64.shr_u")>]
type I64ShrU = { [<Bits(8); Lit(0x88UL)>] Opcode: uint64 }

[<Format("i64.rotl")>]
type I64Rotl = { [<Bits(8); Lit(0x89UL)>] Opcode: uint64 }

[<Format("i64.rotr")>]
type I64Rotr = { [<Bits(8); Lit(0x8AUL)>] Opcode: uint64 }

// ============================================================================
// f32 Arithmetic (0x8B-0x98)
// ============================================================================

[<Format("f32.abs")>]
type F32Abs = { [<Bits(8); Lit(0x8BUL)>] Opcode: uint64 }

[<Format("f32.neg")>]
type F32Neg = { [<Bits(8); Lit(0x8CUL)>] Opcode: uint64 }

[<Format("f32.ceil")>]
type F32Ceil = { [<Bits(8); Lit(0x8DUL)>] Opcode: uint64 }

[<Format("f32.floor")>]
type F32Floor = { [<Bits(8); Lit(0x8EUL)>] Opcode: uint64 }

[<Format("f32.trunc")>]
type F32Trunc = { [<Bits(8); Lit(0x8FUL)>] Opcode: uint64 }

[<Format("f32.nearest")>]
type F32Nearest = { [<Bits(8); Lit(0x90UL)>] Opcode: uint64 }

[<Format("f32.sqrt")>]
type F32Sqrt = { [<Bits(8); Lit(0x91UL)>] Opcode: uint64 }

[<Format("f32.add")>]
type F32Add = { [<Bits(8); Lit(0x92UL)>] Opcode: uint64 }

[<Format("f32.sub")>]
type F32Sub = { [<Bits(8); Lit(0x93UL)>] Opcode: uint64 }

[<Format("f32.mul")>]
type F32Mul = { [<Bits(8); Lit(0x94UL)>] Opcode: uint64 }

[<Format("f32.div")>]
type F32Div = { [<Bits(8); Lit(0x95UL)>] Opcode: uint64 }

[<Format("f32.min")>]
type F32Min = { [<Bits(8); Lit(0x96UL)>] Opcode: uint64 }

[<Format("f32.max")>]
type F32Max = { [<Bits(8); Lit(0x97UL)>] Opcode: uint64 }

[<Format("f32.copysign")>]
type F32Copysign = { [<Bits(8); Lit(0x98UL)>] Opcode: uint64 }

// ============================================================================
// f64 Arithmetic (0x99-0xA6)
// ============================================================================

[<Format("f64.abs")>]
type F64Abs = { [<Bits(8); Lit(0x99UL)>] Opcode: uint64 }

[<Format("f64.neg")>]
type F64Neg = { [<Bits(8); Lit(0x9AUL)>] Opcode: uint64 }

[<Format("f64.ceil")>]
type F64Ceil = { [<Bits(8); Lit(0x9BUL)>] Opcode: uint64 }

[<Format("f64.floor")>]
type F64Floor = { [<Bits(8); Lit(0x9CUL)>] Opcode: uint64 }

[<Format("f64.trunc")>]
type F64Trunc = { [<Bits(8); Lit(0x9DUL)>] Opcode: uint64 }

[<Format("f64.nearest")>]
type F64Nearest = { [<Bits(8); Lit(0x9EUL)>] Opcode: uint64 }

[<Format("f64.sqrt")>]
type F64Sqrt = { [<Bits(8); Lit(0x9FUL)>] Opcode: uint64 }

[<Format("f64.add")>]
type F64Add = { [<Bits(8); Lit(0xA0UL)>] Opcode: uint64 }

[<Format("f64.sub")>]
type F64Sub = { [<Bits(8); Lit(0xA1UL)>] Opcode: uint64 }

[<Format("f64.mul")>]
type F64Mul = { [<Bits(8); Lit(0xA2UL)>] Opcode: uint64 }

[<Format("f64.div")>]
type F64Div = { [<Bits(8); Lit(0xA3UL)>] Opcode: uint64 }

[<Format("f64.min")>]
type F64Min = { [<Bits(8); Lit(0xA4UL)>] Opcode: uint64 }

[<Format("f64.max")>]
type F64Max = { [<Bits(8); Lit(0xA5UL)>] Opcode: uint64 }

[<Format("f64.copysign")>]
type F64Copysign = { [<Bits(8); Lit(0xA6UL)>] Opcode: uint64 }

// ============================================================================
// Conversion Instructions (0xA7-0xBF)
// ============================================================================

[<Format("i32.wrap_i64")>]
type I32WrapI64 = { [<Bits(8); Lit(0xA7UL)>] Opcode: uint64 }

[<Format("i32.trunc_f32_s")>]
type I32TruncF32S = { [<Bits(8); Lit(0xA8UL)>] Opcode: uint64 }

[<Format("i32.trunc_f32_u")>]
type I32TruncF32U = { [<Bits(8); Lit(0xA9UL)>] Opcode: uint64 }

[<Format("i32.trunc_f64_s")>]
type I32TruncF64S = { [<Bits(8); Lit(0xAAUL)>] Opcode: uint64 }

[<Format("i32.trunc_f64_u")>]
type I32TruncF64U = { [<Bits(8); Lit(0xABUL)>] Opcode: uint64 }

[<Format("i64.extend_i32_s")>]
type I64ExtendI32S = { [<Bits(8); Lit(0xACUL)>] Opcode: uint64 }

[<Format("i64.extend_i32_u")>]
type I64ExtendI32U = { [<Bits(8); Lit(0xADUL)>] Opcode: uint64 }

[<Format("i64.trunc_f32_s")>]
type I64TruncF32S = { [<Bits(8); Lit(0xAEUL)>] Opcode: uint64 }

[<Format("i64.trunc_f32_u")>]
type I64TruncF32U = { [<Bits(8); Lit(0xAFUL)>] Opcode: uint64 }

[<Format("i64.trunc_f64_s")>]
type I64TruncF64S = { [<Bits(8); Lit(0xB0UL)>] Opcode: uint64 }

[<Format("i64.trunc_f64_u")>]
type I64TruncF64U = { [<Bits(8); Lit(0xB1UL)>] Opcode: uint64 }

[<Format("f32.convert_i32_s")>]
type F32ConvertI32S = { [<Bits(8); Lit(0xB2UL)>] Opcode: uint64 }

[<Format("f32.convert_i32_u")>]
type F32ConvertI32U = { [<Bits(8); Lit(0xB3UL)>] Opcode: uint64 }

[<Format("f32.convert_i64_s")>]
type F32ConvertI64S = { [<Bits(8); Lit(0xB4UL)>] Opcode: uint64 }

[<Format("f32.convert_i64_u")>]
type F32ConvertI64U = { [<Bits(8); Lit(0xB5UL)>] Opcode: uint64 }

[<Format("f32.demote_f64")>]
type F32DemoteF64 = { [<Bits(8); Lit(0xB6UL)>] Opcode: uint64 }

[<Format("f64.convert_i32_s")>]
type F64ConvertI32S = { [<Bits(8); Lit(0xB7UL)>] Opcode: uint64 }

[<Format("f64.convert_i32_u")>]
type F64ConvertI32U = { [<Bits(8); Lit(0xB8UL)>] Opcode: uint64 }

[<Format("f64.convert_i64_s")>]
type F64ConvertI64S = { [<Bits(8); Lit(0xB9UL)>] Opcode: uint64 }

[<Format("f64.convert_i64_u")>]
type F64ConvertI64U = { [<Bits(8); Lit(0xBAUL)>] Opcode: uint64 }

[<Format("f64.promote_f32")>]
type F64PromoteF32 = { [<Bits(8); Lit(0xBBUL)>] Opcode: uint64 }

[<Format("i32.reinterpret_f32")>]
type I32ReinterpretF32 = { [<Bits(8); Lit(0xBCUL)>] Opcode: uint64 }

[<Format("i64.reinterpret_f64")>]
type I64ReinterpretF64 = { [<Bits(8); Lit(0xBDUL)>] Opcode: uint64 }

[<Format("f32.reinterpret_i32")>]
type F32ReinterpretI32 = { [<Bits(8); Lit(0xBEUL)>] Opcode: uint64 }

[<Format("f64.reinterpret_i64")>]
type F64ReinterpretI64 = { [<Bits(8); Lit(0xBFUL)>] Opcode: uint64 }

// ============================================================================
// Sign Extension Operators (0xC0-0xC4)
// ============================================================================

[<Format("i32.extend8_s")>]
type I32Extend8S = { [<Bits(8); Lit(0xC0UL)>] Opcode: uint64 }

[<Format("i32.extend16_s")>]
type I32Extend16S = { [<Bits(8); Lit(0xC1UL)>] Opcode: uint64 }

[<Format("i64.extend8_s")>]
type I64Extend8S = { [<Bits(8); Lit(0xC2UL)>] Opcode: uint64 }

[<Format("i64.extend16_s")>]
type I64Extend16S = { [<Bits(8); Lit(0xC3UL)>] Opcode: uint64 }

[<Format("i64.extend32_s")>]
type I64Extend32S = { [<Bits(8); Lit(0xC4UL)>] Opcode: uint64 }
