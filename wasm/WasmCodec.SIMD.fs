/// WebAssembly SIMD instruction codec (0xFD prefix - v128 operations)
/// Note: This shows key instruction patterns. Full spec has ~230 SIMD instructions.
module Wasm.SIMD

open Js.BinStruct.Codec
open Js.BinStruct.TypedCodec

// ============================================================================
// v128 Memory Operations (0xFD 0x00-0x0B)
// ============================================================================

[<Format("v128.load")>]
type V128Load = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x00
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("v128.load8x8_s")>]
type V128Load8x8S = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x01
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("v128.load8x8_u")>]
type V128Load8x8U = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x02
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("v128.store")>]
type V128Store = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x0B
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

// ============================================================================
// Lane Operations - Splat (0xFD 0x0F-0x14)
// ============================================================================

[<Format("i8x16.splat")>]
type I8x16Splat = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x0F
}

[<Format("i16x8.splat")>]
type I16x8Splat = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x10
}

[<Format("i32x4.splat")>]
type I32x4Splat = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x11
}

[<Format("i64x2.splat")>]
type I64x2Splat = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x12
}

[<Format("f32x4.splat")>]
type F32x4Splat = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x13
}

[<Format("f64x2.splat")>]
type F64x2Splat = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x14
}

// ============================================================================
// i8x16 Comparisons (0xFD 0x23-0x2C)
// ============================================================================

[<Format("i8x16.eq")>]
type I8x16Eq = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x23
}

[<Format("i8x16.ne")>]
type I8x16Ne = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x24
}

// ============================================================================
// i32x4 Comparisons (0xFD 0x37-0x40)
// ============================================================================

[<Format("i32x4.eq")>]
type I32x4Eq = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x37
}

[<Format("i32x4.ne")>]
type I32x4Ne = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x38
}

// ============================================================================
// f64x2 Comparisons (0xFD 0x47-0x4C)
// ============================================================================

[<Format("f64x2.lt")>]
type F64x2Lt = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x49
}

// ============================================================================
// v128 Bitwise Operations (0xFD 0x4D-0x54)
// ============================================================================

[<Format("v128.not")>]
type V128Not = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x4D
}

[<Format("v128.and")>]
type V128And = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x4E
}

[<Format("v128.or")>]
type V128Or = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x50
}

[<Format("v128.xor")>]
type V128Xor = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x51
}

// ============================================================================
// i8x16 Arithmetic (0xFD 0x6E-0x79)
// ============================================================================

[<Format("i8x16.add")>]
type I8x16Add = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x6E
}

[<Format("i8x16.sub")>]
type I8x16Sub = {
    [<Bits(8); Lit(0xFDUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x71
}

// Note: Full SIMD spec includes ~200+ more instructions following the same pattern
// All i8x16, i16x8, i32x4, i64x2, f32x4, f64x2 operations with variants
