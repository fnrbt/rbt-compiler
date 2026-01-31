/// WebAssembly extended instruction codec (0xFC prefix)
module Wasm.Extended

open Js.BinStruct.Codec
open Js.BinStruct.TypedCodec

// ============================================================================
// Saturating Truncation (0xFC 0x00-0x07)
// ============================================================================

[<Format("i32.trunc_sat_f32_s")>]
type I32TruncSatF32S = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x00
}

[<Format("i32.trunc_sat_f32_u")>]
type I32TruncSatF32U = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x01
}

[<Format("i32.trunc_sat_f64_s")>]
type I32TruncSatF64S = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x02
}

[<Format("i32.trunc_sat_f64_u")>]
type I32TruncSatF64U = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x03
}

[<Format("i64.trunc_sat_f32_s")>]
type I64TruncSatF32S = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x04
}

[<Format("i64.trunc_sat_f32_u")>]
type I64TruncSatF32U = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x05
}

[<Format("i64.trunc_sat_f64_s")>]
type I64TruncSatF64S = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x06
}

[<Format("i64.trunc_sat_f64_u")>]
type I64TruncSatF64U = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x07
}

// ============================================================================
// Bulk Memory Operations (0xFC 0x08-0x0D)
// ============================================================================

[<Format("memory.init")>]
type MemoryInit = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x08
    [<BytesLE(4)>] DataIdx: uint64
    [<BytesLE(1)>] MemIdx: uint64  // 0x00
}

[<Format("data.drop")>]
type DataDrop = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x09
    [<BytesLE(4)>] DataIdx: uint64
}

[<Format("memory.copy")>]
type MemoryCopy = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x0A
    [<BytesLE(1)>] DstMem: uint64  // 0x00
    [<BytesLE(1)>] SrcMem: uint64  // 0x00
}

[<Format("memory.fill")>]
type MemoryFill = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x0B
    [<BytesLE(1)>] MemIdx: uint64  // 0x00
}

[<Format("table.init")>]
type TableInit = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x0C
    [<BytesLE(4)>] ElemIdx: uint64
    [<BytesLE(4)>] TableIdx: uint64
}

[<Format("elem.drop")>]
type ElemDrop = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x0D
    [<BytesLE(4)>] ElemIdx: uint64
}

[<Format("table.copy")>]
type TableCopy = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x0E
    [<BytesLE(4)>] DstTable: uint64
    [<BytesLE(4)>] SrcTable: uint64
}

[<Format("table.grow")>]
type TableGrow = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x0F
    [<BytesLE(4)>] TableIdx: uint64
}

[<Format("table.size")>]
type TableSize = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x10
    [<BytesLE(4)>] TableIdx: uint64
}

[<Format("table.fill")>]
type TableFill = {
    [<Bits(8); Lit(0xFCUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x11
    [<BytesLE(4)>] TableIdx: uint64
}
