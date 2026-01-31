/// WebAssembly atomic instruction codec (0xFE prefix - threads proposal)
module Wasm.Atomic

open Js.BinStruct.Codec
open Js.BinStruct.TypedCodec

// ============================================================================
// Atomic Memory Access (0xFE 0x00-0x17)
// ============================================================================

[<Format("memory.atomic.notify")>]
type MemoryAtomicNotify = {
    [<Bits(8); Lit(0xFEUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x00
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("memory.atomic.wait32")>]
type MemoryAtomicWait32 = {
    [<Bits(8); Lit(0xFEUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x01
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i32.atomic.load")>]
type I32AtomicLoad = {
    [<Bits(8); Lit(0xFEUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x10
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i64.atomic.load")>]
type I64AtomicLoad = {
    [<Bits(8); Lit(0xFEUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x11
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i32.atomic.store")>]
type I32AtomicStore = {
    [<Bits(8); Lit(0xFEUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x17
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i64.atomic.store")>]
type I64AtomicStore = {
    [<Bits(8); Lit(0xFEUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x18
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

// ============================================================================
// Atomic RMW (Read-Modify-Write) Operations
// ============================================================================

[<Format("i32.atomic.rmw.add")>]
type I32AtomicRmwAdd = {
    [<Bits(8); Lit(0xFEUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x1E
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i64.atomic.rmw.add")>]
type I64AtomicRmwAdd = {
    [<Bits(8); Lit(0xFEUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x1F
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i32.atomic.rmw.xchg")>]
type I32AtomicRmwXchg = {
    [<Bits(8); Lit(0xFEUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x3D
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i64.atomic.rmw.xchg")>]
type I64AtomicRmwXchg = {
    [<Bits(8); Lit(0xFEUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x3E
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

// Compare-and-exchange operations
[<Format("i32.atomic.rmw.cmpxchg")>]
type I32AtomicRmwCmpxchg = {
    [<Bits(8); Lit(0xFEUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x43
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

[<Format("i64.atomic.rmw.cmpxchg")>]
type I64AtomicRmwCmpxchg = {
    [<Bits(8); Lit(0xFEUL)>] Prefix: uint64
    [<BytesLE(4)>] Opcode: uint64  // 0x44
    [<BytesLE(4)>] Align: uint64
    [<BytesLE(4)>] Offset: uint64
}

// Note: Full atomic spec includes 50+ more RMW variants
// (sub, and, or, xor with 8/16/32 bit variants)
