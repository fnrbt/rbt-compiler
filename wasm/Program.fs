/// WebAssembly Codec Test Suite - Comprehensive examples using TypedCodec
module Program

open System
open Js.BinStruct.TypedCodec
open Wasm.Codec
open Wasm.Core
open Wasm.Extended
open Wasm.SIMD
open Wasm.Atomic

// ============================================================================
// Helper Functions
// ============================================================================

let hexDump (bytes: byte[]) =
    bytes |> Array.map (sprintf "%02x") |> String.concat " "

let printInstruction name bytes =
    printfn "%-30s %s" name (hexDump bytes)

// ============================================================================
// Core Instructions Test
// ============================================================================

let testCoreInstructions() =
    printfn "\n=== Core Instructions (0x00-0xC4) ==="
    printfn ""

    // Control flow
    printInstruction "unreachable" (encode<Unreachable> { Opcode = 0x00UL })
    printInstruction "nop" (encode<Nop> { Opcode = 0x01UL })
    printInstruction "block (empty)" (encode<Block> { Opcode = 0x02UL; BlockType = 0x40UL })
    printInstruction "loop (i32)" (encode<Loop> { Opcode = 0x03UL; BlockType = 0x7FUL })
    printInstruction "if (empty)" (encode<If> { Opcode = 0x04UL; BlockType = 0x40UL })
    printInstruction "else" (encode<Else> { Opcode = 0x05UL })
    printInstruction "end" (encode<End> { Opcode = 0x0BUL })
    printInstruction "br 2" (encode<Br> { Opcode = 0x0CUL; LabelIdx = 2UL })
    printInstruction "br_if 1" (encode<BrIf> { Opcode = 0x0DUL; LabelIdx = 1UL })
    printInstruction "return" (encode<Return> { Opcode = 0x0FUL })
    printInstruction "call 42" (encode<Call> { Opcode = 0x10UL; FuncIdx = 42UL })
    printInstruction "call_indirect 5 0" (encode<CallIndirect> { Opcode = 0x11UL; TypeIdx = 5UL; TableIdx = 0UL })

    printfn ""

    // Parametric
    printInstruction "drop" (encode<Drop> { Opcode = 0x1AUL })
    printInstruction "select" (encode<Select> { Opcode = 0x1BUL })

    printfn ""

    // Variable access
    printInstruction "local.get 3" (encode<LocalGet> { Opcode = 0x20UL; LocalIdx = 3UL })
    printInstruction "local.set 5" (encode<LocalSet> { Opcode = 0x21UL; LocalIdx = 5UL })
    printInstruction "local.tee 2" (encode<LocalTee> { Opcode = 0x22UL; LocalIdx = 2UL })
    printInstruction "global.get 0" (encode<GlobalGet> { Opcode = 0x23UL; GlobalIdx = 0UL })
    printInstruction "global.set 1" (encode<GlobalSet> { Opcode = 0x24UL; GlobalIdx = 1UL })

    printfn ""

    // Memory access
    printInstruction "i32.load a=2 o=0" (encode<I32Load> { Opcode = 0x28UL; Align = 2UL; Offset = 0UL })
    printInstruction "i64.load a=3 o=16" (encode<I64Load> { Opcode = 0x29UL; Align = 3UL; Offset = 16UL })
    printInstruction "f32.load a=2 o=8" (encode<F32Load> { Opcode = 0x2AUL; Align = 2UL; Offset = 8UL })
    printInstruction "f64.load a=3 o=0" (encode<F64Load> { Opcode = 0x2BUL; Align = 3UL; Offset = 0UL })
    printInstruction "i32.load8_s" (encode<I32Load8S> { Opcode = 0x2CUL; Align = 0UL; Offset = 0UL })
    printInstruction "i32.load8_u" (encode<I32Load8U> { Opcode = 0x2DUL; Align = 0UL; Offset = 0UL })
    printInstruction "i32.load16_s" (encode<I32Load16S> { Opcode = 0x2EUL; Align = 1UL; Offset = 0UL })
    printInstruction "i32.load16_u" (encode<I32Load16U> { Opcode = 0x2FUL; Align = 1UL; Offset = 0UL })

    printfn ""

    printInstruction "i32.store a=2 o=0" (encode<I32Store> { Opcode = 0x36UL; Align = 2UL; Offset = 0UL })
    printInstruction "i64.store a=3 o=0" (encode<I64Store> { Opcode = 0x37UL; Align = 3UL; Offset = 0UL })
    printInstruction "f32.store a=2 o=0" (encode<F32Store> { Opcode = 0x38UL; Align = 2UL; Offset = 0UL })
    printInstruction "f64.store a=3 o=0" (encode<F64Store> { Opcode = 0x39UL; Align = 3UL; Offset = 0UL })

    printfn ""

    printInstruction "memory.size" (encode<MemorySize> { Opcode = 0x3FUL; MemIdx = 0UL })
    printInstruction "memory.grow" (encode<MemoryGrow> { Opcode = 0x40UL; MemIdx = 0UL })

    printfn ""

    // Constants
    printInstruction "i32.const 42" (encode<I32Const> { Opcode = 0x41UL; Value = 42UL })
    printInstruction "i64.const 1000" (encode<I64Const> { Opcode = 0x42UL; Value = 1000UL })
    printInstruction "f32.const 3.14" (encode<F32Const> { Opcode = 0x43UL; Value = BitConverter.SingleToUInt32Bits(3.14f) |> uint64 })
    printInstruction "f64.const 2.71828" (encode<F64Const> { Opcode = 0x44UL; Value = BitConverter.DoubleToUInt64Bits(2.71828) })

    printfn ""

    // i32 operations
    printInstruction "i32.eqz" (encode<I32Eqz> { Opcode = 0x45UL })
    printInstruction "i32.eq" (encode<I32Eq> { Opcode = 0x46UL })
    printInstruction "i32.ne" (encode<I32Ne> { Opcode = 0x47UL })
    printInstruction "i32.lt_s" (encode<I32LtS> { Opcode = 0x48UL })
    printInstruction "i32.lt_u" (encode<I32LtU> { Opcode = 0x49UL })
    printInstruction "i32.gt_s" (encode<I32GtS> { Opcode = 0x4AUL })
    printInstruction "i32.gt_u" (encode<I32GtU> { Opcode = 0x4BUL })
    printInstruction "i32.le_s" (encode<I32LeS> { Opcode = 0x4CUL })
    printInstruction "i32.le_u" (encode<I32LeU> { Opcode = 0x4DUL })
    printInstruction "i32.ge_s" (encode<I32GeS> { Opcode = 0x4EUL })
    printInstruction "i32.ge_u" (encode<I32GeU> { Opcode = 0x4FUL })

    printfn ""

    printInstruction "i32.clz" (encode<I32Clz> { Opcode = 0x67UL })
    printInstruction "i32.ctz" (encode<I32Ctz> { Opcode = 0x68UL })
    printInstruction "i32.popcnt" (encode<I32Popcnt> { Opcode = 0x69UL })
    printInstruction "i32.add" (encode<I32Add> { Opcode = 0x6AUL })
    printInstruction "i32.sub" (encode<I32Sub> { Opcode = 0x6BUL })
    printInstruction "i32.mul" (encode<I32Mul> { Opcode = 0x6CUL })
    printInstruction "i32.div_s" (encode<I32DivS> { Opcode = 0x6DUL })
    printInstruction "i32.div_u" (encode<I32DivU> { Opcode = 0x6EUL })
    printInstruction "i32.rem_s" (encode<I32RemS> { Opcode = 0x6FUL })
    printInstruction "i32.rem_u" (encode<I32RemU> { Opcode = 0x70UL })
    printInstruction "i32.and" (encode<I32And> { Opcode = 0x71UL })
    printInstruction "i32.or" (encode<I32Or> { Opcode = 0x72UL })
    printInstruction "i32.xor" (encode<I32Xor> { Opcode = 0x73UL })
    printInstruction "i32.shl" (encode<I32Shl> { Opcode = 0x74UL })
    printInstruction "i32.shr_s" (encode<I32ShrS> { Opcode = 0x75UL })
    printInstruction "i32.shr_u" (encode<I32ShrU> { Opcode = 0x76UL })
    printInstruction "i32.rotl" (encode<I32Rotl> { Opcode = 0x77UL })
    printInstruction "i32.rotr" (encode<I32Rotr> { Opcode = 0x78UL })

    printfn ""

    // i64 operations
    printInstruction "i64.add" (encode<I64Add> { Opcode = 0x7CUL })
    printInstruction "i64.sub" (encode<I64Sub> { Opcode = 0x7DUL })
    printInstruction "i64.mul" (encode<I64Mul> { Opcode = 0x7EUL })

    printfn ""

    // f32 operations
    printInstruction "f32.abs" (encode<F32Abs> { Opcode = 0x8BUL })
    printInstruction "f32.neg" (encode<F32Neg> { Opcode = 0x8CUL })
    printInstruction "f32.ceil" (encode<F32Ceil> { Opcode = 0x8DUL })
    printInstruction "f32.floor" (encode<F32Floor> { Opcode = 0x8EUL })
    printInstruction "f32.trunc" (encode<F32Trunc> { Opcode = 0x8FUL })
    printInstruction "f32.nearest" (encode<F32Nearest> { Opcode = 0x90UL })
    printInstruction "f32.sqrt" (encode<F32Sqrt> { Opcode = 0x91UL })
    printInstruction "f32.add" (encode<F32Add> { Opcode = 0x92UL })
    printInstruction "f32.sub" (encode<F32Sub> { Opcode = 0x93UL })
    printInstruction "f32.mul" (encode<F32Mul> { Opcode = 0x94UL })
    printInstruction "f32.div" (encode<F32Div> { Opcode = 0x95UL })
    printInstruction "f32.min" (encode<F32Min> { Opcode = 0x96UL })
    printInstruction "f32.max" (encode<F32Max> { Opcode = 0x97UL })
    printInstruction "f32.copysign" (encode<F32Copysign> { Opcode = 0x98UL })

    printfn ""

    // f64 operations
    printInstruction "f64.add" (encode<F64Add> { Opcode = 0xA0UL })
    printInstruction "f64.sub" (encode<F64Sub> { Opcode = 0xA1UL })
    printInstruction "f64.mul" (encode<F64Mul> { Opcode = 0xA2UL })
    printInstruction "f64.div" (encode<F64Div> { Opcode = 0xA3UL })

    printfn ""

    // Conversions
    printInstruction "i32.wrap_i64" (encode<I32WrapI64> { Opcode = 0xA7UL })
    printInstruction "i32.trunc_f32_s" (encode<I32TruncF32S> { Opcode = 0xA8UL })
    printInstruction "i32.trunc_f32_u" (encode<I32TruncF32U> { Opcode = 0xA9UL })
    printInstruction "i32.trunc_f64_s" (encode<I32TruncF64S> { Opcode = 0xAAUL })
    printInstruction "i32.trunc_f64_u" (encode<I32TruncF64U> { Opcode = 0xABUL })
    printInstruction "i64.extend_i32_s" (encode<I64ExtendI32S> { Opcode = 0xACUL })
    printInstruction "i64.extend_i32_u" (encode<I64ExtendI32U> { Opcode = 0xADUL })
    printInstruction "f32.convert_i32_s" (encode<F32ConvertI32S> { Opcode = 0xB2UL })
    printInstruction "f32.convert_i32_u" (encode<F32ConvertI32U> { Opcode = 0xB3UL })
    printInstruction "f32.demote_f64" (encode<F32DemoteF64> { Opcode = 0xB6UL })
    printInstruction "f64.promote_f32" (encode<F64PromoteF32> { Opcode = 0xBBUL })
    printInstruction "i32.reinterpret_f32" (encode<I32ReinterpretF32> { Opcode = 0xBCUL })
    printInstruction "i64.reinterpret_f64" (encode<I64ReinterpretF64> { Opcode = 0xBDUL })
    printInstruction "f32.reinterpret_i32" (encode<F32ReinterpretI32> { Opcode = 0xBEUL })
    printInstruction "f64.reinterpret_i64" (encode<F64ReinterpretI64> { Opcode = 0xBFUL })

    printfn ""

    // Sign extension (0xC0-0xC4)
    printInstruction "i32.extend8_s" (encode<I32Extend8S> { Opcode = 0xC0UL })
    printInstruction "i32.extend16_s" (encode<I32Extend16S> { Opcode = 0xC1UL })
    printInstruction "i64.extend8_s" (encode<I64Extend8S> { Opcode = 0xC2UL })
    printInstruction "i64.extend16_s" (encode<I64Extend16S> { Opcode = 0xC3UL })
    printInstruction "i64.extend32_s" (encode<I64Extend32S> { Opcode = 0xC4UL })

// ============================================================================
// Extended Instructions Test (0xFC prefix)
// ============================================================================

let testExtendedInstructions() =
    printfn "\n=== Extended Instructions (0xFC prefix) ==="
    printfn ""

    // Saturating truncation
    printInstruction "i32.trunc_sat_f32_s" (encode<I32TruncSatF32S> { Prefix = 0xFCUL; Opcode = 0x00UL })
    printInstruction "i32.trunc_sat_f32_u" (encode<I32TruncSatF32U> { Prefix = 0xFCUL; Opcode = 0x01UL })
    printInstruction "i32.trunc_sat_f64_s" (encode<I32TruncSatF64S> { Prefix = 0xFCUL; Opcode = 0x02UL })
    printInstruction "i32.trunc_sat_f64_u" (encode<I32TruncSatF64U> { Prefix = 0xFCUL; Opcode = 0x03UL })
    printInstruction "i64.trunc_sat_f32_s" (encode<I64TruncSatF32S> { Prefix = 0xFCUL; Opcode = 0x04UL })
    printInstruction "i64.trunc_sat_f32_u" (encode<I64TruncSatF32U> { Prefix = 0xFCUL; Opcode = 0x05UL })
    printInstruction "i64.trunc_sat_f64_s" (encode<I64TruncSatF64S> { Prefix = 0xFCUL; Opcode = 0x06UL })
    printInstruction "i64.trunc_sat_f64_u" (encode<I64TruncSatF64U> { Prefix = 0xFCUL; Opcode = 0x07UL })

    printfn ""

    // Bulk memory operations
    printInstruction "memory.init 5" (encode<MemoryInit> { Prefix = 0xFCUL; Opcode = 0x08UL; DataIdx = 5UL; MemIdx = 0UL })
    printInstruction "data.drop 3" (encode<DataDrop> { Prefix = 0xFCUL; Opcode = 0x09UL; DataIdx = 3UL })
    printInstruction "memory.copy" (encode<MemoryCopy> { Prefix = 0xFCUL; Opcode = 0x0AUL; DstMem = 0UL; SrcMem = 0UL })
    printInstruction "memory.fill" (encode<MemoryFill> { Prefix = 0xFCUL; Opcode = 0x0BUL; MemIdx = 0UL })
    printInstruction "table.init 2 1" (encode<TableInit> { Prefix = 0xFCUL; Opcode = 0x0CUL; ElemIdx = 2UL; TableIdx = 1UL })
    printInstruction "elem.drop 4" (encode<ElemDrop> { Prefix = 0xFCUL; Opcode = 0x0DUL; ElemIdx = 4UL })
    printInstruction "table.copy 0 1" (encode<TableCopy> { Prefix = 0xFCUL; Opcode = 0x0EUL; DstTable = 0UL; SrcTable = 1UL })
    printInstruction "table.grow 0" (encode<TableGrow> { Prefix = 0xFCUL; Opcode = 0x0FUL; TableIdx = 0UL })
    printInstruction "table.size 0" (encode<TableSize> { Prefix = 0xFCUL; Opcode = 0x10UL; TableIdx = 0UL })
    printInstruction "table.fill 0" (encode<TableFill> { Prefix = 0xFCUL; Opcode = 0x11UL; TableIdx = 0UL })

// ============================================================================
// SIMD Instructions Test (0xFD prefix)
// ============================================================================

let testSIMDInstructions() =
    printfn "\n=== SIMD Instructions (0xFD prefix) ==="
    printfn ""

    // v128 memory operations
    printInstruction "v128.load" (encode<V128Load> { Prefix = 0xFDUL; Opcode = 0x00UL; Align = 4UL; Offset = 0UL })
    printInstruction "v128.load8x8_s" (encode<V128Load8x8S> { Prefix = 0xFDUL; Opcode = 0x01UL; Align = 3UL; Offset = 0UL })
    printInstruction "v128.load8x8_u" (encode<V128Load8x8U> { Prefix = 0xFDUL; Opcode = 0x02UL; Align = 3UL; Offset = 0UL })
    printInstruction "v128.store" (encode<V128Store> { Prefix = 0xFDUL; Opcode = 0x0BUL; Align = 4UL; Offset = 0UL })

    printfn ""

    // Lane operations - splat
    printInstruction "i8x16.splat" (encode<I8x16Splat> { Prefix = 0xFDUL; Opcode = 0x0FUL })
    printInstruction "i16x8.splat" (encode<I16x8Splat> { Prefix = 0xFDUL; Opcode = 0x10UL })
    printInstruction "i32x4.splat" (encode<I32x4Splat> { Prefix = 0xFDUL; Opcode = 0x11UL })
    printInstruction "i64x2.splat" (encode<I64x2Splat> { Prefix = 0xFDUL; Opcode = 0x12UL })
    printInstruction "f32x4.splat" (encode<F32x4Splat> { Prefix = 0xFDUL; Opcode = 0x13UL })
    printInstruction "f64x2.splat" (encode<F64x2Splat> { Prefix = 0xFDUL; Opcode = 0x14UL })

    printfn ""

    // Comparisons
    printInstruction "i8x16.eq" (encode<I8x16Eq> { Prefix = 0xFDUL; Opcode = 0x23UL })
    printInstruction "i8x16.ne" (encode<I8x16Ne> { Prefix = 0xFDUL; Opcode = 0x24UL })
    printInstruction "i32x4.eq" (encode<I32x4Eq> { Prefix = 0xFDUL; Opcode = 0x37UL })
    printInstruction "i32x4.ne" (encode<I32x4Ne> { Prefix = 0xFDUL; Opcode = 0x38UL })
    printInstruction "f64x2.lt" (encode<F64x2Lt> { Prefix = 0xFDUL; Opcode = 0x49UL })

    printfn ""

    // Bitwise operations
    printInstruction "v128.not" (encode<V128Not> { Prefix = 0xFDUL; Opcode = 0x4DUL })
    printInstruction "v128.and" (encode<V128And> { Prefix = 0xFDUL; Opcode = 0x4EUL })
    printInstruction "v128.or" (encode<V128Or> { Prefix = 0xFDUL; Opcode = 0x50UL })
    printInstruction "v128.xor" (encode<V128Xor> { Prefix = 0xFDUL; Opcode = 0x51UL })

    printfn ""

    // Arithmetic
    printInstruction "i8x16.add" (encode<I8x16Add> { Prefix = 0xFDUL; Opcode = 0x6EUL })
    printInstruction "i8x16.sub" (encode<I8x16Sub> { Prefix = 0xFDUL; Opcode = 0x71UL })

// ============================================================================
// Atomic Instructions Test (0xFE prefix)
// ============================================================================

let testAtomicInstructions() =
    printfn "\n=== Atomic Instructions (0xFE prefix) ==="
    printfn ""

    // Wait/notify
    printInstruction "memory.atomic.notify" (encode<MemoryAtomicNotify> { Prefix = 0xFEUL; Opcode = 0x00UL; Align = 2UL; Offset = 0UL })
    printInstruction "memory.atomic.wait32" (encode<MemoryAtomicWait32> { Prefix = 0xFEUL; Opcode = 0x01UL; Align = 2UL; Offset = 0UL })

    printfn ""

    // Atomic loads
    printInstruction "i32.atomic.load" (encode<I32AtomicLoad> { Prefix = 0xFEUL; Opcode = 0x10UL; Align = 2UL; Offset = 0UL })
    printInstruction "i64.atomic.load" (encode<I64AtomicLoad> { Prefix = 0xFEUL; Opcode = 0x11UL; Align = 3UL; Offset = 0UL })

    printfn ""

    // Atomic stores
    printInstruction "i32.atomic.store" (encode<I32AtomicStore> { Prefix = 0xFEUL; Opcode = 0x17UL; Align = 2UL; Offset = 0UL })
    printInstruction "i64.atomic.store" (encode<I64AtomicStore> { Prefix = 0xFEUL; Opcode = 0x18UL; Align = 3UL; Offset = 0UL })

    printfn ""

    // RMW operations
    printInstruction "i32.atomic.rmw.add" (encode<I32AtomicRmwAdd> { Prefix = 0xFEUL; Opcode = 0x1EUL; Align = 2UL; Offset = 0UL })
    printInstruction "i64.atomic.rmw.add" (encode<I64AtomicRmwAdd> { Prefix = 0xFEUL; Opcode = 0x1FUL; Align = 3UL; Offset = 0UL })
    printInstruction "i32.atomic.rmw.xchg" (encode<I32AtomicRmwXchg> { Prefix = 0xFEUL; Opcode = 0x3DUL; Align = 2UL; Offset = 0UL })
    printInstruction "i64.atomic.rmw.xchg" (encode<I64AtomicRmwXchg> { Prefix = 0xFEUL; Opcode = 0x3EUL; Align = 3UL; Offset = 0UL })

    printfn ""

    // Compare-and-exchange
    printInstruction "i32.atomic.rmw.cmpxchg" (encode<I32AtomicRmwCmpxchg> { Prefix = 0xFEUL; Opcode = 0x43UL; Align = 2UL; Offset = 0UL })
    printInstruction "i64.atomic.rmw.cmpxchg" (encode<I64AtomicRmwCmpxchg> { Prefix = 0xFEUL; Opcode = 0x44UL; Align = 3UL; Offset = 0UL })

// ============================================================================
// Complete Function Examples
// ============================================================================

let testFibonacciFunction() =
    printfn "\n=== Complete Function: Fibonacci (i32) -> i32 ==="
    printfn ""

    let code = WasmBuffer()

    // Function signature: (param i32) (result i32)
    // if (n < 2) return n;
    // return fib(n-1) + fib(n-2);

    emitLocalGet code 0           // get n
    emitI32Const code 2           // const 2
    emitI32LtS code               // n < 2
    emitIf code Empty             // if
    emitLocalGet code 0           // get n (return value)
    emitReturn code               // return
    emitEnd code                  // end if

    emitLocalGet code 0           // get n
    emitI32Const code 1           // const 1
    emitI32Sub code               // n - 1
    emitCall code 0               // call fib

    emitLocalGet code 0           // get n
    emitI32Const code 2           // const 2
    emitI32Sub code               // n - 2
    emitCall code 0               // call fib

    emitI32Add code               // add results
    emitEnd code                  // end function

    let bytes = code.ToArray()
    printfn "Fibonacci function (%d bytes):" bytes.Length
    printfn "%s" (hexDump bytes)

let testMemoryOperations() =
    printfn "\n=== Complete Function: Memory Copy Loop ==="
    printfn ""

    let code = WasmBuffer()

    // Copy loop: while (i < len) { dst[i] = src[i]; i++; }
    // Params: (i32 dst, i32 src, i32 len)
    // Locals: (i32 i)

    emitI32Const code 0           // i = 0
    emitLocalSet code 3           // local i

    emitBlock code Empty          // outer block for break
    emitLoop code Empty           // loop start

    emitLocalGet code 3           // get i
    emitLocalGet code 2           // get len
    emitI32GeU code               // i >= len
    emitBrIf code 1               // break if done

    emitLocalGet code 0           // get dst
    emitLocalGet code 3           // get i
    emitI32Add code               // dst + i

    emitLocalGet code 1           // get src
    emitLocalGet code 3           // get i
    emitI32Add code               // src + i
    emitI32Load code 0 0          // load src[i]

    emitI32Store code 0 0         // store dst[i]

    emitLocalGet code 3           // get i
    emitI32Const code 1           // const 1
    emitI32Add code               // i++
    emitLocalSet code 3           // store i

    emitBr code 0                 // continue loop
    emitEnd code                  // end loop
    emitEnd code                  // end block
    emitEnd code                  // end function

    let bytes = code.ToArray()
    printfn "Memory copy loop (%d bytes):" bytes.Length
    printfn "%s" (hexDump bytes)

// ============================================================================
// Main Entry Point
// ============================================================================

[<EntryPoint>]
let main argv =
    printfn "╔═══════════════════════════════════════════════════════════════╗"
    printfn "║   WebAssembly TypedCodec Test Suite                          ║"
    printfn "║   All instructions use declarative attribute-based encoding  ║"
    printfn "╚═══════════════════════════════════════════════════════════════╝"

    testCoreInstructions()
    testExtendedInstructions()
    testSIMDInstructions()
    testAtomicInstructions()
    testFibonacciFunction()
    testMemoryOperations()

    printfn ""
    getInstructionCount()

    printfn ""
    printfn "✓ All tests completed successfully"
    printfn ""

    0
