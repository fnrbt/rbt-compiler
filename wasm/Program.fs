/// WebAssembly Instruction Test Suite — uses WasmAst DU + WasmGen directly
module Program

open System
open WasmEngine.Ast
open WasmEngine.Gen

// ============================================================================
// Helpers
// ============================================================================

let encodeInstr (instr: Instr) =
    let w = Writer()
    writeInstr w instr
    w.ToArray()

let hexDump (bytes: byte[]) =
    bytes |> Array.map (sprintf "%02x") |> String.concat " "

let p name instr =
    printfn "%-30s %s" name (hexDump (encodeInstr instr))

let pm name (ma: MemArg) instr =
    p (sprintf "%s a=%d o=%d" name ma.Align ma.Offset) instr

// ============================================================================
// Core Instructions Test
// ============================================================================

let testCoreInstructions() =
    printfn "\n=== Core Instructions (0x00-0xC4) ==="
    printfn ""

    // Control flow
    p "unreachable" Unreachable
    p "nop" Nop
    p "block (empty)" (Block(BlockEmpty, []))
    p "loop (i32)" (Loop(BlockVal I32, []))
    p "if (empty)" (If(BlockEmpty, [], []))
    p "br 2" (Br 2)
    p "br_if 1" (BrIf 1)
    p "return" Return
    p "call 42" (Call 42)
    p "call_indirect 5 0" (CallIndirect(5, 0))

    printfn ""

    // Parametric
    p "drop" Drop
    p "select" Select

    printfn ""

    // Variable access
    p "local.get 3" (LocalGet 3)
    p "local.set 5" (LocalSet 5)
    p "local.tee 2" (LocalTee 2)
    p "global.get 0" (GlobalGet 0)
    p "global.set 1" (GlobalSet 1)

    printfn ""

    // Memory access
    let ma a o = { Align = a; Offset = o }
    pm "i32.load" (ma 2 0) (I32Load (ma 2 0))
    pm "i64.load" (ma 3 16) (I64Load (ma 3 16))
    pm "f32.load" (ma 2 8) (F32Load (ma 2 8))
    pm "f64.load" (ma 3 0) (F64Load (ma 3 0))
    pm "i32.load8_s" (ma 0 0) (I32Load8S (ma 0 0))
    pm "i32.load8_u" (ma 0 0) (I32Load8U (ma 0 0))
    pm "i32.load16_s" (ma 1 0) (I32Load16S (ma 1 0))
    pm "i32.load16_u" (ma 1 0) (I32Load16U (ma 1 0))

    printfn ""

    pm "i32.store" (ma 2 0) (I32Store (ma 2 0))
    pm "i64.store" (ma 3 0) (I64Store (ma 3 0))
    pm "f32.store" (ma 2 0) (F32Store (ma 2 0))
    pm "f64.store" (ma 3 0) (F64Store (ma 3 0))

    printfn ""

    p "memory.size" MemorySize
    p "memory.grow" MemoryGrow

    printfn ""

    // Constants
    p "i32.const 42" (I32Const 42)
    p "i64.const 1000" (I64Const 1000L)
    p "f32.const 3.14" (F32Const 3.14f)
    p "f64.const 2.71828" (F64Const 2.71828)

    printfn ""

    // i32 operations
    p "i32.eqz" I32Eqz
    p "i32.eq" I32Eq
    p "i32.ne" I32Ne
    p "i32.lt_s" I32LtS
    p "i32.lt_u" I32LtU
    p "i32.gt_s" I32GtS
    p "i32.gt_u" I32GtU
    p "i32.le_s" I32LeS
    p "i32.le_u" I32LeU
    p "i32.ge_s" I32GeS
    p "i32.ge_u" I32GeU

    printfn ""

    p "i32.clz" I32Clz
    p "i32.ctz" I32Ctz
    p "i32.popcnt" I32Popcnt
    p "i32.add" I32Add
    p "i32.sub" I32Sub
    p "i32.mul" I32Mul
    p "i32.div_s" I32DivS
    p "i32.div_u" I32DivU
    p "i32.rem_s" I32RemS
    p "i32.rem_u" I32RemU
    p "i32.and" I32And
    p "i32.or" I32Or
    p "i32.xor" I32Xor
    p "i32.shl" I32Shl
    p "i32.shr_s" I32ShrS
    p "i32.shr_u" I32ShrU
    p "i32.rotl" I32Rotl
    p "i32.rotr" I32Rotr

    printfn ""

    // i64 operations
    p "i64.add" I64Add
    p "i64.sub" I64Sub
    p "i64.mul" I64Mul

    printfn ""

    // f32 operations
    p "f32.abs" F32Abs
    p "f32.neg" F32Neg
    p "f32.ceil" F32Ceil
    p "f32.floor" F32Floor
    p "f32.trunc" F32Trunc
    p "f32.nearest" F32Nearest
    p "f32.sqrt" F32Sqrt
    p "f32.add" F32Add
    p "f32.sub" F32Sub
    p "f32.mul" F32Mul
    p "f32.div" F32Div
    p "f32.min" F32Min
    p "f32.max" F32Max
    p "f32.copysign" F32Copysign

    printfn ""

    // f64 operations
    p "f64.add" F64Add
    p "f64.sub" F64Sub
    p "f64.mul" F64Mul
    p "f64.div" F64Div

    printfn ""

    // Conversions
    p "i32.wrap_i64" I32WrapI64
    p "i32.trunc_f32_s" I32TruncF32S
    p "i32.trunc_f32_u" I32TruncF32U
    p "i32.trunc_f64_s" I32TruncF64S
    p "i32.trunc_f64_u" I32TruncF64U
    p "i64.extend_i32_s" I64ExtendI32S
    p "i64.extend_i32_u" I64ExtendI32U
    p "f32.convert_i32_s" F32ConvertI32S
    p "f32.convert_i32_u" F32ConvertI32U
    p "f32.demote_f64" F32DemoteF64
    p "f64.promote_f32" F64PromoteF32
    p "i32.reinterpret_f32" I32ReinterpretF32
    p "i64.reinterpret_f64" I64ReinterpretF64
    p "f32.reinterpret_i32" F32ReinterpretI32
    p "f64.reinterpret_i64" F64ReinterpretI64

    printfn ""

    // Sign extension (0xC0-0xC4)
    p "i32.extend8_s" I32Extend8S
    p "i32.extend16_s" I32Extend16S
    p "i64.extend8_s" I64Extend8S
    p "i64.extend16_s" I64Extend16S
    p "i64.extend32_s" I64Extend32S

// ============================================================================
// Complete Function Examples
// ============================================================================

let emit (w: Writer) instrs =
    for i in instrs do writeInstr w i

let testFibonacciFunction() =
    printfn "\n=== Complete Function: Fibonacci (i32) -> i32 ==="
    printfn ""

    let w = Writer()

    emit w [
        LocalGet 0; I32Const 2; I32LtS
        If(BlockEmpty,
            [LocalGet 0; Return],
            [])
        LocalGet 0; I32Const 1; I32Sub; Call 0
        LocalGet 0; I32Const 2; I32Sub; Call 0
        I32Add
    ]

    let bytes = w.ToArray()
    printfn "Fibonacci function (%d bytes):" bytes.Length
    printfn "%s" (hexDump bytes)

let testMemoryOperations() =
    printfn "\n=== Complete Function: Memory Copy Loop ==="
    printfn ""

    let ma0 = { Align = 0; Offset = 0 }
    let w = Writer()

    emit w [
        I32Const 0; LocalSet 3
        Block(BlockEmpty, [
            Loop(BlockEmpty, [
                LocalGet 3; LocalGet 2; I32GeU; BrIf 1
                LocalGet 0; LocalGet 3; I32Add
                LocalGet 1; LocalGet 3; I32Add
                I32Load ma0
                I32Store ma0
                LocalGet 3; I32Const 1; I32Add; LocalSet 3
                Br 0
            ])
        ])
    ]

    let bytes = w.ToArray()
    printfn "Memory copy loop (%d bytes):" bytes.Length
    printfn "%s" (hexDump bytes)

// ============================================================================
// Main Entry Point
// ============================================================================

[<EntryPoint>]
let main _ =
    printfn "WebAssembly Instruction Test Suite"
    printfn "All instructions use WasmAst DU + WasmGen.writeInstr"
    printfn ""

    testCoreInstructions()
    testFibonacciFunction()
    testMemoryOperations()

    printfn ""
    printfn "Done."
    0
