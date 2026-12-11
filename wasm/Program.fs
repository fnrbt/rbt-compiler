/// WebAssembly Instruction Test Suite — uses WasmAst DU + WasmGen directly
module Program

open System
open WasmEngine.Ast
open WasmEngine.Gen
open System.Runtime.InteropServices
open Js.Asm.Jit
module WasmCompile = WasmEngine.Compile
module HL = Js.IR.HighLang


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

// These fixtures are complete binaries, not instruction streams. Constructing
// the sections separately keeps their lengths correct without using the parser
// or the instruction encoder under test.
let binary (types: (byte list * byte list) list) (functions: int list)
           (memory: bool) (exportName: string) (exportIndex: int) (bodies: byte list list) =
    let result = Writer()
    result.WriteBytes [| 0x00uy; 0x61uy; 0x73uy; 0x6duy; 0x01uy; 0x00uy; 0x00uy; 0x00uy |]
    let section id (write: Writer -> unit) =
        let payload = Writer()
        write payload
        result.WriteByte id
        result.WriteU32(uint32 payload.Length)
        result.WriteBytes(payload.ToArray())
    section 1uy (fun w ->
        w.WriteU32(uint32 types.Length)
        for parameters, results in types do
            w.WriteByte 0x60uy
            w.WriteU32(uint32 parameters.Length)
            w.WriteBytes(List.toArray parameters)
            w.WriteU32(uint32 results.Length)
            w.WriteBytes(List.toArray results))
    section 3uy (fun w ->
        w.WriteU32(uint32 functions.Length)
        for typeIndex in functions do w.WriteU32(uint32 typeIndex))
    if memory then
        section 5uy (fun w ->
            w.WriteU32 1u
            w.WriteByte 0uy
            w.WriteU32 1u)
    section 7uy (fun w ->
        w.WriteU32 1u
        w.WriteName exportName
        w.WriteByte 0uy
        w.WriteU32(uint32 exportIndex))
    section 10uy (fun w ->
        w.WriteU32(uint32 bodies.Length)
        for instructions in bodies do
            let body = [ 0uy ] @ instructions @ [ 0x0buy ]
            w.WriteU32(uint32 body.Length)
            w.WriteBytes(List.toArray body))
    result.ToArray()

/// One exported (i32,i32)->i32 function with the given i32 locals. Structured
/// control differential cases keep the baseline's two-parameter admission
/// shape while declaring the locals a real loop needs.
let binaryLocals (locals: byte list) (body: byte list) =
    let result = Writer()
    result.WriteBytes [| 0x00uy; 0x61uy; 0x73uy; 0x6duy; 0x01uy; 0x00uy; 0x00uy; 0x00uy |]
    let section id (write: Writer -> unit) =
        let payload = Writer()
        write payload
        result.WriteByte id
        result.WriteU32(uint32 payload.Length)
        result.WriteBytes(payload.ToArray())
    section 1uy (fun w ->
        w.WriteU32 1u
        w.WriteByte 0x60uy
        w.WriteU32 2u
        w.WriteBytes [| 0x7fuy; 0x7fuy |]
        w.WriteU32 1u
        w.WriteByte 0x7fuy)
    section 3uy (fun w ->
        w.WriteU32 1u
        w.WriteU32 0u)
    section 7uy (fun w ->
        w.WriteU32 1u
        w.WriteName "f"
        w.WriteByte 0uy
        w.WriteU32 0u)
    section 10uy (fun w ->
        w.WriteU32 1u
        // Local declarations are run-length encoded; keep the declared order.
        let declarations =
            locals
            |> List.fold (fun acc ty ->
                match acc with
                | (count, previous) :: rest when previous = ty -> (count + 1, ty) :: rest
                | _ -> (1, ty) :: acc) []
            |> List.rev
        let bodyBytes =
            [ byte declarations.Length ]
            @ (declarations |> List.collect (fun (count, ty) -> [ byte count; ty ]))
            @ body @ [ 0x0buy ]
        w.WriteU32(uint32 bodyBytes.Length)
        w.WriteBytes(List.toArray bodyBytes))
    result.ToArray()

let assertEqual name expected actual =
    if expected <> actual then failwithf "%s: expected %A, got %A" name expected actual

// ============================================================================
// Compiler tier contract: WASM_TIER=baseline|cps
//
// The environment value is read per compilation. Unset keeps the existing CPS
// path. Baseline admits only straight-line (i32,i32)->i32 bodies using
// i32.const/local.get/i32.add/sub/mul/and/or/xor/shl/shr_s/shr_u and must fail
// closed on anything else, never fall back to CPS.
// ============================================================================

/// One exported, zero-local (i32,i32)->i32 function whose body is
/// `local.get 0; local.get 1; <opcode>`.
let private tierModule opcode (name: string) =
    binary [ ([0x7fuy; 0x7fuy], [0x7fuy]) ] [0] false name 0
        [ [ 0x20uy; 0uy; 0x20uy; 1uy; opcode ] ]

let private validatedOrFail name bytes =
    match WasmEngine.Validation.validate bytes with
    | Ok module' -> module'
    | Error message -> failwithf "%s: validation failed: %s" name message

/// Independent checks for the validated loop-site contract: stable identity,
/// per-site header typing, dead-code distinction, and metadata size that does
/// not copy the operand stack per instruction.
let testLoopMetadata () =
    let validate name bytes = validatedOrFail name bytes
    let sitesOf name bytes = WasmEngine.Validation.loopSites (validate name bytes)
    let fingerprint (site: WasmEngine.WasmIR.LoopSite) =
        (site.FunctionIndex, site.SiteId, site.InstructionId, site.ControlDepth,
         site.OpcodeOffset, site.Reachable, site.StackHeight, site.StackShape,
         site.BranchArgCount, site.BranchArgs, site.Result)
    let emptyLoop = [ 0x03uy; 0x40uy; 0x0buy ]
    let padding count = List.replicate count 0x01uy
    let loopsWithPadding loopCount pad =
        binaryLocals [] (padding pad @ List.concat (List.replicate loopCount emptyLoop) @ [ 0x41uy; 0uy ])

    // Sibling loops are distinct, dense per-function sites with stable fields.
    let siblings = loopsWithPadding 3 0
    let siblingSites = sitesOf "sibling loops" siblings
    assertEqual "sibling loop count" 3 siblingSites.Length
    assertEqual "sibling site ids" [ 0; 1; 2 ] (siblingSites |> Array.map (fun s -> s.SiteId) |> List.ofArray)
    assertEqual "sibling function index" [| 0; 0; 0 |] (siblingSites |> Array.map (fun s -> s.FunctionIndex))
    assertEqual "sibling instruction ids distinct"
        true (siblingSites |> Array.map (fun s -> s.InstructionId) |> Array.distinct |> Array.length = 3)
    assertEqual "sibling headers reachable"
        true (siblingSites |> Array.forall (fun s -> s.Reachable && s.StackHeight = 0 && s.Result = ValueNone))
    assertEqual "sibling branch signatures empty"
        true (siblingSites |> Array.forall (fun s ->
            WasmEngine.Validation.loopBranchArgTypes (validate "sibling loops" siblings) s |> Array.isEmpty))

    // Re-validating identical bytes reproduces identity and typing exactly.
    let first = validate "stable first" siblings
    let second = validate "stable second" siblings
    assertEqual "stable loop fingerprints"
        (WasmEngine.Validation.loopSites first |> Array.map fingerprint)
        (WasmEngine.Validation.loopSites second |> Array.map fingerprint)
    // The recorded (InstructionId, SiteId) pairs are exactly the AST pre-order.
    let astIds (module': WasmEngine.WasmIR.Module) =
        (WasmEngine.Validation.moduleAst module').Code.Head.Body
        |> WasmEngine.Validation.loopSiteIds
    assertEqual "sibling ids match AST pre-order"
        (astIds first)
        (WasmEngine.Validation.loopSites first |> Array.map (fun s -> s.InstructionId, s.SiteId))
    let siblingCode = (WasmEngine.Validation.moduleAst first).Code.Head.Body
    let siblingLocations = WasmEngine.Validation.loopSites first
    assertEqual "loop locations share original sibling tails" true
        (obj.ReferenceEquals(siblingLocations.[0].Code, siblingCode)
         && obj.ReferenceEquals(siblingLocations.[1].Code, siblingCode.Tail)
         && obj.ReferenceEquals(siblingLocations.[2].Code, siblingCode.Tail.Tail))
    assertEqual "loop locations retain the original continuation" true
        (obj.ReferenceEquals(siblingLocations.[0].Code.Tail, siblingLocations.[1].Code)
         && obj.ReferenceEquals(siblingLocations.[1].Code.Tail, siblingLocations.[2].Code))

    // Nested loops carry their own header types; the prefix below the frame is
    // shared, bottom to top, and the local types are function-scoped.
    let nested =
        binaryLocals [ 0x7fuy ] [
            0x41uy; 9uy
            0x03uy; 0x7fuy
            0x41uy; 8uy
            0x03uy; 0x7fuy
            0x41uy; 7uy
            0x0buy
            0x1auy
            0x0buy
            0x1auy; 0x1auy
            0x41uy; 42uy ]
    let nestedModule = validate "nested loop map" nested
    let nestedSites = WasmEngine.Validation.loopSites nestedModule
    assertEqual "nested loop count" 2 nestedSites.Length
    assertEqual "nested site ids" [ 0; 1 ] (nestedSites |> Array.map (fun s -> s.SiteId) |> List.ofArray)
    assertEqual "nested control depths" [ 0; 1 ] (nestedSites |> Array.map (fun s -> s.ControlDepth) |> List.ofArray)
    assertEqual "nested stack heights" [ 1; 2 ] (nestedSites |> Array.map (fun s -> s.StackHeight) |> List.ofArray)
    assertEqual "outer header types" [| I32 |] (WasmEngine.Validation.loopStackTypes nestedModule nestedSites.[0])
    assertEqual "inner header types" [| I32; I32 |] (WasmEngine.Validation.loopStackTypes nestedModule nestedSites.[1])
    assertEqual "loop results declared"
        [| ValueSome I32; ValueSome I32 |] (nestedSites |> Array.map (fun s -> s.Result))
    assertEqual "loop locals include parameters"
        [| I32; I32; I32 |] (WasmEngine.Validation.loopLocalTypes nestedModule nestedSites.[0])
    assertEqual "loop locals share the function array"
        (WasmEngine.Validation.functionLocalTypes nestedModule 0)
        (WasmEngine.Validation.loopLocalTypes nestedModule nestedSites.[1])
    assertEqual "function loop sites match filtered module sites"
        (nestedSites |> Array.map fingerprint)
        (WasmEngine.Validation.functionLoopSites nestedModule 0 |> Array.map fingerprint)

    // A loop in a stack-polymorphic dead suffix stays a site but is marked
    // unreachable, with -1 shape fields and empty resolved types.
    let deadBytes = binaryLocals [] ([ 0x00uy ] @ emptyLoop @ [ 0x41uy; 0uy ])
    let deadSites = sitesOf "dead loop" deadBytes
    assertEqual "dead loop retained" 1 deadSites.Length
    let dead = deadSites.[0]
    assertEqual "dead loop unreachable" false dead.Reachable
    assertEqual "dead loop shape fields" (-1, -1, -1) (dead.StackHeight, dead.StackShape, dead.BranchArgs)
    let deadModule = validate "dead loop" deadBytes
    assertEqual "dead loop stack types empty" [||] (WasmEngine.Validation.loopStackTypes deadModule dead)
    assertEqual "dead loop branch args empty" [||] (WasmEngine.Validation.loopBranchArgTypes deadModule dead)
    assertEqual "dead loop keeps syntactic result" ValueNone dead.Result

    // A block whose body returns cannot fall through, so a following loop is
    // dead even though the block itself is reachable. A branch to that block's
    // own end revives its fallthrough and keeps the next loop reachable.
    let afterReturn = binaryLocals [] [
        0x02uy; 0x40uy
        0x41uy; 7uy; 0x0fuy
        0x0buy
        0x03uy; 0x40uy; 0x0buy
        0x41uy; 42uy ]
    let returnSites = sitesOf "loop after returning block" afterReturn
    assertEqual "loop after returning block retained" 1 returnSites.Length
    assertEqual "loop after returning block unreachable" false returnSites.[0].Reachable
    assertEqual "loop after returning block -1 shape"
        (-1, -1) (returnSites.[0].StackHeight, returnSites.[0].BranchArgs)
    let afterBlockBranch = binaryLocals [] [
        0x02uy; 0x40uy
        0x0cuy; 0uy
        0x0buy
        0x03uy; 0x40uy; 0x0buy
        0x41uy; 42uy ]
    let branchSites = sitesOf "loop after block exit branch" afterBlockBranch
    assertEqual "loop after block exit branch retained" 1 branchSites.Length
    assertEqual "branch to block end revives fallthrough" true branchSites.[0].Reachable
    assertEqual "revived loop header height" 0 branchSites.[0].StackHeight

    // Exact control-flow reachability, not stack polymorphism. `br 0` to a
    // block's own end is an exit; an unconditional continue is not; a dead
    // branch inside a returning block does not mark an exit; and an if is
    // reachable after only if some arm can fall through or exits itself.
    let expectReachability (name: string) (bytes: byte[]) (expected: bool list) =
        let sites: WasmEngine.WasmIR.LoopSite[] = sitesOf name bytes
        assertEqual (name + " site count") expected.Length sites.Length
        assertEqual (name + " reachability") expected [ for site in sites -> site.Reachable ]
        sites |> Array.iteri (fun index site ->
            assertEqual (name + " site id") index site.SiteId
            if not site.Reachable then
                assertEqual (name + " dead shape")
                    (-1, -1, -1) (site.StackHeight, site.StackShape, site.BranchArgs))
    expectReachability "unconditional continue kills fallthrough" (binaryLocals [] [
        0x03uy; 0x40uy; 0x0cuy; 0uy; 0x0buy
        0x03uy; 0x40uy; 0x0buy; 0x41uy; 42uy ]) [ true; false ]
    expectReachability "conditional continue falls through" (binaryLocals [] [
        0x03uy; 0x40uy; 0x41uy; 1uy; 0x0duy; 0uy; 0x0buy
        0x03uy; 0x40uy; 0x0buy; 0x41uy; 42uy ]) [ true; true ]
    expectReachability "if with both arms returning" (binaryLocals [] [
        0x20uy; 0uy; 0x04uy; 0x40uy
        0x41uy; 7uy; 0x0fuy
        0x05uy
        0x41uy; 8uy; 0x0fuy
        0x0buy
        0x03uy; 0x40uy; 0x0buy; 0x41uy; 42uy ]) [ false ]
    expectReachability "if without else falls through" (binaryLocals [] [
        0x20uy; 0uy; 0x04uy; 0x40uy
        0x41uy; 7uy; 0x0fuy
        0x0buy
        0x03uy; 0x40uy; 0x0buy; 0x41uy; 42uy ]) [ true ]
    expectReachability "if else nop falls through" (binaryLocals [] [
        0x20uy; 0uy; 0x04uy; 0x40uy
        0x41uy; 7uy; 0x0fuy
        0x05uy; 0x01uy
        0x0buy
        0x03uy; 0x40uy; 0x0buy; 0x41uy; 42uy ]) [ true ]
    expectReachability "dead branch is not an exit" (binaryLocals [] [
        0x02uy; 0x40uy; 0x41uy; 7uy; 0x0fuy; 0x0cuy; 0uy; 0x0buy
        0x03uy; 0x40uy; 0x0buy; 0x41uy; 42uy ]) [ false ]
    expectReachability "branch past inner loop marks block exit" (binaryLocals [] [
        0x02uy; 0x40uy
        0x03uy; 0x40uy; 0x0cuy; 1uy; 0x0buy
        0x0buy
        0x03uy; 0x40uy; 0x0buy; 0x41uy; 42uy ]) [ true; true ]

    // Straight-line padding must not create per-instruction stack copies or
    // site metadata; doubling loop count/depth stays linear and bounded.
    let baseCells = WasmEngine.Validation.loopMetadataCells (validate "cells base" (loopsWithPadding 2 0))
    let paddedCells = WasmEngine.Validation.loopMetadataCells (validate "cells padded" (loopsWithPadding 2 40))
    assertEqual "padding does not grow loop metadata" baseCells paddedCells
    let doubledCells = WasmEngine.Validation.loopMetadataCells (validate "cells doubled" (loopsWithPadding 4 0))
    assertEqual "four loops are two times the site records, not quadratic"
        true (doubledCells <= baseCells + 2 * baseCells)
    let deep depth =
        binaryLocals [] (List.concat (List.replicate depth [ 0x03uy; 0x40uy ])
                         @ List.replicate depth 0x0buy @ [ 0x41uy; 0uy ])
    let shallowModule = validate "depth 4" (deep 4)
    let deepModule = validate "depth 8" (deep 8)
    assertEqual "deep control nesting retains every site" 8
        (WasmEngine.Validation.loopSites deepModule).Length
    assertEqual "deep control depths are pre-order" [ 0 .. 7 ]
        ((WasmEngine.Validation.loopSites deepModule) |> Array.map (fun s -> s.ControlDepth) |> List.ofArray)
    assertEqual "deep metadata linear"
        true (WasmEngine.Validation.loopMetadataCells deepModule
              <= 3 * WasmEngine.Validation.loopMetadataCells shallowModule)
    printfn "PASS validated loop sites (identity|typing|dead code|linear metadata)"

let private withTier (value: string) (action: unit -> 'a) =
    let previous = Environment.GetEnvironmentVariable "WASM_TIER"
    Environment.SetEnvironmentVariable("WASM_TIER", value)
    try action()
    finally Environment.SetEnvironmentVariable("WASM_TIER", previous)

let private assertTrap name expected (action: unit -> unit) =
    let actual =
        try
            action()
            None
        with WasmCompile.WasmTrap code -> Some code
    assertEqual name (Some expected) actual

let private oneArgModule (name: string) (body: byte list) =
    binary [ ([0x7fuy], [0x7fuy]) ] [0] false name 0 [ body ]

/// Runtime proof of the entry guards (depth, work, fuel) and their shared
/// trap word, comparing the baseline and CPS entries under the same drained
/// counters.
///
/// A root Invoke always fixes fuel=100000, work=100000, depth=32. Baseline now
/// admits loops and defined direct calls, so its isolated fuel and depth
/// boundaries and its work boundary (the self-recursive branching tree) are
/// checked directly, per tier; the cross-instance sharing of all three counters
/// is still reached through inherited counters. The supported route is
/// cross-instance reentry that the checked pipeline already uses: a CPS
/// orchestrator imports a JS callback, and that callback spends the shared
/// chain counters (with proven CPS modules) before invoking the baseline/CPS
/// probe. Nested entries inherit the parent's counters, so the probe's guard
/// reads the drained value. No production hook or counter setter is used.
let testTierGuards () =
    let sub = tierModule 0x6buy "sub"
    // Two parameters plus offsetting const/add pairs. Validation charges an
    // opcode plus its immediate bytes against the 128-unit per-body limit:
    // 2*2 + 1 + 40*3 + 1 end = 126. The compiler entry charge (AST nodes) is
    // ~83, well above any residue left by the work drain (~12).
    let heavyBody =
        [ 0x20uy; 0uy; 0x20uy; 1uy; 0x6auy ]
        @ List.concat (List.replicate 40 [ 0x41uy; 0uy; 0x6auy ])
    let heavy = binary [ ([0x7fuy; 0x7fuy], [0x7fuy]) ] [0] false "heavy" 0 [ heavyBody ]
    let importBytes =
        Convert.FromHexString "0061736d0100000001060160017f017f02070101650168000003020100070501016600010a0b0109002000100020006a0b"
    let countdownBody =
        [ 0x03uy; 0x7fuy; 0x20uy; 0uy; 0x41uy; 1uy; 0x6buy
          0x22uy; 0uy; 0x0duy; 0uy; 0x41uy; 42uy; 0x0buy ]
    let countdown = oneArgModule "countdown" countdownBody
    let childCall = [ 0x20uy; 0uy; 0x41uy; 1uy; 0x6buy; 0x10uy; 0uy ]
    let recursiveBody yes no =
        [ 0x20uy; 0uy; 0x04uy; 0x7fuy ] @ yes @ [ 0x05uy ] @ no @ [ 0x0buy ]
    let tree = oneArgModule "tree" (recursiveBody (childCall @ childCall @ [ 0x6auy ]) [ 0x41uy; 1uy ])
    let compileTier tier bytes =
        withTier tier (fun () -> new WasmCompile.CompiledModule(validatedOrFail "tier guard fixture" bytes))
    use cpsSubModule = compileTier "cps" sub
    use baselineSubModule = compileTier "baseline" sub
    use cpsHeavyModule = compileTier "cps" heavy
    use baselineHeavyModule = compileTier "baseline" heavy
    assertEqual "guard CPS sub tier" "cps" cpsSubModule.CompilationTier
    assertEqual "guard baseline sub tier" "baseline" baselineSubModule.CompilationTier
    assertEqual "guard CPS heavy tier" "cps" cpsHeavyModule.CompilationTier
    assertEqual "guard baseline heavy tier" "baseline" baselineHeavyModule.CompilationTier
    use cpsSub = cpsSubModule.Instantiate()
    use baselineSub = baselineSubModule.Instantiate()
    use cpsHeavy = cpsHeavyModule.Instantiate()
    use baselineHeavy = baselineHeavyModule.Instantiate()
    use countdownModule = compileTier "cps" countdown
    use countdownInstance = countdownModule.Instantiate()
    use treeModule = compileTier "cps" tree
    use treeInstance = treeModule.Instantiate()
    // The branching tree is a one-argument self-recursive export, so the
    // baseline emitter now admits it directly. Its fresh-root work boundary is
    // checked per tier, independent of the CPS orchestrator's drained chain.
    use baselineTreeModule = compileTier "baseline" tree
    use baselineTreeInstance = baselineTreeModule.Instantiate()
    use importModule = compileTier "cps" importBytes

    let mutable orchestrator : int -> int64[] -> int64 = fun _ _ -> 0L
    let mutable mode = "idle"
    let findings = System.Collections.Generic.Dictionary<string, string>()
    let observed = System.Collections.Generic.List<string>()
    let trapName (action: unit -> unit) =
        try
            action()
            "none"
        with WasmCompile.WasmTrap trap -> sprintf "%A" trap
    // Same drained state, both tiers: the probes must trap and report the same
    // reason. The pair is returned so the caller can assert it literally.
    let probePair () =
        trapName (fun () -> cpsHeavy.Invoke(0, [| 10L; 3L |]) |> ignore) + "/" +
        trapName (fun () -> baselineHeavy.Invoke(0, [| 10L; 3L |]) |> ignore)
    let smallPair () =
        trapName (fun () -> baselineSub.Invoke(0, [| 10L; 3L |]) |> ignore) + "/" +
        trapName (fun () -> cpsSub.Invoke(0, [| 10L; 3L |]) |> ignore)
    let callback (_: int) (args: int64[]) : int64 =
        match mode with
        | "depth" ->
            // Depth falls by two per import hop (the call passes depth-1 and
            // the import publishes depth-2). Probe every level; the frame whose
            // inherited depth is 0 must trap in both tiers, and only then stop
            // recursing (entering another function would trap first).
            let pair = smallPair()
            observed.Add(sprintf "x=%d %s" (int args.[0]) pair)
            if pair = "CallDepth/CallDepth" then
                findings.["depth"] <- pair
                0L
            else
                let x = int args.[0]
                if x > 0 then
                    try
                        orchestrator 1 [| int64 (x - 1) |]
                    with WasmCompile.WasmTrap trap ->
                        observed.Add(sprintf "escape x=%d %A" x trap)
                        0L
                else
                    findings.["depth"] <- pair
                    0L
        | "work" ->
            findings.["drain"] <- trapName (fun () -> treeInstance.Invoke(0, [| 13L |]) |> ignore)
            findings.["work"] <- probePair()
            0L
        | "fuel" ->
            findings.["fueldrain"] <- trapName (fun () -> countdownInstance.Invoke(0, [| 100000L |]) |> ignore)
            findings.["fuel"] <- probePair()
            0L
        | _ -> 0L
    use orchestratorInstance = importModule.Instantiate(callback)
    orchestrator <- fun index values -> orchestratorInstance.Invoke(index, values)

    // Depth: recurse through 32 frames; the 0-depth probe must trap in both
    // tiers and the chain must still return normally afterwards.
    mode <- "depth"
    orchestratorInstance.Invoke(1, [| 31L |]) |> ignore
    if not (findings.ContainsKey "depth") || findings.["depth"] <> "CallDepth/CallDepth" then
        let seen = if findings.ContainsKey "depth" then findings.["depth"] else "none"
        failwithf "depth guard probes: %s; levels: %s" seen (String.concat " | " observed)
    assertEqual "baseline and CPS depth guard trap" "CallDepth/CallDepth" findings.["depth"]

    // Work: the proven branching call tree exhausts the shared work counter,
    // leaving a residue below the heavy probe charge. Depth stays positive.
    mode <- "work"
    orchestratorInstance.Invoke(1, [| 0L |]) |> ignore
    assertEqual "work drain traps" "FuelExhausted" findings.["drain"]
    assertEqual "baseline and CPS work guard trap" "FuelExhausted/FuelExhausted" findings.["work"]

    // Fuel: the countdown loop spends every remaining fuel unit; work stays
    // ample, so the probe trap can only come from the fuel check.
    mode <- "fuel"
    orchestratorInstance.Invoke(1, [| 0L |]) |> ignore
    assertEqual "fuel drain traps" "FuelExhausted" findings.["fueldrain"]
    assertEqual "baseline and CPS fuel guard trap" "FuelExhausted/FuelExhausted" findings.["fuel"]

    // The trap word is written and read per entry, and every counter resets
    // only at a root invocation: each trapped instance and the orchestrator
    // are usable again.
    assertEqual "baseline guard trap does not poison" 12L (baselineSub.Invoke(0, [| 19L; 7L |]))
    assertEqual "CPS guard trap does not poison" 12L (cpsSub.Invoke(0, [| 19L; 7L |]))
    assertEqual "baseline heavy recovers after work/fuel traps" 26L (baselineHeavy.Invoke(0, [| 19L; 7L |]))
    assertEqual "CPS heavy recovers after work/fuel traps" 26L (cpsHeavy.Invoke(0, [| 19L; 7L |]))
    assertEqual "countdown fresh fuel" 42L (countdownInstance.Invoke(0, [| 1L |]))
    // The one-argument self-recursive branching tree is admitted by the
    // baseline emitter, so its fresh-root work boundary is checked per tier:
    // n=8 builds 2^9-1 bodies; n=13 needs 2^14-1 and traps work; the next root
    // call recovers. This is distinct from the CPS-orchestrator -> baseline
    // probe above, which inherits a drained chain.
    assertEqual "CPS tree fresh work" 256L (treeInstance.Invoke(0, [| 8L |]))
    assertEqual "baseline tree fresh work" 256L (baselineTreeInstance.Invoke(0, [| 8L |]))
    assertTrap "CPS tree work boundary" WasmCompile.Trap.FuelExhausted
        (fun () -> treeInstance.Invoke(0, [| 13L |]) |> ignore)
    assertTrap "baseline tree work boundary" WasmCompile.Trap.FuelExhausted
        (fun () -> baselineTreeInstance.Invoke(0, [| 13L |]) |> ignore)
    assertEqual "CPS tree recovers after work trap" 256L (treeInstance.Invoke(0, [| 8L |]))
    assertEqual "baseline tree recovers after work trap" 256L (baselineTreeInstance.Invoke(0, [| 8L |]))
    mode <- "idle"
    assertEqual "orchestrator fresh chain" 0L (orchestratorInstance.Invoke(1, [| 0L |]))

    // The control emitter admits loops, so an isolated baseline root call can
    // reach the fuel guard directly. Pin the same boundary as CPS: 99999
    // iterations fall through, 100000 traps, and the next root call recovers.
    let countdownPair =
        binary [ ([0x7fuy; 0x7fuy], [0x7fuy]) ] [0] false "countdown" 0 [ countdownBody ]
    use baselineCountdown = compileTier "baseline" countdownPair
    assertEqual "baseline countdown tier" "baseline" baselineCountdown.CompilationTier
    use baselineCountdownInstance = baselineCountdown.Instantiate()
    assertEqual "baseline isolated loop boundary" 42L
        (baselineCountdownInstance.Invoke(0, [| 99999L; 0L |]))
    assertTrap "baseline isolated loop fuel guard" WasmCompile.Trap.FuelExhausted
        (fun () -> baselineCountdownInstance.Invoke(0, [| 100000L; 0L |]) |> ignore)
    assertEqual "baseline isolated loop recovery" 42L
        (baselineCountdownInstance.Invoke(0, [| 1L; 0L |]))

    // The same import orchestrator compiled by the baseline emitter must spend
    // the identical inherited chain counters. Run all three probes through a
    // baseline root and require the same findings as the CPS root above.
    use baselineImportModule = compileTier "baseline" importBytes
    assertEqual "baseline orchestrator tier" "baseline" baselineImportModule.CompilationTier
    use baselineOrchestrator = baselineImportModule.Instantiate(callback)
    orchestrator <- fun index values -> baselineOrchestrator.Invoke(index, values)
    mode <- "depth"
    baselineOrchestrator.Invoke(1, [| 31L |]) |> ignore
    assertEqual "baseline import chain depth guard" "CallDepth/CallDepth" findings.["depth"]
    mode <- "work"
    baselineOrchestrator.Invoke(1, [| 0L |]) |> ignore
    assertEqual "baseline import chain drains work" "FuelExhausted" findings.["drain"]
    assertEqual "baseline import chain work guard" "FuelExhausted/FuelExhausted" findings.["work"]
    mode <- "fuel"
    baselineOrchestrator.Invoke(1, [| 0L |]) |> ignore
    assertEqual "baseline import chain drains fuel" "FuelExhausted" findings.["fueldrain"]
    assertEqual "baseline import chain fuel guard" "FuelExhausted/FuelExhausted" findings.["fuel"]
    mode <- "idle"
    assertEqual "baseline orchestrator fresh chain" 0L (baselineOrchestrator.Invoke(1, [| 0L |]))

    // The pinned decoder's imports include f64 results. Baseline now admits
    // them, so this is a positive differential witness rather than a rejection:
    // the callback returns raw f64 bits and the Wasm body converts them as f64.
    // If either tier treated the result as integer bits the truncation differs.
    let floatImport =
        { emptyModule with
            Types =
                [ { Params = [ I32 ]; Results = [ F64 ] }   // 0: imported h
                  { Params = [ I32 ]; Results = [ I32 ] } ] // 1: f
            Imports = [ { Module = "e"; Name = "h"; Desc = ImportFunc 0 } ]
            Functions = [ 1 ]
            Code = [ { TypeIdx = 1; Locals = []
                       Body = [ LocalGet 0; Call 0; I32TruncF64S ] } ]
            Exports = [ { Name = "f"; Desc = ExportFunc 1 } ] }
        |> WasmEngine.Gen.generate
    for tier in [ "baseline"; "cps" ] do
        use compiled = compileTier tier floatImport
        assertEqual (tier + " float import tier") tier compiled.CompilationTier
        let mutable seen = -1.0
        let mutable argument = -100
        let mutable calls = 0
        use instance = compiled.Instantiate(fun index args ->
            assertEqual (tier + " float import index") 0 index
            calls <- calls + 1
            argument <- int args.[0]
            seen <- 2.5 * float argument
            BitConverter.DoubleToInt64Bits seen)
        assertEqual (tier + " f64 import result enters as f64") 5L (instance.Invoke(1, [| 2L |]))
        assertEqual (tier + " f64 import callback argument") 2 argument
        assertEqual (tier + " f64 import callback count") 1 calls
        assertEqual (tier + " f64 import truncates toward zero") -5L (instance.Invoke(1, [| -2L |]))
        assertEqual (tier + " f64 import callback count after second call") 2 calls

    printfn "PASS compiler tier guards (depth|work|fuel, baseline vs CPS)"

/// Independent differential execution for structured control. Each fixture is
/// the same validated bytes compiled once under forced baseline and once under
/// forced cps; results, explicit trap kinds and recovery after a trap must
/// agree. Every root Invoke starts with fuel=100000, so each call is a fresh
/// budget. The fuel boundary uses three loop sizes: 99999 (falls through),
/// 100000 and 100001 (both trap) pin one charge on header entry plus one per
/// backedge. Losing only the first charge would make 100000 pass; charging
/// only the first would also make 100001 pass.
let testControlDifferential () =
    let compileTier tier bytes =
        withTier tier (fun () -> new WasmCompile.CompiledModule(validatedOrFail "control differential" bytes))

    let invokeBoth name bytes (calls: (int * int64) list) =
        use cpsModule = compileTier "cps" bytes
        use baselineModule = compileTier "baseline" bytes
        assertEqual (name + " cps tier") "cps" cpsModule.CompilationTier
        assertEqual (name + " baseline tier") "baseline" baselineModule.CompilationTier
        use cps = cpsModule.Instantiate()
        use baseline = baselineModule.Instantiate()
        for argument, expected in calls do
            let args = [| int64 argument; 0L |]
            assertEqual (sprintf "%s cps(%d)" name argument) expected (cps.Invoke(0, args))
            assertEqual (sprintf "%s baseline(%d)" name argument) expected (baseline.Invoke(0, args))
        // Repeated root calls, not a cached first result.
        let argument, expected = List.last calls
        assertEqual (name + " cps repeat") expected (cps.Invoke(0, [| int64 argument; 0L |]))
        assertEqual (name + " baseline repeat") expected (baseline.Invoke(0, [| int64 argument; 0L |]))

    let trapAndRecover name bytes argument expected (recoveryArgument, recoveryExpected) =
        use cpsModule = compileTier "cps" bytes
        use baselineModule = compileTier "baseline" bytes
        use cps = cpsModule.Instantiate()
        use baseline = baselineModule.Instantiate()
        assertTrap (name + " cps") expected (fun () -> cps.Invoke(0, [| int64 argument; 0L |]) |> ignore)
        assertTrap (name + " baseline") expected (fun () -> baseline.Invoke(0, [| int64 argument; 0L |]) |> ignore)
        assertEqual (name + " cps recovers") recoveryExpected
            (cps.Invoke(0, [| int64 recoveryArgument; 0L |]))
        assertEqual (name + " baseline recovers") recoveryExpected
            (baseline.Invoke(0, [| int64 recoveryArgument; 0L |]))

    // Nested loops with two independent headers. Both branch conditions are
    // br_if on a loop header's outer block, and both backedges are br to their
    // own loop. sum += 10*i + j for j < i < n, so the expected value depends on
    // the carried locals across every backedge.
    let nestedLoops = [
        0x02uy; 0x40uy; 0x03uy; 0x40uy
        0x20uy; 2uy; 0x20uy; 0uy; 0x4euy; 0x0duy; 1uy
        0x41uy; 0uy; 0x21uy; 3uy
        0x02uy; 0x40uy; 0x03uy; 0x40uy
        0x20uy; 3uy; 0x20uy; 2uy; 0x4euy; 0x0duy; 1uy
        0x20uy; 4uy; 0x20uy; 2uy; 0x41uy; 10uy; 0x6cuy
        0x20uy; 3uy; 0x6auy; 0x6auy; 0x21uy; 4uy
        0x20uy; 3uy; 0x41uy; 1uy; 0x6auy; 0x21uy; 3uy
        0x0cuy; 0uy
        0x0buy
        0x0buy
        0x20uy; 2uy; 0x41uy; 1uy; 0x6auy; 0x21uy; 2uy
        0x0cuy; 0uy
        0x0buy
        0x0buy
        0x20uy; 4uy ]
    let nestedExpected n =
        let mutable total = 0L
        for i in 0 .. n - 1 do
            for j in 0 .. i - 1 do
                total <- total + int64 (10 * i + j)
        total
    invokeBoth "nested loops" (binaryLocals [ 0x7fuy; 0x7fuy; 0x7fuy ] nestedLoops)
        [ for n in 0 .. 6 -> n, nestedExpected n ]

    // br_if not taken leaves its carried i32 on the stack for the fallthrough
    // add; taken, the same value moves out of the block. 42 vs 41 pins both.
    let preservedValue = [
        0x02uy; 0x7fuy
        0x41uy; 41uy
        0x20uy; 0uy
        0x0duy; 0uy
        0x41uy; 1uy; 0x6auy
        0x0buy ]
    invokeBoth "br_if preserves carried value" (binaryLocals [] preservedValue)
        [ 0, 42L; 1, 41L; -1, 41L ]

    // A br_if from an inner block to an outer block carries 77 across both
    // frames when taken; the untaken path computes 78 inside the inner block.
    let nonlocalValue = [
        0x02uy; 0x7fuy
        0x02uy; 0x7fuy
        0x41uy; 0xcduy; 0x00uy
        0x20uy; 0uy
        0x0duy; 1uy
        0x41uy; 1uy; 0x6auy
        0x0buy
        0x0buy ]
    invokeBoth "nonlocal br_if moves value" (binaryLocals [] nonlocalValue)
        [ 0, 78L; 1, 77L; 7, 77L ]

    // br_table reaches the inner block, the explicit outer entry, and the
    // fallback (negative i32 is an unsigned index far past the table).
    let branchTable = [
        0x02uy; 0x7fuy
        0x02uy; 0x7fuy
        0x41uy; 40uy
        0x20uy; 0uy
        0x0euy; 2uy; 0uy; 1uy; 1uy
        0x0buy
        0x41uy; 2uy; 0x6auy
        0x0buy ]
    invokeBoth "br_table targets and default" (binaryLocals [] branchTable)
        [ 0, 42L; 1, 40L; 7, 40L; -1, 40L ]

    // Explicit return exits from the middle of a function; fallthrough yields 9.
    let explicitReturn = [
        0x20uy; 0uy
        0x04uy; 0x40uy
        0x41uy; 7uy
        0x0fuy
        0x0buy
        0x41uy; 9uy ]
    invokeBoth "explicit return" (binaryLocals [] explicitReturn)
        [ 0, 9L; 1, 7L; -1, 7L ]

    // The branch exits before the unreachable instruction; only the untaken
    // path traps, and the instance works again on the next root call.
    let unreachableAfterBranch = [
        0x02uy; 0x7fuy
        0x41uy; 5uy
        0x20uy; 0uy
        0x0duy; 0uy
        0x00uy
        0x0buy ]
    trapAndRecover "unreachable after branch" (binaryLocals [] unreachableAfterBranch)
        0 WasmCompile.Trap.Unreachable (1, 5L)

    // Compile-time reachability joins: a loop after a block whose body returns
    // is dead (never executed); a loop after a branch to that block's own end
    // is reachable and runs. Both tiers must agree with the validated sites.
    let afterReturn = [
        0x02uy; 0x40uy
        0x41uy; 7uy; 0x0fuy
        0x0buy
        0x03uy; 0x40uy; 0x0buy
        0x41uy; 42uy ]
    invokeBoth "loop after returning block" (binaryLocals [] afterReturn) [ 0, 7L; 5, 7L ]
    let afterBlockBranch = [
        0x02uy; 0x40uy
        0x0cuy; 0uy
        0x0buy
        0x03uy; 0x40uy; 0x0buy
        0x41uy; 42uy ]
    invokeBoth "loop after block exit branch" (binaryLocals [] afterBlockBranch)
        [ 0, 42L; 5, 42L ]

    // Reachability joins the emitter must reproduce from validated sites: an
    // if with two returning arms leaves the following loop dead; an if without
    // else falls through; an unconditional continue leaves the next loop dead
    // (compile-only, since the first loop never exits at runtime).
    let compileBoth name bytes =
        use cpsModule = compileTier "cps" bytes
        use baselineModule = compileTier "baseline" bytes
        assertEqual (name + " cps tier") "cps" cpsModule.CompilationTier
        assertEqual (name + " baseline tier") "baseline" baselineModule.CompilationTier
    let bothArmsReturn = [
        0x20uy; 0uy
        0x04uy; 0x40uy
        0x41uy; 7uy; 0x0fuy
        0x05uy
        0x41uy; 8uy; 0x0fuy
        0x0buy
        0x03uy; 0x40uy; 0x0buy
        0x41uy; 42uy ]
    invokeBoth "if both arms return" (binaryLocals [] bothArmsReturn) [ 1, 7L; 0, 8L ]
    let noElseReturn = [
        0x20uy; 0uy
        0x04uy; 0x40uy
        0x41uy; 7uy; 0x0fuy
        0x0buy
        0x03uy; 0x40uy; 0x0buy
        0x41uy; 42uy ]
    invokeBoth "if without else falls through" (binaryLocals [] noElseReturn) [ 1, 7L; 0, 42L ]
    let unconditionalContinue = [
        0x03uy; 0x40uy; 0x0cuy; 0uy; 0x0buy
        0x03uy; 0x40uy; 0x0buy
        0x41uy; 42uy ]
    compileBoth "unconditional continue then dead loop" (binaryLocals [] unconditionalContinue)

    // A loop label names its header: the backedge carries no value, the
    // carried 9 is discarded by the branch, and the declared i32 result comes
    // only from fallthrough. Two iterations prove the header is re-entered.
    let loopHeaderResult = [
        0x03uy; 0x7fuy
        0x41uy; 9uy
        0x20uy; 2uy
        0x41uy; 1uy; 0x6auy
        0x22uy; 2uy
        0x41uy; 2uy; 0x48uy
        0x0duy; 0uy
        0x1auy
        0x20uy; 2uy
        0x0buy ]
    invokeBoth "loop header result" (binaryLocals [ 0x7fuy ] loopHeaderResult) [ 0, 2L ]
    invokeBoth "loop fallthrough result" (binaryLocals [] [ 0x03uy; 0x7fuy; 0x41uy; 42uy; 0x0buy ])
        [ 0, 42L ]

    // An i32 branch from an if inside a loop to the outer block, with local
    // state updated on each backedge.
    let outerBranch = [
        0x02uy; 0x7fuy
        0x03uy; 0x40uy
        0x20uy; 0uy; 0x41uy; 0uy; 0x4cuy
        0x04uy; 0x40uy
        0x41uy; 55uy
        0x0cuy; 2uy
        0x0buy
        0x20uy; 0uy; 0x41uy; 1uy; 0x6buy; 0x21uy; 0uy
        0x0cuy; 0uy
        0x0buy
        0x41uy; 0xe3uy; 0x00uy
        0x0buy ]
    invokeBoth "branch out of nested frames" (binaryLocals [] outerBranch)
        [ 0, 55L; 1, 55L; 5, 55L ]

    // A branch to an outer LOOP header (not a block exit) from an inner
    // block+loop discards the inner frames and continues the outer loop with
    // no value transfer. Header and backedge state must survive.
    let outerLoopContinue = [
        0x02uy; 0x40uy
        0x03uy; 0x40uy
        0x20uy; 0uy; 0x41uy; 0uy; 0x4cuy; 0x0duy; 1uy
        0x20uy; 0uy; 0x41uy; 1uy; 0x6buy; 0x21uy; 0uy
        0x02uy; 0x40uy
        0x03uy; 0x40uy
        0x20uy; 0uy; 0x41uy; 0uy; 0x4cuy; 0x0duy; 2uy
        0x0cuy; 2uy
        0x0buy
        0x0buy
        0x0cuy; 0uy
        0x0buy
        0x0buy
        0x41uy; 42uy ]
    invokeBoth "continue outer loop header" (binaryLocals [] outerLoopContinue)
        [ 0, 42L; 1, 42L; 5, 42L ]

    // Header + backedge fuel charge, fresh root budget each call. Baseline and
    // CPS must agree on the exact boundary and report the same trap kind.
    let countdown = binaryLocals [] [
        0x03uy; 0x7fuy
        0x20uy; 0uy; 0x41uy; 1uy; 0x6buy; 0x22uy; 0uy
        0x0duy; 0uy
        0x41uy; 42uy
        0x0buy ]
    use cpsModule = compileTier "cps" countdown
    use baselineModule = compileTier "baseline" countdown
    use cps = cpsModule.Instantiate()
    use baseline = baselineModule.Instantiate()
    let fuelArgs n = [| int64 n; 0L |]
    for n, expected in [ 1, 42L; 99999, 42L ] do
        assertEqual (sprintf "fuel %d cps" n) expected (cps.Invoke(0, fuelArgs n))
        assertEqual (sprintf "fuel %d baseline" n) expected (baseline.Invoke(0, fuelArgs n))
    for n in [ 100000; 100001 ] do
        assertTrap (sprintf "fuel %d cps" n) WasmCompile.Trap.FuelExhausted
            (fun () -> cps.Invoke(0, fuelArgs n) |> ignore)
        assertTrap (sprintf "fuel %d baseline" n) WasmCompile.Trap.FuelExhausted
            (fun () -> baseline.Invoke(0, fuelArgs n) |> ignore)
    for tier, instance in [ "cps", cps; "baseline", baseline ] do
        assertEqual (tier + " fuel recovery") 42L (instance.Invoke(0, fuelArgs 1))
    printfn "PASS structured-control differential (baseline|cps, loops|branches|fuel)"

// ============================================================================
// Defined direct calls through the shared descriptor table
// ============================================================================

/// Build one validated multi-function module through the AST generator. Each
/// body names its type index, so a private callee may have a signature the
/// host boundary does not expose (zero arguments, zero results, more than 16
/// parameters). Only listed exports receive a host wrapper.
let private callModule name (types: (ValType list * ValType list) list)
                            (bodies: (int * Instr list) list) (exports: (string * int) list) =
    { emptyModule with
        Types = [ for parameters, results in types -> { Params = parameters; Results = results } ]
        Functions = bodies |> List.map fst
        Code = [ for typeIndex, body in bodies -> { TypeIdx = typeIndex; Locals = []; Body = body } ]
        Exports = [ for exportName, index in exports -> { Name = exportName; Desc = ExportFunc index } ] }
    |> generate

/// A private function has no host entry: invoking its function index must be
/// rejected, so the only way to reach it is the compiled call site.
let private assertNotExposed name (instance: WasmCompile.ValidatedInstance) index =
    let rejected =
        try
            instance.Invoke(index, [||]) |> ignore
            false
        with :? ArgumentException -> true
    assertEqual (name + ": private function has no host wrapper") true rejected

/// Independent differential proof for defined direct calls in the baseline
/// emitter. The same validated bytes run under forced baseline and forced CPS;
/// results and trap kinds must agree, and only baseline's descriptor dispatch
/// is under test. Coverage: forward and private callees, argument order,
/// operands live across a call, zero-argument and zero-result callees,
/// non-commutative and overlapping argument sources, mutual recursion at the
/// 32-frame depth boundary with recovery, a callee trap that must suppress the
/// caller suffix and keep its own reason, two instances of one compiled
/// module, and a forward private callee with 17 i32 parameters.
let testCallDifferential () =
    let compileTier tier name bytes =
        withTier tier (fun () -> new WasmCompile.CompiledModule(validatedOrFail name bytes))
    let bothTiers name bytes
            (run: string -> WasmCompile.CompiledModule -> WasmCompile.ValidatedInstance -> unit) =
        use cpsModule = compileTier "cps" name bytes
        use baselineModule = compileTier "baseline" name bytes
        assertEqual (name + " cps tier") "cps" cpsModule.CompilationTier
        assertEqual (name + " baseline tier") "baseline" baselineModule.CompilationTier
        use cps = cpsModule.Instantiate()
        use baseline = baselineModule.Instantiate()
        run "cps" cpsModule cps
        run "baseline" baselineModule baseline

    // f (index 0) forward-calls the private g (index 1, defined after it)
    // through the descriptor table with its arguments swapped. `a-b` is
    // computed before that call and must survive it. A private zero-result
    // callee and a private zero-argument callee share the module; a second
    // function of the zero-argument type is exported. f(19,7)=700 and
    // f(7,19)=1888 depend on operand order, so a folded, swapped or
    // argument-insensitive call cannot produce both.
    let forward =
        callModule "forward private calls"
            [ ([ I32; I32 ], [ I32 ])
              ([ I32; I32 ], [ I32 ])
              ([], [ I32 ])
              ([ I32; I32 ], []) ]
            [ (0, [ LocalGet 0; LocalGet 1; I32Sub
                    LocalGet 1; LocalGet 0; Call 1
                    I32Add
                    LocalGet 1; LocalGet 0; Call 3
                    Call 2
                    I32Add ])
              (1, [ LocalGet 0; I32Const 100; I32Mul; LocalGet 1; I32Sub ])
              (2, [ I32Const 7 ])
              (3, [])
              (2, [ I32Const 7 ]) ]
            [ ("f", 0); ("zero", 4) ]
    bothTiers "forward private calls" forward (fun tier module' instance ->
        assertEqual (tier + " forward call order") 700L (instance.Invoke(0, [| 19L; 7L |]))
        assertEqual (tier + " forward call swapped") 1888L (instance.Invoke(0, [| 7L; 19L |]))
        assertEqual (tier + " zero-argument export") 7L (instance.Invoke(4, [||]))
        assertNotExposed (tier + " zero-argument callee") instance 2
        assertNotExposed (tier + " zero-result callee") instance 3
        use sibling = module'.Instantiate()
        assertEqual (tier + " sibling call order") 1888L (sibling.Invoke(0, [| 7L; 19L |]))
        assertEqual (tier + " interleaved instance") 700L (instance.Invoke(0, [| 19L; 7L |]))
        assertEqual (tier + " interleaved sibling") 1888L (sibling.Invoke(0, [| 7L; 19L |]))
        assertEqual (tier + " interleaved instance again") 700L (instance.Invoke(0, [| 19L; 7L |])))

    // A and B are mutually recursive and forward-reference each other. The
    // root entry receives depth 32 and every direct call passes depth-1, so 32
    // bodies run at depths 32..1 and the 33rd (depth 0) traps. A(31,0)=31 is
    // that boundary; A(32,0) needs one more body and must trap CallDepth.
    let mutualBody target =
        [ LocalGet 0; I32Eqz
          If (BlockEmpty, [ LocalGet 1; Return ], [])
          LocalGet 0; I32Const 1; I32Sub
          LocalGet 1; I32Const 1; I32Add
          Call target ]
    let mutual =
        callModule "mutual recursion depth boundary"
            [ ([ I32; I32 ], [ I32 ]) ]
            [ (0, mutualBody 1); (0, mutualBody 0) ]
            [ ("A", 0) ]
    bothTiers "mutual recursion depth boundary" mutual (fun tier module' instance ->
        assertEqual (tier + " shallow mutual call") 31L (instance.Invoke(0, [| 30L; 1L |]))
        assertEqual (tier + " depth 31 succeeds") 31L (instance.Invoke(0, [| 31L; 0L |]))
        assertTrap (tier + " depth 32 traps CallDepth") WasmCompile.Trap.CallDepth
            (fun () -> instance.Invoke(0, [| 32L; 0L |]) |> ignore)
        assertEqual (tier + " depth recovers on next root call") 1L (instance.Invoke(0, [| 1L; 0L |]))
        assertEqual (tier + " depth boundary still 31") 31L (instance.Invoke(0, [| 31L; 0L |]))
        use sibling = module'.Instantiate()
        assertEqual (tier + " sibling after depth trap") 31L (sibling.Invoke(0, [| 31L; 0L |])))

    // The callee traps immediately. The caller's suffix is an infinite loop
    // whose fuel guard would store FuelExhausted over the callee's reason if
    // it ran. Expect Unreachable: the propagated reason is preserved and the
    // suffix is skipped, not merely masked by a later return.
    let calleeTrap =
        callModule "callee trap propagation"
            [ ([ I32; I32 ], [ I32 ])
              ([ I32; I32 ], [])
              ([ I32; I32 ], [ I32 ]) ]
            [ (0, [ LocalGet 0; LocalGet 1; Call 1
                    Loop (BlockEmpty, [ Br 0 ])
                    I32Const 5 ])
              (1, [ Unreachable ])
              (2, [ LocalGet 0; LocalGet 1; I32Sub ]) ]
            [ ("f", 0); ("r", 2) ]
    bothTiers "callee trap propagation" calleeTrap (fun tier module' instance ->
        assertTrap (tier + " callee trap reason survives caller suffix") WasmCompile.Trap.Unreachable
            (fun () -> instance.Invoke(0, [| 1L; 2L |]) |> ignore)
        assertEqual (tier + " recovery after propagated trap") 5L (instance.Invoke(2, [| 9L; 4L |]))
        assertTrap (tier + " second propagated trap") WasmCompile.Trap.Unreachable
            (fun () -> instance.Invoke(0, [| 0L; 0L |]) |> ignore)
        use sibling = module'.Instantiate()
        assertEqual (tier + " sibling unaffected by trap") 7L (sibling.Invoke(2, [| 9L; 2L |])))

    // A forward private callee with 17 i32 parameters. Arguments are
    // p_i = a+i; the callee returns (p0-p1) + p11 + 3*p16, and the root adds
    // its second parameter. p11 lives at [rbp+128] and p16 at [rbp+168], past a
    // signed disp8, so a disp8 frame read returns another slot. p16 is also the
    // first argument past the 16-parameter host boundary, so a host wrapper or
    // a truncated argument packet drops it. 67 and 64 distinguish a correct
    // disp32 parameter read from either failure.
    let wideParams = List.replicate 17 I32
    let wide =
        callModule "wide forward private call"
            [ ([ I32; I32 ], [ I32 ]); (wideParams, [ I32 ]) ]
            [ (0, [ for i in 0 .. 16 do
                        yield LocalGet 0
                        yield I32Const (int32 i)
                        yield I32Add
                    yield Call 1
                    yield LocalGet 1
                    yield I32Add ])
              (1, [ LocalGet 0; LocalGet 1; I32Sub
                    LocalGet 11; I32Add
                    LocalGet 16; I32Const 3; I32Mul; I32Add ]) ]
            [ ("f", 0) ]
    bothTiers "wide forward private call" wide (fun tier module' instance ->
        assertEqual (tier + " 17-parameter forward call") 67L (instance.Invoke(0, [| 2L; 1L |]))
        assertEqual (tier + " 17-parameter swapped") 64L (instance.Invoke(0, [| 1L; 2L |]))
        assertNotExposed (tier + " 17-parameter callee is private") instance 1)

    printfn "PASS defined direct calls (descriptor|forward|private|order|live|zero|mutual|trap|instances|wide)"

/// Independent differential proof for linked function imports under forced
/// baseline and forced CPS. Both tiers compile the same validated bytes and
/// run the same host callbacks. Coverage: direct calls to i32 and void imports,
/// call_indirect through a fixed table whose slots are the imports, re-export
/// (the module exports the import itself, and its table entry resolves to the
/// import), indexed non-commutative arguments, and a defined body *after* two
/// imports with a reachable loop that enters and falls through. The last two
/// exercise the import-offset function index space used by charges and loop
/// site metadata, not just the import descriptor.
///
/// The host callback throws one fixed exception object; the caller's suffix
/// (a global store) must be skipped and the next call must recover.
let testImportDifferential () =
    let compileTier tier name bytes =
        withTier tier (fun () -> new WasmCompile.CompiledModule(validatedOrFail name bytes))

    // Function index space: imports 0-1, definitions 2-8. The import count is
    // part of every later index, so the loop body is at module index 6, not 4.
    let bytes =
        { emptyModule with
            Types =
                [ { Params = [ I32; I32 ]; Results = [ I32 ] } // 0: h
                  { Params = [ I32 ]; Results = [] }           // 1: s
                  { Params = [ I32 ]; Results = [ I32 ] }      // 2
                  { Params = []; Results = [ I32 ] } ]         // 3
            Imports =
                [ { Module = "e"; Name = "h"; Desc = ImportFunc 0 }
                  { Module = "e"; Name = "s"; Desc = ImportFunc 1 } ]
            Functions = [ 0; 0; 2; 2; 2; 2; 3 ]
            Tables = [ { ElemType = 0x70uy; Limits = { Min = 2; Max = None } } ]
            Elements = [ { TableIdx = 0; Offset = [ I32Const 0 ]; FuncIdxs = [ 0; 1 ] } ]
            Globals = [ { Type = { ValType = I32; Mutable = true }; Init = [ I32Const 0 ] } ]
            Code =
                [ { TypeIdx = 0; Locals = []; Body = [ LocalGet 0; LocalGet 1; Call 0; I32Const 1; I32Add ] }
                  { TypeIdx = 0; Locals = []
                    Body = [ LocalGet 0; LocalGet 1; I32Const 0; CallIndirect(0, 0)
                             I32Const 2; I32Add ] }
                  { TypeIdx = 2; Locals = []
                    Body = [ LocalGet 0; Call 1; LocalGet 0; I32Const 7; I32Add ] }
                  { TypeIdx = 2; Locals = []
                    Body = [ LocalGet 0; I32Const 1; CallIndirect(1, 0)
                             LocalGet 0; I32Const 9; I32Add ] }
                  // n = a; acc = h(a, 1); then a loop iterations adding three.
                  { TypeIdx = 2; Locals = [ { Count = 2; Type = I32 } ]
                    Body = [ LocalGet 0; LocalSet 1
                             LocalGet 0; I32Const 1; Call 0; LocalSet 2
                             Block(BlockEmpty,
                                   [ Loop(BlockEmpty,
                                          [ LocalGet 1; I32Eqz; BrIf 1
                                            LocalGet 2; I32Const 3; I32Add; LocalSet 2
                                            LocalGet 1; I32Const 1; I32Sub; LocalSet 1
                                            Br 0 ]) ])
                             LocalGet 2 ] }
                  { TypeIdx = 2; Locals = []
                    Body = [ LocalGet 0; I32Const 0; Call 0; I32Const 99; GlobalSet 0 ] }
                  { TypeIdx = 3; Locals = []; Body = [ GlobalGet 0 ] } ]
            Exports =
                [ { Name = "f"; Desc = ExportFunc 2 }
                  { Name = "g"; Desc = ExportFunc 3 }
                  { Name = "v"; Desc = ExportFunc 4 }
                  { Name = "w"; Desc = ExportFunc 5 }
                  { Name = "loopAfter"; Desc = ExportFunc 6 }
                  { Name = "t"; Desc = ExportFunc 7 }
                  { Name = "read"; Desc = ExportFunc 8 }
                  { Name = "h"; Desc = ExportFunc 0 }
                  { Name = "s"; Desc = ExportFunc 1 }
                  { Name = "tbl"; Desc = ExportTable 0 } ] }
        |> WasmEngine.Gen.generate

    let run tier =
        use compiled = compileTier tier "import differential" bytes
        assertEqual (tier + " import tier") tier compiled.CompilationTier
        let thrown = exn "import failure"
        let mutable side = -1000
        let calls = System.Collections.Generic.List<int * int>()
        let host (index: int) (args: int64[]) : int64 =
            match index with
            | 0 ->
                let a, b = int args.[0], int args.[1]
                calls.Add(a, b)
                if a = 123456 then raise thrown
                int64 (a * 10 - b)
            | 1 ->
                side <- int args.[0]
                0L
            | other -> invalidArg (nameof index) (sprintf "unexpected import %d" other)
        use instance = compiled.Instantiate(host)

        // Invoke names the module function index, where the two imports hold
        // slots 0 and 1; f=2, g=3, v=4, w=5, loopAfter=6, t=7, read=8.
        assertEqual (tier + " direct import order") 184L (instance.Invoke(2, [| 19L; 7L |]))
        assertEqual (tier + " direct import swapped") 52L (instance.Invoke(2, [| 7L; 19L |]))
        assertEqual (tier + " host observed both pairs")
            [ 19, 7; 7, 19 ] (List.ofSeq calls)

        // Fixed-table slots are the imported functions themselves.
        assertEqual (tier + " table length") 2 instance.TableLength
        assertEqual (tier + " table slot is import h") 0 (instance.TableFunction 0)
        assertEqual (tier + " table slot is import s") 1 (instance.TableFunction 1)
        assertEqual (tier + " indirect i32 import order") 185L (instance.Invoke(3, [| 19L; 7L |]))
        assertEqual (tier + " indirect i32 import swapped") 53L (instance.Invoke(3, [| 7L; 19L |]))

        // Void imports: the direct and indirect wrappers return their own
        // suffix, so a coerced or dropped result cannot explain the value.
        side <- -1000
        assertEqual (tier + " direct void import suffix") 48L (instance.Invoke(4, [| 41L |]))
        assertEqual (tier + " direct void side effect") 41 side
        side <- -1000
        assertEqual (tier + " indirect void import suffix") 50L (instance.Invoke(5, [| 41L |]))
        assertEqual (tier + " indirect void side effect") 41 side

        // Defined body after two imports, with a reachable loop: result is
        // h(a,1) + 3a = 13a - 1. The import call precedes the loop.
        assertEqual (tier + " loop after imports") 38L (instance.Invoke(6, [| 3L |]))
        assertEqual (tier + " loop after imports zero trips") -1L (instance.Invoke(6, [| 0L |]))
        assertEqual (tier + " loop after imports again") 64L (instance.Invoke(6, [| 5L |]))

        // Re-export: invoking the exported import reaches the host directly,
        // and the void variant is not coerced into an i32 result.
        assertEqual (tier + " re-exported i32 import") 183L (instance.Invoke(0, [| 19L; 7L |]))
        side <- -1000
        instance.Invoke(1, [| 17L |]) |> ignore
        assertEqual (tier + " re-exported void side effect") 17 side

        // A thrown JS value propagates with identity; the caller's suffix is
        // skipped; a later call succeeds and its suffix runs.
        assertEqual (tier + " global starts zero") 0L (instance.Invoke(8, [||]))
        let mutable identity = false
        try
            instance.Invoke(7, [| 123456L |]) |> ignore
        with error ->
            identity <- Object.ReferenceEquals(error, thrown)
        assertEqual (tier + " thrown JS value identity") true identity
        assertEqual (tier + " caller suffix skipped after throw") 0L (instance.Invoke(8, [||]))
        assertEqual (tier + " recovers after thrown import") 40L (instance.Invoke(7, [| 4L |]))
        assertEqual (tier + " suffix ran after recovery") 99L (instance.Invoke(8, [||]))

    run "cps"
    run "baseline"

    // The pinned decoder's imports include f64 results. Both tiers must admit
    // them and pass raw IEEE bits from the host callback; the Wasm body then
    // converts the value as f64. Integer-bit interpretation would truncate the
    // bit pattern instead, so the values below distinguish the two.
    let floatImport =
        { emptyModule with
            Types =
                [ { Params = [ I32 ]; Results = [ F64 ] }
                  { Params = [ I32 ]; Results = [ I32 ] } ]
            Imports = [ { Module = "e"; Name = "g"; Desc = ImportFunc 0 } ]
            Functions = [ 1 ]
            Code = [ { TypeIdx = 1; Locals = []
                       Body = [ LocalGet 0; Call 0; I32TruncF64S ] } ]
            Exports = [ { Name = "f"; Desc = ExportFunc 1 } ] }
        |> WasmEngine.Gen.generate
    for tier in [ "cps"; "baseline" ] do
        use compiled = compileTier tier "float import" floatImport
        assertEqual (tier + " float import tier") tier compiled.CompilationTier
        let mutable calls = 0
        use instance = compiled.Instantiate(fun _ args ->
            calls <- calls + 1
            BitConverter.DoubleToInt64Bits (0.5 * float (int args.[0]) + 0.25))
        assertEqual (tier + " f64 import truncates positive") 2L (instance.Invoke(1, [| 5L |]))
        assertEqual (tier + " f64 import callback count") 1 calls
        assertEqual (tier + " f64 import truncates toward zero") -2L (instance.Invoke(1, [| -5L |]))
        assertEqual (tier + " f64 import callback count after second call") 2 calls

    printfn "PASS linked imports (direct|indirect|re-export|void|loop-after-import|throw|baseline|cps)"

/// Build one validated module with i32 globals, one optional memory and
/// function exports through the AST generator. The tier fixture in
/// tests/compat/test_wasm_tier.html encodes the same shapes independently.
let private stateModule (types: (ValType list * ValType list) list)
                        (bodies: (int * Instr list) list)
                        (globals: Global list) (memories: MemType list)
                        (exports: (string * ExportDesc) list) =
    { emptyModule with
        Types = [ for parameters, results in types -> { Params = parameters; Results = results } ]
        Functions = bodies |> List.map fst
        Code = [ for typeIndex, body in bodies -> { TypeIdx = typeIndex; Locals = []; Body = body } ]
        Globals = globals
        Memories = memories
        Exports = [ for exportName, desc in exports -> { Name = exportName; Desc = desc } ] }
    |> generate

/// Independent differential proof for the Wasm state families both emitters
/// admit: i32 mutable and immutable globals, private and exported linear
/// memory, narrow and unaligned accesses, checked unsigned address+offset
/// arithmetic, all-or-nothing bounds traps, zero-page memory, a callee trap
/// that skips the caller's side effect, and the JS grow/rebind contract
/// modelled through borrowed backing. Every case compiles under forced
/// baseline and forced CPS and must produce the same value, trap and bytes.
let testStateDifferential () =
    let compileTier tier name bytes =
        withTier tier (fun () -> new WasmCompile.CompiledModule(validatedOrFail name bytes))
    let bothTiers name bytes
            (run: string -> WasmCompile.CompiledModule -> unit) =
        use cpsModule = compileTier "cps" name bytes
        use baselineModule = compileTier "baseline" name bytes
        assertEqual (name + " cps tier") "cps" cpsModule.CompilationTier
        assertEqual (name + " baseline tier") "baseline" baselineModule.CompilationTier
        run "cps" cpsModule
        run "baseline" baselineModule

    // ---- i32 globals: mutable state and an immutable initializer ----------
    let mutableGlobal = { Type = { ValType = I32; Mutable = true }; Init = [ I32Const 5 ] }
    let immutableGlobal = { Type = { ValType = I32; Mutable = false }; Init = [ I32Const 7 ] }
    let globalsModule =
        stateModule
            [ ([], [ I32 ]); ([], [ I32 ]); ([ I32 ], [ I32 ]); ([], [ I32 ]) ]
            [ (0, [ GlobalGet 0 ])
              (1, [ GlobalGet 1 ])
              (2, [ LocalGet 0; GlobalSet 0; GlobalGet 0 ])
              (3, [ GlobalGet 0; I32Const 1; I32Add; GlobalSet 0; GlobalGet 0 ]) ]
            [ mutableGlobal; immutableGlobal ] []
            [ ("read", ExportFunc 0); ("constant", ExportFunc 1)
              ("write", ExportFunc 2); ("increment", ExportFunc 3) ]
    bothTiers "globals" globalsModule (fun tier module' ->
        use first = module'.Instantiate()
        use second = module'.Instantiate()
        assertEqual (tier + " mutable global starts at its initializer") 5L (first.Invoke(0, [||]))
        assertEqual (tier + " sibling starts at its own initializer") 5L (second.Invoke(0, [||]))
        assertEqual (tier + " immutable global returns its initializer") 7L (first.Invoke(1, [||]))
        assertEqual (tier + " immutable global agrees across instances") 7L (second.Invoke(1, [||]))
        assertEqual (tier + " global.set reads back") 42L (first.Invoke(2, [| 42L |]))
        assertEqual (tier + " sibling mutable state is independent") 5L (second.Invoke(0, [||]))
        assertEqual (tier + " increment returns the new value") 43L (first.Invoke(3, [||]))
        assertEqual (tier + " sibling unaffected by the increment") 5L (second.Invoke(0, [||]))
        assertEqual (tier + " signed global roundtrip") -7L (first.Invoke(2, [| -7L |]))
        assertEqual (tier + " signed global reads back") -7L (first.Invoke(0, [||]))
        assertEqual (tier + " writes cannot change an immutable global") 7L (first.Invoke(1, [||])))
    // global.set of an immutable global is a validation error, not a trap.
    let immutableWrite =
        stateModule [ ([], [ I32 ]) ] [ (0, [ I32Const 1; GlobalSet 1 ]) ]
            [ mutableGlobal; immutableGlobal ] [] [ ("f", ExportFunc 0) ]
    match WasmEngine.Validation.validate immutableWrite with
    | Ok _ -> failwith "immutable global accepted a write"
    | Error message ->
        assertEqual "immutable global write names the cause" true (message.Contains "immutable")

    // ---- Linear memory: narrow, unaligned, checked, all-or-nothing -------
    let i32u (value: uint32) = int (int32 value)
    let ma = { Align = 0; Offset = 0 }
    // Stored as the full unsigned u32; without a u64 effective address, address
    // 17 plus 0xffffffff would truncate to byte 16, an in-bounds address.
    let farOffset = { Align = 0; Offset = -1 }
    let displaced = { Align = 0; Offset = 5 }
    let highOffset = { Align = 0; Offset = -2147483648 }
    let memoryTypes = [ ([ I32; I32 ], []); ([ I32 ], [ I32 ]); ([], [ I32 ]) ]
    let memoryBodies =
        [ (0, [ LocalGet 0; LocalGet 1; I32Store8 ma ])
          (0, [ LocalGet 0; LocalGet 1; I32Store16 ma ])
          (0, [ LocalGet 0; LocalGet 1; I32Store ma ])
          (1, [ LocalGet 0; I32Load8S ma ])
          (1, [ LocalGet 0; I32Load8U ma ])
          (1, [ LocalGet 0; I32Load16S ma ])
          (1, [ LocalGet 0; I32Load16U ma ])
          (1, [ LocalGet 0; I32Load ma ])
          (1, [ LocalGet 0; I32Load farOffset ])
          (1, [ LocalGet 0; I32Load ma ]) // private callee: checked load
          (1, [ LocalGet 0; Call 9; Drop
                I32Const 0; I32Const 99; I32Store ma
                I32Const 0; I32Load ma ])
          (2, [ MemorySize ]) ]
    let addressBodies =
        [ (0, [ LocalGet 0; LocalGet 1; I32Store displaced ])
          (1, [ LocalGet 0; I32Load displaced ])
          (1, [ LocalGet 0; I32Const 1; I32Add; I32Load ma ])
          (1, [ LocalGet 0; I32Load highOffset ]) ]
    let memoryExports =
        [ ("st8", ExportFunc 0); ("st16", ExportFunc 1); ("st32", ExportFunc 2)
          ("ld8s", ExportFunc 3); ("ld8u", ExportFunc 4)
          ("ld16s", ExportFunc 5); ("ld16u", ExportFunc 6)
          ("ld32", ExportFunc 7); ("far", ExportFunc 8); ("caller", ExportFunc 10)
          ("size", ExportFunc 11) ]
    let addressExports =
        [ ("displacedStore", ExportFunc 12)
          ("displacedLoad", ExportFunc 13); ("computedLoad", ExportFunc 14)
          ("highOffsetLoad", ExportFunc 15) ]
    // Exported memory is a JS raw array with one int32 Smi slot per byte.
    let exportedMemory =
        stateModule memoryTypes (memoryBodies @ addressBodies) [] [ { Min = 1; Max = Some 2 } ]
            ([ ("m", ExportMem 0); ("n", ExportMem 0) ] @ memoryExports @ addressExports)
    bothTiers "exported memory" exportedMemory (fun tier module' ->
        let len = 65536
        // The logical grown memory is two pages. Two spare slots past the
        // logical end make the beyond-end bytes observable without reading
        // outside the allocation; the engine never sees them as memory.
        let grownSlots = 2 * len + 2
        let words = Marshal.AllocHGlobal(len * sizeof<int>)
        let grown = Marshal.AllocHGlobal(grownSlots * sizeof<int>)
        try
            NativeMemory.Clear(words.ToPointer(), unativeint (len * sizeof<int>))
            NativeMemory.Clear(grown.ToPointer(), unativeint (grownSlots * sizeof<int>))
            use instance = module'.Instantiate(words, len)
            let call index args = instance.Invoke(index, args, words, len)
            let callGrown index args = instance.Invoke(index, args, grown, 2 * len)
            // Read the Smi-encoded byte back without asking the engine.
            let byteSlot address = Marshal.ReadInt32(words, address * sizeof<int>) >>> 3
            let grownSlot address = Marshal.ReadInt32(grown, address * sizeof<int>) >>> 3
            assertEqual (tier + " exported memory starts zeroed") 0L (call 7 [| 0L |])
            assertEqual (tier + " a later word is also zero") 0L (call 7 [| 100L |])
            assertEqual (tier + " exported memory.size reports the initial page count") 1L (call 11 [||])
            call 2 [| 0L; int64 (i32u 0x11223344u) |] |> ignore
            assertEqual (tier + " 32-bit store/load roundtrip")
                (int64 (i32u 0x11223344u)) (call 7 [| 0L |])
            assertEqual (tier + " exported store writes a Smi-encoded byte")
                ((0x44 <<< 3) ||| 1) (Marshal.ReadInt32(words, 0))
            call 0 [| 0L; 0x1FFL |] |> ignore
            assertEqual (tier + " store8 truncates the value to one byte")
                (int64 (i32u 0x112233FFu)) (call 7 [| 0L |])
            assertEqual (tier + " store8 leaves the next byte untouched") 0x33 (byteSlot 1)
            assertEqual (tier + " store8 leaves the next tagged slot intact")
                ((0x33 <<< 3) ||| 1) (Marshal.ReadInt32(words, sizeof<int>))
            assertEqual (tier + " ld8s sign extends") -1L (call 3 [| 0L |])
            assertEqual (tier + " ld8u zero extends") 255L (call 4 [| 0L |])
            call 1 [| 2L; 0x1ABCDL |] |> ignore
            assertEqual (tier + " store16 truncates the value to two bytes") 43981L (call 6 [| 2L |])
            assertEqual (tier + " ld16s interprets the high bit") -21555L (call 5 [| 2L |])
            assertEqual (tier + " store16 rewrites only bytes 2 and 3")
                (int64 (i32u 0xABCD33FFu)) (call 7 [| 0L |])
            assertEqual (tier + " store16 leaves byte 1") 0x33 (byteSlot 1)
            assertEqual (tier + " store16 writes byte 3") 0xAB (byteSlot 3)
            call 2 [| 1L; int64 (i32u 0x0A0B0C0Du) |] |> ignore
            assertEqual (tier + " unaligned 32-bit load") (int64 (i32u 0x0A0B0C0Du)) (call 7 [| 1L |])
            assertEqual (tier + " unaligned store leaves byte 0") 0xFF (byteSlot 0)
            assertEqual (tier + " unaligned store spans bytes 1..4") 0x0A (byteSlot 4)
            assertEqual (tier + " unaligned word over bytes 0..3")
                (int64 (i32u 0x0B0C0DFFu)) (call 7 [| 0L |])
            call 0 [| 8L; 0x80L |] |> ignore
            assertEqual (tier + " ld8u reads 0x80 as 128") 128L (call 4 [| 8L |])
            assertEqual (tier + " ld8s reads 0x80 as -128") -128L (call 3 [| 8L |])
            call 0 [| 9L; 0x7FL |] |> ignore
            assertEqual (tier + " ld8s reads 0x7f as 127") 127L (call 3 [| 9L |])
            call 1 [| 10L; 0x8000L |] |> ignore
            assertEqual (tier + " ld16u reads 0x8000 as 32768") 32768L (call 6 [| 10L |])
            assertEqual (tier + " ld16s reads 0x8000 as -32768") -32768L (call 5 [| 10L |])
            // Unsigned address + unsigned offset, checked in 64 bits.
            call 2 [| 16L; int64 (i32u 0x55667788u) |] |> ignore
            assertTrap (tier + " unsigned offset cannot wrap onto byte 16")
                WasmCompile.Trap.OutOfBounds (fun () -> call 8 [| 17L |] |> ignore)
            assertEqual (tier + " the wrapped address never read byte 16")
                (int64 (i32u 0x55667788u)) (call 7 [| 16L |])
            assertTrap (tier + " maximal offset is out of bounds")
                WasmCompile.Trap.OutOfBounds (fun () -> call 8 [| 0L |] |> ignore)
            assertTrap (tier + " a negative i32 address is unsigned")
                WasmCompile.Trap.OutOfBounds (fun () -> call 2 [| -1L; 1L |] |> ignore)
            assertTrap (tier + " high-bit static offset remains unsigned")
                WasmCompile.Trap.OutOfBounds (fun () -> call 15 [| 17L |] |> ignore)
            // The direct-base path truncates i32 before the u64 bounds check;
            // a computed address is captured once before guard and access.
            assertEqual (tier + " computed i32 wraps before zero-offset load")
                (call 7 [| 0L |]) (call 14 [| -1L |])
            call 12 [| 11L; int64 (i32u 0x11223344u) |] |> ignore
            assertEqual (tier + " nonzero static offset stores at base+offset")
                (int64 (i32u 0x11223344u)) (call 13 [| 11L |])
            assertTrap (tier + " displaced negative base is unsigned")
                WasmCompile.Trap.OutOfBounds (fun () -> call 13 [| -1L |] |> ignore)
            call 0 [| 65533L; 0xABL |] |> ignore
            assertTrap (tier + " displaced crossing-end store traps")
                WasmCompile.Trap.OutOfBounds
                (fun () -> call 12 [| 65528L; 0xCAFEL |] |> ignore)
            assertEqual (tier + " displaced crossing-end store leaves first byte")
                0xAB (byteSlot 65533)
            assertEqual (tier + " displaced crossing-end store leaves earlier word")
                (int64 (i32u 0x11223344u)) (call 13 [| 11L |])
            // All-or-nothing crossing-end stores: check bytes the guard would
            // have written before any side effect.
            call 2 [| 65532L; int64 (i32u 0x11223344u) |] |> ignore
            assertTrap (tier + " crossing-end 32-bit store traps")
                WasmCompile.Trap.OutOfBounds
                (fun () -> call 2 [| 65534L; int64 (i32u 0xAABBCCDDu) |] |> ignore)
            assertEqual (tier + " crossing-end store wrote no first byte") 0x44 (byteSlot 65532)
            assertEqual (tier + " crossing-end store wrote no last byte") 0x11 (byteSlot 65535)
            assertEqual (tier + " the word before the trap is intact")
                (int64 (i32u 0x11223344u)) (call 7 [| 65532L |])
            assertTrap (tier + " crossing-end 16-bit store traps")
                WasmCompile.Trap.OutOfBounds (fun () -> call 1 [| 65535L; 0xFFFFL |] |> ignore)
            assertEqual (tier + " crossing-end store16 wrote no byte") 0x11 (byteSlot 65535)
            assertTrap (tier + " store8 at the page end traps")
                WasmCompile.Trap.OutOfBounds (fun () -> call 0 [| 65536L; 1L |] |> ignore)
            assertTrap (tier + " crossing-end load traps")
                WasmCompile.Trap.OutOfBounds (fun () -> call 7 [| 65534L |] |> ignore)
            call 2 [| 65532L; int64 (i32u 0x55AA55AAu) |] |> ignore
            assertEqual (tier + " last word is writable after the traps")
                (int64 (i32u 0x55AA55AAu)) (call 7 [| 65532L |])
            // The callee traps; the caller's store after the call must not run.
            call 2 [| 0L; int64 (i32u 0x01020304u) |] |> ignore
            assertTrap (tier + " callee trap propagates through the caller")
                WasmCompile.Trap.OutOfBounds (fun () -> call 10 [| 65536L |] |> ignore)
            assertEqual (tier + " callee trap skips the caller store") 0x04 (byteSlot 0)
            assertEqual (tier + " caller field is unchanged after the trap")
                (int64 (i32u 0x01020304u)) (call 7 [| 0L |])
            assertEqual (tier + " caller suffix runs when the callee returns") 99L (call 10 [| 32L |])
            assertEqual (tier + " caller suffix store is visible") 99 (byteSlot 0)
            // JS Memory.prototype.grow: replace the backing, keep the length
            // checked, preserve bytes, detach the old store and expose the new
            // page. The native API models the same handoff explicitly.
            call 2 [| 5L; int64 (i32u 0x0A0B0C0Du) |] |> ignore
            assertEqual (tier + " grow preflight returns the target page count") 2
                (instance.BorrowedGrowTarget 1)
            assertEqual (tier + " replace backing returns the old page count") 1
                (instance.ReplaceBorrowedMemory(words, len, grown, 2 * len))
            assertEqual (tier + " grown backing preserves earlier bytes")
                (int64 (i32u 0x0A0B0C0Du)) (callGrown 7 [| 5L |])
            assertEqual (tier + " memory.size tracks the JS-grown page count") 2L
                (callGrown 11 [||])
            assertEqual (tier + " the new page is exposed and zeroed") 0L
                (callGrown 7 [| 131068L |])
            callGrown 2 [| 131068L; int64 (i32u 0x55AA55AAu) |] |> ignore
            assertEqual (tier + " last word of the grown memory")
                (int64 (i32u 0x55AA55AAu)) (callGrown 7 [| 131068L |])
            assertTrap (tier + " grown memory still traps past the end")
                WasmCompile.Trap.OutOfBounds
                (fun () -> callGrown 2 [| 131070L; 1L |] |> ignore)
            // The store's first two bytes are in range and its last two are
            // past the end: none of the four may change.
            assertEqual (tier + " crossing-end store left its in-range byte") 0xAA (grownSlot 131070)
            assertEqual (tier + " crossing-end store left its second byte") 0x55 (grownSlot 131071)
            assertEqual (tier + " no byte was written past the grown end") 0 (grownSlot 131072)
            assertEqual (tier + " nor the byte after that") 0 (grownSlot 131073)
            assertEqual (tier + " backing at capacity refuses another page") -1
                (instance.BorrowedGrowTarget 1)
            assertEqual (tier + " oversized replacement is refused") -1
                (instance.ReplaceBorrowedMemory(grown, 2 * len, words, 3 * len))
            assertEqual (tier + " refused replacement leaves memory.size unchanged") 2L
                (callGrown 11 [||])
        finally
            Marshal.FreeHGlobal words
            Marshal.FreeHGlobal grown)

    // An import can move the exported backing while this activation is
    // suspended. The second checked access must use the refreshed base.
    let importRefreshMemory =
        { emptyModule with
            Types = [ { Params = []; Results = [] }; { Params = []; Results = [ I32 ] } ]
            Imports = [ { Module = "e"; Name = "move"; Desc = ImportFunc 0 } ]
            Functions = [ 1 ]
            Memories = [ { Min = 1; Max = Some 1 } ]
            Code = [ { TypeIdx = 1; Locals = []
                       Body = [ I32Const 23; I32Load8U ma; Call 0
                                I32Const 23; I32Load8U ma; I32Sub ] } ]
            Exports = [ { Name = "m"; Desc = ExportMem 0 }
                        { Name = "readAroundImport"; Desc = ExportFunc 1 } ] }
        |> generate
    bothTiers "import backing refresh" importRefreshMemory (fun tier module' ->
        let len = 65536
        let before = Marshal.AllocHGlobal(len * sizeof<int>)
        let after = Marshal.AllocHGlobal(len * sizeof<int>)
        try
            NativeMemory.Clear(before.ToPointer(), unativeint (len * sizeof<int>))
            NativeMemory.Clear(after.ToPointer(), unativeint (len * sizeof<int>))
            let mutable current = before
            let mutable calls = 0
            use instance = module'.Instantiate(before, len, fun _ _ ->
                calls <- calls + 1
                current <- after
                0L)
            Marshal.WriteInt32(before, 23 * sizeof<int>, (91 <<< 3) ||| 1)
            Marshal.WriteInt32(after, 23 * sizeof<int>, (17 <<< 3) ||| 1)
            let refresh () = ValueSome(struct (current, len))
            assertEqual (tier + " checked load refreshes backing after import") 74L
                (instance.Invoke(1, [||], refresh))
            assertEqual (tier + " backing refresh import runs once") 1 calls
        finally
            Marshal.FreeHGlobal before
            Marshal.FreeHGlobal after)

    // Exercise wide tagged-byte accesses and intervening overlapping stores
    // within a single CPS invocation, alongside the shared narrow tier cases.
    let wideStoreMemory =
        stateModule
            [ ([ I32; I64 ], []); ([], [ I32 ]); ([ I32 ], [ I64 ]); ([], [ I64 ])
              ([ I32; I32 ], []) ]
            [ (0, [ LocalGet 0; LocalGet 1; I64Store ma ])
              (1, [ I32Const 32; I32Const 0x11223344; I32Store ma
                    I32Const 33; I32Const 0xAA; I32Store8 ma
                    I32Const 32; I32Load ma
                    I32Const 34; I32Const 0xBB; I32Store8 ma ])
              (2, [ LocalGet 0; I64Load ma ])
              (3, [ I32Const 19; I64Load ma
                    I32Const 20; I32Const 0x10; I32Store8 ma
                    I32Const 19; I64Load ma; I64Xor ])
              (4, [ LocalGet 0; LocalGet 1; I32Store ma ])
              (2, [ LocalGet 0; I32Const 0xDB; I32Store8 ma; LocalGet 0; I64Load ma ])
              (2, [ LocalGet 0; I64Load ma; Drop; I32Const 65532; LocalSet 0
                    LocalGet 0; I64Load ma ])
              (2, [ I32Const 0; If(BlockEmpty, [ LocalGet 0; I64Load ma; Drop ], [])
                    LocalGet 0; I64Load ma ]) ]
            [] [ { Min = 1; Max = Some 1 } ]
            [ ("m", ExportMem 0); ("wide", ExportFunc 0); ("ordered", ExportFunc 1)
              ("load", ExportFunc 2); ("loadAfterStore", ExportFunc 3); ("store32", ExportFunc 4)
              ("writeThenRead", ExportFunc 5); ("rebind", ExportFunc 6); ("join", ExportFunc 7) ]
    bothTiers "exported wide lanes and bounds" wideStoreMemory (fun tier module' ->
        let len = 65536
        let words = Marshal.AllocHGlobal((len + 8) * sizeof<int>)
        try
            NativeMemory.Clear(words.ToPointer(), unativeint ((len + 8) * sizeof<int>))
            use instance = module'.Instantiate(words, len)
            let call index args = instance.Invoke(index, args, words, len)
            let tagged byte = (byte <<< 3) ||| 1
            let bytes = [ 0x10; 0x32; 0x54; 0x76; 0x98; 0xBA; 0xDC; 0xFE ]
            call 0 [| 3L; -81985529216486896L |] |> ignore
            for lane, byte in List.indexed bytes do
                assertEqual (sprintf "%s i64 store lane %d" tier lane)
                    (tagged byte) (Marshal.ReadInt32(words, (3 + lane) * sizeof<int>))
            assertEqual (tier + " unaligned i64 load preserves high lanes")
                -81985529216486896L (call 2 [| 3L |])
            for lane in 0 .. 11 do
                Marshal.WriteInt32(words, (len - 4 + lane) * sizeof<int>, tagged (0x40 + lane))
            assertTrap (tier + " crossing-end i64 load traps") WasmCompile.Trap.OutOfBounds
                (fun () -> call 2 [| int64 (len - 7) |] |> ignore)
            assertTrap (tier + " crossing-end i64 store traps") WasmCompile.Trap.OutOfBounds
                (fun () -> call 0 [| int64 (len - 4); -1L |] |> ignore)
            for lane in 0 .. 11 do
                assertEqual (sprintf "%s crossing-end i64 preserves lane %d" tier lane)
                    (tagged (0x40 + lane)) (Marshal.ReadInt32(words, (len - 4 + lane) * sizeof<int>))
            assertTrap (tier + " smaller check does not license a wider access") WasmCompile.Trap.OutOfBounds
                (fun () -> call 5 [| int64 (len - 4) |] |> ignore)
            assertEqual (tier + " successful store before later trap remains visible")
                (tagged 0xDB) (Marshal.ReadInt32(words, (len - 4) * sizeof<int>))
            assertTrap (tier + " new local value needs its own check") WasmCompile.Trap.OutOfBounds
                (fun () -> call 6 [| 0L |] |> ignore)
            assertTrap (tier + " untaken check does not dominate join") WasmCompile.Trap.OutOfBounds
                (fun () -> call 7 [| int64 (len - 4) |] |> ignore)
        finally
            Marshal.FreeHGlobal words)
    use wideModule = compileTier "cps" "exported wide stores" wideStoreMemory
    assertEqual "exported wide stores cps tier" "cps" wideModule.CompilationTier
    let wideLen = 65536
    let wideWords = Marshal.AllocHGlobal((wideLen + 8) * sizeof<int>)
    try
        NativeMemory.Clear(wideWords.ToPointer(), unativeint ((wideLen + 8) * sizeof<int>))
        use instance = wideModule.Instantiate(wideWords, wideLen)
        let call index args = instance.Invoke(index, args, wideWords, wideLen)
        let slot address = Marshal.ReadInt32(wideWords, address * sizeof<int>)
        let tagged byte = (byte <<< 3) ||| 1
        // Exercise every packed lane with byte boundaries, including exact-end
        // and unaligned addresses; inspect physical words and both canaries.
        let checkStore index address value bytes =
            let before = address - 1
            let after = address + List.length bytes
            Marshal.WriteInt32(wideWords, before * sizeof<int>, tagged 0x5A)
            Marshal.WriteInt32(wideWords, after * sizeof<int>, tagged 0xA5)
            call index [| int64 address; value |] |> ignore
            assertEqual (sprintf "cps store%d at %d leading canary" (List.length bytes) address)
                (tagged 0x5A) (slot before)
            for lane, byte in List.indexed bytes do
                assertEqual (sprintf "cps store%d at %d tagged lane %d" (List.length bytes) address lane)
                    (tagged byte) (slot (address + lane))
            assertEqual (sprintf "cps store%d at %d trailing canary" (List.length bytes) address)
                (tagged 0xA5) (slot after)
        let bytes32 = [ 0x00; 0x7F; 0x80; 0xFF ]
        let bytes64 = [ 0x00; 0x7F; 0x80; 0xFF; 0xFF; 0x80; 0x7F; 0x00 ]
        for address in [ 41; wideLen - 4 ] do
            checkStore 4 address (int64 (i32u 0xFF807F00u)) bytes32
        for address in [ 49; wideLen - 8 ] do
            checkStore 0 address 0x007F80FFFF807F00L bytes64
        // A crossing write must not touch either logical memory or the
        // allocated words beyond its end, including vector-width lanes.
        for index, width in [ (4, 4); (0, 8) ] do
            for lane in 0 .. width + 1 do
                Marshal.WriteInt32(wideWords, (wideLen - width + lane) * sizeof<int>, tagged (0x90 + lane))
            assertTrap (sprintf "cps crossing-end store%d traps" width) WasmCompile.Trap.OutOfBounds
                (fun () -> call index [| int64 (wideLen - width + 1); -1L |] |> ignore)
            for lane in 0 .. width + 1 do
                assertEqual (sprintf "cps crossing-end store%d preserves word %d" width lane)
                    (tagged (0x90 + lane)) (slot (wideLen - width + lane))
        call 0 [| 3L; -81985529216486896L |] |> ignore
        for index, byte in [ 0x10; 0x32; 0x54; 0x76; 0x98; 0xBA; 0xDC; 0xFE ] |> List.indexed do
            assertEqual (sprintf "cps unaligned i64 store tagged byte %d" index)
                (tagged byte) (slot (3 + index))
        assertEqual "cps overlapping store is visible to intervening load"
            0x1122AA44L (call 1 [||])
        for index, byte in [ 0x44; 0xAA; 0xBB; 0x11 ] |> List.indexed do
            assertEqual (sprintf "cps ordered stores tagged byte %d" index)
                (tagged byte) (slot (32 + index))
        // Initialize through the JS-format backing, not through a Wasm store.
        for index, byte in [ 0x10; 0x32; 0x54; 0x76; 0x98; 0xBA; 0xDC; 0xFE ] |> List.indexed do
            Marshal.WriteInt32(wideWords, (19 + index) * sizeof<int>, tagged byte)
        assertEqual "cps unaligned i64 load preserves high bits"
            -81985529216486896L (call 2 [| 19L |])
        Marshal.WriteInt32(wideWords, 26 * sizeof<int>, tagged 0x80)
        assertEqual "cps i64 load sees backing mutation"
            (Int64.MinValue + 0x00DCBA9876543210L) (call 2 [| 19L |])
        assertEqual "cps repeated i64 load observes overlapping store"
            0x2200L (call 3 [||])
        assertTrap "cps crossing-end i64 load traps" WasmCompile.Trap.OutOfBounds
            (fun () -> call 2 [| int64 (wideLen - 7) |] |> ignore)
        // Include allocated slots beyond the logical end so an erroneous
        // partial or unchecked write is observable on either side.
        for index in 0 .. 11 do
            Marshal.WriteInt32(wideWords, (wideLen - 4 + index) * sizeof<int>, tagged (0x40 + index))
        assertTrap "cps crossing-end i64 store traps" WasmCompile.Trap.OutOfBounds
            (fun () -> call 0 [| int64 (wideLen - 4); -81985529216486896L |] |> ignore)
        for index in 0 .. 11 do
            assertEqual (sprintf "cps crossing-end i64 leaves sentinel %d" index)
                (tagged (0x40 + index)) (slot (wideLen - 4 + index))
    finally
        Marshal.FreeHGlobal wideWords

    // Private memory reuses the exported module's bodies and exports, only
    // without a memory export: the same movsx/movzx narrow loads and raw
    // 8/16-bit stores must run against private native backing, and its bytes
    // are observable only through exported functions. It declares a maximum
    // of 4 pages, which memory.grow must honour (Validation.memoryMaxPages).
    // The growth functions share these instances so the realm instance budget
    // is not spent on a second module.
    let growthType = ([ I32; I32 ], [ I32 ])
    // Address of the last 4 bytes of the current, already-grown memory. The
    // private policy cap is 4 pages, so this i32 arithmetic cannot overflow.
    let newPageTail = [ MemorySize; I32Const 65536; I32Mul; I32Const 4; I32Sub ]
    // A checked load before growth forces a length read in the same activation;
    // the later new-page access must not reuse that pre-growth length.
    let growthBodies =
        [ (1, [ LocalGet 0; MemoryGrow ])                                  // grow
          (1, [ I32Const 0; I32Load ma; Drop
                LocalGet 0; MemoryGrow; Drop ] @ newPageTail @ [ I32Load ma ]) // growPeek
          (3, [ I32Const 0; I32Load ma; Drop
                LocalGet 0; MemoryGrow; Drop ] @ newPageTail
              @ [ LocalGet 1; I32Store ma ] @ newPageTail @ [ I32Load ma ]) // growStore
          (1, [ LocalGet 0; MemoryGrow; Drop; MemorySize; I32Const 65536; I32Mul
                I32Load ma ]) ]                                             // growThenOob
    let growthExports =
        [ ("grow", ExportFunc 12); ("growPeek", ExportFunc 13)
          ("growStore", ExportFunc 14); ("growThenOob", ExportFunc 15) ]
    let growthBodiesAll = memoryBodies @ growthBodies
    let growthExportsAll = memoryExports @ growthExports
    // memoryExports already exports "size" as function 11 ([ MemorySize ]).
    let privateMemory =
        stateModule (memoryTypes @ [ growthType ]) growthBodiesAll [] [ { Min = 1; Max = Some 4 } ]
            growthExportsAll
    // Both forced tiers reserve exactly the declared maximum.
    let validatedPrivateGrowth = validatedOrFail "private growth policy" privateMemory
    assertEqual "declared private max is Validation.memoryMaxPages" 4
        (WasmEngine.Validation.memoryMaxPages validatedPrivateGrowth)
    bothTiers "private memory" privateMemory (fun tier module' ->
        use first = module'.Instantiate()
        use second = module'.Instantiate()
        assertEqual (tier + " private memory starts zeroed") 0L (first.Invoke(7, [| 0L |]))
        assertEqual (tier + " sibling private memory starts zeroed") 0L (second.Invoke(7, [| 0L |]))
        first.Invoke(2, [| 0L; int64 (i32u 0x11223344u) |]) |> ignore
        assertEqual (tier + " private 32-bit store reads back")
            (int64 (i32u 0x11223344u)) (first.Invoke(7, [| 0L |]))
        assertEqual (tier + " sibling sees no private store") 0L (second.Invoke(7, [| 0L |]))
        // Raw narrow stores on private backing: truncation plus the untouched
        // neighbour, and signed/unsigned byte and word loads.
        first.Invoke(0, [| 0L; 0x1FFL |]) |> ignore
        assertEqual (tier + " private store8 truncates")
            (int64 (i32u 0x112233FFu)) (first.Invoke(7, [| 0L |]))
        assertEqual (tier + " private ld8s sign extends") -1L (first.Invoke(3, [| 0L |]))
        assertEqual (tier + " private ld8u zero extends") 255L (first.Invoke(4, [| 0L |]))
        assertEqual (tier + " private store8 leaves the adjacent byte")
            0x33L (first.Invoke(4, [| 1L |]))
        first.Invoke(1, [| 2L; 0x1ABCDL |]) |> ignore
        assertEqual (tier + " private store16 truncates") 43981L (first.Invoke(6, [| 2L |]))
        assertEqual (tier + " private ld16s interprets the high bit")
            -21555L (first.Invoke(5, [| 2L |]))
        assertEqual (tier + " private store16 rewrites only bytes 2 and 3")
            (int64 (i32u 0xABCD33FFu)) (first.Invoke(7, [| 0L |]))
        assertEqual (tier + " private store16 leaves byte 1") 0x33L (first.Invoke(4, [| 1L |]))
        first.Invoke(0, [| 8L; 0x80L |]) |> ignore
        assertEqual (tier + " private ld8u reads 0x80") 128L (first.Invoke(4, [| 8L |]))
        assertEqual (tier + " private ld8s reads 0x80") -128L (first.Invoke(3, [| 8L |]))
        first.Invoke(1, [| 10L; 0x8000L |]) |> ignore
        assertEqual (tier + " private ld16u reads 0x8000") 32768L (first.Invoke(6, [| 10L |]))
        assertEqual (tier + " private ld16s reads 0x8000") -32768L (first.Invoke(5, [| 10L |]))
        // Unaligned 16-bit store at odd address 5: both owned bytes move and
        // neighbours 4 and 7 do not.
        first.Invoke(1, [| 5L; 0xCDEFL |]) |> ignore
        assertEqual (tier + " private unaligned store16 reads back")
            (int64 (i32u 0xCDEFu)) (first.Invoke(6, [| 5L |]))
        assertEqual (tier + " private unaligned ld16s sign extends")
            -12817L (first.Invoke(5, [| 5L |]))
        assertEqual (tier + " private unaligned store16 low byte") 0xEFL (first.Invoke(4, [| 5L |]))
        assertEqual (tier + " private unaligned store16 high byte") 0xCDL (first.Invoke(4, [| 6L |]))
        assertEqual (tier + " private unaligned store16 leaves byte 4") 0L (first.Invoke(4, [| 4L |]))
        assertEqual (tier + " private unaligned store16 leaves byte 7") 0L (first.Invoke(4, [| 7L |]))
        // Unaligned 32-bit raw store on private backing.
        first.Invoke(2, [| 13L; int64 (i32u 0x0A0B0C0Du) |]) |> ignore
        assertEqual (tier + " private unaligned store32 reads back")
            (int64 (i32u 0x0A0B0C0Du)) (first.Invoke(7, [| 13L |]))
        // Sibling isolation after the narrow writes; address 20 is untouched
        // by the narrow/unaligned sequence above.
        second.Invoke(2, [| 20L; 7L |]) |> ignore
        assertEqual (tier + " first instance sees no sibling store") 0L (first.Invoke(7, [| 20L |]))
        assertEqual (tier + " sibling store reads back") 7L (second.Invoke(7, [| 20L |]))
        // Checked bounds under private backing.
        assertTrap (tier + " private load before the base traps")
            WasmCompile.Trap.OutOfBounds (fun () -> first.Invoke(7, [| -1L |]) |> ignore)
        assertTrap (tier + " private store at the page end traps")
            WasmCompile.Trap.OutOfBounds (fun () -> first.Invoke(2, [| 65536L; 1L |]) |> ignore)
        first.Invoke(2, [| 16L; int64 (i32u 0x55667788u) |]) |> ignore
        assertTrap (tier + " private unsigned offset cannot wrap onto byte 16")
            WasmCompile.Trap.OutOfBounds (fun () -> first.Invoke(8, [| 17L |]) |> ignore)
        assertEqual (tier + " private wrapped address never read byte 16")
            (int64 (i32u 0x55667788u)) (first.Invoke(7, [| 16L |]))
        // A trapping private callee skips the caller store with the private
        // native backing, not only the exported byte-slot backing.
        first.Invoke(2, [| 0L; int64 (i32u 0x01020304u) |]) |> ignore
        assertTrap (tier + " private callee trap propagates")
            WasmCompile.Trap.OutOfBounds (fun () -> first.Invoke(10, [| 65536L |]) |> ignore)
        assertEqual (tier + " private callee trap skips the caller store")
            (int64 (i32u 0x01020304u)) (first.Invoke(7, [| 0L |]))
        assertEqual (tier + " private caller suffix runs") 99L (first.Invoke(10, [| 32L |]))
        assertEqual (tier + " private caller suffix store is visible") 99L (first.Invoke(7, [| 0L |]))
        // ---- Private memory.size and memory.grow -----------------------
        // `size` is function 11, `ld32` 7, `st32` 2; growth exports are 12..15.
        assertEqual (tier + " private capacity is the declared max") (4L * 65536L)
            module'.OwnedMemoryBytes
        assertEqual (tier + " memory.size starts at the declared minimum") 1L
            (first.Invoke(11, [||]))
        let marker = int64 (i32u 0x1234ABCDu)
        let tailValue = int64 (i32u 0x55AA55AAu)
        first.Invoke(2, [| 4096L; marker |]) |> ignore
        first.Invoke(2, [| 65532L; tailValue |]) |> ignore
        // grow(0) succeeds, reports the prior page count, and preserves bytes.
        assertEqual (tier + " grow(0) returns the prior page count") 1L
            (first.Invoke(12, [| 0L |]))
        assertEqual (tier + " grow(0) leaves memory.size unchanged") 1L
            (first.Invoke(11, [||]))
        assertEqual (tier + " grow(0) preserves content") marker
            (first.Invoke(7, [| 4096L |]))
        // Grow two pages: the prior count is returned, the new pages are
        // exposed zeroed, and the earlier pages keep their bytes.
        assertEqual (tier + " grow(2) returns the prior page count") 1L
            (first.Invoke(12, [| 2L |]))
        assertEqual (tier + " grow(2) publishes the new size") 3L
            (first.Invoke(11, [||]))
        assertEqual (tier + " first new page starts zeroed") 0L
            (first.Invoke(7, [| 65536L |]))
        assertEqual (tier + " last word of the first new page is zero") 0L
            (first.Invoke(7, [| 131068L |]))
        assertEqual (tier + " last word of the second new page is zero") 0L
            (first.Invoke(7, [| 196604L |]))
        assertEqual (tier + " growth preserves the old page") marker
            (first.Invoke(7, [| 4096L |]))
        assertEqual (tier + " growth preserves the old page tail") tailValue
            (first.Invoke(7, [| 65532L |]))
        // Grow, store and load on the new page in one activation.
        assertEqual (tier + " same-activation store/load on the new page") tailValue
            (first.Invoke(14, [| 1L; tailValue |]))
        assertEqual (tier + " same-activation grow/store publishes size 4") 4L
            (first.Invoke(11, [||]))
        assertEqual (tier + " same-activation store persists") tailValue
            (first.Invoke(7, [| 262140L |]))
        // Exact policy limit: further growth is refused without a trap.
        assertEqual (tier + " growth at the policy cap returns -1") -1L
            (first.Invoke(12, [| 1L |]))
        assertEqual (tier + " refused growth leaves memory.size") 4L
            (first.Invoke(11, [||]))
        assertEqual (tier + " refused growth preserves content") marker
            (first.Invoke(7, [| 4096L |]))
        // Large unsigned deltas fail cleanly, with no wrap and no trap.
        assertEqual (tier + " grow(0xffffffff) returns -1") -1L
            (first.Invoke(12, [| -1L |]))
        assertEqual (tier + " grow(0x7fffffff) returns -1") -1L
            (first.Invoke(12, [| int64 Int32.MaxValue |]))
        assertEqual (tier + " large unsigned deltas leave memory.size") 4L
            (first.Invoke(11, [||]))
        assertEqual (tier + " large unsigned deltas preserve content") marker
            (first.Invoke(7, [| 4096L |]))
        // Sibling isolation, then a same-activation load from a fresh growth.
        assertEqual (tier + " sibling page count is independent") 1L
            (second.Invoke(11, [||]))
        assertEqual (tier + " sibling bytes remain independent") 7L
            (second.Invoke(7, [| 20L |]))
        assertEqual (tier + " same-activation load sees the new page") 0L
            (second.Invoke(13, [| 1L |]))
        assertEqual (tier + " same-activation load publishes size 2") 2L
            (second.Invoke(11, [||]))
        assertEqual (tier + " second growth publishes size 3") 2L
            (second.Invoke(12, [| 1L |]))
        // A successful growth followed by a trap is not rolled back.
        assertTrap (tier + " access just past a grown page traps")
            WasmCompile.Trap.OutOfBounds
            (fun () -> second.Invoke(15, [| 1L |]) |> ignore)
        assertEqual (tier + " trap does not roll back the successful growth") 4L
            (second.Invoke(11, [||]))
        assertEqual (tier + " trap does not lose earlier bytes") 7L
            (second.Invoke(7, [| 20L |]))
        assertEqual (tier + " page added by the trapping activation is zeroed") 0L
            (second.Invoke(7, [| 262140L |])))

    // Exported memory.grow is validated and compiled cleanly on both tiers
    // (the runtime bridge checks the host backing when run via BrowserWasm;
    // direct native execution without a grow callback safely returns -1).
    let exportedGrowth =
        stateModule (memoryTypes @ [ growthType ])
            [ (2, [ MemorySize ]); (1, [ LocalGet 0; MemoryGrow ]) ]
            [] [ { Min = 1; Max = Some 4 } ]
            [ ("m", ExportMem 0); ("size", ExportFunc 0); ("grow", ExportFunc 1) ]
    assertEqual "exported-grow fixture is structurally well typed" true
        (WasmEngine.Validation.isValidBinary exportedGrowth)
    bothTiers "exported-memory grow admitted" exportedGrowth (fun tier module' ->
        assertEqual (tier + " exported grow flag") true module'.UsesExportedMemoryGrow
        use instance = module'.Instantiate()
        assertEqual (tier + " initial size is 1") 1L (instance.Invoke(0, [||]))
        assertEqual (tier + " unbacked native grow returns -1") -1L (instance.Invoke(1, [| 1L |])))

    // The same no-maximum private module with a declared maximum of three
    // pages pins the exact declared limit in both tiers, distinct from the
    // policy cap. One instance keeps the realm instance budget small.
    let declaredGrowth =
        stateModule (memoryTypes @ [ growthType ]) growthBodiesAll [] [ { Min = 1; Max = Some 3 } ]
            growthExportsAll
    let validatedDeclaredGrowth = validatedOrFail "declared growth limit" declaredGrowth
    assertEqual "declared max is used as the growth cap" 3
        (WasmEngine.Validation.memoryMaxPages validatedDeclaredGrowth)
    bothTiers "declared private growth limit" declaredGrowth (fun tier module' ->
        assertEqual (tier + " declared growth allocates the declared max") (3L * 65536L)
            module'.OwnedMemoryBytes
        use instance = module'.Instantiate()
        let marker = int64 (i32u 0x0BADF00Du)
        instance.Invoke(2, [| 0L; marker |]) |> ignore
        assertEqual (tier + " grow to the exact declared max returns the prior count") 1L
            (instance.Invoke(12, [| 2L |]))
        assertEqual (tier + " exact-max growth publishes the size") 3L
            (instance.Invoke(11, [||]))
        assertEqual (tier + " exact-max growth preserves content") marker
            (instance.Invoke(7, [| 0L |]))
        assertEqual (tier + " exact-max growth exposes a zeroed new page") 0L
            (instance.Invoke(7, [| 196604L |]))
        assertEqual (tier + " one past the declared max returns -1") -1L
            (instance.Invoke(12, [| 1L |]))
        assertEqual (tier + " refused declared growth leaves the size") 3L
            (instance.Invoke(11, [||]))
        assertEqual (tier + " refused declared growth preserves content") marker
            (instance.Invoke(7, [| 0L |])))

    // Zero-page memory: every access is out of bounds, and the instance still
    // executes the rest of the module afterwards.
    let privateTypes = [ ([ I32 ], [ I32 ]); ([ I32; I32 ], []); ([], [ I32 ]) ]
    let zeroPage =
        stateModule privateTypes
            [ (0, [ LocalGet 0; I32Load ma ])
              (1, [ LocalGet 0; LocalGet 1; I32Store ma ])
              (2, [ I32Const 7 ]) ]
            [] [ { Min = 0; Max = Some 0 } ]
            [ ("ld", ExportFunc 0); ("st", ExportFunc 1); ("seven", ExportFunc 2) ]
    bothTiers "zero-page memory" zeroPage (fun tier module' ->
        use instance = module'.Instantiate()
        for _ in 1..2 do
            assertTrap (tier + " zero-page load traps")
                WasmCompile.Trap.OutOfBounds (fun () -> instance.Invoke(0, [| 0L |]) |> ignore)
            assertTrap (tier + " zero-page store traps")
                WasmCompile.Trap.OutOfBounds (fun () -> instance.Invoke(1, [| 0L; 1L |]) |> ignore)
            assertEqual (tier + " zero-page instance still executes") 7L (instance.Invoke(2, [||])))

    printfn "PASS state differential (globals|memory|narrow|unaligned|offsets|traps|views|size|grow|cap)"

// ============================================================================
// Fixed tables and call_indirect through the shared descriptors
// ============================================================================

/// One validated module with a fixed funcref table, one mutable i32 global and
/// function exports. The page fixture in tests/compat/test_wasm_tier.html
/// encodes the same shapes independently.
let private tableModule (types: (ValType list * ValType list) list)
                        (bodies: (int * Locals list * Instr list) list)
                        (globals: Global list) (tableMin: int) (elements: Elem list)
                        (exports: (string * ExportDesc) list) =
    { emptyModule with
        Types = [ for parameters, results in types -> { Params = parameters; Results = results } ]
        Functions = bodies |> List.map (fun (typeIndex, _, _) -> typeIndex)
        Code = [ for typeIndex, locals, body in bodies -> { TypeIdx = typeIndex; Locals = locals; Body = body } ]
        Globals = globals
        Tables = [ { ElemType = 0x70uy; Limits = { Min = tableMin; Max = None } } ]
        Elements = elements
        Exports = [ for exportName, desc in exports -> { Name = exportName; Desc = desc } ] }
    |> generate

/// Independent differential proof for fixed tables and call_indirect. The same
/// validated bytes run under forced baseline and forced CPS and must agree on
/// values, exported-table reads and trap kinds.
///
/// One callsite selects two type-0 targets; the callsite's immediate names a
/// duplicate of type 0, so structurally equal signatures must compare by the
/// canonical id. A void target and a void callsite stay supported while a
/// same-arity/different-result target traps SignatureMismatch in both
/// directions. The mutable counter makes dispatch checks observable: a null,
/// out-of-bounds or mismatched slot must run neither the target body nor the
/// caller suffix, and the next root call recovers. Indirect recursion checks
/// the 32-frame depth boundary; a branching indirect tree checks the shared
/// work counter. A zero-length table reports TableBounds for every index, and
/// table.get exposes unexported but table-visible functions (a private
/// non-table function has no host wrapper).
let testTableDifferential () =
    let compileTier tier name bytes =
        withTier tier (fun () -> new WasmCompile.CompiledModule(validatedOrFail name bytes))
    let bothTiers name bytes
            (run: string -> WasmCompile.CompiledModule -> unit) =
        use cpsModule = compileTier "cps" name bytes
        use baselineModule = compileTier "baseline" name bytes
        assertEqual (name + " cps tier") "cps" cpsModule.CompilationTier
        assertEqual (name + " baseline tier") "baseline" baselineModule.CompilationTier
        run "cps" cpsModule
        run "baseline" baselineModule

    let localSnapshots =
        tableModule [ ([ I32 ], [ I32 ]) ]
            [ (0, [], [ LocalGet 0; LocalGet 0; I32Const 9; LocalSet 0
                        LocalGet 0; I32Add; I32Add ])
              (0, [], [ LocalGet 0; I32Const 7; LocalTee 0
                        LocalGet 0; I32Add; I32Add ])
              (0, [], [ LocalGet 0; LocalGet 0
                        If(BlockEmpty, [ I32Const 11; LocalSet 0 ], [ I32Const 13; LocalSet 0 ])
                        LocalGet 0; I32Add ])
              (0, [], [ Loop(BlockEmpty,
                            [ LocalGet 0; I32Const 1; I32Sub; LocalTee 0; BrIf 0 ])
                        LocalGet 0 ]) ]
            [] 0 [] [ ("set", ExportFunc 0); ("tee", ExportFunc 1)
                      ("if", ExportFunc 2); ("loop", ExportFunc 3) ]
    bothTiers "local snapshots" localSnapshots (fun tier module' ->
        use instance = module'.Instantiate()
        assertEqual (tier + " snapshots survive set") 19L (instance.Invoke(0, [| 5L |]))
        assertEqual (tier + " tee snapshot and old operand") 19L (instance.Invoke(1, [| 5L |]))
        assertEqual (tier + " snapshots across taken branch") 16L (instance.Invoke(2, [| 5L |]))
        assertEqual (tier + " snapshots across other branch") 13L (instance.Invoke(2, [| 0L |]))
        assertEqual (tier + " loop re-reads local") 0L (instance.Invoke(3, [| 3L |])))

    let counter : Global = { Type = { ValType = I32; Mutable = true }; Init = [ I32Const 0 ] }
    // Types: 0 (i32,i32)->i32, 1 (i32,i32)->void, 2 (i32)->i32,
    // 3 duplicate of 0, 4 (i32,i32,i32)->i32, 5 ()->i32, 6 (i32,i32,i32)->void.
    let mainTypes =
        [ ([ I32; I32 ], [ I32 ])
          ([ I32; I32 ], [])
          ([ I32 ], [ I32 ])
          ([ I32; I32 ], [ I32 ])
          ([ I32; I32; I32 ], [ I32 ])
          ([], [ I32 ])
          ([ I32; I32; I32 ], []) ]
    let mainBodies =
        // 0 run: base stays live under the call; arguments are reversed.
        [ (0, [], [ LocalGet 0; I32Const 7; I32Mul
                    LocalGet 1; LocalGet 0
                    LocalGet 0; I32Const 1; I32And
                    CallIndirect(3, 0)
                    I32Sub
                    GlobalGet 0; I32Const 100; I32Add; GlobalSet 0
                    GlobalGet 0; I32Add ])
          (0, [], [ GlobalGet 0; I32Const 1; I32Add; GlobalSet 0
                    LocalGet 0; LocalGet 1; I32Sub ])
          (3, [], [ GlobalGet 0; I32Const 1; I32Add; GlobalSet 0
                    LocalGet 0; I32Const 10; I32Mul; LocalGet 1; I32Sub ])
          (1, [], [ GlobalGet 0; I32Const 1; I32Add; GlobalSet 0 ])
          (4, [], [ LocalGet 1; LocalGet 2; LocalGet 0; CallIndirect(0, 0)
                    GlobalGet 0; I32Const 100; I32Add; GlobalSet 0
                    GlobalGet 0; I32Add ])
          (5, [], [ GlobalGet 0 ])
          (5, [], [ I32Const 0; GlobalSet 0; GlobalGet 0 ])
          (2, [], [ LocalGet 0; I32Eqz
                    If(BlockVal I32, [ I32Const 0 ]
                       , [ LocalGet 0; I32Const 1; I32Sub
                           I32Const 5; CallIndirect(2, 0) ]) ])
          (2, [ { Count = 1; Type = I32 } ],
                [ LocalGet 0; I32Eqz
                  If(BlockVal I32, [ I32Const 1 ]
                     , [ LocalGet 0; I32Const 1; I32Sub; LocalTee 1
                         I32Const 6; CallIndirect(2, 0)
                         LocalGet 1
                         I32Const 6; CallIndirect(2, 0)
                         I32Add ]) ])
          (0, [], [ LocalGet 0; LocalGet 1; I32Add ])
          (0, [], [ Loop(BlockEmpty, [ Br 0 ]); I32Const 0 ])
          (0, [], [ LocalGet 0; LocalGet 1; I32Add ])
          (6, [], [ LocalGet 1; LocalGet 2; LocalGet 0; CallIndirect(1, 0)
                    GlobalGet 0; I32Const 100; I32Add; GlobalSet 0 ]) ]
    let mainTable =
        tableModule mainTypes mainBodies [ counter ] 9
            [ { TableIdx = 0; Offset = [ I32Const 0 ]; FuncIdxs = [ 1; 2 ] }
              { TableIdx = 0; Offset = [ I32Const 3 ]; FuncIdxs = [ 3; 10; 7; 8; 9 ] } ]
            [ ("run", ExportFunc 0); ("sub", ExportFunc 1)
              ("callAt", ExportFunc 4); ("count", ExportFunc 5); ("reset", ExportFunc 6)
              ("rec", ExportFunc 7); ("tree", ExportFunc 8); ("callVoidAt", ExportFunc 12)
              ("t", ExportTable 0) ]
    bothTiers "fixed table differential" mainTable (fun tier module' ->
        use first = module'.Instantiate()
        use second = module'.Instantiate()
        // Exported table: fixed slots, null holes, and out-of-range reads.
        assertEqual (tier + " table length") 9 first.TableLength
        assertEqual (tier + " table slots")
            [| 1; 2; -1; 3; 10; 7; 8; 9; -1 |]
            [| for slot in 0 .. 8 -> first.TableFunction slot |]
        assertTrap (tier + " table read past the end") WasmCompile.Trap.TableBounds
            (fun () -> first.TableFunction(9) |> ignore)
        // A table-visible function that is not a named export still has a host
        // wrapper; a private non-table function does not.
        let tableOnly = first.CallableSignature(9)
        assertEqual (tier + " table-only callable signature") (2, 0u, true)
            (tableOnly.Arity, tableOnly.F64ParameterMask, tableOnly.ReturnsI32)
        assertEqual (tier + " table-only function arguments") 5L (first.Invoke(9, [| 2; 3 |]))
        assertNotExposed (tier + " private non-table function") first 11
        // One callsite, two targets, reversed arguments and a live base. The
        // callsite names type 3 while the targets declare type 0 and type 3.
        assertEqual (tier + " reset counter") 0L (first.Invoke(6, [||]))
        assertEqual (tier + " callsite target B order") 183L (first.Invoke(0, [| 19; 7 |]))
        assertEqual (tier + " target and suffix ran once") 101L (first.Invoke(5, [||]))
        assertEqual (tier + " reset before target A") 0L (first.Invoke(6, [||]))
        assertEqual (tier + " callsite target A order") 238L (first.Invoke(0, [| 18; 7 |]))
        assertEqual (tier + " target A counter and suffix") 101L (first.Invoke(5, [||]))
        // Directly addressed slots prove argument order independently.
        assertEqual (tier + " reset before direct slots") 0L (first.Invoke(6, [||]))
        assertEqual (tier + " slot zero argument order") 89L (first.Invoke(4, [| 0; 7; 19 |]))
        assertEqual (tier + " reset before slot one") 0L (first.Invoke(6, [||]))
        assertEqual (tier + " slot one argument order") 152L (first.Invoke(4, [| 1; 7; 19 |]))
        assertEqual (tier + " direct slots counter") 101L (first.Invoke(5, [||]))
        // Each trap kind leaves the counter untouched: neither the would-be
        // target nor the caller suffix ran, and dispatch recovered afterwards.
        let trappedCounter reason name run =
            assertEqual (tier + " reset before " + name) 0L (first.Invoke(6, [||]))
            assertTrap (tier + " " + name) reason run
            assertEqual (tier + " " + name + " skipped target and suffix") 0L (first.Invoke(5, [||]))
        trappedCounter WasmCompile.Trap.NullElement "null slot"
            (fun () -> first.Invoke(4, [| 2; 7; 19 |]) |> ignore)
        trappedCounter WasmCompile.Trap.TableBounds "out-of-range slot"
            (fun () -> first.Invoke(4, [| 9; 7; 19 |]) |> ignore)
        trappedCounter WasmCompile.Trap.TableBounds "negative u32 slot"
            (fun () -> first.Invoke(4, [| -1; 7; 19 |]) |> ignore)
        trappedCounter WasmCompile.Trap.SignatureMismatch "void target at i32 callsite"
            (fun () -> first.Invoke(4, [| 3; 7; 19 |]) |> ignore)
        trappedCounter WasmCompile.Trap.SignatureMismatch "i32 target at void callsite"
            (fun () -> first.Invoke(12, [| 0; 7; 19 |]) |> ignore)
        assertEqual (tier + " recovery after dispatch traps") 89L (first.Invoke(4, [| 0; 7; 19 |]))
        assertEqual (tier + " recovery counter") 101L (first.Invoke(5, [||]))
        // The void signature stays supported on a matching target.
        assertEqual (tier + " reset before void success") 0L (first.Invoke(6, [||]))
        first.Invoke(12, [| 3; 5; 6 |]) |> ignore
        assertEqual (tier + " void target and suffix") 101L (first.Invoke(5, [||]))
        // A target that never returns propagates its own reason and skips the
        // caller suffix; the instance recovers on the next root call.
        assertEqual (tier + " reset before fuel burn") 0L (first.Invoke(6, [||]))
        assertTrap (tier + " indirect target exhausts fuel") WasmCompile.Trap.FuelExhausted
            (fun () -> first.Invoke(4, [| 4; 0; 0 |]) |> ignore)
        assertEqual (tier + " fuel trap skipped caller suffix") 0L (first.Invoke(5, [||]))
        assertEqual (tier + " recovery after fuel trap") 89L (first.Invoke(4, [| 0; 7; 19 |]))
        // Indirect recursion shares the same 32-frame depth boundary.
        assertEqual (tier + " depth 31 succeeds") 0L (first.Invoke(7, [| 31 |]))
        assertTrap (tier + " depth 32 traps CallDepth") WasmCompile.Trap.CallDepth
            (fun () -> first.Invoke(7, [| 32 |]) |> ignore)
        assertEqual (tier + " depth recovers") 0L (first.Invoke(7, [| 1 |]))
        // The branching indirect tree shares the work counter.
        assertEqual (tier + " indirect work tree n=8") 256L (first.Invoke(8, [| 8 |]))
        assertTrap (tier + " indirect work exhausts") WasmCompile.Trap.FuelExhausted
            (fun () -> first.Invoke(8, [| 14 |]) |> ignore)
        assertEqual (tier + " indirect work recovers") 256L (first.Invoke(8, [| 8 |]))
        // Instances share the fixed table and code but not the mutable global.
        assertEqual (tier + " sibling counter starts at its own initializer") 0L (second.Invoke(5, [||]))
        assertEqual (tier + " sibling indirect call") 183L (second.Invoke(0, [| 19; 7 |]))
        assertEqual (tier + " sibling counter") 101L (second.Invoke(5, [||]))
        assertEqual (tier + " sibling table length") 9 second.TableLength
        assertEqual (tier + " first instance keeps its counter") 101L (first.Invoke(5, [||]))
        second.Invoke(6, [||]) |> ignore
        assertEqual (tier + " first instance unaffected by sibling reset") 101L (first.Invoke(5, [||])))

    // A declared table of length zero: every index, including zero and the
    // wrapped negative index, is an unsigned out-of-range read.
    let zeroTable =
        tableModule
            [ ([ I32 ], [ I32 ]); ([], [ I32 ]) ]
            [ (0, [], [ LocalGet 0; LocalGet 0; CallIndirect(0, 0) ])
              (1, [], [ I32Const 7 ]) ]
            [] 0 []
            [ ("f", ExportFunc 0); ("g", ExportFunc 1); ("t", ExportTable 0) ]
    bothTiers "zero-length table" zeroTable (fun tier module' ->
        use instance = module'.Instantiate()
        assertEqual (tier + " zero-length table length") 0 instance.TableLength
        assertTrap (tier + " zero-length table read") WasmCompile.Trap.TableBounds
            (fun () -> instance.TableFunction(0) |> ignore)
        assertTrap (tier + " zero-length index zero") WasmCompile.Trap.TableBounds
            (fun () -> instance.Invoke(0, [| 0 |]) |> ignore)
        assertTrap (tier + " zero-length negative index") WasmCompile.Trap.TableBounds
            (fun () -> instance.Invoke(0, [| -1 |]) |> ignore)
        assertEqual (tier + " zero-length instance still executes") 7L (instance.Invoke(1, [||])))

    // Native admission edge. An unused wide type entry (no indirect site names
    // it) must not block compilation. The pinned decoder's table declares wide
    // signatures, so a wide type named by `call_indirect` is now admitted under
    // both tiers, including when the site is statically unreachable: the dead
    // call never runs, but admission still scans its signature.
    let wideTypes = [ ([ I32 ], [ I32 ]); ([ I64 ], [ I32 ]); ([ I32 ], [ I64 ]) ]
    let unusedWide =
        tableModule wideTypes [ (0, [], [ I32Const 7 ]) ] [] 1 []
            [ ("f", ExportFunc 0); ("t", ExportTable 0) ]
    bothTiers "unused wide type" unusedWide (fun tier module' ->
        use instance = module'.Instantiate()
        assertEqual (tier + " unused wide type does not block admission") 7L (instance.Invoke(0, [| 0 |])))
    let deadWide =
        tableModule wideTypes [ (0, [], [ Unreachable; CallIndirect(1, 0) ]) ] [] 1 []
            [ ("f", ExportFunc 0) ]
    bothTiers "unreachable wide indirect type" deadWide (fun tier module' ->
        use instance = module'.Instantiate()
        assertTrap (tier + " unreachable wide callsite stays dead") WasmCompile.Trap.Unreachable
            (fun () -> instance.Invoke(0, [| 0 |]) |> ignore))
    // The reachable callsite names a wide-result signature but needs no wide
    // operand: `local.get 0; i32.const 0` supplies its two i32 operands, and the
    // wide result is dropped. The null slot is the runtime failure, so both
    // tiers must compile the wide site and dispatch to it.
    let reachableWide =
        tableModule wideTypes
            [ (0, [], [ LocalGet 0; I32Const 0; CallIndirect(2, 0); Drop; I32Const 0 ]) ] [] 1 []
            [ ("f", ExportFunc 0) ]
    bothTiers "reachable wide indirect type" reachableWide (fun tier module' ->
        use instance = module'.Instantiate()
        assertTrap (tier + " reachable wide callsite dispatches to the null slot")
            WasmCompile.Trap.NullElement
            (fun () -> instance.Invoke(0, [| 0 |]) |> ignore))

    printfn "PASS fixed tables and indirect calls (targets|dup|void|order|live|traps|counter|depth|work|table|instances|wide-edge)"

/// A prepared cold artifact is a product of exactly one tier. Reading it in a
/// process that forces the other tier must fail, and a cache installed before a
/// `WASM_TIER` switch must not satisfy the switched tier in the same process.
let private testColdArtifactTiers () =
    let source = tierModule 0x6buy "sub"
    let writeArtifact tier =
        let path = IO.Path.Combine(IO.Path.GetTempPath(), "wasm-cold-" + Guid.NewGuid().ToString("N"))
        withTier tier (fun () ->
            use output = new IO.FileStream(path, IO.FileMode.CreateNew, IO.FileAccess.Write)
            WasmCompile.writeColdModule source output)
        path, Convert.ToHexString(Security.Cryptography.SHA256.HashData(IO.File.ReadAllBytes path))
    let expectTierMismatch name path digest =
        try
            (WasmCompile.installSupervisedColdModule path digest).Dispose()
            failwithf "%s: accepted a foreign-tier artifact" name
        with
        | :? InvalidOperationException as ex when ex.Message.StartsWith "Cold Wasm artifact tier mismatch" -> ()
    let load source =
        match WasmCompile.tryLoadSupervisedModule source with
        | ValueSome compiled -> ValueSome compiled
        | ValueNone -> ValueNone
    let consume name tier path digest =
        withTier tier (fun () ->
            use scope = WasmCompile.installSupervisedColdModule path digest
            use budget = WasmCompile.beginSupervisedDocumentOperation()
            match load source with
            | ValueSome compiled ->
                use compiled = compiled
                assertEqual (name + " tier") tier compiled.CompilationTier
                use instance = compiled.Instantiate()
                assertEqual (name + " result") 12L (instance.Invoke(0, [| 19L; 7L |]))
            | ValueNone -> failwithf "%s: prepared %s artifact was not consumed" name tier
            // The tier is read at every compilation: after a switch the same
            // installed cache must be refused, then work again when restored.
            let other = if tier = "cps" then "baseline" else "cps"
            withTier other (fun () ->
                match load source with
                | ValueNone -> ()
                | ValueSome foreign ->
                    use foreign = foreign
                    failwithf "%s: consumed a %s cache under forced %s" name tier other)
            withTier tier (fun () ->
                match load source with
                | ValueSome compiled ->
                    use compiled = compiled
                    assertEqual (name + " restored tier") tier compiled.CompilationTier
                | ValueNone -> failwithf "%s: cache no longer loaded after restoring %s" name tier))
    let baselinePath, baselineDigest = writeArtifact "baseline"
    let cpsPath, cpsDigest = writeArtifact "cps"
    try
        // Direct read refusal, both directions, before any mapping.
        withTier "cps" (fun () -> expectTierMismatch "cps reads a baseline artifact" baselinePath baselineDigest)
        withTier "baseline" (fun () -> expectTierMismatch "baseline reads a cps artifact" cpsPath cpsDigest)
        consume "cps cache" "cps" cpsPath cpsDigest
        consume "baseline cache" "baseline" baselinePath baselineDigest
        printfn "PASS prepared cold artifact tiers (reject|switch|restore, no foreign cache)"
    finally
        IO.File.Delete baselinePath
        IO.File.Delete cpsPath

// ============================================================================
// Opt-in tier-up: hot-call publication (milestone 4) and live-loop transfer
// (milestone 5)
//
// The flag and trace contract is shared with the browser fixtures
// (tests/compat/test_wasm_promote.html, test_wasm_osr.html) and the gate
// (tools/wasm-tier-page-gate.mjs): WASM_HOT_CALL=k / WASM_HOT_BACKEDGE=k are
// honoured only on the baseline tier, entry k+1 of a function or the k-th taken
// backedge transfers, and the optimized body is witnessed by its own runtime
// counter (TierCallEntryCount / TierBackedgeEntryCount), not by publication.
// ============================================================================

type private TierEvent =
    { Verb: string; Kind: string; Func: int; Site: int option }

/// Set/clear a fixed set of environment variables for one compilation+run and
/// restore the previous values afterwards.
let private withEnvSettings (settings: (string * string option) list) (action: unit -> 'a) =
    let saved =
        settings
        |> List.map (fun (key, _) ->
            let previous = Environment.GetEnvironmentVariable key
            key, (if isNull previous then None else Some previous))
    try
        for key, value in settings do Environment.SetEnvironmentVariable(key, Option.toObj value)
        action()
    finally
        for key, value in saved do Environment.SetEnvironmentVariable(key, Option.toObj value)

/// Capture the runtime's stderr without changing process-visible behaviour.
let private captureError (action: unit -> 'a) =
    let original = Console.Error
    let writer = new System.IO.StringWriter()
    Console.SetError writer
    try
        let value = action()
        Console.SetError original
        value, writer.ToString()
    finally
        Console.SetError original

/// Parse `[wasm-tier] promote|enter call|backedge FuncId=<n> [site=<n>]`.
let private tierEvents (text: string) =
    text.Split('\n')
    |> Array.choose (fun raw ->
        let parts = raw.Trim().Split(' ', StringSplitOptions.RemoveEmptyEntries)
        if parts.Length >= 4 && parts.[0] = "[wasm-tier]"
           && (parts.[1] = "enter" || parts.[1] = "promote")
           && (parts.[2] = "call" || parts.[2] = "backedge")
           && parts.[3].StartsWith "FuncId=" then
            let site =
                parts
                |> Array.tryFind (fun part -> part.StartsWith "site=")
                |> Option.map (fun part -> int (part.Substring 5))
            Some { Verb = parts.[1]; Kind = parts.[2]
                   Func = int (parts.[3].Substring 7); Site = site }
        else None)

let private assertNoTierEvents name text =
    assertEqual (name + " has no tier-up trace") [] (List.ofArray (tierEvents text))

/// Configure the four tier-up variables for the next compilation. The caller
/// keeps them set for the run as well (trace emission and any lazily published
/// body happen after compilation), and the enclosing test restores them.
let private promotionCompile tier hotCall hotBackedge name bytes =
    Environment.SetEnvironmentVariable("WASM_TIER", Option.toObj tier)
    Environment.SetEnvironmentVariable("WASM_HOT_CALL", Option.toObj hotCall)
    Environment.SetEnvironmentVariable("WASM_HOT_BACKEDGE", Option.toObj hotBackedge)
    Environment.SetEnvironmentVariable("WASM_TIER_TRACE", "1")
    new WasmCompile.CompiledModule(validatedOrFail name bytes)

/// The fixture behind every hot-call dispatch route: export, internal direct
/// call, and call_indirect. `g(x,y) = counter++; 3*x + y`.
let private hotCallRouteModule (route: string) =
    let gBody =
        [ GlobalGet 0; I32Const 1; I32Add; GlobalSet 0
          LocalGet 0; I32Const 3; I32Mul; LocalGet 1; I32Add ]
    let types =
        [ { Params = [ I32; I32 ]; Results = [ I32 ] } // 0: g
          { Params = [ I32 ]; Results = [ I32 ] }      // 1: f
          { Params = []; Results = [ I32 ] } ]         // 2: counter
    let globals = [ { Type = { ValType = I32; Mutable = true }; Init = [ I32Const 0 ] } ]
    let loopCall (invoke: Instr list) =
        [ I32Const 0; LocalSet 1
          I32Const 0; LocalSet 2
          Block(BlockEmpty,
                [ Loop(BlockEmpty,
                       [ LocalGet 2; LocalGet 0; I32GeS; BrIf 1
                         LocalGet 1; LocalGet 2; I32Const 1 ]
                       @ invoke
                       @ [ I32Add; LocalSet 1
                           LocalGet 2; I32Const 1; I32Add; LocalSet 2
                           Br 0 ]) ])
          LocalGet 1 ]
    match route with
    | "export" ->
        { emptyModule with
            Types = types
            Functions = [ 0; 2 ]
            Globals = globals
            Code =
                [ { TypeIdx = 0; Locals = []; Body = gBody }
                  { TypeIdx = 2; Locals = []; Body = [ GlobalGet 0 ] } ]
            Exports = [ { Name = "g"; Desc = ExportFunc 0 }
                        { Name = "counter"; Desc = ExportFunc 1 } ] }
        |> WasmEngine.Gen.generate
    | "direct" ->
        { emptyModule with
            Types = types
            Functions = [ 0; 1; 2 ]
            Globals = globals
            Code =
                [ { TypeIdx = 0; Locals = []; Body = gBody }
                  { TypeIdx = 1; Locals = [ { Count = 2; Type = I32 } ]
                    Body = loopCall [ Call 0 ] }
                  { TypeIdx = 2; Locals = []; Body = [ GlobalGet 0 ] } ]
            Exports = [ { Name = "f"; Desc = ExportFunc 1 }
                        { Name = "counter"; Desc = ExportFunc 2 } ] }
        |> WasmEngine.Gen.generate
    | "indirect" ->
        { emptyModule with
            Types = types
            Functions = [ 0; 1; 2 ]
            Tables = [ { ElemType = 0x70uy; Limits = { Min = 1; Max = Some 1 } } ]
            Elements = [ { TableIdx = 0; Offset = [ I32Const 0 ]; FuncIdxs = [ 0 ] } ]
            Globals = globals
            Code =
                [ { TypeIdx = 0; Locals = []; Body = gBody }
                  { TypeIdx = 1; Locals = [ { Count = 2; Type = I32 } ]
                    Body = loopCall [ I32Const 0; CallIndirect(0, 0) ] }
                  { TypeIdx = 2; Locals = []; Body = [ GlobalGet 0 ] } ]
            Exports = [ { Name = "f"; Desc = ExportFunc 1 }
                        { Name = "counter"; Desc = ExportFunc 2 }
                        { Name = "tbl"; Desc = ExportTable 0 } ] }
        |> WasmEngine.Gen.generate
    | other -> failwithf "unknown hot-call route %s" other

/// A live loop with an import before it, an i64 above JS integer precision, a
/// signed-zero f64, a nested branch around the i64 update, a continue edge and
/// observable stores. The i64/f64 setup and the final stores live in separate
/// small functions so the loop body stays inside the validator's per-function
/// work limit. Matches tests/compat/test_wasm_osr.html.
let private backedgeModule () =
    let loopBody =
        [ LocalGet 1; LocalGet 0; I32GeS; BrIf 1
          LocalGet 1; I32Const 1; I32And; I32Eqz
          If(BlockEmpty,
             [ LocalGet 2; LocalGet 1; I64ExtendI32S; I64Add; LocalSet 2 ],
             [ LocalGet 2; LocalGet 1; I64ExtendI32S; I64Sub; LocalSet 2 ])
          LocalGet 1; I32Const 3; I32And; I32Const 2; I32Eq
          If(BlockEmpty, [ LocalGet 1; I32Const 1; I32Add; LocalSet 1; Br 1 ], [])
          I32Const 100; I32Const 0xAA; I32Store8 { Align = 0; Offset = 0 }
          LocalGet 1; I32Const 1; I32Add; LocalSet 1
          Br 0 ]
    { emptyModule with
        Types =
            [ { Params = [ I32 ]; Results = [ I32 ] }             // f, tick
              { Params = []; Results = [ I32 ] }                 // entry
              { Params = []; Results = [ I64 ] }                 // big
              { Params = []; Results = [ F64 ] }                 // negZero
              { Params = [ I64; F64; I32 ]; Results = [ I32 ] } ] // finish
        Imports = [ { Module = "e"; Name = "tick"; Desc = ImportFunc 0 } ]
        // Module index: tick = 0, f = 1, big = 2, negZero = 3, finish = 4, entry = 5
        Functions = [ 0; 2; 3; 4; 1 ]
        Memories = [ { Min = 1; Max = Some 1 } ]
        Globals = [ { Type = { ValType = I32; Mutable = true }; Init = [ I32Const 0 ] } ]
        Code =
            [ { TypeIdx = 0
                Locals = [ { Count = 1; Type = I32 }
                           { Count = 1; Type = I64 }
                           { Count = 1; Type = F64 } ]
                Body =
                    [ GlobalGet 0; I32Const 1; I32Add; GlobalSet 0
                      I32Const 0; Call 0; Drop
                      I32Const 0; LocalSet 1
                      Call 2; LocalSet 2
                      Call 3; LocalSet 3
                      Block(BlockEmpty, [ Loop(BlockEmpty, loopBody) ])
                      LocalGet 2; LocalGet 3; LocalGet 1; Call 4 ] }
              { TypeIdx = 2; Locals = []; Body = [ I64Const 9007199254740993L ] }
              { TypeIdx = 3; Locals = []; Body = [ F64Const -0.0 ] }
              { TypeIdx = 4; Locals = []
                Body =
                    [ I32Const 0; LocalGet 0; I64Store { Align = 3; Offset = 0 }
                      I32Const 8; LocalGet 1; F64Store { Align = 3; Offset = 0 }
                      LocalGet 0; I32WrapI64; LocalGet 2; I32Xor ] }
              { TypeIdx = 1; Locals = []; Body = [ GlobalGet 0 ] } ]
        Exports =
            [ { Name = "f"; Desc = ExportFunc 1 }
              { Name = "entry"; Desc = ExportFunc 5 }
              { Name = "m"; Desc = ExportMem 0 } ] }
    |> WasmEngine.Gen.generate

/// Read one modeled JS raw-array byte slot (Smi-encoded byte).
let private modeledByte (words: nativeint) (address: int) =
    byte (((Marshal.ReadInt32(words, address * sizeof<int>) >>> 3) &&& 0xff))

let private modeledBytes (words: nativeint) (length: int) =
    Array.init length (modeledByte words)

let private assertModeledMemory name (expected: byte[]) (words: nativeint) (length: int) =
    let actual = modeledBytes words length
    let mutable difference = -1
    let mutable i = 0
    while difference < 0 && i < length do
        if expected.[i] <> actual.[i] then difference <- i
        i <- i + 1
    if difference >= 0 then
        failwithf "%s: first memory difference at byte %d (expected %d, got %d)"
            name difference expected.[difference] actual.[difference]

/// `f(n)` reference: the alternating i64 sum, the f64 sum and the wrapped
/// result. Valid where the f64 sum fits an i32 (all fixtures below).
let private backedgeReference n =
    let alternating = int64 (List.sum [ for i in 0 .. n - 1 -> (if i % 2 = 0 then i else -i) ])
    let acc = 9007199254740993L + alternating
    let low = int (int32 (uint32 (uint64 acc)))
    let result = int64 (low ^^^ n)
    let expected = Array.zeroCreate<byte> 65536
    BitConverter.GetBytes acc |> Array.iteri (fun i b -> expected.[i] <- b)
    BitConverter.GetBytes -0.0 |> Array.iteri (fun i b -> expected.[8 + i] <- b)
    // The marker store runs on every iteration that is not `(i & 3) == 2`.
    expected.[100] <- 0xAAuy
    result, expected

let private withModeledMemory action =
    let words = Marshal.AllocHGlobal(65536 * sizeof<int>)
    NativeMemory.Clear(words.ToPointer(), unativeint (65536 * sizeof<int>))
    try action words
    finally Marshal.FreeHGlobal words

/// One borrowed-memory instance per run, so entry state is fresh every time.
let private runBackedge (module': WasmCompile.CompiledModule) (words: nativeint)
                        (n: int) (callback: int -> int64[] -> int64) =
    use instance = module'.Instantiate(words, 65536, callback)
    // This module imports a JS function, so every borrowed-memory invocation
    // resolves the current backing through the refreshable overload.
    let refresh () = ValueSome(struct (words, 65536))
    let outcome =
        try Ok(instance.Invoke(1, [| int64 n |], refresh))
        with WasmCompile.WasmTrap code -> Error code
    let entry = instance.Invoke(5, [||], refresh)
    outcome, entry

/// A counted loop that calls one import before every backedge, plus a second
/// entry that burns fuel without calling the host. The host can spend the
/// invoked chain's remaining fuel through `drain` (a nested entry on the same
/// instance) and catch its FuelExhausted trap, so the next taken backedge of an
/// already published loop is reached with no fuel left for the transfer.
let private backedgeFuelModule () =
    let countedLoop (callTick: bool) =
        let tick = if callTick then [ LocalGet 1; Call 0; Drop ] else []
        [ I32Const 0; LocalSet 1
          Block(BlockEmpty,
                [ Loop(BlockEmpty,
                       [ LocalGet 1; LocalGet 0; I32GeS; BrIf 1 ]
                       @ tick
                       @ [ LocalGet 1; I32Const 1; I32Add; LocalSet 1
                           Br 0 ]) ])
          LocalGet 1 ]
    { emptyModule with
        Types = [ { Params = [ I32 ]; Results = [ I32 ] } ]
        // Module index: tick = 0 (import), f = 1, drain = 2.
        Imports = [ { Module = "e"; Name = "tick"; Desc = ImportFunc 0 } ]
        Functions = [ 0; 0 ]
        Code =
            [ { TypeIdx = 0; Locals = [ { Count = 1; Type = I32 } ]
                Body = countedLoop true }
              { TypeIdx = 0; Locals = [ { Count = 1; Type = I32 } ]
                Body = countedLoop false } ]
        Exports = [ { Name = "f"; Desc = ExportFunc 1 }
                    { Name = "drain"; Desc = ExportFunc 2 } ] }
    |> WasmEngine.Gen.generate

/// Milestone 4: with only hot-call enabled, the baseline call happens first and
/// a later call executes inside the published optimized body, through every
/// dispatch route, with wrapper/state identity preserved.
let private hotCallPromotionBody () =
    let plainBytes = hotCallRouteModule "export"
    use plainModule = promotionCompile (Some "baseline") None None "plain export" plainBytes
    assertEqual "plain compilation tier-up mode" "off" plainModule.TierUpMode
    assertEqual "plain compilation publishes nothing" 0 plainModule.TierPublicationCount
    use plainInstance = plainModule.Instantiate()
    let plainResult, plainTrace =
        captureError (fun () -> plainInstance.Invoke(0, [| 19L; 7L |]))
    assertEqual "plain export result" 64L plainResult
    assertNoTierEvents "plain export" plainTrace
    assertEqual "plain export attempt" false (plainModule.TierCallAttempted 0)
    assertEqual "plain export publication" false (plainModule.TierCallPublished 0)
    assertEqual "plain export optimized entries" 0L (plainModule.TierCallEntryCount 0)

    // Export route: threshold 3, first three calls baseline, fourth optimized.
    use exportModule = promotionCompile (Some "baseline") (Some "3") None "hot export" plainBytes
    assertEqual "hot-call mode" "call" exportModule.TierUpMode
    use exportInstance = exportModule.Instantiate()
    let results = ResizeArray<int64>()
    // Calls 1..k are pure baseline: no counter hook fires and nothing is
    // published. The observed threshold semantics are "first k entries
    // baseline, entry k+1 publishes and executes optimized".
    let (), traceBefore = captureError (fun () ->
        for x in 0L .. 2L do results.Add(exportInstance.Invoke(0, [| x; 7L |])))
    assertEqual "first k calls stay baseline" [ 7L; 10L; 13L ] (List.ofSeq results)
    assertEqual "no optimized entry before the threshold" 0L (exportModule.TierCallEntryCount 0)
    assertEqual "not published before the threshold" false (exportModule.TierCallPublished 0)
    assertNoTierEvents "pre-threshold export" traceBefore
    // Entry k+1 publishes and transfers through the published body.
    let fourth, traceAfter = captureError (fun () -> exportInstance.Invoke(0, [| 3L; 7L |]))
    assertEqual "fourth call result" 16L fourth
    assertEqual "fourth call entered optimized code" true (exportModule.TierCallEntryCount 0 >= 1L)
    assertEqual "fourth call published" true (exportModule.TierCallPublished 0)
    assertEqual "fourth call attempted" true (exportModule.TierCallAttempted 0)
    let enters = tierEvents traceAfter |> Array.filter (fun event -> event.Verb = "enter")
    assertEqual "exactly one execution witness" 1 enters.Length
    assertEqual "execution witness kind" ("call", 0) (enters.[0].Kind, enters.[0].Func)
    assertEqual "a retained call still resolves" 28L (exportInstance.Invoke(0, [| 7L; 7L |]))
    assertEqual "counter shared by hot and baseline calls" 5L (exportInstance.Invoke(1, [||]))

    // Internal defined direct call route: one root call enters g four times.
    use directModule = promotionCompile (Some "baseline") (Some "3") None "hot direct" (hotCallRouteModule "direct")
    use directInstance = directModule.Instantiate()
    let beforeDirect, directTrace0 = captureError (fun () -> directInstance.Invoke(1, [| 3L |]))
    assertEqual "three internal entries stay baseline" 12L beforeDirect
    assertEqual "no optimized internal entry yet" 0L (directModule.TierCallEntryCount 0)
    assertNoTierEvents "pre-threshold internal" directTrace0
    let afterDirect, directTrace = captureError (fun () -> directInstance.Invoke(1, [| 1L |]))
    assertEqual "internal call reaches the published body" 1L afterDirect
    assertEqual "internal route entered optimized code" true (directModule.TierCallEntryCount 0 >= 1L)
    assertEqual "internal route published" true (directModule.TierCallPublished 0)
    let directEnters = tierEvents directTrace |> Array.filter (fun event -> event.Verb = "enter")
    assertEqual "internal execution witness" ("call", 0) (directEnters.[0].Kind, directEnters.[0].Func)

    // Indirect route through the fixed table.
    use indirectModule = promotionCompile (Some "baseline") (Some "3") None "hot indirect" (hotCallRouteModule "indirect")
    use indirectInstance = indirectModule.Instantiate()
    let beforeIndirect, indirectTrace0 = captureError (fun () -> indirectInstance.Invoke(1, [| 3L |]))
    assertEqual "three indirect entries stay baseline" 12L beforeIndirect
    assertNoTierEvents "pre-threshold indirect" indirectTrace0
    let afterIndirect, indirectTrace = captureError (fun () -> indirectInstance.Invoke(1, [| 1L |]))
    assertEqual "indirect call reaches the published body" 1L afterIndirect
    assertEqual "indirect route entered optimized code" true (indirectModule.TierCallEntryCount 0 >= 1L)
    assertEqual "table still resolves the same function" 0 (indirectInstance.TableFunction 0)
    let indirectEnters = tierEvents indirectTrace |> Array.filter (fun event -> event.Verb = "enter")
    assertEqual "indirect execution witness" ("call", 0) (indirectEnters.[0].Kind, indirectEnters.[0].Func)

    // Two instances share published code but not globals/memory.
    use siblingA = exportModule.Instantiate()
    use siblingB = exportModule.Instantiate()
    assertEqual "sibling B starts with its own counter" 0L (siblingB.Invoke(1, [||]))
    for i in 0L .. 3L do siblingA.Invoke(0, [| i; 1L |]) |> ignore
    assertEqual "sibling A promoted" true (exportModule.TierCallPublished 0)
    assertEqual "sibling A counter" 4L (siblingA.Invoke(1, [||]))
    assertEqual "sibling B state independent" 0L (siblingB.Invoke(1, [||]))
    assertEqual "sibling B executes correctly" 61L (siblingB.Invoke(0, [| 20L; 1L |]))
    assertEqual "sibling B counter after its call" 1L (siblingB.Invoke(1, [||]))
    assertEqual "sibling A counter unaffected" 4L (siblingA.Invoke(1, [||]))

    // A re-exported import has no defined body: no attempt, no publication, and
    // the baseline entry keeps answering.
    let imported =
        { emptyModule with
            Types = [ { Params = [ I32 ]; Results = [ I32 ] } ]
            Imports = [ { Module = "e"; Name = "h"; Desc = ImportFunc 0 } ]
            Functions = []
            Exports = [ { Name = "h"; Desc = ExportFunc 0 } ] }
        |> WasmEngine.Gen.generate
    use importModule = promotionCompile (Some "baseline") (Some "2") None "hot import" imported
    let mutable importedCalls = 0
    use importInstance = importModule.Instantiate(fun _ args ->
        importedCalls <- importedCalls + 1
        int64 (int args.[0] * 10))
    let (), importTrace = captureError (fun () ->
        for i in 1L .. 10L do
            assertEqual "re-exported import result" (i * 10L) (importInstance.Invoke(0, [| i |])))
    assertEqual "import called every time" 10 importedCalls
    assertNoTierEvents "re-exported import" importTrace
    assertEqual "import has no attempted body" false (importModule.TierCallAttempted 0)
    assertEqual "import publishes nothing" 0 importModule.TierPublicationCount

    // The flag is a baseline-tier option. On any other effective tier (or with
    // no tier at all) it is a configuration error, not a silent fallback.
    for tier in [ Some "cps"; None ] do
        let rejected =
            try
                promotionCompile tier (Some "3") None "hot on non-baseline" plainBytes |> ignore
                false
            with :? InvalidOperationException -> true
        assertEqual (sprintf "hot call with tier %A is rejected" tier) true rejected
    // Explicitly disabled values are off and need no tier.
    use disabled = promotionCompile None (Some "0") (Some "") "disabled" plainBytes
    assertEqual "zero threshold disables" "off" disabled.TierUpMode
    printfn "PASS hot-call promotion (export|direct|indirect|wrapper|siblings|decline|config)"

let testHotCallPromotion () =
    withEnvSettings
        [ "WASM_TIER", None; "WASM_HOT_CALL", None
          "WASM_HOT_BACKEDGE", None; "WASM_TIER_TRACE", None ]
        hotCallPromotionBody

/// Milestone 5: with only backedge transfer enabled, one call enters the loop
/// on the baseline body, the k-th taken edge transfers, and the optimized body
/// finishes with the same result, state and budget as baseline; nothing replays
/// from function entry.
let private backedgeTransferBody () =
    let bytes = backedgeModule ()
    let tickCalls = ref 0
    let host _ (args: int64[]) : int64 =
        tickCalls.Value <- tickCalls.Value + 1
        int64 args.[0] + 1L
    let n = 64
    let expectedResult, expectedBytes = backedgeReference n

    use baselineModule = promotionCompile (Some "baseline") None (Some "0") "pure backedge" bytes
    assertEqual "pure backedge mode" "off" baselineModule.TierUpMode
    use hotModule = promotionCompile (Some "baseline") (Some "0") (Some "8") "hot backedge" bytes
    assertEqual "hot backedge mode" "backedge" hotModule.TierUpMode
    let mutable baselineSnapshot = [||]

    withModeledMemory (fun words ->
        tickCalls.Value <- 0
        let outcome, entry = runBackedge baselineModule words n host
        assertEqual "baseline fixture returns" (Ok expectedResult) outcome
        assertEqual "baseline single entry" 1L entry
        assertEqual "baseline single import call" 1 tickCalls.Value
        assertModeledMemory "baseline typed state" expectedBytes words 65536
        baselineSnapshot <- modeledBytes words 65536)
    assertEqual "baseline did not attempt promotion" false (baselineModule.TierBackedgeAttempted 0)

    let hotTrace =
        withModeledMemory (fun words ->
            tickCalls.Value <- 0
            let (outcome, entry), trace =
                captureError (fun () -> runBackedge hotModule words n host)
            assertEqual "hot fixture returns" (Ok expectedResult) outcome
            assertEqual "hot execution equals baseline"
                (List.ofArray baselineSnapshot) (List.ofArray (modeledBytes words 65536))
            assertEqual "hot single entry (no replay)" 1L entry
            assertEqual "hot single import call (no replay)" 1 tickCalls.Value
            assertModeledMemory "hot typed state" expectedBytes words 65536
            assertEqual "backedge published" true (hotModule.TierBackedgePublished 0)
            assertEqual "backedge attempted" true (hotModule.TierBackedgeAttempted 0)
            assertEqual "backedge transferred" true (hotModule.TierBackedgeEntryCount 0 >= 1L)
            trace)
    let enters = tierEvents hotTrace |> Array.filter (fun event -> event.Verb = "enter")
    assertEqual "one backedge execution witness" 1 enters.Length
    assertEqual "witness kind, function and site"
        ("backedge", 1, Some 0) (enters.[0].Kind, enters.[0].Func, enters.[0].Site)

    // A threshold the loop never reaches leaves the baseline entry untouched.
    use belowModule = promotionCompile (Some "baseline") (Some "0") (Some "1000") "below backedge" bytes
    withModeledMemory (fun words ->
        let (outcome, entry), trace = captureError (fun () -> runBackedge belowModule words n host)
        assertEqual "below-threshold result" (Ok expectedResult) outcome
        assertEqual "below-threshold entry" 1L entry
        assertNoTierEvents "below-threshold backedge" trace
        assertEqual "below-threshold not published" false (belowModule.TierBackedgePublished 0)
        assertEqual "below-threshold not entered" 0L (belowModule.TierBackedgeEntryCount 0))

    // Budget: the transfer consumes the target iteration's normal charge and
    // adds nothing, so a loop that exhausts fuel does so identically on either
    // side of the transfer and traps the same way.
    let trapOutcome (module': WasmCompile.CompiledModule) (iterations: int) =
        withModeledMemory (fun words ->
            tickCalls.Value <- 0
            let outcome, entry = runBackedge module' words iterations host
            outcome, entry, tickCalls.Value, modeledBytes words 65536)
    let baselineOutcome, baselineEntry, baselineCalls, baselineTrapBytes = trapOutcome baselineModule 200000
    let hotOutcome, hotEntry, hotCalls, hotTrapBytes = trapOutcome hotModule 200000
    assertEqual "fuel trap kind agrees" baselineOutcome hotOutcome
    assertEqual "fuel exhaustion is the shared trap" (Error WasmCompile.Trap.FuelExhausted) hotOutcome
    assertEqual "fuel trap entry agrees" baselineEntry hotEntry
    assertEqual "fuel trap does not replay entry" 1L hotEntry
    assertEqual "fuel trap import count agrees" baselineCalls hotCalls
    assertEqual "fuel trap state agrees"
        (List.ofArray baselineTrapBytes) (List.ofArray hotTrapBytes)
    // Transfer on the first taken edge and never: if the transfer added fuel
    // or replayed the body, the trap iteration or the bytes would differ.
    for threshold in [ "1"; "1000000" ] do
        use boundaryModule = promotionCompile (Some "baseline") (Some "0") (Some threshold) "boundary backedge" bytes
        let outcome, entry, calls, snapshot = trapOutcome boundaryModule 200000
        assertEqual (threshold + " boundary trap kind") (Error WasmCompile.Trap.FuelExhausted) outcome
        assertEqual (threshold + " boundary entry") 1L entry
        assertEqual (threshold + " boundary import calls") 1 calls
        assertEqual (threshold + " boundary bytes")
            (List.ofArray baselineTrapBytes) (List.ofArray snapshot)

    // Recovery on both modules after the trap, with the same result.
    let recoveryResult, _ = backedgeReference 4
    withModeledMemory (fun words ->
        let (outcome, _) = runBackedge hotModule words 4 host
        assertEqual "hot module recovers after fuel trap" (Ok recoveryResult) outcome)
    withModeledMemory (fun words ->
        let (outcome, _) = runBackedge baselineModule words 4 host
        assertEqual "baseline module recovers after fuel trap" (Ok recoveryResult) outcome)
    // Exercise checked exits inside nested control flow after a live transfer.
    // Each iteration leaves an observable mark before the failing operation;
    // the suffix must not run and a crossing store must not partially write.
    let ma = { Align = 0; Offset = 0 }
    let nestedBytes =
        { emptyModule with
            Types = [ { Params = [ I32 ]; Results = [ I32 ] }
                      { Params = []; Results = [ I32 ] } ]
            Functions = [ 0; 1; 1 ]
            Memories = [ { Min = 1; Max = Some 1 } ]
            Globals = [ { Type = { ValType = I32; Mutable = true }; Init = [ I32Const 0 ] } ]
            Code =
                [ { TypeIdx = 0; Locals = [ { Count = 1; Type = I32 } ]
                    Body =
                        [ I32Const 0; LocalSet 1
                          Block(BlockEmpty,
                            [ Loop(BlockEmpty,
                                [ GlobalGet 0; I32Const 1; I32Add; GlobalSet 0
                                  LocalGet 1; I32Const 3; I32Eq
                                  If(BlockEmpty,
                                    [ LocalGet 0; I32Eqz
                                      If(BlockEmpty, [ I32Const 65535; I32Load ma; Drop ],
                                        [ LocalGet 0; I32Const 1; I32Eq
                                          If(BlockEmpty, [ I32Const 65535; I32Const 0x1234; I32Store ma ],
                                            [ LocalGet 0; I32Const 2; I32Eq
                                              If(BlockEmpty, [ Unreachable ],
                                                [ LocalGet 0; I32Const 3; I32Eq
                                                  If(BlockEmpty, [ I32Const 1; I32Const 0; I32DivS; Drop ], []) ]) ]) ]) ],
                                    [])
                                  LocalGet 1; I32Const 1; I32Add; LocalSet 1
                                  LocalGet 1; I32Const 4; I32LtS; BrIf 0 ]) ])
                          I32Const 99; GlobalSet 0
                          LocalGet 1 ] }
                  { TypeIdx = 1; Locals = []; Body = [ GlobalGet 0 ] }
                  { TypeIdx = 1; Locals = []; Body = [ I32Const 65535; I32Load8U ma ] } ]
            Exports = [ { Name = "run"; Desc = ExportFunc 0 }
                        { Name = "count"; Desc = ExportFunc 1 }
                        { Name = "last"; Desc = ExportFunc 2 } ] }
        |> WasmEngine.Gen.generate
    for tier, threshold in [ "baseline", None; "cps", None; "baseline", Some "1" ] do
        for mode in 0 .. 4 do
            use module' =
                if Option.isSome threshold then
                    promotionCompile (Some tier) (Some "0") threshold "nested checked exit" nestedBytes
                else
                    promotionCompile (Some tier) None None "nested checked exit" nestedBytes
            use instance = module'.Instantiate()
            let label = sprintf "%s backedge=%A mode=%d" tier threshold mode
            match mode with
            | 0 -> assertTrap label WasmCompile.Trap.OutOfBounds (fun () -> instance.Invoke(0, [| int64 mode |]) |> ignore)
            | 1 -> assertTrap label WasmCompile.Trap.OutOfBounds (fun () -> instance.Invoke(0, [| int64 mode |]) |> ignore)
            | 2 -> assertTrap label WasmCompile.Trap.Unreachable (fun () -> instance.Invoke(0, [| int64 mode |]) |> ignore)
            | 3 -> assertTrap label WasmCompile.Trap.DivideByZero (fun () -> instance.Invoke(0, [| int64 mode |]) |> ignore)
            | _ -> assertEqual label 4L (instance.Invoke(0, [| int64 mode |]))
            assertEqual (label + " side effects") (if mode = 4 then 99L else 4L) (instance.Invoke(1, [||]))
            assertEqual (label + " no partial store") 0L (instance.Invoke(2, [||]))
            if Option.isSome threshold then
                assertEqual (label + " transferred into optimized loop") true (module'.TierBackedgeEntryCount 0 > 0L)
    // Transfer in either arm's inner loop, then finish that arm and restart
    // the enclosing loop. The global records entry, both iterations and the
    // selected arm's suffix independently.
    let addGlobal n = [ GlobalGet 0; I32Const n; I32Add; GlobalSet 0 ]
    let arm step suffix =
        [ I32Const 0; LocalSet 3
          Loop(BlockEmpty,
            addGlobal step @
            [ LocalGet 3; I32Const 1; I32Add; LocalTee 3
              I32Const 2; I32LtS; BrIf 0 ]) ] @ addGlobal suffix
    let armBytes =
        { emptyModule with
            Types = [ { Params = [ I32; I32 ]; Results = [ I32 ] }
                      { Params = []; Results = [ I32 ] } ]
            Functions = [ 0; 1 ]
            Globals = [ { Type = { ValType = I32; Mutable = true }; Init = [ I32Const 0 ] } ]
            Code =
                [ { TypeIdx = 0; Locals = [ { Count = 2; Type = I32 } ]
                    Body =
                        addGlobal 1000 @
                        [ I32Const 0; LocalSet 2
                          Loop(BlockEmpty,
                            [ LocalGet 0; If(BlockEmpty, arm 1 10, arm 2 20)
                              LocalGet 2; I32Const 1; I32Add; LocalTee 2
                              LocalGet 1; I32LtS; If(BlockEmpty, [ Br 1 ], []) ])
                          GlobalGet 0 ] }
                  { TypeIdx = 1; Locals = []; Body = [ GlobalGet 0 ] } ]
            Exports = [ { Name = "run"; Desc = ExportFunc 0 }
                        { Name = "state"; Desc = ExportFunc 1 } ] }
        |> WasmEngine.Gen.generate
    for mode, expected, site in [ 1L, 1024L, 1; 0L, 1048L, 2 ] do
        use plain = promotionCompile (Some "baseline") (Some "0") (Some "0") "nested arms baseline" armBytes
        use hot = promotionCompile (Some "baseline") (Some "0") (Some "1") "nested arms hot" armBytes
        use plainInstance = plain.Instantiate()
        use hotInstance = hot.Instantiate()
        assertEqual "nested arm baseline result" expected (plainInstance.Invoke(0, [| mode; 2L |]))
        assertEqual "nested arm hot result" expected (hotInstance.Invoke(0, [| mode; 2L |]))
        assertEqual "nested arm inner transfer" true (hot.TierBackedgeEntryCount site > 0L)
        use plainTrap = plain.Instantiate()
        use hotTrap = hot.Instantiate()
        assertTrap "nested arm baseline fuel" WasmCompile.Trap.FuelExhausted
            (fun () -> plainTrap.Invoke(0, [| mode; 1000000L |]) |> ignore)
        assertTrap "nested arm hot fuel" WasmCompile.Trap.FuelExhausted
            (fun () -> hotTrap.Invoke(0, [| mode; 1000000L |]) |> ignore)
        assertEqual "nested arm fuel effects agree" (plainTrap.Invoke(1, [||])) (hotTrap.Invoke(1, [||]))
    printfn "PASS live-loop transfer (single call|typed state|no replay|fuel boundary|recovery)"

let testBackedgeTransfer () =
    withEnvSettings
        [ "WASM_TIER", None; "WASM_HOT_CALL", None
          "WASM_HOT_BACKEDGE", None; "WASM_TIER_TRACE", None ]
        backedgeTransferBody

/// Regression: a published OSR backedge whose incoming fuel is spent before the
/// next transfer point must not report a target entry. The loop body's import
/// drains the shared budget through a nested entry (catching its trap), so the
/// taken backedge reaches the transfer trampoline with fuel 0. The transfer
/// cannot happen, and the optimized-entry counter must not move: an entry that
/// was never executed is not an optimized run.
let private backedgeFuelExhaustionBody () =
    let bytes = backedgeFuelModule ()
    use hotModule = promotionCompile (Some "baseline") (Some "0") (Some "8") "fuel backedge" bytes
    assertEqual "fuel backedge mode" "backedge" hotModule.TierUpMode
    let mutable drain = false
    let mutable drainTraps = 0
    let mutable tickCalls = 0
    let mutable instance = Unchecked.defaultof<WasmCompile.ValidatedInstance>
    let host _ (args: int64[]) : int64 =
        tickCalls <- tickCalls + 1
        if drain then
            // Nested entry on the same instance: it spends the interrupted
            // chain's remaining units and traps when they run out. Catching
            // here leaves the outer body running with fuel 0.
            try instance.Invoke(2, [| 1_000_000_000L |]) |> ignore
            with WasmCompile.WasmTrap WasmCompile.Trap.FuelExhausted -> drainTraps <- drainTraps + 1
        int64 (int32 args.[0])
    use inst = hotModule.Instantiate(host)
    instance <- inst
    // Publish on the 8th taken edge and transfer; one optimized entry.
    assertEqual "fuel fixture result" 16L (inst.Invoke(1, [| 16L |]))
    assertEqual "fuel fixture published" true (hotModule.TierBackedgePublished 0)
    let entered = hotModule.TierBackedgeEntryCount 0
    assertEqual "published entry witnessed" true (entered >= 1L)
    let callsBefore = tickCalls
    // Same instance, already published: the first iteration's import drains the
    // whole remaining budget, so the first taken backedge finds no fuel.
    drain <- true
    let trap =
        try inst.Invoke(1, [| 16L |]) |> ignore; None
        with WasmCompile.WasmTrap code -> Some code
    assertEqual "fuel exhausted before the transfer" (Some WasmCompile.Trap.FuelExhausted) trap
    assertEqual "nested drain spent the budget once" 1 drainTraps
    assertEqual "starved invocation ran the loop body" (callsBefore + 1) tickCalls
    assertEqual "no target entry without fuel" entered (hotModule.TierBackedgeEntryCount 0)
    // The published body and its budget are intact for the next invocation.
    drain <- false
    assertEqual "published fuel fixture recovers" 16L (inst.Invoke(1, [| 16L |]))
    assertEqual "recovery transfers exactly once" (entered + 1L) (hotModule.TierBackedgeEntryCount 0)
    printfn "PASS published-loop fuel exhaustion (no target entry before transfer)"

let testBackedgeFuelExhaustion () =
    withEnvSettings
        [ "WASM_TIER", None; "WASM_HOT_CALL", None
          "WASM_HOT_BACKEDGE", None; "WASM_TIER_TRACE", None ]
        backedgeFuelExhaustionBody

let testTierContract () =
    // Validation and tier contract are both narrowed behind --tier-test; the
    // default suite reaches them once through testExecution's final call.
    testLoopMetadata()
    let sub = tierModule 0x6buy "sub"
    let div = tierModule 0x6duy "div"
    // Same lengths, invalid final opcode.
    let malformed = Array.append sub.[.. sub.Length - 2] [| 0xffuy |]
    let compile tier bytes =
        withTier tier (fun () -> new WasmCompile.CompiledModule(validatedOrFail "tier fixture" bytes))

    // Default unchanged: unset selects the existing CPS path.
    use defaultModule = compile null sub
    assertEqual "WASM_TIER unset keeps CPS" "cps" defaultModule.CompilationTier
    use emptyModule = compile "" sub
    assertEqual "WASM_TIER empty keeps CPS" "cps" emptyModule.CompilationTier
    // Selection is per compilation, not cached for the process.
    use baseline = compile "baseline" sub
    use cps = compile "cps" sub
    assertEqual "WASM_TIER=baseline selects baseline" "baseline" baseline.CompilationTier
    assertEqual "WASM_TIER=cps selects cps" "cps" cps.CompilationTier

    // The same validated export from two instances, identical results in both
    // forced tiers. Order matters: sub is noncommutative. i32 arithmetic wraps.
    for tier, compiled in [ ("baseline", baseline); ("cps", cps) ] do
        use first = compiled.Instantiate()
        use second = compiled.Instantiate()
        assertEqual (tier + " first instance order") 12L (first.Invoke(0, [| 19L; 7L |]))
        assertEqual (tier + " second instance order") -12L (second.Invoke(0, [| 7L; 19L |]))
        assertEqual (tier + " instances agree") (first.Invoke(0, [| 19L; 7L |]))
            (second.Invoke(0, [| 19L; 7L |]))
        assertEqual (tier + " wraps below Int32.MinValue") (int64 Int32.MaxValue)
            (first.Invoke(0, [| int64 Int32.MinValue; 1L |]))
        assertEqual (tier + " wraps above Int32.MaxValue") (int64 Int32.MinValue)
            (first.Invoke(0, [| int64 Int32.MaxValue; -1L |]))
        // Per-call arguments, not a cached first result.
        assertEqual (tier + " interleaved first") 99L (first.Invoke(0, [| 100L; 1L |]))
        assertEqual (tier + " interleaved second") -99L (second.Invoke(0, [| 1L; 100L |]))
        assertEqual (tier + " interleaved first again") -1L (first.Invoke(0, [| 2L; 3L |]))
        assertEqual (tier + " interleaved second again") 1L (second.Invoke(0, [| 3L; 2L |]))

    // Every admitted integer opcode, in both tiers, through the same exported
    // entry the instances use. Unequal results, operand order, wraparound and
    // the shift-count mask cannot come from a constant or argument-insensitive
    // descriptor body.
    let matrix =
        [ (0x6auy, [ (19L, 23L, 42L);
                     (int64 Int32.MaxValue, 1L, int64 Int32.MinValue) ]);
          (0x6buy, [ (19L, 7L, 12L);
                     (7L, 19L, -12L);
                     (100L, 1L, 99L);
                     (2L, 3L, -1L) ]);
          (0x6cuy, [ (65536L, 65536L, 0L);
                     (-3L, 5L, -15L) ]);
          (0x6duy, [ (19L, 7L, 2L);
                     (-19L, 7L, -2L);
                     (7L, -2L, -3L) ]);
          (0x6euy, [ (-1L, 2L, int64 Int32.MaxValue);
                     (7L, 2L, 3L) ]);
          (0x6fuy, [ (19L, 7L, 5L);
                     (-19L, 7L, -5L) ]);
          (0x70uy, [ (-1L, 7L, 3L);
                     (19L, 7L, 5L) ]);
          (0x74uy, [ (1L, 31L, int64 Int32.MinValue);
                     (3L, 33L, 6L) ]);
          (0x75uy, [ (int64 Int32.MinValue, 1L, -1073741824L) ]);
          (0x76uy, [ (int64 Int32.MinValue, 1L, 1073741824L) ]);
          (0x71uy, [ (-1L, 240L, 240L) ]);
          (0x72uy, [ (240L, 15L, 255L) ]);
          (0x73uy, [ (255L, 15L, 240L) ]) ]
    for tier in [ "baseline"; "cps" ] do
        for opcode, cases in matrix do
            use compiled = compile tier (tierModule opcode "f")
            use instance = compiled.Instantiate()
            for left, right, expected in cases do
                assertEqual (sprintf "%s opcode 0x%02x (%d,%d)" tier (int opcode) left right)
                    expected (instance.Invoke(0, [| left; right |]))

    // Malformed input fails validation before either tier can be selected.
    match WasmEngine.Validation.validate malformed with
    | Error _ -> ()
    | Ok _ -> failwith "malformed module passed validation"

    // i32.div_s was the first-cut baseline's fail-closed probe. Baseline now
    // admits the decoder's integer family, so the same module must execute
    // identically under both forced tiers, including trap semantics.
    for tier in [ "baseline"; "cps" ] do
        use probe = compile tier div
        assertEqual (tier + " division probe tier") tier probe.CompilationTier
        use divInstance = probe.Instantiate()
        assertEqual (tier + " division truncates") 2L (divInstance.Invoke(0, [| 19L; 7L |]))
        assertEqual (tier + " division truncates toward zero") -3L (divInstance.Invoke(0, [| 7L; -2L |]))
        assertTrap (tier + " divide by zero") WasmCompile.Trap.DivideByZero
            (fun () -> divInstance.Invoke(0, [| 1L; 0L |]) |> ignore)
        assertTrap (tier + " signed division overflow") WasmCompile.Trap.IntegerOverflow
            (fun () -> divInstance.Invoke(0, [| int64 Int32.MinValue; -1L |]) |> ignore)
        assertEqual (tier + " recovers after trap") 5L (divInstance.Invoke(0, [| 20L; 4L |]))

    // An unrecognised forced value is rejected, not treated as either tier.
    let invalidRejected =
        try
            compile "Baseline" sub |> ignore
            false
        with ex -> ex.Message.Contains "Unsupported WASM_TIER value 'Baseline'"
    assertEqual "invalid WASM_TIER rejected" true invalidRejected

    testTierGuards()
    testControlDifferential()
    testCallDifferential()
    testTableDifferential()
    testStateDifferential()
    testHotCallPromotion()
    testBackedgeTransfer()
    testBackedgeFuelExhaustion()
    testImportDifferential()
    testColdArtifactTiers()
    printfn "PASS compiler tier contract (baseline|cps)"

/// The JS-API implementation limits (wasm/Validation.fs): each module is
/// accepted at the limit and rejected one past it; the module shapes that a
/// page can now compile (large frames, 1000 parameters, 4 GiB memory, deep
/// recursion, many functions, every MVP numeric opcode) run on both tiers.
let testAdmissionLimits () =
    let leb (b: ResizeArray<byte>) (value: int64) =
        let mutable x = uint64 value
        let mutable go = true
        while go do
            let low = byte (x &&& 0x7FUL)
            x <- x >>> 7
            if x = 0UL then b.Add low; go <- false
            else b.Add(low ||| 0x80uy)
    let section (m: ResizeArray<byte>) (id: byte) (fill: ResizeArray<byte> -> unit) =
        let payload = ResizeArray<byte>()
        fill payload
        m.Add id
        leb m (int64 payload.Count)
        m.AddRange payload
    let wasm (sections: (byte * (ResizeArray<byte> -> unit)) list) =
        let m = ResizeArray<byte>()
        m.AddRange [| 0uy; 97uy; 115uy; 109uy; 1uy; 0uy; 0uy; 0uy |]
        for id, fill in sections do section m id fill
        m.ToArray()
    let vector count (each: ResizeArray<byte> -> int -> unit) (b: ResizeArray<byte>) =
        leb b (int64 count)
        for i in 0 .. count - 1 do each b i
    let voidType = 1uy, vector 1 (fun b _ -> b.AddRange [| 0x60uy; 0uy; 0uy |])
    let accepted name bytes =
        match WasmEngine.Validation.validate bytes with
        | Ok _ -> ()
        | Error message -> failwithf "%s: expected acceptance, got %s" name message
    let checkedOnly name bytes =
        if not (WasmEngine.Validation.isValidBinary bytes) then failwithf "%s: expected a valid binary" name
    let rejectedWith name (fragment: string) bytes =
        match WasmEngine.Validation.validate bytes with
        | Error message when message.Contains fragment -> ()
        | Error message -> failwithf "%s: rejected for another reason: %s" name message
        | Ok _ -> failwithf "%s: expected rejection (%s)" name fragment
        if WasmEngine.Validation.isValidBinary bytes then failwithf "%s: WebAssembly.validate accepts it" name
    let boundary name (make: int -> byte[]) limit fragment full =
        if full then accepted (name + " at the limit") (make limit) else checkedOnly (name + " at the limit") (make limit)
        rejectedWith (name + " past the limit") fragment (make (limit + 1))
        printfn "PASS admission %s limit %d" name limit
    // Types: 1,000,000.
    boundary "types" (fun n -> wasm [ 1uy, vector n (fun b _ -> b.AddRange [| 0x60uy; 0uy; 0uy |]) ])
        1000000 "type count" true
    // Functions: 1,000,000 defined functions (their bodies are decoded too).
    boundary "functions" (fun n ->
        wasm [ voidType
               3uy, vector n (fun b _ -> b.Add 0uy)
               10uy, vector (min n 1000000) (fun b _ -> b.AddRange [| 2uy; 0uy; 0x0buy |]) ])
        1000000 "function count" false
    // Imports: 1,000,000.
    boundary "imports" (fun n ->
        wasm [ voidType
               2uy, vector n (fun b _ -> b.AddRange [| 1uy; 0x61uy; 1uy; 0x62uy; 0uy; 0uy |]) ])
        1000000 "import count" false
    // Exports: 1,000,000 distinct names of one function.
    boundary "exports" (fun n ->
        wasm [ voidType
               3uy, vector 1 (fun b _ -> b.Add 0uy)
               7uy, vector n (fun b i ->
                   let name = Text.Encoding.ASCII.GetBytes(string i)
                   leb b (int64 name.Length)
                   b.AddRange name
                   b.AddRange [| 0uy; 0uy |])
               10uy, vector 1 (fun b _ -> b.AddRange [| 2uy; 0uy; 0x0buy |]) ])
        1000000 "export count" false
    // Globals: 1,000,000 immutable i32 globals.
    boundary "globals" (fun n -> wasm [ 6uy, vector n (fun b _ -> b.AddRange [| 0x7fuy; 0uy; 0x41uy; 0uy; 0x0buy |]) ])
        1000000 "global count" true
    // Data segments: 100,000.
    boundary "data segments" (fun n ->
        wasm [ 5uy, vector 1 (fun b _ -> b.AddRange [| 0uy; 1uy |])
               11uy, vector n (fun b _ -> b.AddRange [| 0uy; 0x41uy; 0uy; 0x0buy; 0uy |]) ])
        100000 "data segment count" true
    // Table: 10,000,000 entries.
    boundary "table size" (fun n ->
        wasm [ 4uy, vector 1 (fun b _ -> b.AddRange [| 0x70uy; 0uy |]; leb b (int64 n)) ])
        10000000 "count exceeds limit" true
    // Memory: 65,536 pages (4 GiB), as minimum and as maximum.
    boundary "memory maximum" (fun n ->
        wasm [ 5uy, vector 1 (fun b _ -> b.AddRange [| 1uy; 0uy |]; leb b (int64 n)) ])
        65536 "count exceeds limit" true
    boundary "memory minimum" (fun n ->
        wasm [ 5uy, vector 1 (fun b _ -> b.Add 0uy; leb b (int64 n)) ])
        65536 "count exceeds limit" true
    // Parameters and results: 1,000 each; more than one result is this
    // engine's own limit (no multi-value).
    boundary "parameters" (fun n ->
        wasm [ 1uy, vector 1 (fun b _ -> b.Add 0x60uy; vector n (fun b _ -> b.Add 0x7fuy) b; b.Add 0uy) ])
        1000 "parameter count" true
    rejectedWith "two results" "multi-value"
        (wasm [ 1uy, vector 1 (fun b _ -> b.AddRange [| 0x60uy; 0uy; 2uy; 0x7fuy; 0x7fuy |]) ])
    rejectedWith "1001 results" "result count"
        (wasm [ 1uy, vector 1 (fun b _ -> b.AddRange [| 0x60uy; 0uy |]; vector 1001 (fun b _ -> b.Add 0x7fuy) b) ])
    printfn "PASS admission results (one; more is multi-value, unsupported)"
    // Function body: 7,654,321 bytes including the local declarations.
    boundary "function body size" (fun size ->
        wasm [ voidType
               3uy, vector 1 (fun b _ -> b.Add 0uy)
               10uy, vector 1 (fun b _ ->
                   leb b (int64 size)
                   b.Add 0uy
                   for _ in 1 .. size - 2 do b.Add 0x01uy
                   b.Add 0x0buy) ])
        7654321 "function body size" false
    // Locals: 50,000 including the parameters; the last one is used.
    let localsModule n =
        { emptyModule with
            Types = [ { Params = [ I32 ]; Results = [ I32 ] } ]
            Functions = [ 0 ]
            Code = [ { TypeIdx = 0; Locals = [ { Count = n - 1; Type = I64 } ]
                       Body = [ LocalGet 0; I64ExtendI32S; LocalSet (n - 1); LocalGet (n - 1); I32WrapI64 ] } ]
            Exports = [ { Name = "f"; Desc = ExportFunc 0 } ] }
        |> WasmEngine.Gen.generate
    boundary "locals" localsModule 50000 "locals" true
    for tier in [ "baseline"; "cps" ] do
        withTier tier (fun () ->
            use compiled = new WasmCompile.CompiledModule(validatedOrFail "50,000 locals" (localsModule 50000))
            use instance = compiled.Instantiate()
            assertEqual (tier + " 50,000 locals: the last local holds its value") 1234L (instance.Invoke(0, [| 1234L |])))
    printfn "PASS admission 50,000 locals run (baseline|cps)"

    // A call with 1,000 arguments, and one with 1,000 parameters in between.
    let wide =
        { emptyModule with
            Types = [ { Params = List.replicate 1000 I32; Results = [ I32 ] }; { Params = []; Results = [ I32 ] } ]
            Functions = [ 0; 1 ]
            Code = [ { TypeIdx = 0; Locals = []; Body = [ LocalGet 999; LocalGet 0; I32Sub ] }
                     { TypeIdx = 1; Locals = []; Body = [ for i in 0 .. 999 -> I32Const (i * 3) ] @ [ Call 0 ] } ]
            Exports = [ { Name = "run"; Desc = ExportFunc 1 } ] }
        |> WasmEngine.Gen.generate
    for tier in [ "baseline"; "cps" ] do
        withTier tier (fun () ->
            use compiled = new WasmCompile.CompiledModule(validatedOrFail "1,000 parameters" wide)
            use instance = compiled.Instantiate()
            assertEqual (tier + " 1,000 arguments arrive in order") 2997L (instance.Invoke(1, [||])))
    printfn "PASS admission 1,000-parameter call (baseline|cps)"

    // Control nesting: this engine's limit, 10,000 open constructs.
    let nested n = wasm [ voidType
                          3uy, vector 1 (fun b _ -> b.Add 0uy)
                          10uy, vector 1 (fun b _ ->
                              let body = ResizeArray<byte>()
                              body.Add 0uy
                              for _ in 1 .. n do body.AddRange [| 2uy; 0x40uy |]
                              for _ in 1 .. n do body.Add 0x0buy
                              body.Add 0x0buy
                              leb b (int64 body.Count)
                              b.AddRange body) ]
    boundary "control nesting" nested 10000 "control nesting" true

    // Memory up to 4 GiB: a private memory that grows to 65,536 pages and is
    // read and written in its last bytes; the byte after them traps.
    let bigMemory =
        { emptyModule with
            Types = [ { Params = [ I32 ]; Results = [ I32 ] }; { Params = [ I32; I32 ]; Results = [ I32 ] } ]
            Functions = [ 0; 1; 0; 0 ]
            Memories = [ { Min = 1; Max = None } ]
            Code = [ { TypeIdx = 0; Locals = []; Body = [ LocalGet 0; MemoryGrow ] }
                     { TypeIdx = 1; Locals = []; Body = [ LocalGet 0; LocalGet 1; I32Store { Align = 2; Offset = 0 }; I32Const 0 ] }
                     { TypeIdx = 0; Locals = []; Body = [ LocalGet 0; I32Load { Align = 2; Offset = 0 } ] }
                     { TypeIdx = 0; Locals = []; Body = [ MemorySize ] } ]
            Exports = [ { Name = "grow"; Desc = ExportFunc 0 }; { Name = "store"; Desc = ExportFunc 1 }
                        { Name = "load"; Desc = ExportFunc 2 }; { Name = "size"; Desc = ExportFunc 3 } ] }
        |> WasmEngine.Gen.generate
    for tier in [ "baseline"; "cps" ] do
        withTier tier (fun () ->
            use compiled = new WasmCompile.CompiledModule(validatedOrFail "4 GiB memory" bigMemory)
            assertEqual (tier + " no maximum reserves 4 GiB") (65536L * 65536L) compiled.OwnedMemoryBytes
            use instance = compiled.Instantiate()
            assertEqual (tier + " grow to 65,536 pages") 1L (instance.Invoke(0, [| 65535L |]))
            assertEqual (tier + " memory.size is 65,536 (reported as i32)") 65536L (instance.Invoke(3, [| 0L |]))
            assertEqual (tier + " grow past 4 GiB fails") -1L (instance.Invoke(0, [| 1L |]))
            let last = int64 (int32 0xFFFFFFFCu)
            instance.Invoke(1, [| last; 0x5A5A1234L |]) |> ignore
            assertEqual (tier + " last word of 4 GiB") 0x5A5A1234L (instance.Invoke(2, [| last |]))
            instance.Invoke(1, [| 0x80000000L |> int32 |> int64; 77L |]) |> ignore
            assertEqual (tier + " word at 2 GiB") 77L (instance.Invoke(2, [| 0x80000000L |> int32 |> int64 |]))
            assertTrap (tier + " a word over the 4 GiB end traps") WasmCompile.Trap.OutOfBounds (fun () ->
                instance.Invoke(2, [| int64 (int32 0xFFFFFFFDu) |]) |> ignore))
    printfn "PASS admission 4 GiB private memory (baseline|cps)"

    // Recursion as deep as the stack allows: f(n) = n = 0 ? 0 : f(n - 1) + 1.
    let recursive =
        { emptyModule with
            Types = [ { Params = [ I32 ]; Results = [ I32 ] } ]
            Functions = [ 0 ]
            Code = [ { TypeIdx = 0; Locals = []
                       Body = [ LocalGet 0; I32Eqz
                                If(BlockVal I32, [ I32Const 0 ],
                                   [ LocalGet 0; I32Const 1; I32Sub; Call 0; I32Const 1; I32Add ]) ] } ]
            Exports = [ { Name = "f"; Desc = ExportFunc 0 } ] }
        |> WasmEngine.Gen.generate
    let onThread (stackBytes: int) (work: unit -> unit) =
        let failure = ref null
        let thread = Threading.Thread((fun () ->
            try work () with ex -> failure.Value <- Runtime.ExceptionServices.ExceptionDispatchInfo.Capture ex), stackBytes)
        thread.Start()
        thread.Join()
        if not (isNull failure.Value) then failure.Value.Throw()
    for tier in [ "baseline"; "cps" ] do
        withTier tier (fun () ->
            use page = new WasmCompile.CompiledModule(validatedOrFail "recursion" recursive, WasmCompile.EntryPolicy.Page)
            use bounded = new WasmCompile.CompiledModule(validatedOrFail "recursion" recursive)
            for stackBytes in [ 256 * 1024 * 1024; 16 * 1024 * 1024 ] do
                onThread stackBytes (fun () ->
                    use instance = page.Instantiate()
                    if stackBytes > 16 * 1024 * 1024 then
                        assertEqual (tier + " page entry recurses 100,000 deep") 100000L (instance.Invoke(0, [| 100000L |]))
                    else
                        assertEqual (tier + " page entry recurses 10,000 deep on a 16 MiB stack") 10000L (instance.Invoke(0, [| 10000L |]))
                    // Far deeper than any stack: a clean CallDepth trap, never a fault.
                    assertTrap (tier + " unbounded recursion traps") WasmCompile.Trap.CallDepth (fun () ->
                        instance.Invoke(0, [| 100000000L |]) |> ignore)
                    assertEqual (tier + " instance recovers after the depth trap") 5L (instance.Invoke(0, [| 5L |])))
            use instance = bounded.Instantiate()
            assertTrap (tier + " the bounded policy keeps 32 frames") WasmCompile.Trap.CallDepth (fun () ->
                instance.Invoke(0, [| 32L |]) |> ignore))
    printfn "PASS admission call depth from the stack (baseline|cps; 256 and 16 MiB stacks)"

    // A page entry has no fuel bound: a loop of 10,000,000 iterations ends.
    let counting =
        { emptyModule with
            Types = [ { Params = [ I32 ]; Results = [ I32 ] } ]
            Functions = [ 0 ]
            Code = [ { TypeIdx = 0; Locals = [ { Count = 1; Type = I32 } ]
                       Body = [ Loop(BlockEmpty, [ LocalGet 1; I32Const 1; I32Add; LocalTee 1; LocalGet 0; I32LtS; BrIf 0 ])
                                LocalGet 1 ] } ]
            Exports = [ { Name = "count"; Desc = ExportFunc 0 } ] }
        |> WasmEngine.Gen.generate
    for tier in [ "baseline"; "cps" ] do
        withTier tier (fun () ->
            use page = new WasmCompile.CompiledModule(validatedOrFail "counting" counting, WasmCompile.EntryPolicy.Page)
            use instance = page.Instantiate()
            assertEqual (tier + " 10,000,000 iterations under the page policy") 10000000L (instance.Invoke(0, [| 10000000L |])))
    printfn "PASS admission page entry without fuel bound (baseline|cps)"

    // A large module: 3,000 functions, each calling the next.
    let chainLength = 3000
    let chain =
        { emptyModule with
            Types = [ { Params = [ I32 ]; Results = [ I32 ] } ]
            Functions = List.replicate chainLength 0
            Code = [ for i in 0 .. chainLength - 1 ->
                        { TypeIdx = 0; Locals = []
                          Body = if i = chainLength - 1 then [ LocalGet 0 ]
                                 else [ LocalGet 0; I32Const (i % 7); I32Add; Call (i + 1) ] } ]
            Exports = [ { Name = "run"; Desc = ExportFunc 0 } ] }
        |> WasmEngine.Gen.generate
    let expectedChain = int64 (Seq.sum (seq { for i in 0 .. chainLength - 2 -> i % 7 }))
    for tier in [ "baseline"; "cps" ] do
        withTier tier (fun () ->
            use page = new WasmCompile.CompiledModule(validatedOrFail "3,000 functions" chain, WasmCompile.EntryPolicy.Page)
            onThread (256 * 1024 * 1024) (fun () ->
                use instance = page.Instantiate()
                assertEqual (tier + " 3,000-function chain") expectedChain (instance.Invoke(0, [| 0L |]))))
    printfn "PASS admission 3,000-function module (baseline|cps)"

    // The MVP numeric opcodes the page path did not admit before, checked
    // against .NET on both tiers. Float results leave as their bits.
    let f64Bits (x: float) = BitConverter.DoubleToInt64Bits x
    let f32Bits (x: float32) = int64 (BitConverter.SingleToInt32Bits x)
    let unaryF64 (op: Instr) = [ LocalGet 0; F64ReinterpretI64; op; I64ReinterpretF64 ]
    let unaryF32 (op: Instr) = [ LocalGet 0; I32WrapI64; F32ReinterpretI32; op; I32ReinterpretF32; I64ExtendI32U ]
    let binaryF64 (op: Instr) = [ LocalGet 0; F64ReinterpretI64; LocalGet 1; F64ReinterpretI64; op; I64ReinterpretF64 ]
    let binaryF32 (op: Instr) =
        [ LocalGet 0; I32WrapI64; F32ReinterpretI32; LocalGet 1; I32WrapI64; F32ReinterpretI32; op
          I32ReinterpretF32; I64ExtendI32U ]
    let cases : (string * Instr list * (int64 * int64) * int64) list =
        let u32 (bits: int64) = bits &&& 0xFFFFFFFFL
        [ "f64.sqrt", unaryF64 F64Sqrt, (f64Bits 2.0, 0L), f64Bits (sqrt 2.0)
          "f64.ceil", unaryF64 F64Ceil, (f64Bits -1.5, 0L), f64Bits -1.0
          "f64.floor", unaryF64 F64Floor, (f64Bits -1.5, 0L), f64Bits -2.0
          "f64.trunc", unaryF64 F64Trunc, (f64Bits -1.7, 0L), f64Bits -1.0
          "f64.nearest (ties to even)", unaryF64 F64Nearest, (f64Bits 2.5, 0L), f64Bits 2.0
          "f64.min (-0, +0)", binaryF64 F64Min, (f64Bits 0.0, f64Bits -0.0), f64Bits -0.0
          "f64.max", binaryF64 F64Max, (f64Bits 3.0, f64Bits 7.5), f64Bits 7.5
          "f64.copysign", binaryF64 F64Copysign, (f64Bits 3.0, f64Bits -1.0), f64Bits -3.0
          "f32.sqrt", unaryF32 F32Sqrt, (f32Bits 9.0f, 0L), u32 (f32Bits 3.0f)
          "f32.neg", unaryF32 F32Neg, (f32Bits 1.5f, 0L), u32 (f32Bits -1.5f)
          "f32.ceil", unaryF32 F32Ceil, (f32Bits 1.25f, 0L), u32 (f32Bits 2.0f)
          "f32.trunc", unaryF32 F32Trunc, (f32Bits -2.75f, 0L), u32 (f32Bits -2.0f)
          "f32.nearest (ties to even)", unaryF32 F32Nearest, (f32Bits 3.5f, 0L), u32 (f32Bits 4.0f)
          "f32.min", binaryF32 F32Min, (f32Bits 2.0f, f32Bits -4.0f), u32 (f32Bits -4.0f)
          "f32.max", binaryF32 F32Max, (f32Bits 2.0f, f32Bits -4.0f), u32 (f32Bits 2.0f)
          "f32.copysign", binaryF32 F32Copysign, (f32Bits 2.0f, f32Bits -0.0f), u32 (f32Bits -2.0f)
          "f32.ne", [ LocalGet 0; I32WrapI64; F32ReinterpretI32; LocalGet 1; I32WrapI64; F32ReinterpretI32; F32Ne; I64ExtendI32U ],
              (f32Bits 1.0f, f32Bits 2.0f), 1L
          "f32.le", [ LocalGet 0; I32WrapI64; F32ReinterpretI32; LocalGet 1; I32WrapI64; F32ReinterpretI32; F32Le; I64ExtendI32U ],
              (f32Bits 2.0f, f32Bits 2.0f), 1L
          "f64.gt", [ LocalGet 0; F64ReinterpretI64; LocalGet 1; F64ReinterpretI64; F64Gt; I64ExtendI32U ],
              (f64Bits 1.0, f64Bits 2.0), 0L
          "f64.le", [ LocalGet 0; F64ReinterpretI64; LocalGet 1; F64ReinterpretI64; F64Le; I64ExtendI32U ],
              (f64Bits 1.0, f64Bits 2.0), 1L
          "i64.trunc_f64_s", [ LocalGet 0; F64ReinterpretI64; I64TruncF64S ], (f64Bits -12345678901.9, 0L), -12345678901L
          "i64.trunc_f64_u", [ LocalGet 0; F64ReinterpretI64; I64TruncF64U ], (f64Bits 1.8446744073709550e19, 0L), int64 (uint64 1.8446744073709550e19)
          "i64.trunc_f32_s", [ LocalGet 0; I32WrapI64; F32ReinterpretI32; I64TruncF32S ], (f32Bits -3.9f, 0L), -3L
          "i64.trunc_f32_u", [ LocalGet 0; I32WrapI64; F32ReinterpretI32; I64TruncF32U ], (f32Bits 4294967296.0f, 0L), 4294967296L
          "f64.convert_i64_s", [ LocalGet 0; F64ConvertI64S; I64ReinterpretF64 ], (-9007199254740993L, 0L), f64Bits (float -9007199254740993L)
          "f32.convert_i64_s", [ LocalGet 0; F32ConvertI64S; I32ReinterpretF32; I64ExtendI32U ], (-3L, 0L), u32 (f32Bits -3.0f)
          "f32.convert_i64_u", [ LocalGet 0; F32ConvertI64U; I32ReinterpretF32; I64ExtendI32U ], (-1L, 0L), u32 (f32Bits 1.8446744e19f)
          "f32.demote_f64", [ LocalGet 0; F64ReinterpretI64; F32DemoteF64; I32ReinterpretF32; I64ExtendI32U ],
              (f64Bits 0.1, 0L), u32 (f32Bits (float32 0.1))
          "f64.promote_f32", [ LocalGet 0; I32WrapI64; F32ReinterpretI32; F64PromoteF32; I64ReinterpretF64 ],
              (f32Bits 0.1f, 0L), f64Bits (float 0.1f) ]
    let opsModule =
        { emptyModule with
            Types = [ { Params = [ I64; I64 ]; Results = [ I64 ] } ]
            Functions = List.replicate cases.Length 0
            Code = [ for _, body, _, _ in cases -> { TypeIdx = 0; Locals = []; Body = body } ]
            Exports = [ for i, (name, _, _, _) in List.indexed cases -> { Name = name; Desc = ExportFunc i } ] }
        |> WasmEngine.Gen.generate
    for tier in [ "baseline"; "cps" ] do
        withTier tier (fun () ->
            use compiled = new WasmCompile.CompiledModule(validatedOrFail "MVP numeric opcodes" opsModule)
            use instance = compiled.Instantiate()
            for i, (name, _, (a, b), expected) in List.indexed cases do
                assertEqual (tier + " " + name) expected (instance.Invoke(i, [| a; b |]))
            let index name = cases |> List.findIndex (fun (n, _, _, _) -> n = name)
            let traps name operand expected =
                assertTrap (sprintf "%s %s traps on %x" tier name operand) expected (fun () ->
                    instance.Invoke(index name, [| operand; 0L |]) |> ignore)
            traps "i64.trunc_f64_s" (f64Bits nan) WasmCompile.Trap.InvalidConversion
            traps "i64.trunc_f64_s" (f64Bits 9223372036854775808.0) WasmCompile.Trap.IntegerOverflow
            assertEqual (tier + " i64.trunc_f64_s of -2^63") Int64.MinValue
                (instance.Invoke(index "i64.trunc_f64_s", [| f64Bits -9223372036854775808.0; 0L |]))
            traps "i64.trunc_f64_u" (f64Bits 18446744073709551616.0) WasmCompile.Trap.IntegerOverflow
            traps "i64.trunc_f64_u" (f64Bits -1.0) WasmCompile.Trap.IntegerOverflow
            assertEqual (tier + " i64.trunc_f64_u of -0.9") 0L (instance.Invoke(index "i64.trunc_f64_u", [| f64Bits -0.9; 0L |]))
            assertEqual (tier + " i64.trunc_f64_u of 2^63") Int64.MinValue
                (instance.Invoke(index "i64.trunc_f64_u", [| f64Bits 9223372036854775808.0; 0L |]))
            traps "i64.trunc_f32_s" (f32Bits nanf) WasmCompile.Trap.InvalidConversion
            traps "i64.trunc_f32_u" (f32Bits -1.0f) WasmCompile.Trap.IntegerOverflow
            assertEqual (tier + " f32.convert_i64_u of 2^63 + 1") (f32Bits 9.223372e18f &&& 0xFFFFFFFFL)
                (instance.Invoke(index "f32.convert_i64_u", [| Int64.MinValue + 1L; 0L |])))
    printfn "PASS admission MVP numeric opcodes (%d cases, baseline|cps)" cases.Length

let testExecution() =
    let i32 = 0x7fuy
    let i64 = 0x7euy
    // The add fixture is also a fixed, independently encoded binary.
    let add = Convert.FromHexString("0061736d0100000001070160027f7f017f030201000707010361646400000a09010700200020016a0b")
    let directCall =
        binary [ ([i32; i32], [i32]) ] [0; 0] false "call_sub" 1
            [ [0x20uy; 0uy; 0x20uy; 1uy; 0x6buy]
              [0x20uy; 0uy; 0x20uy; 1uy; 0x10uy; 0uy] ]
    let add64 =
        binary [ ([i64; i64], [i64]) ] [0] false "add64" 0
            [ [0x20uy; 0uy; 0x20uy; 1uy; 0x7cuy] ]
    // Store at address 16 and load the same aligned 32-bit word. The address
    // is safely within the single declared 64 KiB page.
    let memory =
        binary [ ([i32], [i32]) ] [0] true "roundtrip" 0
            [ [0x41uy; 16uy; 0x20uy; 0uy; 0x36uy; 2uy; 0uy
               0x41uy; 16uy; 0x28uy; 2uy; 0uy] ]
    // The loaded value must be captured before the later store to that address.
    let loadBeforeStore =
        binary [ ([], [i32]) ] [0] true "load_before_store" 0
            [ [0x41uy; 16uy; 0x28uy; 2uy; 0uy
               0x41uy; 16uy; 0x41uy; 42uy; 0x36uy; 2uy; 0uy] ]
    let noElse =
        binary [ ([i32], [i32]) ] [0] false "no_else" 0
            [ [0x20uy; 0uy; 0x04uy; 0x40uy; 0x41uy; 19uy; 0x0fuy; 0x0buy
               0x41uy; 23uy] ]
    let parsedNoElse = WasmEngine.Parser.parse noElse
    assertEqual "if without else AST"
        [LocalGet 0; If(BlockEmpty, [I32Const 19; Return], []); I32Const 23]
        parsedNoElse.Code.Head.Body

    let validated name bytes =
        match WasmEngine.Validation.validate bytes with
        | Ok module' -> module'
        | Error message -> failwithf "%s: validation failed: %s" name message
    let rejected name bytes =
        match WasmEngine.Validation.validate bytes with
        | Error _ -> printfn "PASS %s rejected" name
        | Ok _ -> failwithf "%s: expected validation failure" name
    let checkBinary = WasmEngine.Validation.isValidBinary
    let validationFixture ops = binary [([], [])] [0] false "f" 0 [ops]
    let largePrefix = List.replicate 70000 0x01uy
    let largeValid = validationFixture largePrefix
    assertEqual "decoder-sized body checked" true (checkBinary largeValid)
    assertEqual "a 70,000-byte body is admitted to the native compiler" true
        (Result.isOk (WasmEngine.Validation.validate largeValid))
    assertEqual "large unreachable tail still checks types" false
        (checkBinary (validationFixture (largePrefix @ [0x00uy; 0x42uy; 0uy; 0x45uy; 0x1auy])))
    assertEqual "large unreachable tail still checks opcodes" false
        (checkBinary (validationFixture (largePrefix @ [0x00uy; 0xffuy])))
    let nested n = List.concat (List.replicate n [0x02uy; 0x40uy]) @ List.replicate n 0x0buy
    assertEqual "bounded iterative control validation" true (checkBinary (validationFixture (nested 200)))
    assertEqual "deep control nesting admitted" true (checkBinary (validationFixture (nested 4096)))
    assertEqual "excessive control nesting rejected" false (checkBinary (validationFixture (nested 10001)))
    let bigMemory = Convert.FromHexString("0061736d01000000050701018002808002")
    assertEqual "large memory declaration checked without allocation" true (checkBinary bigMemory)
    assertEqual "a 256-page memory with a 32768-page maximum is admitted" true
        (Result.isOk (WasmEngine.Validation.validate bigMemory))
    let rejectsArgument name action =
        let rejected =
            try
                action()
                false
            with :? ArgumentException -> true
        assertEqual name true rejected

    let compile name bytes = new WasmCompile.CompiledModule(validated name bytes)
    use addModule = compile "add" add
    use nativeAdd = addModule.Instantiate()
    assertEqual "validated native add" 42L (nativeAdd.Invoke(0, [|20; 22|]))
    assertEqual "validated signed overflow" (int64 Int32.MinValue) (nativeAdd.Invoke(0, [|int64 Int32.MaxValue; 1L|]))
    assertEqual "validated signed underflow" (int64 Int32.MaxValue) (nativeAdd.Invoke(0, [|int64 Int32.MinValue; -1L|]))
    rejectsArgument "validated bad export" (fun () -> nativeAdd.Invoke(1, [|20; 22|]) |> ignore)
    rejectsArgument "validated bad arity" (fun () -> nativeAdd.Invoke(0, [|20|]) |> ignore)
    let manyArgs exportIndex =
        binary [(List.replicate 33 i32,[i32]); ([],[i32])] [0;1] false "f" exportIndex
            [[32uy;32uy;32uy;0uy;107uy]; [for i in 1..33 do yield! [65uy;byte i]] @ [16uy;0uy]]
    use manyModule = compile "33 native parameters" (manyArgs 1)
    use many = manyModule.Instantiate()
    assertEqual "native argument order beyond JS packet limit" 32L (many.Invoke(1,[||]))
    rejected "host call wider than JS packet" (manyArgs 0)
    // Exercise the top parameter-mask bit, and pass a noncanonical NaN
    // payload as raw bits (never via a numeric conversion on the host).
    let f64Tail = binary [(List.replicate 15 i32 @ [0x7cuy], [i32])] [0] false "last" 0
                        [[32uy;15uy;189uy;167uy]]
    use tailModule = compile "mixed host signature" f64Tail
    use tail = tailModule.Instantiate()
    assertEqual "last host parameter is f64" (1u <<< 15) (tail.CallableSignature(0)).F64ParameterMask
    let tailArgs = Array.zeroCreate<int64> 16
    tailArgs.[15] <- 0xfff81234deadbeefUL |> int64
    assertEqual "raw NaN payload reaches Wasm" (int64 (int32 0xdeadbeefu)) (tail.Invoke(0, tailArgs))
    // Mixed all-MVP-type boundary test: f32/f64/i64 import & export params and results + 26 params.
    let mixedBoundary =
        { emptyModule with
            Types =
                [ { Params = [ I32; F32; F64; I64 ]; Results = [ F32 ] }
                  { Params = [ F32; F64; I64 ]; Results = [ F64 ] }
                  { Params = List.replicate 25 I32 @ [ F32 ]; Results = [ F32 ] } ]
            Imports = [ { Module = "e"; Name = "mix"; Desc = ImportFunc 0 } ]
            Functions = [ 1; 2 ]
            Code =
                [ { TypeIdx = 1; Locals = []
                    Body = [ I32Const 7; LocalGet 0; LocalGet 1; LocalGet 2; Call 0; F64PromoteF32 ] }
                  { TypeIdx = 2; Locals = []
                    Body = [ LocalGet 25 ] } ]
            Exports = [ { Name = "callMix"; Desc = ExportFunc 1 }; { Name = "wide26"; Desc = ExportFunc 2 } ] }
        |> WasmEngine.Gen.generate
    use mixedBoundaryModule = compile "all MVP boundary types" mixedBoundary
    let mutable sawMix = false
    use mixedBoundaryInstance = mixedBoundaryModule.Instantiate(fun _ args ->
        sawMix <-
            int32 args.[0] = 7
            && BitConverter.Int32BitsToSingle(int32 args.[1]) = 1.5f
            && BitConverter.Int64BitsToDouble(args.[2]) = 2.25
            && args.[3] = 1234567890123L
        int64 (uint32 (BitConverter.SingleToInt32Bits 3.25f)))
    let f32bits = BitConverter.SingleToInt32Bits 1.5f |> uint32 |> int64
    let f64bits = BitConverter.DoubleToInt64Bits 2.25
    let mixRes = mixedBoundaryInstance.Invoke(1, [| f32bits; f64bits; 1234567890123L |])
    assertEqual "all-type import args received" true sawMix
    assertEqual "f64 export result from promoted f32 import" (BitConverter.DoubleToInt64Bits 3.25) mixRes
    let wide26Args = Array.zeroCreate<int64> 26
    wide26Args.[25] <- int64 (uint32 (BitConverter.SingleToInt32Bits 6.5f))
    assertEqual "26-param f32 return" (int64 (uint32 (BitConverter.SingleToInt32Bits 6.5f)))
        (mixedBoundaryInstance.Invoke(2, wide26Args))
    // The exported caller precedes its private callee. Return only the high
    // word so narrowing either side of the internal link is observable.
    let wideForward =
        binary [([i32],[i32]); ([i64],[i64])] [0;1] false "hi" 0
            [[0x20uy;0uy;0xaduy;0x42uy;32uy;0x86uy;0x10uy;1uy;0x42uy;32uy;0x88uy;0xa7uy]
             [0x20uy;0uy;0x42uy;1uy;0x7cuy]]
    use wideLinkModule = compile "forward i64 call" wideForward
    use wideLink = wideLinkModule.Instantiate()
    (wideLinkModule :> IDisposable).Dispose()
    assertEqual "forward link retains wide values and code after module release"
        (int64 Int32.MinValue) (wideLink.Invoke(0,[|int64 Int32.MinValue|]))
    // f(x) = imported h(x) + x. A nested invocation must preserve the outer x and
    // share its depth budget, even when h dispatches into a different instance.
    let importBytes = Convert.FromHexString("0061736d0100000001060160017f017f02070101650168000003020100070501016600010a0b0109002000100020006a0b")
    use importModule = compile "reentrant native function import" importBytes
    let mutable again : int32 -> int64 = int64
    use firstImport = importModule.Instantiate(fun i args ->
        assertEqual "callback ordinal" 0 i
        if args.[0] = 0L then 42L else again (int args.[0] - 1))
    use secondImport = importModule.Instantiate(fun _ args -> firstImport.Invoke(1, [|int64 args.[0]|]))
    again <- fun n -> secondImport.Invoke(1,[|int64 n|])
    assertEqual "nested cross-instance arguments" 46L (firstImport.Invoke(1,[|2|]))
    let exhausted =
        try firstImport.Invoke(1,[|1000|]) |> ignore; false
        with WasmCompile.WasmTrap WasmCompile.Trap.CallDepth -> true
    assertEqual "callback recursion shares native depth limit" true exhausted
    assertEqual "callback depth trap does not poison instance" 43L (firstImport.Invoke(1,[|1|]))
    printfn "PASS checked reentrant Wasm imports"
    use callModule = compile "call_sub" directCall
    use nativeCall = callModule.Instantiate()
    let conditional body = binary [([i32], [i32])] [0] true "f" 0 [body]
    // select evaluates both operands: choosing the first cannot hide a trap in the second.
    use eagerModule = compile "select eager operands"
                        (conditional [0x41uy; 42uy; 0x41uy; 9uy; 0x20uy; 0uy; 0x6duy; 0x41uy; 1uy; 0x1buy])
    use eager = eagerModule.Instantiate()
    let eagerTrapped =
        try eager.Invoke(0, [|0|]) |> ignore; false
        with WasmCompile.WasmTrap WasmCompile.Trap.DivideByZero -> true
    assertEqual "unselected operand traps" true eagerTrapped
    assertEqual "select recovers after trap" 42L (eager.Invoke(0, [|3|]))
    rejected "select with mismatched types" (conditional [0x42uy; 1uy; 0x41uy; 2uy; 0x41uy; 0uy; 0x1buy])
    validated "unreachable select with unknown result" (conditional [0x00uy; 0x1buy]) |> ignore
    rejected "unreachable select retains concrete type" (conditional [0x00uy; 0x42uy; 2uy; 0x41uy; 0uy; 0x1buy])
    // Keep 9 below the if frame. Drop its result: the selected arm's store must still happen.
    let conditionalStore =
        conditional [0x41uy; 9uy; 0x20uy; 0uy; 0x04uy; i32; 0x02uy; i32
                     0x41uy; 0uy; 0x41uy; 31uy; 0x36uy; 2uy; 0uy; 0x41uy; 4uy; 0x0buy
                     0x05uy; 0x41uy; 7uy; 0x0buy; 0x1auy; 0x41uy; 0uy; 0x28uy; 2uy; 0uy; 0x6auy]
    use conditionalModule = compile "conditional effects" conditionalStore
    use selected = conditionalModule.Instantiate()
    assertEqual "unselected arm does not store" 9L (selected.Invoke(0, [|0|]))
    assertEqual "discarded result preserves selected store" 40L (selected.Invoke(0, [|1|]))
    assertEqual "next branch observes prior store" 40L (selected.Invoke(0, [|0|]))
    let selectedTrap =
        conditional [0x20uy; 0uy; 0x04uy; 0x40uy; 0x41uy; 0x7fuy; 0x28uy; 2uy; 0uy
                     0x1auy; 0x0buy; 0x41uy; 42uy]
    use trapModule = compile "conditional trap" selectedTrap
    use trapInstance = trapModule.Instantiate()
    let trapped =
        try
            trapInstance.Invoke(0, [|1|]) |> ignore
            false
        with WasmCompile.WasmTrap _ -> true
    assertEqual "discarded load traps in selected arm" true trapped
    assertEqual "unselected arm does not trap" 42L (trapInstance.Invoke(0, [|0|]))
    rejected "branch cannot consume outer operand" (conditional [0x41uy; 9uy; 0x20uy; 0uy; 0x04uy; 0x40uy; 0x1auy; 0x41uy; 9uy; 0x0buy])
    rejected "value conditional without else" (conditional [0x20uy; 0uy; 0x04uy; i32; 0x41uy; 1uy; 0x0buy])
    printfn "PASS validated conditional effects and traps"
    // Loop depth 0 targets its header; falling through supplies the loop's i32 result.
    let countdownBody = [3uy; i32; 32uy; 0uy; 65uy; 1uy; 107uy; 34uy; 0uy; 13uy; 0uy; 65uy; 42uy; 11uy]
    use countdownModule = compile "countdown" (conditional countdownBody)
    use countdown = countdownModule.Instantiate()
    assertEqual "last fuel unit permits loop fallthrough" 42L (countdown.Invoke(0, [|99999|]))
    let exhausted =
        try
            countdown.Invoke(0, [|100000|]) |> ignore
            false
        with WasmCompile.WasmTrap WasmCompile.Trap.FuelExhausted -> true
    assertEqual "loop budget interrupts an otherwise finite call" true exhausted
    assertEqual "fresh budget after a trap" 42L (countdown.Invoke(0, [|1|]))
    use budgetImport = importModule.Instantiate(fun _ args ->
        let values = [|int64 args.[0]|]
        countdown.Invoke(0,values) |> ignore
        int64 (countdown.Invoke(0,values)))
    let sharedFuel =
        try budgetImport.Invoke(1,[|55000|]) |> ignore; false
        with WasmCompile.WasmTrap WasmCompile.Trap.FuelExhausted -> true
    assertEqual "sibling calls from one callback share execution fuel" true sharedFuel
    assertEqual "fresh fuel on next imported call" 43L (budgetImport.Invoke(1,[|1|]))
    let twice = binary [([i32], [i32])] [0; 0] false "twice" 1
                    [countdownBody; [32uy; 0uy; 16uy; 0uy; 26uy; 32uy; 0uy; 16uy; 0uy; 15uy; 0uy]]
    use twiceModule = compile "shared fuel" twice
    use twiceInstance = twiceModule.Instantiate()
    let combinedExhausted =
        try
            twiceInstance.Invoke(1, [|60000|]) |> ignore
            false
        with WasmCompile.WasmTrap WasmCompile.Trap.FuelExhausted -> true
    assertEqual "direct calls spend one invocation budget" true combinedExhausted
    assertEqual "explicit return skips trailing trap" 42L (twiceInstance.Invoke(1, [|2|]))
    // Table index zero exits the inner block; other indices take the outer label with the same value.
    use tableModule = compile "branch table" (conditional [2uy; i32; 2uy; i32; 65uy; 40uy; 32uy; 0uy; 14uy; 1uy; 0uy; 1uy; 11uy; 65uy; 2uy; 106uy; 11uy])
    use table = tableModule.Instantiate()
    assertEqual "branch table inner value" 42L (table.Invoke(0, [|0|]))
    assertEqual "branch table nonlocal value" 40L (table.Invoke(0, [|-1|]))
    use labelModule = compile "function label" (conditional [65uy; 19uy; 12uy; 0uy; 0uy])
    use label = labelModule.Instantiate()
    assertEqual "implicit function label bypasses unreachable" 19L (label.Invoke(0, [|0|]))
    use unreachableModule = compile "unreachable arm" (conditional [32uy; 0uy; 4uy; i32; 0uy; 5uy; 65uy; 23uy; 11uy])
    use deadArm = unreachableModule.Instantiate()
    let unreachable =
        try
            deadArm.Invoke(0, [|1|]) |> ignore
            false
        with WasmCompile.WasmTrap WasmCompile.Trap.Unreachable -> true
    assertEqual "selected unreachable instruction traps" true unreachable
    assertEqual "recover after unreachable" 23L (deadArm.Invoke(0, [|0|]))
    rejected "invalid branch depth" (conditional [65uy; 1uy; 12uy; 1uy])
    rejected "branch table requires matching target signatures" (conditional [2uy; 0x40uy; 65uy; 1uy; 32uy; 0uy; 14uy; 1uy; 0uy; 1uy; 11uy; 65uy; 0uy])
    rejected "polymorphic br_if retains concrete fallthrough operand" (conditional [0uy; 13uy; 0uy; 65uy; 7uy])
    rejected "nested dead block starts with its declared inputs" (conditional [0uy; 2uy; 0x40uy; 26uy; 11uy])
    rejected "void block does not export a polymorphic stack" (conditional [2uy; 0x40uy; 0uy; 11uy; 26uy])
    printfn "PASS bounded loops and label branches"
    // The second element segment either retains the self edge or overwrites it
    // with the identity function. Only the *final* private table can be called.
    let overlappingTable finalIndex =
        Convert.FromHexString("0061736d0100000001060160017f017f030302000004040170000107050101660000090d020041000b01000041000b01" +
                              finalIndex + "0a10020900200041001100000b040020000b")
    let expectCallTrap name reason run =
        let actual =
            try run() |> ignore; None
            with WasmCompile.WasmTrap why -> Some why
        assertEqual name (Some reason) actual
    use selfTableModule = compile "indirect recursion" (overlappingTable "00")
    use selfTable = selfTableModule.Instantiate()
    expectCallTrap "indirect recursion bounded" WasmCompile.Trap.CallDepth (fun () -> selfTable.Invoke(0, [|0|]))
    use overwrittenModule = compile "overwritten indirect recursion" (overlappingTable "01")
    use overwritten = overwrittenModule.Instantiate()
    assertEqual "final table replaces the recursive edge" 19L (overwritten.Invoke(0, [|19|]))
    rejectsArgument "private table is not a host entry" (fun () -> overwritten.Invoke(1, [|19|]) |> ignore)
    // The first segment installs (i64)->void at slot zero. Only the final
    // contents of an exported table must fit the host signature boundary.
    let exposedTable tableIndex offset target =
        Convert.FromHexString(
            "0061736d01000000" + "010b0260017e0060027f7f017f" + "0303020001" +
            "040401700003" + "070501017401" + tableIndex +
            "090e020041000b01000041" + offset + "0b02" + target + "01" +
            "0a090202000b040020010b")
    rejected "invalid table export index" (exposedTable "01" "00" "01")
    use wideTableModule = compile "exposed final i64 signature" (exposedTable "00" "00" "00")
    use wideTable = wideTableModule.Instantiate()
    assertEqual "final table target accepts i64" 1u (wideTable.CallableSignature(0).I64ParameterMask)
    wideTable.Invoke(0,[|Int64.MinValue|]) |> ignore
    use publicTableModule = compile "exported final table" (exposedTable "00" "00" "01")
    use publicTable = publicTableModule.Instantiate()
    assertEqual "table descriptor" (WasmEngine.Validation.ExportDescriptor.Table "t") (publicTableModule.ExportAt(0))
    assertEqual "table logical length" 3 publicTable.TableLength
    assertEqual "final first slot" 1 (publicTable.TableFunction(0))
    assertEqual "duplicate target" 1 (publicTable.TableFunction(1))
    assertEqual "null table slot" -1 (publicTable.TableFunction(2))
    expectCallTrap "table read bounds" WasmCompile.Trap.TableBounds (fun () -> publicTable.TableFunction(3))
    let tableSignature = publicTable.CallableSignature(1)
    assertEqual "table callable signature" (2, 0u, true)
        (tableSignature.Arity, tableSignature.F64ParameterMask, tableSignature.ReturnsI32)
    assertEqual "table-only function arguments" 42L (publicTable.Invoke(1, [|19; 42|]))
    rejectsArgument "overwritten target has no host entry" (fun () -> publicTable.Invoke(0, [|0|]) |> ignore)
    use badTableModule = compile "table initializer does not fit" (exposedTable "00" "02" "01")
    expectCallTrap "table initialization bounds" WasmCompile.Trap.TableBounds (fun () ->
        use instance = badTableModule.Instantiate()
        instance.TableLength)
    printfn "PASS validated indirect-call policy"
    let childCall = [32uy;0uy;65uy;1uy;107uy;16uy;0uy]
    let recursiveBody yes no = [32uy;0uy;4uy;i32] @ yes @ [5uy] @ no @ [11uy]
    use countModule = compile "direct recursive return" (conditional (recursiveBody (childCall @ [65uy;1uy;106uy]) [65uy;0uy]))
    use count = countModule.Instantiate()
    assertEqual "32 simultaneously entered frames" 31L (count.Invoke(0,[|31|]))
    expectCallTrap "33rd frame rejected" WasmCompile.Trap.CallDepth (fun () -> count.Invoke(0,[|32|]))
    assertEqual "recursive call recovers after depth trap" 7L (count.Invoke(0,[|7|]))
    use treeModule = compile "branching recursion" (conditional (recursiveBody (childCall @ childCall @ [106uy]) [65uy;1uy]))
    use tree = treeModule.Instantiate()
    // Only 16,383 entries and 14 simultaneous frames: neither depth nor entry
    // fuel explains this trap. Function-body work is shared by both branches.
    expectCallTrap "shared call work exhausted" WasmCompile.Trap.FuelExhausted (fun () -> tree.Invoke(0,[|13|]))
    assertEqual "sibling calls neither leak depth nor reset work" 256L (tree.Invoke(0,[|8|]))
    printfn "PASS bounded recursive Wasm calls"
    let mixed =
        binary [([i64], [i64]); ([i32], [i32])] [0; 1] false "roundtrip64" 1
            [[32uy;0uy;66uy;32uy;137uy]; // rotate the high half into the low half
             [32uy;0uy;173uy;66uy;32uy;134uy;66uy;7uy;132uy;16uy;0uy;167uy]]
    use mixedModule = compile "mixed i32/i64 call" mixed
    use mixedInstance = mixedModule.Instantiate()
    for expected in [0; 7; -1; Int32.MinValue] do
        assertEqual "i64 high half survives internal call" (int64 expected) (mixedInstance.Invoke(1, [|int64 expected|]))
    let privateWide name body =
        compile name (binary [([i32], [i32])] [0] true name 0 [body])
    use bits64 = privateWide "pop64" [32uy;0uy;172uy;123uy;167uy]
    use count64 = bits64.Instantiate()
    assertEqual "i64 popcount includes high bits" 64L (count64.Invoke(0,[|-1|]))
    assertEqual "i64 popcount sign-extended minimum" 33L (count64.Invoke(0,[|int64 Int32.MinValue|]))
    rejectsArgument "private i64 cannot be invoked via JS-style entry" (fun () -> mixedInstance.Invoke(0,[|7|]) |> ignore)
    // i64.store starts four bytes before this load32_s; the low half is zero.
    use highMemory = privateWide "i64_memory"
                        [65uy;0uy;32uy;0uy;173uy;66uy;32uy;134uy;55uy;3uy;0uy
                         65uy;0uy;52uy;2uy;4uy;66uy;32uy;135uy;167uy]
    use highBytes = highMemory.Instantiate()
    assertEqual "wide store and sign-extending load preserve bit 63" -1L (highBytes.Invoke(0, [|int64 Int32.MinValue|]))
    assertEqual "positive high half does not sign-extend" 0L (highBytes.Invoke(0, [|1|]))
    // i64.min / sign_extend(arg), dropping its result cannot suppress div/0 or overflow.
    let wideMinimum = [66uy] @ List.replicate 9 128uy @ [127uy]
    use wideDiv = privateWide "i64_div" (wideMinimum @ [32uy;0uy;172uy;127uy;26uy;65uy;42uy])
    use divideWide = wideDiv.Instantiate()
    for arg, reason in [0, WasmCompile.Trap.DivideByZero; -1, WasmCompile.Trap.IntegerOverflow] do
        let actual =
            try divideWide.Invoke(0, [|int64 arg|]) |> ignore; None
            with WasmCompile.WasmTrap why -> Some why
        assertEqual "i64 division trap" (Some reason) actual
    assertEqual "i64 division recovers" 42L (divideWide.Invoke(0,[|2|]))
    rejected "i64 not an i32 block result" (conditional [2uy;i32;66uy;0uy;11uy])
    rejected "i64 value cannot index memory" (conditional [66uy;0uy;40uy;2uy;0uy])
    use add64Module = compile "public exact i64 addition" add64
    use wideAdd = add64Module.Instantiate()
    assertEqual "odd i64 above JS Number precision" 9007199254740993L (wideAdd.Invoke(0, [|9007199254740992L; 1L|]))
    assertEqual "public i64 signed wrap" Int64.MinValue (wideAdd.Invoke(0, [|Int64.MaxValue; 1L|]))
    printfn "PASS checked internal i64 execution"
    let f64Const value = 0x44uy :: (BitConverter.DoubleToInt64Bits value |> BitConverter.GetBytes |> Array.toList)
    let floatResult name expected body =
        use m = privateWide name body
        use inst = m.Instantiate()
        assertEqual name (int64 expected) (inst.Invoke(0, [|0|]))
    // Reinterpret roundtrips must preserve even a NaN's noncanonical payload.
    floatResult "float memory payload" 0x1234567
        ([65uy;0uy] @ f64Const (BitConverter.Int64BitsToDouble 0x7ff8000001234567L) @
         [57uy;0uy;1uy;65uy;1uy;43uy;0uy;0uy;189uy;167uy])
    floatResult "unsigned i64 max rounds up to two to the 64" 1
        ([66uy;127uy;186uy] @ f64Const (2. ** 64.) @ [97uy])
    for bits, expected in [0xbfc00000u,0xc0000000u; 0x80000000u,0x80000000u; 0x00000001u,0u; 0x80000001u,0xbf800000u] do
        let operand = 0x43uy :: (BitConverter.GetBytes bits |> Array.toList)
        floatResult "floor includes negative zero and subnormals" (int32 expected) (operand @ [142uy;188uy])
    floatResult "signed trunc between minimum minus one and minimum" Int32.MinValue
        (f64Const -2147483648.75 @ [170uy])
    for opcode, expected in [97uy,0; 98uy,1; 99uy,0; 102uy,0] do
        floatResult "unordered f64 comparison" expected (f64Const Double.NaN @ f64Const 0. @ [opcode])
    for value, reason in [Double.NaN, WasmCompile.Trap.InvalidConversion
                          Double.PositiveInfinity, WasmCompile.Trap.IntegerOverflow
                          -2147483649., WasmCompile.Trap.IntegerOverflow] do
        use m = privateWide "trapping f64 trunc" (f64Const value @ [170uy;26uy;65uy;42uy])
        use inst = m.Instantiate()
        let actual =
            try inst.Invoke(0, [|0|]) |> ignore; None
            with WasmCompile.WasmTrap why -> Some why
        assertEqual "dropping float-to-int result does not suppress trap" (Some reason) actual
    // The decoder converts f64 to i32, so the forced baseline emitter must
    // agree with CPS on in-range values, negative values and both trap edges.
    // This also catches an unconditional InvalidConversion path that the CPS
    // suite alone cannot see.
    let truncOutcome tier value =
        let body = f64Const value @ [170uy]
        use m = withTier tier (fun () ->
                    new WasmCompile.CompiledModule(validated "forced f64 trunc" (binary [([], [i32])] [0] false "t" 0 [body])))
        assertEqual (tier + " f64 trunc tier") tier m.CompilationTier
        use inst = m.Instantiate()
        try Ok(inst.Invoke(0, [||]))
        with WasmCompile.WasmTrap why -> Error why
    for tier in [ "baseline"; "cps" ] do
        assertEqual (tier + " f64 trunc positive") (Ok 2L) (truncOutcome tier 2.75)
        assertEqual (tier + " f64 trunc negative") (Ok -2L) (truncOutcome tier -2.75)
        assertEqual (tier + " f64 trunc lower boundary") (Ok (int64 Int32.MinValue)) (truncOutcome tier -2147483648.75)
        assertEqual (tier + " f64 trunc NaN") (Error WasmCompile.Trap.InvalidConversion) (truncOutcome tier Double.NaN)
        assertEqual (tier + " f64 trunc infinity") (Error WasmCompile.Trap.IntegerOverflow) (truncOutcome tier Double.PositiveInfinity)
        assertEqual (tier + " f64 trunc below minimum") (Error WasmCompile.Trap.IntegerOverflow) (truncOutcome tier -2147483649.0)
    use f32ExportMod = compile "f32 export result" (binary [([], [0x7duy])] [0] false "f" 0 [[67uy;0uy;0uy;0x40uy;0x40uy]])
    use f32ExportInst = f32ExportMod.Instantiate()
    assertEqual "f32 export returns exact IEEE bits" (int64 (uint32 (BitConverter.SingleToInt32Bits 3.0f))) (f32ExportInst.Invoke(0, [||]))
    rejected "short float immediate" (conditional [68uy; 0uy; 0uy])
    printfn "PASS checked internal float execution"
    let liveBytes = Convert.FromHexString("0061736d0100000001060160017f017f03020100050401010101070902016d0200016600000a1801160041012000ac4220863700004101290000422088a70b")
    use liveModule = compile "fixed exported memory" liveBytes
    use ownedLive = liveModule.Instantiate()
    assertEqual "owned exported words preserve high half" (int64 Int32.MinValue) (ownedLive.Invoke(0,[|int64 Int32.MinValue|]))
    let logicalLength = 65536
    let words = Marshal.AllocHGlobal(logicalLength * sizeof<int>)
    try
        // Model the JS raw array: untouched bytes are zero, stored bytes are Smis.
        for i = 0 to logicalLength - 1 do Marshal.WriteInt32(words, 4*i, 0)
        use borrowed = liveModule.Instantiate(words, logicalLength)
        assertEqual "borrowed wide unaligned store/load" -2147483647L (borrowed.Invoke(0,[|-2147483647|],words,logicalLength))
        let slots = [|for i in 1..8 -> Marshal.ReadInt32(words, i*4)|]
        assertEqual "Wasm stores real Smi bytes" [|1;1;1;1;9;1;1;1025|] slots
        rejectsArgument "wrong backing length" (fun () -> borrowed.Invoke(0,[|1|],words,logicalLength-1) |> ignore)
    finally Marshal.FreeHGlobal words
    printfn "PASS shared exported memory backing"
    let payload = Array.zeroCreate<byte> 70000
    payload.[69999] <- 231uy
    let largeData =
        { emptyModule with Types=[{Params=[I32]; Results=[I32]}]; Functions=[0]
                           Code=[{TypeIdx=0; Locals=[]; Body=[LocalGet 0; I32Load8U {Offset=0; Align=0}]}]
                           Memories=[{Min=2; Max=Some 2}]
                           Exports=[{Name="read"; Desc=ExportFunc 0}]
                           Data=[{MemIdx=0; Offset=[I32Const 17]; Init=payload}] }
        |> WasmEngine.Gen.generate
    use dataModule = compile "large active data" largeData
    use dataInstance = dataModule.Instantiate()
    assertEqual "active data above the compiler byte limit initializes at its declared offset"
        231L (dataInstance.Invoke(0,[|70016|]))
    let growThenSize = binary [([i32],[i32])] [0] true "grow" 0
                           [[63uy;0uy;32uy;0uy;64uy;0uy;26uy;63uy;0uy;107uy]]
    use growModule = compile "ordered memory.size and dropped memory.grow" growThenSize
    use growInstance = growModule.Instantiate()
    // Return old minus new. Delaying the first memory.size across the growth
    // or optimizing away the dropped grow would incorrectly produce zero.
    assertEqual "ordered sizes around dropped grow" -3L (growInstance.Invoke(0,[|3|]))
    // No declared maximum: the wasm32 limit (65536 pages), not a policy cap.
    assertEqual "implicit max is the wasm32 limit" -1L (growInstance.Invoke(0,[|1|]))
    rejected "reserved memory index on grow" (conditional [32uy;0uy;64uy;1uy])
    printfn "PASS bounded private Wasm growth"
    assertEqual "validated direct subtraction" 12L (nativeCall.Invoke(1, [|19; 7|]))
    assertEqual "validated direct subtraction negative" -12L (nativeCall.Invoke(1, [|7; 19|]))
    rejected "malformed binary" add.[0..add.Length - 2]
    let exchange =
        binary [([i32], [i32]); ([i32; i32], [i32])] [0; 1] true "exchange" 1
            [ [0x20uy; 0uy; 0x28uy; 2uy; 0uy] // local.get 0; i32.load
              [0x20uy; 0uy; 0x10uy; 0uy // keep the loaded value as the result
               0x41uy; 0uy; 0x20uy; 1uy; 0x36uy; 2uy; 0uy] ]
    use checkedModule = compile "checked memory" exchange
    use firstMemory = checkedModule.Instantiate()
    use secondMemory = checkedModule.Instantiate()
    assertEqual "first memory starts zeroed" 0L (firstMemory.Invoke(1, [|0; 29|]))
    assertEqual "instances own separate memory" 0L (secondMemory.Invoke(1, [|0; 7|]))
    for address in [-1; Int32.MinValue; 65533] do
        let trapped =
            try
                firstMemory.Invoke(1, [|int64 address; 99L|]) |> ignore
                false
            with WasmCompile.WasmTrap _ -> true
        assertEqual "checked memory traps across a direct call" true trapped
    assertEqual "trap skips caller store and next call recovers" 29L (firstMemory.Invoke(1, [|0; 42|]))
    assertEqual "other instance unaffected by traps" 7L (secondMemory.Invoke(1, [|0; 0|]))
    assertEqual "last complete word is readable" 0L (firstMemory.Invoke(1, [|65532; 43|]))
    (checkedModule :> IDisposable).Dispose()
    let refused =
        try
            use unexpected = checkedModule.Instantiate()
            false
        with :? ObjectDisposedException -> true
    assertEqual "disposed module refuses new instances" true refused
    (secondMemory :> IDisposable).Dispose()
    assertEqual "surviving instance keeps executable code and memory" 43L (firstMemory.Invoke(1, [|0; 44|]))
    printfn "PASS shared module independent lifetimes"
    let hugeOffset =
        binary [([i32], [i32])] [0] true "huge_offset" 0
            [ [0x20uy; 0uy; 0x28uy; 2uy; 0xffuy; 0xffuy; 0xffuy; 0xffuy; 0x0fuy] ]
    use offsetModule = compile "unsigned offset" hugeOffset
    use offsetMemory = offsetModule.Instantiate()
    let overflowTrapped =
        try
            offsetMemory.Invoke(0, [|1|]) |> ignore
            false
        with WasmCompile.WasmTrap _ -> true
    assertEqual "unsigned address plus unsigned offset cannot wrap" true overflowTrapped
    let emptyMemory =
        Convert.FromHexString("0061736d010000000105016000017f0304030000000503010000070d0301730000016c0001017700020a1a0304003f000b070041002802000b0b004100410036020041000b")
    use emptyModule = compile "zero-page memory" emptyMemory
    use zeroPages = emptyModule.Instantiate()
    assertEqual "zero-page memory.size" 0L (zeroPages.Invoke(0, [||]))
    for index in [1; 2] do
        let trapped =
            try
                zeroPages.Invoke(index, [||]) |> ignore
                false
            with WasmCompile.WasmTrap _ -> true
        assertEqual "zero-page access traps without touching native memory" true trapped
    rejected "overlong memory limits tag" (Convert.FromHexString("0061736d01000000050401800000"))
    printfn "PASS checked linear memory and trap propagation"
    // Numeric fixtures use the checked binary decoder and native entry, not
    // the instruction encoder or the unchecked compileWasmWithArgs path.
    let numericBinary opcode =
        binary [([i32; i32], [i32])] [0] false "numeric" 0
            [[0x20uy; 0uy; 0x20uy; 1uy; opcode]]
    let numericUnary opcode =
        binary [([i32], [i32])] [0] false "numeric" 0
            [[0x20uy; 0uy; opcode]]
    let binaryCases =
        [ "shl high bit", 0x74uy, -1, 1, -2
          "shl masks 33", 0x74uy, 1, 33, 2
          "shl masks 32", 0x74uy, -1, 32, -1
          "shr_s high bit", 0x75uy, Int32.MinValue, 1, -1073741824
          "shr_s masks 33", 0x75uy, Int32.MinValue, 33, -1073741824
          "shr_u high bit", 0x76uy, Int32.MinValue, 1, 1073741824
          "shr_u masks 32", 0x76uy, Int32.MinValue, 32, Int32.MinValue
          "rotl high bit", 0x77uy, Int32.MinValue ||| 1, 1, 3
          "rotl masks 33", 0x77uy, Int32.MinValue ||| 1, 33, 3
          "rotr high bit", 0x78uy, Int32.MinValue ||| 1, 1, -1073741824
          "rotr masks 32", 0x78uy, Int32.MinValue ||| 1, 32, Int32.MinValue ||| 1
          "div_s negative", 0x6duy, -7, 3, -2
          "div_u high bit", 0x6euy, Int32.MinValue, 2, 1073741824
          "div_u all bits", 0x6euy, -1, 2, Int32.MaxValue
          "rem_s negative", 0x6fuy, -7, 3, -1
          "rem_s min/-1", 0x6fuy, Int32.MinValue, -1, 0
          "rem_u all bits", 0x70uy, -1, 2, 1 ]
    for name, opcode, left, right, expected in binaryCases do
        use compiled = compile name (numericBinary opcode)
        use instance = compiled.Instantiate()
        assertEqual name (int64 expected) (instance.Invoke(0, [|int64 left; int64 right|]))
    let unaryCases =
        [ "clz zero", 0x67uy, 0, 32
          "clz high bit", 0x67uy, Int32.MinValue, 0
          "ctz zero", 0x68uy, 0, 32
          "ctz high bit", 0x68uy, Int32.MinValue, 31
          "popcnt zero", 0x69uy, 0, 0
          "popcnt all bits", 0x69uy, -1, 32
          "extend8 negative", 0xc0uy, 0x80, -128
          "extend8 positive", 0xc0uy, 0x7f, 127
          "extend16 negative", 0xc1uy, 0x8000, -32768
          "extend16 positive", 0xc1uy, 0x7fff, 32767 ]
    for name, opcode, input, expected in unaryCases do
        use compiled = compile name (numericUnary opcode)
        use instance = compiled.Instantiate()
        assertEqual name (int64 expected) (instance.Invoke(0, [|int64 input|]))
    let assertTrap name reason (action: unit -> unit) =
        let actual =
            try
                action()
                None
            with WasmCompile.WasmTrap code -> Some code
        assertEqual name (Some reason) actual
    let divisionEffects opcode =
        binary [([i32; i32], [i32])] [0; 0] true "divide_effects" 1
            [ // The first function reads memory without changing it.
              [0x41uy; 0uy; 0x28uy; 2uy; 0uy]
              // A zero dividend selects that read path. Otherwise store 19,
              // discard the division, and store 23 only if division returns.
              [0x20uy; 0uy; 0x45uy; 0x04uy; 0x40uy
               0x20uy; 0uy; 0x20uy; 1uy; 0x10uy; 0uy; 0x0fuy; 0x0buy
               0x41uy; 0uy; 0x41uy; 19uy; 0x36uy; 2uy; 0uy
               0x20uy; 0uy; 0x20uy; 1uy; opcode; 0x1auy
               0x41uy; 0uy; 0x41uy; 23uy; 0x36uy; 2uy; 0uy
               0x20uy; 0uy; 0x20uy; 1uy; 0x10uy; 0uy] ]
    for name, opcode in ["signed", 0x6duy; "unsigned", 0x6euy;
                         "signed remainder", 0x6fuy; "unsigned remainder", 0x70uy] do
        use compiled = compile (name + " dropped division effects") (divisionEffects opcode)
        use instance = compiled.Instantiate()
        assertTrap (name + " dropped zero divisor") WasmCompile.Trap.DivideByZero
            (fun () -> instance.Invoke(1, [|8; 0|]) |> ignore)
        assertEqual (name + " trap skips later store") 19L (instance.Invoke(1, [|0; 1|]))
        assertEqual (name + " recovers after trap") 23L (instance.Invoke(1, [|8; 2|]))
        if opcode = 0x6duy then
            assertTrap "dropped signed divide overflow" WasmCompile.Trap.IntegerOverflow
                (fun () -> instance.Invoke(1, [|int64 Int32.MinValue; -1L|]) |> ignore)
            assertEqual "overflow skips later store" 19L (instance.Invoke(1, [|0; 1|]))
    use overflowModule = compile "signed divide overflow" (numericBinary 0x6duy)
    use overflowInstance = overflowModule.Instantiate()
    assertTrap "signed divide minimum/-1" WasmCompile.Trap.IntegerOverflow
        (fun () -> overflowInstance.Invoke(0, [|int64 Int32.MinValue; -1L|]) |> ignore)
    assertEqual "signed divide recovers after overflow" 4L (overflowInstance.Invoke(0, [|8; 2|]))
    let signedLoad opcode storeOpcode alignment =
        binary [([i32; i32], [i32])] [0] true "signed_load" 0
            [[0x20uy; 0uy; 0x20uy; 1uy; storeOpcode; alignment; 0uy
              0x20uy; 0uy; opcode; alignment; 0uy]]
    let signedLoadOnly opcode alignment =
        binary [([i32], [i32])] [0] true "signed_load_only" 0
            [[0x20uy; 0uy; opcode; alignment; 0uy]]
    for name, loadOpcode, storeOpcode, align, lastAddress, value, expected in
        [ "load8_s last byte", 0x2cuy, 0x3auy, 0uy, 65535, 0x80, -128
          "load8_s all bits", 0x2cuy, 0x3auy, 0uy, 65535, -1, -1
          "load16_s last halfword", 0x2euy, 0x3buy, 1uy, 65534, 0x8000, -32768
          "load16_s all bits", 0x2euy, 0x3buy, 1uy, 65534, -1, -1 ] do
        use compiled = compile name (signedLoad loadOpcode storeOpcode align)
        use instance = compiled.Instantiate()
        assertEqual name (int64 expected) (instance.Invoke(0, [|int64 lastAddress; int64 value|]))
        use loadModule = compile (name + " bounds") (signedLoadOnly loadOpcode align)
        use loadInstance = loadModule.Instantiate()
        assertTrap (name + " load past end") WasmCompile.Trap.OutOfBounds
            (fun () -> loadInstance.Invoke(0, [|int64 (lastAddress + 1)|]) |> ignore)
        assertEqual (name + " recovers after bounds trap") 0L
            (loadInstance.Invoke(0, [|int64 lastAddress|]))
    printfn "PASS checked i32 numerics and signed loads"
    let unsupportedInstruction =
        binary [ ([i32; i32], [i32]) ] [0] false "unsupported" 0
            [ [0x20uy; 0uy; 0x20uy; 1uy; 0x7cuy] ] // i64.add is outside the checked i32 subset
    rejected "unsupported instruction" unsupportedInstruction
    printfn "PASS validated native execution"


    use jit = new JitCompiler(1024 * 1024)
    let runtime = WasmCompile.createRuntime 1
    // The JIT entry expects its context immediately below a heap with initialized
    // allocation bounds, even though these fixtures need no JS heap objects.
    let contextSize = Js.IR.RuntimeContextLayout.ContextSize
    let heapSize = 4096
    let context = Marshal.AllocHGlobal(contextSize + heapSize)
    try
        Marshal.Copy(Array.zeroCreate<byte> (contextSize + heapSize), 0, context, contextSize + heapSize)
        let heap = context + nativeint contextSize
        Marshal.WriteInt64(context + nativeint Js.IR.JitConvention.Context.AllocPtr, int64 heap)
        Marshal.WriteInt64(context + nativeint Js.IR.JitConvention.Context.AllocEnd, int64 (heap + nativeint heapSize))
        Marshal.WriteInt64(context + nativeint Js.IR.JitConvention.Context.HeapBase, int64 heap)
        let execute name exportIndex bytes args expected =
            assertEqual (name + " export") [name, exportIndex] (WasmCompile.getExports bytes)
            let fn = WasmCompile.compileWasmWithArgs jit bytes args (int64 runtime.MemoryPtr)
            assertEqual name expected (WasmCompile.run fn context)
            printfn "PASS %s" name
        execute "add" 0 add [20L; 22L] 42L
        execute "call_sub" 1 directCall [19L; 7L] 12L
        execute "no_else" 0 noElse [1L] 19L
        execute "no_else" 0 noElse [0L] 23L
        execute "add64" 0 add64 [0x100000002L; 40L] 0x10000002aL
        execute "roundtrip" 0 memory [0x12345678L] 0x12345678L
        assertEqual "linear memory bytes" [|0x78uy; 0x56uy; 0x34uy; 0x12uy|] runtime.Memory.[16..19]
        printfn "PASS linear memory bytes"
        execute "load_before_store" 0 loadBeforeStore [] 0x12345678L
        assertEqual "linear memory after store" [|42uy; 0uy; 0uy; 0uy|] runtime.Memory.[16..19]
    finally
        Marshal.FreeHGlobal context
        WasmCompile.freeRuntime runtime
    testAdmissionLimits()
    // Last: it forces WASM_TIER per compilation and restores the environment.
    testTierContract()

/// Run as its own process: neither the fixtures nor the assertions recurse
/// over a deep AST. Report each completed boundary before entering the next.
let private testCompilerStack depth =
    if depth <= 0 then invalidArg (nameof depth) "Expected positive fixture depth"
    let boundary name = printfn "PASS wasm compiler-stack %s depth=%d" name depth
    let malformed what = failwith ("Unexpected Wasm lowering: " + what)
    let raw body = binaryLocals [] body
    let cold bytes =
        match WasmEngine.Validation.validateCold bytes with
        | Ok m -> m
        | Error reason -> failwith reason
    let uncheckedBody bytes =
        let ast = WasmEngine.Parser.parse bytes
        let _, _, _, body = WasmEngine.ToIR.translateFunc ast 0 ast.Code.Head
        match body with HL.Return [value] -> value | _ -> malformed "unchecked function return"
    let checkedBody bytes =
        let program = WasmEngine.ToIR.translateValidatedUnit (cold bytes) 0
        let binding = function HL.Let(_, _, body) -> body | _ -> malformed "binding"
        let success = function HL.IfRawBool(_, yes, _) -> yes | _ -> malformed "entry guard"
        let after = function HL.Seq(_, next) -> next | _ -> malformed "budget debit"
        match program.Main |> binding |> binding with
        | HL.LetRec([_, _, _, guard], _) ->
            guard |> success |> binding |> success |> after |> binding |> success |> after
        | _ -> malformed "checked function unit"
    let finalValue = function
        | HL.Return [HL.Lit(HL.LInt 42L)] -> ()
        | _ -> malformed "checked fallthrough"
    let finish = [0x41uy; 42uy]

    // The alternate parser/writer has no 256-frame validation bound. Nest
    // in the else arm, distinguish the then arm, and check exact bytes.
    let nested =
        [ for _ in 1 .. depth do
              yield! [0x41uy; 1uy; 0x04uy; 0x7fuy; 0x41uy; 23uy; 0x05uy]
          yield! finish
          for _ in 1 .. depth do yield 0x0buy ]
    let nestedBytes = raw nested
    let tree = (WasmEngine.Parser.parse nestedBytes).Code.Head.Body
    let writer = Writer()
    for instr in tree do writeInstr writer instr
    assertEqual "standalone nested instruction bytes" (Array.ofList nested) (writer.ToArray())
    let mutable node = uncheckedBody nestedBytes
    for _ in 1 .. depth do
        match node with
        | HL.IfRawBool(HL.Lit(HL.LInt 1L), HL.Lit(HL.LInt 23L), no) -> node <- no
        | _ -> malformed "unchecked if arm/condition"
    assertEqual "unchecked terminal" true (match node with HL.Lit(HL.LInt 42L) -> true | _ -> false)
    boundary "standalone-roundtrip/unchecked-control"

    let assignment i = [0x41uy; byte (i % 32); 0x21uy; 0uy]
    let flat = [ for i in 0 .. depth - 1 do yield! assignment i
                 yield! finish ]
    node <- uncheckedBody (raw flat)
    for i in 0 .. depth - 1 do
        match node with
        | HL.Seq(HL.Set(_, HL.Lit(HL.LInt value)), next) when value = int64 (i % 32) -> node <- next
        | _ -> malformed "unchecked assignment order"
    assertEqual "unchecked flat terminal" true (match node with HL.Lit(HL.LInt 42L) -> true | _ -> false)
    boundary "unchecked-instruction-spine"

    let siblings =
        [ for i in 0 .. depth - 1 do
              yield! [0x02uy; 0x40uy]; yield! assignment i; yield 0x0buy
          yield! finish ]
    node <- checkedBody (raw siblings)
    for i in 0 .. depth - 1 do
        match node with
        | HL.Seq(HL.Block(HL.Seq(HL.Set(_, HL.Lit(HL.LInt v)), HL.Break(0, []))), next)
            when v = int64 (i % 32) -> node <- next
        | _ -> malformed "sibling scope/assignment order"
    finalValue node
    boundary "checked-depth-one-siblings"

    // Even dropped results must keep trapping conversions and divisions
    // before their suffix. Verify the success and trap arms at every step.
    let numeric =
        [ for i in 0 .. depth - 1 do
              if i % 2 = 0 then yield! [0x41uy; 7uy; 0x41uy; 3uy; 0x6euy; 0x1auy]
              else yield! [0x43uy; 0uy; 0uy; 0x80uy; 0x3fuy; 0xa8uy; 0x1auy]
          yield! finish ]
    node <- checkedBody (raw numeric)
    let trapReason = function
        | HL.Seq(HL.Store(_, _, HL.Lit(HL.LInt code)), HL.Return [HL.Lit(HL.LInt 0L)]) -> code
        | _ -> malformed "trap"
    for i in 0 .. depth - 1 do
        match i % 2, node with
        | 0, HL.Let(_, _, HL.Let(_, _, HL.IfRawBool(_, zero, HL.Let(_, _, next)))) ->
            assertEqual "division trap" WasmEngine.ToIR.TrapReason.DivideByZero (trapReason zero)
            node <- next
        | 1, HL.IfRawBool(_, HL.Let(_, _, next), HL.IfRawBool(_, nan, overflow)) ->
            assertEqual "NaN trap" WasmEngine.ToIR.TrapReason.InvalidConversion (trapReason nan)
            assertEqual "conversion overflow" WasmEngine.ToIR.TrapReason.IntegerOverflow (trapReason overflow)
            node <- next
        | _ -> malformed "numeric guard order"
    finalValue node
    boundary "checked-trap-suffixes"

    let dispatch = Writer()
    dispatch.WriteBytes [|0x02uy; 0x40uy; 0x02uy; 0x40uy; 0x41uy; 0uy; 0x0euy|]
    dispatch.WriteU32(uint32 depth)
    for i in 0 .. depth - 1 do dispatch.WriteByte(byte (i % 2))
    dispatch.WriteBytes [|1uy; 0x0buy; 0x0buy; 0x41uy; 42uy|]
    match checkedBody (raw (List.ofArray (dispatch.ToArray()))) with
    | HL.Seq(HL.Block(HL.Seq(HL.Block(HL.Let([selector], _, chain)), HL.Break(0, []))), tail) ->
        finalValue tail
        node <- chain
        for i in 0 .. depth - 1 do
            match node with
            | HL.IfRawBool(HL.Op(_, [HL.Var id; HL.Lit(HL.LInt index)]), HL.Break(target, []), next)
                when id = selector && index = int64 i && target = i % 2 -> node <- next
            | _ -> malformed "branch table index/target order"
        match node with HL.Break(1, []) -> () | _ -> malformed "branch table fallback"
    | _ -> malformed "branch table scope"
    boundary "checked-wide-table"

    // Resume the inner of two loops. Branches in a nested suffix block
    // target either the enclosing loop header or the outermost block. Only
    // the former needs a full-body copy for subsequent iterations.
    for restart in [false; true] do
        let target = if restart then 1uy else 2uy
        let body =
            [ yield! [0x02uy; 0x40uy; 0x03uy; 0x40uy; 0x03uy; 0x40uy; 0x0buy; 0x02uy; 0x40uy]
              for _ in 1 .. depth do yield! [0x41uy; 0uy; 0x0duy; target]
              yield! [0x0buy; 0x0buy; 0x0buy]; yield! finish ]
        let validated = cold (raw body)
        let site = (WasmEngine.Validation.loopSites validated).[1]
        let side =
            match WasmEngine.ToIR.translateOsrEntry validated site 1 with
            | ValueSome entry -> entry
            | ValueNone -> malformed "missing inner-loop side entry"
        let checkSuffix = function
            | HL.Seq(HL.Loop _, HL.Seq(HL.Block branches, HL.Break(0, []))) ->
                node <- branches
                for _ in 1 .. depth do
                    match restart, node with
                    | true, HL.IfRawBool(_, HL.Continue 1, next)
                    | false, HL.IfRawBool(_, HL.Break(2, []), next) -> node <- next
                    | _ -> malformed "side entry branch transfer"
                match node with HL.Break(0, []) -> () | _ -> malformed "side entry block fallthrough"
            | _ -> malformed "side entry suffix"
        match side.Module.Main with
        | HL.Let(_, _, HL.LetRec([_, _, _, entry], _)) ->
            node <- entry
            for _ in 0 .. side.LocalCount do // packet pointer and two locals
                match node with HL.Let(_, _, next) -> node <- next | _ -> malformed "side entry packet"
            match node with
            | HL.Seq(_, HL.Seq(HL.Block(HL.Seq(scope, HL.Break(0, []))), tail)) ->
                finalValue tail
                match restart, scope with
                | false, HL.Block resumed -> checkSuffix resumed
                | true, HL.Let(_, _, HL.Loop(HL.IfRawBool(_, HL.Seq(_, resumed),
                                                           HL.Let(_, _, HL.IfRawBool(_, HL.Seq(_, full), _))))) ->
                    checkSuffix resumed
                    checkSuffix full
                | _ -> malformed "side entry restart selection"
            | _ -> malformed "side entry reconstructed ancestors"
        | _ -> malformed "side entry unit"
    boundary "osr-restart/fallthrough"

    // In the first block the branch skips 255 nested loops. Its successor
    // reaches the 256th control level normally. Neither tier may execute the
    // dead loops or lose the enclosing block's branch exit.
    let nest n =
        [ yield! [0x02uy; 0x40uy; 0x0cuy; 0uy]
          for _ in 1 .. n - 1 do yield! [0x03uy; 0x40uy]
          for _ in 1 .. n do yield 0x0buy
          for _ in 1 .. n - 1 do yield! [0x02uy; 0x40uy]
          yield! [0x03uy; 0x40uy; 0x0buy]
          for _ in 1 .. n - 1 do yield 0x0buy
          yield! finish ] |> raw
    let limit = 10000
    let admitted = cold (nest limit)
    let sites = WasmEngine.Validation.loopSites admitted
    let ids = WasmEngine.Validation.loopSiteIds (WasmEngine.Validation.moduleAst admitted).Code.Head.Body
    assertEqual "loop count at nesting boundary" limit sites.Length
    assertEqual "AST loop count" sites.Length ids.Length
    for i in 0 .. sites.Length - 1 do
        let instructionId = if i = limit - 1 then 2 * limit else i + 2
        assertEqual "loop preorder" (instructionId, i) ids.[i]
        assertEqual "validated order/reachability" (instructionId, i, i = limit - 1)
            (sites.[i].InstructionId, sites.[i].SiteId, sites.[i].Reachable)
    match WasmEngine.Validation.validateCold (nest (limit + 1)) with
    | Error message when message.Contains "control nesting exceeds" -> ()
    | _ -> malformed "validator nesting boundary"
    for tier in ["baseline"; "cps"] do
        withTier tier (fun () ->
            use compiled = new WasmCompile.CompiledModule(admitted)
            assertEqual "forced tier" tier compiled.CompilationTier
            use instance = compiled.Instantiate()
            assertEqual "nested control execution" 42L (instance.Invoke(0, [|0L; 0L|])))
    boundary "validated-nesting-limit/live-dead-baseline-cps"

    // The JS-API body size limit (7,654,321 bytes including the locals) is
    // checked by the admission-limit tests (--admission-test).
    let quota work = raw (List.replicate (work - 3) 0x01uy @ finish)
    for limit in [128; 131072] do
        match WasmEngine.Validation.validate (quota limit) with
        | Ok _ -> ()
        | Error message -> malformed ("validator body work: " + message)
    boundary "body-work-limits"

[<EntryPoint>]
let main args =
    match args with
    | [| "--encode" |] ->
        testCoreInstructions()
        testFibonacciFunction()
        testMemoryOperations()
        0
    | [| "--compiler-stack-test"; n |] ->
        try
            testCompilerStack (Int32.Parse n)
            0
        with ex ->
            eprintfn "FAIL wasm compiler-stack depth=%s: %s" n (ex.ToString())
            1
    | [| "--admission-test" |] ->
        try
            testAdmissionLimits()
            0
        with ex ->
            eprintfn "FAIL %s" (ex.ToString())
            1
    | [| "--tier-test" |] ->
        try
            testTierContract()
            0
        with ex ->
            eprintfn "FAIL %s" (ex.ToString())
            1
    | [||] ->
        try
            testExecution()
            0
        with ex ->
            eprintfn "FAIL %s" (ex.ToString())
            1
    | _ ->
        eprintfn "Usage: Wasm [--encode | --tier-test | --admission-test | --compiler-stack-test N]"
        2
