/// WebAssembly Instruction Test Suite — uses WasmAst DU + WasmGen directly
module Program

open System
open WasmEngine.Ast
open WasmEngine.Gen
open System.Runtime.InteropServices
open Js.Asm.Jit
module WasmCompile = WasmEngine.Compile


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
/// A root Invoke always fixes fuel=100000, work=100000, depth=32, and baseline
/// admits no calls, imports or loops, so an isolated baseline invocation can
/// never approach a guard. The supported route is cross-instance reentry that
/// the checked pipeline already uses: a CPS orchestrator imports a JS callback,
/// and that callback spends the shared chain counters (with proven CPS modules)
/// before invoking the baseline/CPS probe. Nested entries inherit the parent's
/// counters, so the probe's guard reads the drained value. No production hook
/// or counter setter is used.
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
    let callback (_: int) (args: int32[]) : int64 =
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
    assertEqual "tree fresh work" 256L (treeInstance.Invoke(0, [| 8L |]))
    mode <- "idle"
    assertEqual "orchestrator fresh chain" 0L (orchestratorInstance.Invoke(1, [| 0L |]))

    // In isolation the guard routes are unreachable for baseline: a root
    // invocation fixes its budgets, and these are the only shapes that could
    // spend depth/work/fuel. Forced baseline must reject them at admission.
    for name, bytes in
        [ "loop", countdown; "recursion", tree; "import", importBytes ] do
        let rejected =
            try
                use compiled = compileTier "baseline" bytes
                compiled.CompilationTier |> ignore
                false
            with ex -> ex.GetType().Name = "BaselineUnsupported"
        assertEqual ("baseline rejects " + name + " (no isolated guard route)") true rejected

    printfn "PASS compiler tier guards (depth|work|fuel, baseline vs CPS)"

let testTierContract () =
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

    // Every admitted first-cut opcode, in both tiers, through the same exported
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

    // Baseline fails closed on i32.div_s: no fallback, a typed rejection from
    // module construction.
    let baselineRejection =
        try
            use probe = compile "baseline" div
            probe.CompilationTier |> ignore
            None
        with ex -> Some ex
    match baselineRejection with
    | None -> failwith "baseline compiled i32.div_s instead of failing closed"
    | Some ex ->
        if not (ex.Message.StartsWith "WASM baseline unsupported: ") then
            failwithf "baseline rejection message: %s" ex.Message
        if ex.GetType().Name <> "BaselineUnsupported" then
            failwithf "baseline rejection type: %s" (ex.GetType().FullName)

    // The same module runs on the forced CPS path, including trap semantics.
    use cpsProbe = compile "cps" div
    assertEqual "CPS probe runs on CPS" "cps" cpsProbe.CompilationTier
    use divInstance = cpsProbe.Instantiate()
    assertEqual "CPS division truncates" 2L (divInstance.Invoke(0, [| 19L; 7L |]))
    assertEqual "CPS division truncates toward zero" -3L (divInstance.Invoke(0, [| 7L; -2L |]))
    assertTrap "CPS divide by zero" WasmCompile.Trap.DivideByZero
        (fun () -> divInstance.Invoke(0, [| 1L; 0L |]) |> ignore)
    assertTrap "CPS signed division overflow" WasmCompile.Trap.IntegerOverflow
        (fun () -> divInstance.Invoke(0, [| int64 Int32.MinValue; -1L |]) |> ignore)
    assertEqual "CPS recovers after trap" 5L (divInstance.Invoke(0, [| 20L; 4L |]))

    // An unrecognised forced value is rejected, not treated as either tier.
    let invalidRejected =
        try
            compile "Baseline" sub |> ignore
            false
        with ex -> ex.Message.Contains "Unsupported WASM_TIER value 'Baseline'"
    assertEqual "invalid WASM_TIER rejected" true invalidRejected

    testTierGuards()
    printfn "PASS compiler tier contract (baseline|cps)"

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
    rejected "decoder-sized body not admitted to native compiler" largeValid
    assertEqual "large unreachable tail still checks types" false
        (checkBinary (validationFixture (largePrefix @ [0x00uy; 0x42uy; 0uy; 0x45uy; 0x1auy])))
    assertEqual "large unreachable tail still checks opcodes" false
        (checkBinary (validationFixture (largePrefix @ [0x00uy; 0xffuy])))
    let nested n = List.concat (List.replicate n [0x02uy; 0x40uy]) @ List.replicate n 0x0buy
    assertEqual "bounded iterative control validation" true (checkBinary (validationFixture (nested 200)))
    assertEqual "excessive control nesting rejected" false (checkBinary (validationFixture (nested 4096)))
    let bigMemory = Convert.FromHexString("0061736d01000000050701018002808002")
    assertEqual "large memory declaration checked without allocation" true (checkBinary bigMemory)
    rejected "large memory not admitted to native compiler" bigMemory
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
        binary [(List.replicate 19 i32,[i32]); ([],[i32])] [0;1] false "f" exportIndex
            [[32uy;18uy;32uy;0uy;107uy]; [for i in 1..19 do yield! [65uy;byte i]] @ [16uy;0uy]]
    use manyModule = compile "19 native parameters" (manyArgs 1)
    use many = manyModule.Instantiate()
    assertEqual "native argument order beyond JS packet limit" 18L (many.Invoke(1,[||]))
    rejected "host call wider than JS packet" (manyArgs 0)
    // Exercise the top parameter-mask bit, and pass a noncanonical NaN
    // payload as raw bits (never via a numeric conversion on the host).
    let f64Tail = binary [(List.replicate 15 i32 @ [0x7cuy], [i32])] [0] false "last" 0
                        [[32uy;15uy;189uy;167uy]]
    use tailModule = compile "mixed host signature" f64Tail
    use tail = tailModule.Instantiate()
    assertEqual "last host parameter is f64" (1 <<< 15) (tail.CallableSignature(0)).F64ParameterMask
    let tailArgs = Array.zeroCreate<int64> 16
    tailArgs.[15] <- 0xfff81234deadbeefUL |> int64
    assertEqual "raw NaN payload reaches Wasm" (int64 (int32 0xdeadbeefu)) (tail.Invoke(0, tailArgs))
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
        if args.[0] = 0 then 42L else again (args.[0]-1))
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
    assertEqual "final table target accepts i64" 1 (wideTable.CallableSignature(0).I64ParameterMask)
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
    assertEqual "table callable signature" (2, 0, true)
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
    rejected "non-i32 float export" (binary [([], [0x7duy])] [0] false "f" 0 [[67uy;0uy;0uy;0uy;0uy]])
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
    assertEqual "implicit max is the page policy cap" 0L (growInstance.Invoke(0,[|1|]))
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
    // Last: it forces WASM_TIER per compilation and restores the environment.
    testTierContract()

[<EntryPoint>]
let main args =
    match args with
    | [| "--encode" |] ->
        testCoreInstructions()
        testFibonacciFunction()
        testMemoryOperations()
        0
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
        eprintfn "Usage: Wasm [--encode | --tier-test]"
        2
