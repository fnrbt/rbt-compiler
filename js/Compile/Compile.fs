/// Main JS compiler using unified IR pipeline
/// JS → Expr → ANF → CPS → Linear → LowIR → x64
module Js.Compile.Compile

open System.Runtime.InteropServices
open Microsoft.FSharp.NativeInterop
open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.Asm.Jit
open Js.Lang.Parser
open Js.Runtime.Builtins
open Js.Runtime.Context
open Js.Runtime.BuiltinRegistry
// Alias for backward compatibility with existing code
module Intrinsics = Js.Runtime.Builtins
open Js.Compile.JsToIR
module HL = Js.IR.HighLang
module ANF = Js.IR.ANF
module CpsConvert = Js.IR.CpsConvert
module Linearity = Js.IR.Linearity
module LowerToLowIR = Js.IR.LowerToLowIR
module Low = Js.IR.LowIR
open Js.IR.LowCodeGen
open Js.IR.Types

// ============================================================================
// Builtin Registry Bridge
// ============================================================================

/// Get a BuiltinRegistry from the js BuiltinRegistry
let getBuiltinRegistry () : Js.IR.Types.BuiltinRegistry =
    { TryGetAddress = fun name ->
        if Js.Runtime.BuiltinRegistry.isBuiltin name then
            Some (Js.Runtime.BuiltinRegistry.getAddress name)
        else
            None }

// ============================================================================
// Heap State for JIT
// ============================================================================

/// Heap state passed to JIT code
/// Layout: [0:8]  = allocation pointer (R12)
///         [8:8]  = heap base (for special value computation)
///         [16:8] = microtask queue head
///         [24:8] = microtask queue tail
[<Struct; StructLayout(LayoutKind.Sequential)>]
type HeapState =
    val mutable AllocPtr: nativeint
    val mutable HeapBase: nativeint
    val mutable MicrotaskHead: nativeint
    val mutable MicrotaskTail: nativeint

/// Global heap state (mutable, updated by JIT code)
let mutable private heapState = HeapState(AllocPtr = 0n, HeapBase = 0n, MicrotaskHead = 0n, MicrotaskTail = 0n)

/// Get heap base from heap state (for diagnostics)
let getHeapStateBase () = heapState.HeapBase

/// Get pointer to heap state
let private getHeapStatePtr () =
    // Pin the struct and get its address
    // For simplicity, we use a GCHandle to pin it
    let handle = GCHandle.Alloc(heapState, GCHandleType.Pinned)
    let ptr = handle.AddrOfPinnedObject()
    // Note: In real code, we'd need to free this handle
    // For now, we keep it pinned for the lifetime of the JIT
    ptr

// ============================================================================
// Compiled Function
// ============================================================================

/// Compiled function signature: heapStatePtr -> result
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type CompiledFuncWithHeap = delegate of nativeint -> int64

/// Legacy signature for compatibility (no heap)
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type CompiledFunc = delegate of unit -> int64

// ============================================================================
// Full Compilation Pipeline
// ============================================================================

/// Compile HL.Expr through full pipeline to machine code
let compileIRToMachineCode (backend: IBackend) (jit: JitCompiler) (ir: HL.Expr) : nativeint =
    // Wrap expression in a module with no functions
    let prog: HL.Module = { Functions = []; Main = ir }

    // HL.Module → ANF
    let anfProg = ANF.anfModule prog

    // ANF → CPS
    let cpsProg = CpsConvert.convertModule anfProg

    // CPS → Linear (with closure conversion)
    let linearProg = Linearity.linearizeProgram cpsProg

    // Linear → LowIR
    let lowProg = LowerToLowIR.lowerProgram linearProg

    // LowIR Program → machine code bytes (with builtin registry)
    let code = compileProgramToBytes backend (getBuiltinRegistry()) lowProg

    // Write to executable memory
    jit.WriteCode(code)

/// Compile Module (with functions) through full pipeline to machine code
let compileProgramToMachineCode (backend: IBackend) (jit: JitCompiler) (prog: HL.Module) : nativeint =
    // HL.Module → ANF
    let anfProg = ANF.anfModule prog

    // ANF → CPS
    let cpsProg = CpsConvert.convertModule anfProg

    // DEBUG: Print CPS for main
    let cpsStr = CpsConvert.prettyExpr "  " cpsProg.Main
    // Check if this looks like the prelude (has closure for mathAbs)
    let hasFunctions = cpsProg.Functions.Length > 0
    let funcNames = cpsProg.Functions |> List.map (fun f -> f.Name) |> String.concat ", "
    printfn "  DEBUG compileProgramToMachineCode: %d functions [%s]" cpsProg.Functions.Length funcNames
    if funcNames.Contains("mathAbs") then
        printfn "  PRELUDE CPS Main:"
        printfn "%s" cpsStr

    // CPS → Linear (with closure conversion)
    let linearProg = Linearity.linearizeProgram cpsProg

    // DEBUG: Print Linear for specific functions we're debugging
    for f in linearProg.Functions do
        if f.Name = "mathMin" || f.Name = "mathFloor" || f.Name = "myMin" then
            let linStr = Linearity.prettyExpr "    " f.Body
            printfn "  Linear for %s (body length=%d):" f.Name linStr.Length
            printfn "    params: %A" f.Params
            printfn "%s" linStr

    // DEBUG: Print Linear for main
    let linStr = Linearity.prettyExpr "  " linearProg.Main
    if linStr.Contains("mathAbs") then
        printfn "  Linear Main (first 6000 chars):"
        printfn "%s" (if linStr.Length > 6000 then linStr.Substring(0, 6000) + "..." else linStr)

    // Linear → LowIR
    let lowProg = LowerToLowIR.lowerProgram linearProg

    // DEBUG: Print LowIR for functions (using %A)
    for f in lowProg.Functions do
        if f.Name = "mathMin" || f.Name = "mathFloor" || f.Name = "myMin" || f.Name = "mathAbs" then
            printfn "  LowIR for %s:" f.Name
            printfn "    %A" f.Body
    if funcNames.Contains("mathMin") || funcNames.Contains("myMin") then
        printfn "  DEBUG: Starting code generation..."

    // LowIR Program → machine code bytes (with builtin registry)
    printfn "  DEBUG: About to call compileProgramToBytes..."
    // DEBUG: Dump main LowIR if it contains CallIndirect or ICGet
    let mainStr = sprintf "%A" lowProg.Main
    if mainStr.Contains("CallIndirect") || mainStr.Contains("ICGet") then
        printfn "  DEBUG LowIR Main (CallIndirect/ICGet found):"
        printfn "    %A" lowProg.Main
    // Also dump if we have functions with CallIndirect in main (like user-myMin test)
    if lowProg.Functions.Length > 0 && mainStr.Contains("CallIndirect") then
        printfn "  DEBUG: Program has %d functions with CallIndirect in main" lowProg.Functions.Length
    let code = compileProgramToBytes backend (getBuiltinRegistry()) lowProg
    printfn "  DEBUG: Code generated, %d bytes" code.Length
    // Dump code to file for disassembly (around Test 10 size)
    if code.Length > 1000 && code.Length < 2000 then
        let filename = sprintf "C:\\Users\\olivia\\Dev\\browser\\jit_code_%d.bin" code.Length
        System.IO.File.WriteAllBytes(filename, code)
        printfn "  DEBUG: Dumped code to %s for disassembly" filename
    // If this is a CallIndirect caller without functions, dump the code bytes
    if lowProg.Functions.Length = 0 && mainStr.Contains("CallIndirect") && code.Length < 800 then
        printfn "  DEBUG: Caller code bytes (CallIndirect):"
        for i in 0 .. (min 750 (code.Length - 1)) / 8 do
            let start = i * 8
            let len = min 8 (code.Length - start)
            let bytes = code.[start .. start + len - 1]
            printfn "    +%03d: %s" start (bytes |> Array.map (sprintf "%02X") |> String.concat " ")

    // Write to executable memory
    let addr = jit.WriteCode(code)
    printfn "  DEBUG: Code written to 0x%X" addr
    addr

/// Compile JS source to executable function (with heap state)
let compileWithHeap (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    let backend = X64Backend() :> IBackend

    // Parse JS → Js.Lang.Ast.Program (which is Stmt list)
    let ast = parse source

    // JS AST → Expr
    let ir = compileProgram ast

    // Expr → machine code
    let addr = compileIRToMachineCode backend jit ir

    // Create callable delegate
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

/// Compile JS source to executable function (legacy, no heap support)
let compile (jit: JitCompiler) (source: string) : CompiledFunc =
    let backend = X64Backend() :> IBackend
    let ast = parse source
    let ir = compileProgram ast
    let addr = compileIRToMachineCode backend jit ir
    Marshal.GetDelegateForFunctionPointer<CompiledFunc>(addr)

/// Compile JS source with functions to executable
let compileWithFunctions (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    let backend = X64Backend() :> IBackend

    // Parse JS → Js.Lang.Ast.Program (which is Stmt list)
    let ast = parse source

    // JS AST → IR Program (with functions)
    let prog = compileProgramToIR ast

    // Program → machine code
    let addr = compileProgramToMachineCode backend jit prog

    // Create callable delegate
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

/// Compile JS source (convenience wrapper)
let compileSource (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    compileWithFunctions jit source

/// Compile user code with functions (legacy name, alias for compileWithFunctions)
let compileUserWithFunctions (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    compileWithFunctions jit source

// ============================================================================
// IC Slow Path Compilation
// ============================================================================

/// Compile the IC slow path intrinsic to native code
/// Must be called before compiling any code that uses ICs
/// The slow path scans shape descriptors to find property by hash
let compileICSlowPath (jit: JitCompiler) (ctxAddr: int64) : int64 =
    let backend = X64Backend() :> IBackend

    // Create the IC slow path intrinsic with baked context address
    let intrinsic = createICSlowPathIntrinsic ctxAddr

    // The intrinsic body is Expr - wrap in a function and compile
    // Slow path signature: (obj, propHash, icDataAddr) -> value
    // Create a function definition
    let funDef : HL.FunDef = {
        Name = "__ic_slow_get"
        Params = intrinsic.Parameters
        ResultCount = 1
        Body = intrinsic.Body
    }

    // Compile through pipeline: HL → ANF → CPS → Linearity → LowIR
    // We create a minimal module with just this function to get LowIR FunDef
    let prog : HL.Module = {
        Functions = [funDef]
        Main = HL.Return [HL.Const 0L]
    }
    let anfProg = ANF.anfModule prog
    let cpsProg = CpsConvert.convertModule anfProg
    let linearProg = Linearity.linearizeProgram cpsProg
    let lowProg = LowerToLowIR.lowerProgram linearProg

    // Get the function definition from lowProg and compile it standalone
    match lowProg.Functions with
    | [lowFunc] ->
        let code = compileFunctionToBytes backend (getBuiltinRegistry()) lowFunc
        let addr = jit.WriteCode(code)
        let funcAddr = int64 addr

        // Register the slow path address
        Js.IR.LowCodeGen.setICSlowPath funcAddr

        printfn "IC slow path compiled at 0x%X (standalone function)" funcAddr
        funcAddr
    | _ ->
        failwith "Expected exactly one function in IC slow path program"

/// Initialize IC slow paths - must be called after heap is initialized and before any IC usage
let initializeIC (jit: JitCompiler) =
    let ctxPtr = getHeapStatePtr()
    let ctxAddr = int64 ctxPtr
    printfn "Initializing IC slow path with context at 0x%X" ctxAddr
    compileICSlowPath jit ctxAddr |> ignore

// ============================================================================
// Demo
// ============================================================================

/// Initialize heap state with allocation pointer from JS heap
let initHeapState () =
    // Initialize the JS heap if not already done
    if Js.Runtime.Heap.globalHeap.IsNone then
        Js.Runtime.Heap.initDefault()
    let heap = Js.Runtime.Heap.get()
    let allocPtr = heap.FreePtr()
    let heapBase = heap.FromSpaceBase()
    printfn "Heap initialized. AllocPtr = 0x%X, HeapBase = 0x%X" allocPtr heapBase
    heapState <- HeapState(
        AllocPtr = allocPtr,
        HeapBase = heapBase,
        MicrotaskHead = 0n,  // Empty queue
        MicrotaskTail = 0n)

/// Run a compiled function with heap state and process microtask queue
let runWithHeap (func: CompiledFuncWithHeap) : int64 =
    // Get pinned pointer to heap state
    use handle = fixed &heapState
    let ptr = NativeInterop.NativePtr.toNativeInt handle
    printfn "    DEBUG runWithHeap: heapState ptr = 0x%X" (int64 ptr)
    System.Console.Out.Flush()
    printfn "    DEBUG runWithHeap: calling func.Invoke..."
    System.Console.Out.Flush()
    let result = func.Invoke(ptr)
    printfn "    DEBUG runWithHeap: func.Invoke returned 0x%X" result
    System.Console.Out.Flush()

    // Process microtask queue (promise continuations)
    // Queue node layout: [callback:8][arg:8][next:8]
    let mutable iterations = 0
    let maxIterations = 10000  // Prevent infinite loops
    while heapState.MicrotaskHead <> 0n && iterations < maxIterations do
        iterations <- iterations + 1
        let nodePtr = heapState.MicrotaskHead
        let callback = Marshal.ReadInt64(nodePtr, 0)
        let arg = Marshal.ReadInt64(nodePtr, 8)
        let next = Marshal.ReadInt64(nodePtr, 16)

        // Update queue head
        heapState.MicrotaskHead <- nativeint next
        if next = 0L then
            heapState.MicrotaskTail <- 0n

        // Call the callback with the argument
        // Callback signature: (heapState: nativeint, arg: int64) -> int64
        if callback <> 0L then
            let callbackPtr = nativeint callback
            let callbackDelegate = Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(callbackPtr)
            callbackDelegate.Invoke(ptr) |> ignore

    result

let demo () =
    printfn ""
    printfn "=========================================="
    printfn "JS → IR COMPILER WITH INTRINSIC INLINING"
    printfn "=========================================="
    printfn ""

    // Initialize heap state
    initHeapState()
    printfn "Heap initialized. AllocPtr = 0x%X" heapState.AllocPtr

    // Create intrinsic registry
    let registry = Intrinsics.createRegistry()

    // Create JIT
    use jit = new JitCompiler(1024 * 1024)
    let backend = X64Backend() :> IBackend

    printfn ""
    printfn "Test 1: Simple Smi arithmetic"
    printfn "  Source: 21 + 21"
    let source1 = "21 + 21"
    let ast1 = parse source1
    printfn "  AST: %A" ast1
    let ir1 = compileProgram ast1
    printfn "  IR: %A" ir1
    let func1 = compileWithFunctions jit source1
    let result1 = runWithHeap func1
    // Result is Smi-encoded with 3-bit tagging: (42<<3)|1 = 337
    printfn "  Result (raw): %d" result1
    printfn "  Result (decoded): %d" (result1 >>> 3)
    printfn "  Expected: 42"
    printfn ""

    printfn "Test 2: Comparison"
    printfn "  Source: 21 < 42"
    let source2 = "21 < 42"
    let ast2 = parse source2
    printfn "  AST: %A" ast2
    let ir2 = compileProgram ast2
    printfn "  IR: %A" ir2
    let func2 = compileWithFunctions jit source2
    let result2 = runWithHeap func2
    // true = 5, false = 4 with 3-bit tagging
    printfn "  Result (raw): %d (5=true, 4=false)" result2
    printfn "  Expected: 5 (true)"
    printfn ""

    printfn "Test 3: Strict equality"
    printfn "  Source: 42 === 42"
    let source3 = "42 === 42"
    let func3 = compileWithFunctions jit source3
    let result3 = runWithHeap func3
    // true = 5 with 3-bit tagging
    printfn "  Result (raw): %d (5=true, 4=false)" result3
    printfn "  Expected: 5 (true)"
    printfn ""

    printfn "Test 4: Multiplication"
    printfn "  Source: 6 * 7"
    let source4 = "6 * 7"
    let func4 = compileWithFunctions jit source4
    let result4 = runWithHeap func4
    printfn "  Result (raw): %d" result4
    printfn "  Result (decoded): %d" (result4 >>> 3)
    printfn "  Expected: 42"
    printfn ""

    printfn "Test 4b: Ternary expression"
    printfn "  Source: 1 < 2 ? 42 : 0"
    let source4b = "1 < 2 ? 42 : 0"
    try
        let func4b = compileWithFunctions jit source4b
        let result4b = runWithHeap func4b
        printfn "  Result (raw): %d" result4b
        printfn "  Result (decoded): %d" (result4b >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 4c: Function with ternary"
    printfn "  Source: function myAbs(x) { return x < 0 ? -x : x; } myAbs(-21)"
    let source4c = "function myAbs(x) { return x < 0 ? -x : x; } myAbs(-21)"
    try
        let func4c = compileUserWithFunctions jit source4c
        let result4c = runWithHeap func4c
        printfn "  Result (raw): %d" result4c
        printfn "  Result (decoded): %d" (result4c >>> 3)
        printfn "  Expected: 21"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 5: Function definition and call"
    printfn "  Source: function double(x) { return x + x; } double(21)"
    let source5 = "function double(x) { return x + x; } double(21)"
    try
        let func5 = compileUserWithFunctions jit source5
        let result5 = runWithHeap func5
        // 21 as Smi is 42, double(42) = 84, which is Smi for 42
        printfn "  Result (raw): %d" result5
        printfn "  Result (decoded): %d" (result5 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 6: Closure (lambda lifting)"
    printfn "  Source: var y = 10; function addY(x) { return x + y; } addY(32)"
    let source6 = "var y = 10; function addY(x) { return x + y; } addY(32)"
    try
        let func6 = compileUserWithFunctions jit source6
        let result6 = runWithHeap func6
        // y=10, addY(32) = 32 + 10 = 42
        printfn "  Result (raw): %d" result6
        printfn "  Result (decoded): %d" (result6 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 7: Multiple function calls"
    printfn "  Source: function inc(x) { return x + 1; } inc(inc(40))"
    let source7 = "function inc(x) { return x + 1; } inc(inc(40))"
    try
        let func7 = compileUserWithFunctions jit source7
        let result7 = runWithHeap func7
        // inc(40) = 41, inc(41) = 42
        printfn "  Result (raw): %d" result7
        printfn "  Result (decoded): %d" (result7 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 8: Two functions with multiply"
    printfn "  Source: function add(a,b) { return a+b; } function mul(a,b) { return a*b; } add(mul(6,7),0)"
    let source8 = "function add(a,b) { return a+b; } function mul(a,b) { return a*b; } add(mul(6,7),0)"
    try
        let func8 = compileUserWithFunctions jit source8
        let result8 = runWithHeap func8
        // mul(6,7) = 42, add(42,0) = 42
        printfn "  Result (raw): %d" result8
        printfn "  Result (decoded): %d" (result8 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9: Object allocation with R12 heap pointer"
    printfn "  Source: var p = {x: 1, y: 2}; p.x"
    let source9 = "var p = {x: 1, y: 2}; p.x"
    printfn "  AllocPtr before: 0x%X" heapState.AllocPtr
    try
        let func9 = compileUserWithFunctions jit source9
        let result9 = runWithHeap func9
        printfn "  AllocPtr after: 0x%X" heapState.AllocPtr
        printfn "  Result (raw): %d" result9
        printfn "  Result (decoded): %d" (result9 >>> 3)
        printfn "  Expected: 1"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9b: Array literal and index access"
    printfn "  Source: var arr = [10, 20, 30]; arr[1]"
    let source9b = "var arr = [10, 20, 30]; arr[1]"
    try
        let func9b = compileUserWithFunctions jit source9b
        let result9b = runWithHeap func9b
        printfn "  Result (raw): %d" result9b
        printfn "  Result (decoded): %d" (result9b >>> 3)
        printfn "  Expected: 20"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9c: If/else statement"
    printfn "  Source: var x = 10; if (x > 5) { x = 42; } x"
    let source9c = "var x = 10; if (x > 5) { x = 42; } x"
    try
        let func9c = compileUserWithFunctions jit source9c
        let result9c = runWithHeap func9c
        printfn "  Result (raw): %d, decoded: %d" result9c (result9c >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9d: While loop"
    printfn "  Source: var sum = 0; var i = 1; while (i < 5) { sum = sum + i; i = i + 1; } sum"
    let source9d = "var sum = 0; var i = 1; while (i < 5) { sum = sum + i; i = i + 1; } sum"
    try
        let func9d = compileUserWithFunctions jit source9d
        let result9d = runWithHeap func9d
        printfn "  Result (raw): %d, decoded: %d" result9d (result9d >>> 3)
        printfn "  Expected: 10 (1+2+3+4)"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9e: For loop"
    printfn "  Source: var sum = 0; for (var i = 1; i <= 5; i = i + 1) { sum = sum + i; } sum"
    let source9e = "var sum = 0; for (var i = 1; i <= 5; i = i + 1) { sum = sum + i; } sum"
    try
        let func9e = compileUserWithFunctions jit source9e
        let result9e = runWithHeap func9e
        printfn "  Result (raw): %d, decoded: %d" result9e (result9e >>> 3)
        printfn "  Expected: 15 (1+2+3+4+5)"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9f: Logical AND"
    printfn "  Source: 5 > 3 && 10 > 5"
    let source9f = "5 > 3 && 10 > 5"
    try
        let func9f = compileUserWithFunctions jit source9f
        let result9f = runWithHeap func9f
        printfn "  Result (raw): %d (5=true, 4=false)" result9f
        printfn "  Expected: 5 (true)"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9g: Logical OR"
    printfn "  Source: 5 < 3 || 10 > 5"
    let source9g = "5 < 3 || 10 > 5"
    try
        let func9g = compileUserWithFunctions jit source9g
        let result9g = runWithHeap func9g
        printfn "  Result (raw): %d (5=true, 4=false)" result9g
        printfn "  Expected: 5 (true)"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    printfn ""

    printfn "Test 10: Inline cache property access"
    printfn "  Source: function getX(obj) { return obj.x; } var p = {x: 21, y: 2}; getX(p) + getX(p)"
    let source10 = "function getX(obj) { return obj.x; } var p = {x: 21, y: 2}; getX(p) + getX(p)"
    try
        let func10 = compileUserWithFunctions jit source10
        let result10 = runWithHeap func10
        // getX(p) returns 21 (Smi 42), getX(p) + getX(p) = 21 + 21 = 42
        printfn "  Result (raw): %d" result10
        printfn "  Result (decoded): %d" (result10 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    printfn ""

    printfn "Test 11: Function expression (callback)"
    printfn "  Source: var add = function(a, b) { return a + b; }; add(20, 22)"
    let source11 = "var add = function(a, b) { return a + b; }; add(20, 22)"
    try
        // Debug: trace through compilation
        let ast11 = parse source11
        let prog11 = Js.Compile.JsToIR.compileProgramToIR ast11
        printfn "  Functions: %A" (prog11.Functions |> List.map (fun f -> f.Name))
        let anfProg11 = ANF.anfModule prog11
        printfn "  ANF Main (first 1000 chars): %s"
            (ANF.prettyExpr anfProg11.Main |> fun s -> if s.Length > 1000 then s.Substring(0, 1000) + "..." else s)
        let func11 = compileUserWithFunctions jit source11
        let result11 = runWithHeap func11
        // add(20, 22) = 42
        printfn "  Result (raw): %d" result11
        printfn "  Result (decoded): %d" (result11 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    printfn ""

    printfn "Test 12: Function in object property"
    printfn "  Source: function f(x) { return x + 1; } var obj = {fn: f}; obj.fn"
    let source12 = "function f(x) { return x + 1; } var obj = {fn: f}; obj.fn"
    try
        let func12 = compileUserWithFunctions jit source12
        let result12 = runWithHeap func12
        printfn "  Result (raw): 0x%X (tag=%d)" result12 (result12 &&& 7L)
        printfn "  Expected: heap pointer to closure"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    printfn ""

    // Minimal test: assign function closure to variable and return it directly
    printfn "Test 12c: Just return the function variable"
    printfn "  Source: function f(x) { return x; } f"
    let source12c = "function f(x) { return x; } f"
    try
        let func12c = compileUserWithFunctions jit source12c
        let result12c = runWithHeap func12c
        printfn "  Result (raw): 0x%X (tag=%d)" result12c (result12c &&& 7L)
        printfn "  Expected: heap pointer to closure"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    printfn ""

    printfn "Test 12b: Nested object with function (SKIPPED - HeapBase fix needs more work)"
    // Temporarily skipped while investigating HeapBase compression fix
    (*
    printfn "  Source: function f(x) { return x; } var outer = { inner: { fn: f } }; outer.inner.fn"
    let source12b = "function f(x) { return x; } var outer = { inner: { fn: f } }; outer.inner.fn"
    try
        let ast12b = parse source12b
        let prog12b = Js.Compile.JsToIR.compileProgramToIR ast12b
        printfn "  Functions: %A" (prog12b.Functions |> List.map (fun f -> f.Name))

        // Debug: trace through ANF/CPS
        let anfProg = ANF.anfModule prog12b
        printfn "  ANF Main (first 1500 chars): %s"
            (ANF.prettyExpr anfProg.Main |> fun s -> if s.Length > 1500 then s.Substring(0, 1500) + "..." else s)

        // Skip detailed CPS debug for now

        let func12b = compileUserWithFunctions jit source12b
        let result12b = runWithHeap func12b
        printfn "  Result (raw): 0x%X (tag=%d)" result12b (result12b &&& 7L)
        printfn "  Expected: heap pointer to closure"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    *)
    printfn ""
    // Temporarily skipped to test array intrinsics
    //let source12 = "var x = 10; var addX = function(n) { return n + x; }; addX(32)"
    //try
    //    System.Console.Out.Flush()
    //    printfn "  [DEBUG] Compiling..."
    //    System.Console.Out.Flush()
    //    let func12 = compileUserWithFunctions jit source12
    //    printfn "  [DEBUG] Compiled OK, about to run..."
    //    System.Console.Out.Flush()
    //    let result12 = runWithHeap func12
    //    // addX(32) = 32 + 10 = 42
    //    printfn "  Result (raw): %d" result12
    //    printfn "  Result (decoded): %d" (result12 >>> 3)
    //    printfn "  Expected: 42"
    //with ex ->
    //    printfn "  Error: %s" ex.Message
    //    printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    //printfn ""

    printfn "Test 13a: Low-level small array allocation"
    printfn "  Source: __small_arr_alloc(5)"
    let source13a = "__small_arr_alloc(5)"
    try
        let func13a = compileWithFunctions jit source13a
        let result13a = runWithHeap func13a
        printfn "  Result: 0x%X (isPointer: %b)" result13a ((result13a &&& 1L) = 1L)
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 13b: Array shape on fresh array"
    printfn "  Source: __arr_shape(__small_arr_alloc(5))"
    let source13b = "__arr_shape(__small_arr_alloc(5))"
    try
        let func13b = compileWithFunctions jit source13b
        let result13b = runWithHeap func13b
        printfn "  Result: %d (expected: 0 for small array)" result13b
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 13c: Array length on fresh array"
    printfn "  Source: __arr_len(__small_arr_alloc(5))"
    let source13c = "__arr_len(__small_arr_alloc(5))"
    try
        let func13c = compileWithFunctions jit source13c
        let result13c = runWithHeap func13c
        printfn "  Result: %d (expected: 5)" result13c
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 13: Array allocation and push (intrinsics)"
    printfn "  Source: var arr = __arr_alloc(0); __arr_push(arr, 42); __arr_get(arr, 0)"
    // Simpler test first: just allocation and get
    let source13simple = "__arr_get(__arr_alloc(0), 0)"
    printfn "  Testing simpler: __arr_get(__arr_alloc(0), 0)"
    try
        let func13s = compileWithFunctions jit source13simple
        let result13s = runWithHeap func13s
        printfn "    Result: %d (expected: 0 - uninitialized)" result13s
    with ex ->
        printfn "    Error: %s" ex.Message
    // Test set+get - note: must allocate with capacity for 1 element (length=1 means SMI 2)
    let source13sg = "var arr = __arr_alloc(2); __arr_set(arr, 0, 42); __arr_get(arr, 0)"
    printfn "  Testing set+get: var arr = __arr_alloc(2); __arr_set(arr, 0, 42); __arr_get(arr, 0)"
    try
        let func13sg = compileWithFunctions jit source13sg
        let result13sg = runWithHeap func13sg
        printfn "    Result: %d (raw), %d (decoded), expected: 42" result13sg (result13sg >>> 3)
    with ex ->
        printfn "    Error: %s" ex.Message
    // Test 13: Full push test
    let source13full = "var arr = __arr_alloc(0); __arr_push(arr, 42); __arr_get(arr, 0)"
    printfn "  Testing full push: var arr = __arr_alloc(0); __arr_push(arr, 42); __arr_get(arr, 0)"
    try
        let func13full = compileWithFunctions jit source13full
        let result13full = runWithHeap func13full
        printfn "    Result: %d (raw), %d (decoded), expected: 42" result13full (result13full >>> 3)
    with ex ->
        printfn "    Error: %s" ex.Message
    printfn ""

    printfn "Test 14: Multiple pushes to array"
    printfn "  Source: var arr = __arr_alloc(0); __arr_push(arr, 10); __arr_push(arr, 20); __arr_len(arr)"
    let source14 = "var arr = __arr_alloc(0); __arr_push(arr, 10); __arr_push(arr, 20); __arr_len(arr)"
    try
        let func14 = compileWithFunctions jit source14
        let result14 = runWithHeap func14
        printfn "  Result: %d (expected: 2)" result14
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "=========================================="
    printfn "Pipeline: JS → AST → Expr → CPS → LowIR → x64"
    printfn "Intrinsics inlined at Expr level"
    printfn "Objects: Compile-time slot layout, R12 bump allocation"
    printfn "IC: Inline cache for property access on unknown objects"
    printfn "=========================================="

    // Suppress unused variable warning
    ignore backend
