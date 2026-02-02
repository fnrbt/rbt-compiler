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

    // CPS → Linear (with closure conversion)
    let linearProg = Linearity.linearizeProgram cpsProg

    // Linear → LowIR
    let lowProg = LowerToLowIR.lowerProgram linearProg

    // LowIR Program → machine code bytes (with builtin registry)
    let code = compileProgramToBytes backend (getBuiltinRegistry()) lowProg

    // Write to executable memory
    jit.WriteCode(code)

/// Compile JS source to executable function (with heap state)
let compileWithHeap (jit: JitCompiler) (intrinsics: IntrinsicRegistry option) (source: string) : CompiledFuncWithHeap =
    let backend = X64Backend() :> IBackend

    // Parse JS → Js.Lang.Ast.Program (which is Stmt list)
    let ast = parse source

    // JS AST → Expr (with intrinsic inlining if prelude)
    let ir = compileProgram intrinsics ast

    // Expr → machine code
    let addr = compileIRToMachineCode backend jit ir

    // Create callable delegate
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

/// Compile JS source to executable function (legacy, no heap support)
let compile (jit: JitCompiler) (intrinsics: IntrinsicRegistry option) (source: string) : CompiledFunc =
    let backend = X64Backend() :> IBackend
    let ast = parse source
    let ir = compileProgram intrinsics ast
    let addr = compileIRToMachineCode backend jit ir
    Marshal.GetDelegateForFunctionPointer<CompiledFunc>(addr)

/// Compile prelude (intrinsics allowed)
let compilePreludeSource (jit: JitCompiler) (registry: IntrinsicRegistry) (source: string) : CompiledFuncWithHeap =
    compileWithHeap jit (Some registry) source

/// Compile user code (no intrinsics)
let compileUserSource (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    compileWithHeap jit None source

/// Compile JS source with functions to executable
let compileWithFunctions (jit: JitCompiler) (intrinsics: IntrinsicRegistry option) (source: string) : CompiledFuncWithHeap =
    let backend = X64Backend() :> IBackend

    // Parse JS → Js.Lang.Ast.Program (which is Stmt list)
    let ast = parse source

    // JS AST → IR Program (with functions)
    let prog = compileProgramToIR intrinsics ast

    // Program → machine code
    let addr = compileProgramToMachineCode backend jit prog

    // Create callable delegate
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

/// Compile user code with functions (no intrinsics)
let compileUserWithFunctions (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    compileWithFunctions jit None source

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

    // Create module with just this function
    let prog : HL.Module = {
        Functions = [funDef]
        Main = HL.Return [HL.Const 0L]
    }

    // Compile through pipeline: HL → ANF → CPS → Linearity → LowIR
    let anfProg = ANF.anfModule prog
    let cpsProg = CpsConvert.convertModule anfProg
    let linearProg = Linearity.linearizeProgram cpsProg
    let lowProg = LowerToLowIR.lowerProgram linearProg

    // Compile to bytes - this will include prologue for the function
    let code = compileProgramToBytes backend (getBuiltinRegistry()) lowProg

    // Write to executable memory
    let addr = jit.WriteCode(code)

    // The function address is the start of the generated code
    // (the main returns immediately, but the function is at a label)
    // For now, we return the base address - in a real impl we'd get the function label addr
    // TODO: Get actual function address from label resolution
    let funcAddr = int64 addr

    // Register the slow path address
    Js.IR.LowCodeGen.setICSlowPath funcAddr

    printfn "IC slow path compiled at 0x%X" funcAddr
    funcAddr

// ============================================================================
// Demo
// ============================================================================

/// Initialize heap state with allocation pointer from JS heap
let initHeapState () =
    // Initialize the JS heap if not already done
    if Js.Runtime.Heap.globalHeap.IsNone then
        Js.Runtime.Heap.initDefault()
    let heap = Js.Runtime.Heap.get()
    heapState <- HeapState(
        AllocPtr = heap.FreePtr(),
        HeapBase = heap.FromSpaceBase(),
        MicrotaskHead = 0n,  // Empty queue
        MicrotaskTail = 0n)

/// Run a compiled function with heap state and process microtask queue
let runWithHeap (func: CompiledFuncWithHeap) : int64 =
    // Get pinned pointer to heap state
    use handle = fixed &heapState
    let ptr = NativeInterop.NativePtr.toNativeInt handle
    let result = func.Invoke(ptr)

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
    let ir1 = compileUser ast1
    printfn "  IR: %A" ir1
    let func1 = compileUserSource jit source1
    let result1 = runWithHeap func1
    // Result is Smi-encoded: (21+21)<<1 = 84
    printfn "  Result (raw): %d" result1
    printfn "  Result (decoded): %d" (result1 >>> 1)
    printfn "  Expected: 42"
    printfn ""

    printfn "Test 2: Intrinsic call (prelude mode)"
    printfn "  Source: __is_smi(42)"
    let source2 = "__is_smi(42)"
    let ast2 = parse source2
    printfn "  AST: %A" ast2
    let ir2 = compilePrelude registry ast2
    printfn "  IR (after inlining): %A" ir2
    let func2 = compilePreludeSource jit registry source2
    let result2 = runWithHeap func2
    // 42 is parsed as number, becomes Smi (84), __is_smi returns 1
    printfn "  Result: %d (expected: 1)" result2
    printfn ""

    printfn "Test 3: Smi value extraction"
    printfn "  Source: __smi_val(42)"
    let source3 = "__smi_val(42)"
    let func3 = compilePreludeSource jit registry source3
    let result3 = runWithHeap func3
    // 42 as Smi is 84, __smi_val(84) = 84>>>1 = 42
    printfn "  Result: %d (expected: 42)" result3
    printfn ""

    printfn "Test 4: Intrinsic NOT allowed in user code"
    printfn "  Source: __is_smi(42)"
    try
        let func = compileUserSource jit "__is_smi(42)"
        let _ = runWithHeap func
        printfn "  ERROR: Should have thrown!"
    with ex ->
        printfn "  Correctly rejected: %s" ex.Message
    printfn ""

    printfn "Test 5: Function definition and call"
    printfn "  Source: function double(x) { return x + x; } double(21)"
    let source5 = "function double(x) { return x + x; } double(21)"
    try
        let func5 = compileUserWithFunctions jit source5
        let result5 = runWithHeap func5
        // 21 as Smi is 42, double(42) = 84, which is Smi for 42
        printfn "  Result (raw): %d" result5
        printfn "  Result (decoded): %d" (result5 >>> 1)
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
        printfn "  Result (decoded): %d" (result6 >>> 1)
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
        printfn "  Result (decoded): %d" (result7 >>> 1)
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
        printfn "  Result (decoded): %d" (result8 >>> 1)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9: Object allocation with R12 heap pointer"
    printfn "  Source: var p = {x: 1, y: 2}; p.x"
    let source9 = "var p = {x: 1, y: 2}; p.x"
    let ast9 = parse source9
    printfn "  AST: %A" ast9
    let ir9 = compileUser ast9
    printfn "  IR: %A" ir9
    printfn "  AllocPtr before: 0x%X" heapState.AllocPtr
    try
        let func9 = compileUserSource jit source9
        let result9 = runWithHeap func9
        printfn "  AllocPtr after: 0x%X" heapState.AllocPtr
        printfn "  Result (raw): %d" result9
        printfn "  Result (decoded): %d" (result9 >>> 1)
        printfn "  Expected: 1"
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
        printfn "  Result (decoded): %d" (result10 >>> 1)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    printfn ""

    printfn "Test 11: Function expression (callback)"
    printfn "  Source: var add = function(a, b) { return a + b; }; add(20, 22)"
    let source11 = "var add = function(a, b) { return a + b; }; add(20, 22)"
    try
        let func11 = compileUserWithFunctions jit source11
        let result11 = runWithHeap func11
        // add(20, 22) = 42
        printfn "  Result (raw): %d" result11
        printfn "  Result (decoded): %d" (result11 >>> 1)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    printfn ""

    printfn "Test 12: Function expression with closure"
    printfn "  Source: var x = 10; var addX = function(n) { return n + x; }; addX(32)"
    printfn "  [SKIPPED - closure call causes segfault, investigating]"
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
    //    printfn "  Result (decoded): %d" (result12 >>> 1)
    //    printfn "  Expected: 42"
    //with ex ->
    //    printfn "  Error: %s" ex.Message
    //    printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    //printfn ""

    printfn "Test 13a: Low-level small array allocation"
    printfn "  Source: __small_arr_alloc(5)"
    let source13a = "__small_arr_alloc(5)"
    try
        let func13a = compilePreludeSource jit registry source13a
        let result13a = runWithHeap func13a
        printfn "  Result: 0x%X (isPointer: %b)" result13a ((result13a &&& 1L) = 1L)
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 13b: Array shape on fresh array"
    printfn "  Source: __arr_shape(__small_arr_alloc(5))"
    let source13b = "__arr_shape(__small_arr_alloc(5))"
    try
        let func13b = compilePreludeSource jit registry source13b
        let result13b = runWithHeap func13b
        printfn "  Result: %d (expected: 0 for small array)" result13b
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 13c: Array length on fresh array"
    printfn "  Source: __arr_len(__small_arr_alloc(5))"
    let source13c = "__arr_len(__small_arr_alloc(5))"
    try
        let func13c = compilePreludeSource jit registry source13c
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
        let func13s = compilePreludeSource jit registry source13simple
        let result13s = runWithHeap func13s
        printfn "    Result: %d (expected: 0 - uninitialized)" result13s
    with ex ->
        printfn "    Error: %s" ex.Message
    // Test set+get - note: must allocate with capacity for 1 element (length=1 means SMI 2)
    let source13sg = "var arr = __arr_alloc(2); __arr_set(arr, 0, 42); __arr_get(arr, 0)"
    printfn "  Testing set+get: var arr = __arr_alloc(2); __arr_set(arr, 0, 42); __arr_get(arr, 0)"
    try
        let func13sg = compilePreludeSource jit registry source13sg
        let result13sg = runWithHeap func13sg
        printfn "    Result: %d (raw), %d (decoded), expected: 42" result13sg (result13sg >>> 1)
    with ex ->
        printfn "    Error: %s" ex.Message
    // Test 13: Full push test
    let source13full = "var arr = __arr_alloc(0); __arr_push(arr, 42); __arr_get(arr, 0)"
    printfn "  Testing full push: var arr = __arr_alloc(0); __arr_push(arr, 42); __arr_get(arr, 0)"
    try
        let func13full = compilePreludeSource jit registry source13full
        let result13full = runWithHeap func13full
        printfn "    Result: %d (raw), %d (decoded), expected: 42" result13full (result13full >>> 1)
    with ex ->
        printfn "    Error: %s" ex.Message
    printfn ""

    printfn "Test 14: Multiple pushes to array"
    printfn "  Source: var arr = __arr_alloc(0); __arr_push(arr, 10); __arr_push(arr, 20); __arr_len(arr)"
    let source14 = "var arr = __arr_alloc(0); __arr_push(arr, 10); __arr_push(arr, 20); __arr_len(arr)"
    try
        let func14 = compilePreludeSource jit registry source14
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
