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
module NewPipeline = Js.IR.NewPipeline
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
/// Layout matches RuntimeContext offsets for fields used by JIT code.
/// Fields at specific offsets: AllocPtr(0), HeapBase(8), ShapeTableBase(16), ShapeCount(24),
/// MicrotaskHead(32), MicrotaskTail(40), ExceptionHandlerChain(112).
/// Buffer sized to 136 bytes to cover all fields through offset 128.
[<Struct; StructLayout(LayoutKind.Sequential)>]
type HeapState =
    val mutable AllocPtr: nativeint       // offset 0
    val mutable HeapBase: nativeint       // offset 8
    val mutable ShapeTableBase: nativeint // offset 16 (IC slow path reads this)
    val mutable ShapeCount: nativeint     // offset 24 (obj_set_prop reads this)
    val mutable MicrotaskHead: nativeint  // offset 32
    val mutable MicrotaskTail: nativeint  // offset 40

/// Global heap state stored as a pinned byte array for stable addressing
/// 136 bytes to cover ExceptionHandlerChain at offset 112 + MicrotaskQueue at 120/128
let private heapStateBuffer = Array.zeroCreate<byte> 136
let private heapStateHandle = GCHandle.Alloc(heapStateBuffer, GCHandleType.Pinned)
let private heapStatePtr = heapStateHandle.AddrOfPinnedObject()

/// Read/write heap state fields at stable pinned address
let private readHeapStateField (offset: int) = Marshal.ReadIntPtr(heapStatePtr + nativeint offset)
let private writeHeapStateField (offset: int) (value: nativeint) = Marshal.WriteIntPtr(heapStatePtr + nativeint offset, value)

/// Get heap base from heap state (for diagnostics)
let getHeapStateBase () = readHeapStateField 8

/// Get allocation pointer from heap state (JIT's current allocPtr)
let getHeapStateAllocPtr () = readHeapStateField 0

/// Shape table for IC slow path (pinned in memory)
let private maxShapes = 1024
let private shapeTableBuffer = Array.zeroCreate<byte> (maxShapes * ShapeDescriptorSize)
let private shapeTableHandle = GCHandle.Alloc(shapeTableBuffer, GCHandleType.Pinned)
let private shapeTableBase = int64 (shapeTableHandle.AddrOfPinnedObject())

/// Sync all registered shapes to the shape table
/// Must be called after compilation (when all shapes are known) and before JIT execution
let syncShapeTable () =
    let allShapes = Js.Object.Shape.registry.AllShapes()
    // printfn "  syncShapeTable: %d shapes" (List.length allShapes)
    for shape in allShapes do
        // Shape ID format: (counter << 8) | HeapTag, so table index is (shapeId >> 8)
        let tableIndex = shape.Id >>> 8
        if tableIndex >= 0L && tableIndex < int64 maxShapes then
            let propsWithHash =
                shape.PropertyMap
                |> Seq.map (fun kv -> (Js.Runtime.Builtins.hashPropertyName kv.Key, kv.Value))
                |> Seq.toList
            Js.Runtime.Builtins.writeShapeDescriptor shapeTableBase shape.Id propsWithHash
    // Update ShapeTableBase at offset 16 and ShapeCount at offset 24
    writeHeapStateField 16 (nativeint shapeTableBase)
    writeHeapStateField 24 (nativeint (List.length allShapes))

/// Get pointer to heap state (stable pinned address)
let private getHeapStatePtr () = heapStatePtr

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

/// Reusable large-stack worker thread to avoid creating 64MB threads per compilation.
/// The thread blocks on a semaphore waiting for work, executes it, and signals completion.
let private workerWork = System.Threading.SemaphoreSlim(0, 1)
let private workerDone = System.Threading.SemaphoreSlim(0, 1)
let mutable private workerFunc: (unit -> unit) = fun () -> ()
let private workerThread =
    let t = System.Threading.Thread(
        (fun () ->
            while true do
                workerWork.Wait()
                workerFunc()
                workerDone.Release() |> ignore
        ), 64 * 1024 * 1024)
    t.IsBackground <- true
    t.Start()
    t

/// Run a function on the reusable large-stack thread
let private runWithLargeStack (f: unit -> 'T) : 'T =
    let mutable result = Unchecked.defaultof<'T>
    let mutable exn: System.Exception = null
    workerFunc <- fun () ->
        try result <- f()
        with e -> exn <- e
    workerWork.Release() |> ignore
    workerDone.Wait()
    if exn <> null then raise exn
    result

/// Compile HL.Module through the selected pipeline to CpsProgram
let private compileModuleToCps (prog: HL.Module) : CpsConvert.CpsProgram =
    if NewPipeline.useNewPipeline then
        NewPipeline.compileNew prog
    else
        let anfProg = ANF.anfModule prog
        CpsConvert.convertModule anfProg

/// Accumulated timing stats for compilation phases (milliseconds)
let mutable private timeCps = 0L
let mutable private timeLinearity = 0L
let mutable private timeLower = 0L
let mutable private timeCodegen = 0L
let mutable private timeTotal = 0L
let mutable private compileCount = 0

let dumpTimingStats () =
    if compileCount > 0 then
        eprintfn "[compile-stats] %d compilations: cps=%dms linearity=%dms lower=%dms codegen=%dms total=%dms"
            compileCount timeCps timeLinearity timeLower timeCodegen timeTotal

/// Compile HL.Expr through full pipeline to machine code
let compileIRToMachineCode (backend: IBackend) (jit: JitCompiler) (ir: HL.Expr) : nativeint =
    runWithLargeStack (fun () ->
        LowerToLowIR.heapBaseAddr <- int64 (readHeapStateField 8)
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let prog: HL.Module = { Functions = []; Main = ir }
        let cpsProg = compileModuleToCps prog
        let t1 = sw.ElapsedMilliseconds
        let linearProg = Linearity.linearizeProgram cpsProg
        let t2 = sw.ElapsedMilliseconds
        let lowProg = LowerToLowIR.lowerProgram linearProg
        let t3 = sw.ElapsedMilliseconds
        let code = compileProgramToBytes backend (getBuiltinRegistry()) lowProg
        let t4 = sw.ElapsedMilliseconds
        compileCount <- compileCount + 1
        timeCps <- timeCps + t1; timeLinearity <- timeLinearity + (t2-t1)
        timeLower <- timeLower + (t3-t2); timeCodegen <- timeCodegen + (t4-t3)
        timeTotal <- timeTotal + t4
        jit.WriteCode(code)
    )

/// Compile Module (with functions) through full pipeline to machine code
let compileProgramToMachineCode (backend: IBackend) (jit: JitCompiler) (prog: HL.Module) : nativeint =
    runWithLargeStack (fun () ->
        // Set up funcTable callbacks and heap base for Linearity closure format
        LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
        LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
        LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
        LowerToLowIR.heapBaseAddr <- int64 (readHeapStateField 8)  // HeapBase at offset 8
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let cpsProg = compileModuleToCps prog
        let t1 = sw.ElapsedMilliseconds
        let linearProg = Linearity.linearizeProgram cpsProg
        let t2 = sw.ElapsedMilliseconds
        let lowProg = LowerToLowIR.lowerProgram linearProg
        let t3 = sw.ElapsedMilliseconds
        let (code, labelOffsets) = compileProgramToBytesWithLabels backend (getBuiltinRegistry()) lowProg
        let t4 = sw.ElapsedMilliseconds
        compileCount <- compileCount + 1
        timeCps <- timeCps + t1; timeLinearity <- timeLinearity + (t2-t1)
        timeLower <- timeLower + (t3-t2); timeCodegen <- timeCodegen + (t4-t3)
        timeTotal <- timeTotal + t4
        let codeBase = jit.WriteCode(code)
        // Patch FuncTable entries with absolute function addresses
        // JsToIR closure funcTable entries
        let funcTableIndices = Js.Compile.JsToIR.getLastFuncTableIndices()
        for KeyValue(funcName, ftIdx) in funcTableIndices do
            match Map.tryFind funcName labelOffsets with
            | Some byteOffset ->
                let absAddr = int64 codeBase + int64 byteOffset
                Js.Runtime.FuncTable.patch ftIdx absAddr
            | None -> ()
        // Linearity continuation funcTable entries
        let linearityFtIndices = LowerToLowIR.getLinearityFuncTableIndices()
        let mutable patchCount = 0
        let mutable missCount = 0
        for KeyValue(funcName, ftIdx) in linearityFtIndices do
            match Map.tryFind funcName labelOffsets with
            | Some byteOffset ->
                let absAddr = int64 codeBase + int64 byteOffset
                Js.Runtime.FuncTable.patch ftIdx absAddr
                patchCount <- patchCount + 1
            | None ->
                eprintfn "WARNING: Linearity funcTable entry '%s' (idx=%d) not found in labels" funcName ftIdx
                missCount <- missCount + 1
        if missCount > 0 then
            eprintfn "  Linearity funcTable: %d patched, %d missing (of %d)" patchCount missCount linearityFtIndices.Count
        codeBase
    )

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
    // Sync shapes to shape table for IC slow path
    syncShapeTable()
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

/// Compile an ES module file (with import/export) through the module graph
let compileModuleFile (jit: JitCompiler) (entryPath: string) : CompiledFuncWithHeap =
    let backend = X64Backend() :> IBackend
    let modules = Js.Compile.ModuleLoader.resolveModules entryPath
    let prog = Js.Compile.JsToIR.compileModuleGraph modules
    syncShapeTable()
    let addr = compileProgramToMachineCode backend jit prog
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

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

/// Compile the obj_set_prop intrinsic (runtime property setting by string name)
let compileObjSetProp (jit: JitCompiler) (ctxAddr: int64) : int64 =
    let backend = X64Backend() :> IBackend
    let intrinsic = createObjSetPropIntrinsic ctxAddr
    let funDef : HL.FunDef = {
        Name = "__obj_set_prop"
        Params = intrinsic.Parameters
        ResultCount = 1
        Body = intrinsic.Body
    }
    let prog : HL.Module = {
        Functions = [funDef]
        Main = HL.Return [HL.Const 0L]
    }
    let anfProg = ANF.anfModule prog
    let cpsProg = CpsConvert.convertModule anfProg
    let linearProg = Linearity.linearizeProgram cpsProg
    let lowProg = LowerToLowIR.lowerProgram linearProg
    match lowProg.Functions with
    | [lowFunc] ->
        let code = compileFunctionToBytes backend (getBuiltinRegistry()) lowFunc
        let addr = jit.WriteCode(code)
        let funcAddr = int64 addr
        // Register as a builtin so HL.Builtin("__obj_set_prop", ...) can call it
        Js.Runtime.BuiltinRegistry.registerByAddress "__obj_set_prop" funcAddr 3
        printfn "obj_set_prop compiled at 0x%X" funcAddr
        funcAddr
    | _ ->
        failwith "Expected exactly one function in obj_set_prop program"

/// Initialize IC slow paths - must be called after heap is initialized and before any IC usage
let initializeIC (jit: JitCompiler) =
    let ctxPtr = getHeapStatePtr()
    let ctxAddr = int64 ctxPtr
    printfn "Initializing IC slow path with context at 0x%X" ctxAddr
    compileICSlowPath jit ctxAddr |> ignore
    compileObjSetProp jit ctxAddr |> ignore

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
    writeHeapStateField 0 allocPtr
    writeHeapStateField 8 heapBase
    writeHeapStateField 16 (nativeint shapeTableBase)
    writeHeapStateField 24 0n  // ShapeCount (initialized by syncShapeTable)
    writeHeapStateField 32 0n  // MicrotaskHead
    writeHeapStateField 40 0n  // MicrotaskTail

/// Convert a JIT return value (32-bit offset-based) to absolute address for managed code
/// Heap pointers (tag=000, non-zero) are offsets from heapBase that need conversion.
/// Other values (Smi, null, undefined, true, false) pass through unchanged.
let jitValueToManaged (v: int64) : int64 =
    let tag = v &&& 7L
    if tag = 0L && v <> 0L then
        // Heap pointer offset: convert to absolute address
        int64 (readHeapStateField 8) + v
    else
        v

/// Run a compiled function with heap state and process microtask queue
let runWithHeap (func: CompiledFuncWithHeap) : int64 =
    // Sync HeapState.AllocPtr with F# heap's nextFree before running JIT code
    // This ensures JIT doesn't overwrite F# allocations
    let heap = Js.Runtime.Heap.get()
    writeHeapStateField 0 (heap.FreePtr())

    let result = func.Invoke(heapStatePtr)

    // Sync F# heap's nextFree with JIT's updated AllocPtr
    // This ensures F# allocations don't overwrite JIT allocations
    Js.Runtime.Heap.syncWithJitAllocPtr (readHeapStateField 0)

    // Process microtask queue (promise continuations)
    // Queue node layout: [callback:8][arg:8][next:8]
    let mutable iterations = 0
    let maxIterations = 10000  // Prevent infinite loops
    while readHeapStateField 32 <> 0n && iterations < maxIterations do
        iterations <- iterations + 1
        let nodePtr = readHeapStateField 32  // MicrotaskHead
        let callback = Marshal.ReadInt64(nodePtr, 0)
        let arg = Marshal.ReadInt64(nodePtr, 8)
        let next = Marshal.ReadInt64(nodePtr, 16)

        // Update queue head
        writeHeapStateField 32 (nativeint next)  // MicrotaskHead
        if next = 0L then
            writeHeapStateField 40 0n  // MicrotaskTail

        // Call the callback with the argument
        // Callback signature: (heapState: nativeint, arg: int64) -> int64
        if callback <> 0L then
            let callbackPtr = nativeint callback
            let callbackDelegate = Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(callbackPtr)
            callbackDelegate.Invoke(heapStatePtr) |> ignore

    // Convert JIT result from offset-based to absolute for managed code
    jitValueToManaged result

let demo () =
    printfn ""
    printfn "=========================================="
    printfn "JS → IR COMPILER WITH INTRINSIC INLINING"
    printfn "=========================================="
    printfn ""

    // Initialize heap state
    initHeapState()
    printfn "Heap initialized. AllocPtr = 0x%X" (readHeapStateField 0)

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
    printfn "  AllocPtr before: 0x%X" (readHeapStateField 0)
    try
        let func9 = compileUserWithFunctions jit source9
        let result9 = runWithHeap func9
        printfn "  AllocPtr after: 0x%X" (readHeapStateField 0)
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
