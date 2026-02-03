/// WASM Compiler - Main compilation pipeline
/// WASM binary -> Parse -> IR -> LinearCPS -> LowIR -> x64
module WasmEngine.Compile

open System.Runtime.InteropServices
open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.Asm.Jit
open WasmEngine.Parser
open WasmEngine.ToIR
open Js.IR.Types
module Wasm = WasmEngine.Ast
module HL = Js.IR.HighLang
module LowIR = Js.IR.LowIR
module LowCodeGen = Js.IR.LowCodeGen
module ANF = Js.IR.ANF
module CpsConvert = Js.IR.CpsConvert
module Linearity = Js.IR.Linearity
module LowerToLowIR = Js.IR.LowerToLowIR

// ============================================================================
// Compiled Function Types
// ============================================================================

/// Compiled WASM function: memBase -> result
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type CompiledFunc = delegate of nativeint -> int64

/// Simple compiled function (no args)
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type SimpleFunc = delegate of unit -> int64

// ============================================================================
// WASM Runtime State
// ============================================================================

/// Runtime state for WASM execution
type WasmRuntime = {
    Memory: byte[]
    MemoryHandle: System.Runtime.InteropServices.GCHandle
    MemoryPtr: nativeint
    Globals: int64[]
}

/// Create a WASM runtime with the specified memory size (in pages, 64KB each)
let createRuntime (memoryPages: int) =
    let memSize = memoryPages * 65536
    let memory = Array.zeroCreate<byte> memSize
    let handle = GCHandle.Alloc(memory, GCHandleType.Pinned)
    let ptr = handle.AddrOfPinnedObject()
    {
        Memory = memory
        MemoryHandle = handle
        MemoryPtr = ptr
        Globals = Array.zeroCreate 16  // Up to 16 globals
    }

/// Free runtime resources
let freeRuntime (rt: WasmRuntime) =
    rt.MemoryHandle.Free()

// ============================================================================
// Compilation Pipeline
// ============================================================================

/// Compile HighLang Expr through full pipeline to machine code
let compileIRToMachineCode (backend: IBackend) (jit: JitCompiler) (ir: HL.Expr) : nativeint =
    // Wrap in module
    let hlModule: HL.Module = { Functions = []; Main = ir }

    // HighLang -> ANF -> CPS -> Linearity -> LowIR
    let anfModule = ANF.anfModule hlModule
    let cpsModule = CpsConvert.convertModule anfModule
    let linearModule = Linearity.linearizeProgram cpsModule
    let lowModule = LowerToLowIR.lowerProgram linearModule

    // LowIR -> machine code bytes
    let code = LowCodeGen.compileToBytes backend BuiltinRegistry.empty lowModule.Main

    // Write to executable memory
    jit.WriteCode(code)

/// Compile HighLang Module to machine code
let compileProgramToMachineCode (backend: IBackend) (jit: JitCompiler) (prog: HL.Module) : nativeint =
    // HighLang -> ANF -> CPS -> Linearity -> LowIR
    let anfModule = ANF.anfModule prog
    let cpsModule = CpsConvert.convertModule anfModule
    let linearModule = Linearity.linearizeProgram cpsModule
    let lowModule = LowerToLowIR.lowerProgram linearModule

    // LowIR Program -> machine code bytes
    let code = LowCodeGen.compileProgramToBytes backend BuiltinRegistry.empty lowModule

    // Write to executable memory
    jit.WriteCode(code)

/// Compile WASM bytes with test arguments
let compileWasmWithArgs (jit: JitCompiler) (wasmBytes: byte[]) (testArgs: int64 list) : CompiledFunc =
    let backend = X64Backend() :> IBackend

    // Parse WASM binary
    let wasmModule = parse wasmBytes

    // Translate to IR with test args
    let irProgram = translateModuleWithArgs wasmModule testArgs

    // Compile through pipeline
    let addr = compileProgramToMachineCode backend jit irProgram

    // Create callable delegate
    Marshal.GetDelegateForFunctionPointer<CompiledFunc>(addr)

/// Compile WASM bytes to executable function (no test args)
let compileWasm (jit: JitCompiler) (wasmBytes: byte[]) : CompiledFunc =
    compileWasmWithArgs jit wasmBytes []

/// Compile WASM file to executable function
let compileWasmFile (jit: JitCompiler) (path: string) : CompiledFunc =
    let bytes = System.IO.File.ReadAllBytes(path)
    compileWasm jit bytes

// ============================================================================
// Execution
// ============================================================================

/// Run a compiled WASM function with runtime
let run (func: CompiledFunc) (rt: WasmRuntime) : int64 =
    func.Invoke(rt.MemoryPtr)

/// Compile and run WASM bytes
let compileAndRun (wasmBytes: byte[]) : int64 =
    use jit = new JitCompiler(1024 * 1024)  // 1MB code buffer
    let func = compileWasm jit wasmBytes
    let rt = createRuntime 1  // 1 page = 64KB
    try
        run func rt
    finally
        freeRuntime rt

/// Compile and run WASM file
let compileAndRunFile (path: string) : int64 =
    let bytes = System.IO.File.ReadAllBytes(path)
    compileAndRun bytes

// ============================================================================
// Debugging Utilities
// ============================================================================

/// Dump parsed WASM module info
let dumpModule (m: Wasm.Module) =
    printfn "WASM Module:"
    printfn "  Types: %d" m.Types.Length
    printfn "  Imports: %d" m.Imports.Length
    printfn "  Functions: %d" m.Functions.Length
    printfn "  Tables: %d" m.Tables.Length
    printfn "  Memories: %d" m.Memories.Length
    printfn "  Globals: %d" m.Globals.Length
    printfn "  Exports: %d" m.Exports.Length
    printfn "  Code: %d functions" m.Code.Length
    printfn "  Data: %d segments" m.Data.Length
    printfn ""

    printfn "Types:"
    for i, t in List.indexed m.Types do
        let ps = t.Params |> List.map (sprintf "%A") |> String.concat ", "
        let rs = t.Results |> List.map (sprintf "%A") |> String.concat ", "
        printfn "  [%d] (%s) -> (%s)" i ps rs

    printfn ""
    printfn "Exports:"
    for e in m.Exports do
        match e.Desc with
        | Wasm.ExportFunc i -> printfn "  %s -> func[%d]" e.Name i
        | Wasm.ExportTable i -> printfn "  %s -> table[%d]" e.Name i
        | Wasm.ExportMem i -> printfn "  %s -> memory[%d]" e.Name i
        | Wasm.ExportGlobal i -> printfn "  %s -> global[%d]" e.Name i

    printfn ""
    printfn "Functions:"
    for i, code in List.indexed m.Code do
        let numLocals = code.Locals |> List.sumBy (fun l -> l.Count)
        printfn "  [%d] type[%d], %d locals, %d instructions"
            i code.TypeIdx numLocals code.Body.Length

/// Dump IR module
let dumpIR (prog: HL.Module) =
    printfn "IR Module:"
    printfn "  Functions: %d" prog.Functions.Length
    for func in prog.Functions do
        let paramsStr = func.Params |> String.concat ", "
        printfn "  %s(%s):" func.Name paramsStr
        printfn "    %s" (HL.prettyPrint func.Body)
    printfn ""
    printfn "Main:"
    printfn "  %s" (HL.prettyPrint prog.Main)
