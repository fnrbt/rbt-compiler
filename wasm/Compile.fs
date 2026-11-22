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
module Pipeline = Js.IR.Pipeline
module CpsConvert = Js.IR.CpsConvert
module Linearity = Js.IR.Linearity
module LowerToLowIR = Js.IR.LowerToLowIR

// ============================================================================
// Compiled Function Types
// ============================================================================

/// Compiled WASM function: contextPtr -> result
/// Uses the same calling convention as JS: takes RuntimeContext pointer in RDI
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type CompiledFunc = delegate of nativeint -> int64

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

/// Compile HighLang Module to machine code
let compileProgramToMachineCode (backend: IBackend) (jit: JitCompiler) (prog: HL.Module) : nativeint =
    // HighLang -> CPS -> Linearity -> LowIR
    let cpsModule = Pipeline.compile prog
    let linearModule = Linearity.linearizeProgram cpsModule
    let lowModule = LowerToLowIR.lowerProgram linearModule false false

    // Generic barriers test whether a store targets the JS heap's old generation.
    // Linear memory is a separately pinned allocation, so the guard skips it.
    // Do not toggle LowCodeGen's process-wide barrier flag: concurrent JS
    // compilation must continue to emit its write barriers.
    let code = LowCodeGen.compileProgramToBytes backend BuiltinRegistry.empty lowModule false

    // Write to executable memory
    jit.WriteCode(code)

/// Compile WASM bytes with test arguments, using a specific memory pointer baked into the IR
let compileWasmWithArgs (jit: JitCompiler) (wasmBytes: byte[]) (testArgs: int64 list) (memPtr: int64) : CompiledFunc =
    let backend = X64Backend() :> IBackend

    // Parse WASM binary
    let wasmModule = parse wasmBytes

    // Translate to IR with test args and baked-in memory pointer
    let irProgram = translateModuleWithArgs wasmModule testArgs memPtr

    // Compile through pipeline
    let addr = compileProgramToMachineCode backend jit irProgram

    // Create callable delegate (takes contextPtr, same as JS compiled functions)
    Marshal.GetDelegateForFunctionPointer<CompiledFunc>(addr)

/// Compile WASM bytes to executable function (no test args)
let compileWasm (jit: JitCompiler) (wasmBytes: byte[]) (memPtr: int64) : CompiledFunc =
    compileWasmWithArgs jit wasmBytes [] memPtr

/// Compile WASM bytes for callable exports.
/// Arguments are read from a pinned int64[] buffer at argsPtr:
///   slot 0 = function index to call, slots 1..N = arguments
let compileWasmCallable (jit: JitCompiler) (wasmBytes: byte[]) (memPtr: int64) (argsPtr: int64) : CompiledFunc =
    let backend = X64Backend() :> IBackend
    let wasmModule = parse wasmBytes
    let irProgram = translateModuleCallable wasmModule memPtr argsPtr
    let addr = compileProgramToMachineCode backend jit irProgram
    Marshal.GetDelegateForFunctionPointer<CompiledFunc>(addr)

/// Get exported function names and indices from parsed WASM bytes
let getExports (wasmBytes: byte[]) : (string * int) list =
    let wasmModule = parse wasmBytes
    wasmModule.Exports
    |> List.choose (fun e ->
        match e.Desc with
        | Wasm.ExportFunc i -> Some (e.Name, i)
        | _ -> None)

/// Get function type info: maps funcIdx → FuncType for all defined functions
let getFuncTypes (wasmBytes: byte[]) : Map<int, Wasm.FuncType> =
    let wasmModule = parse wasmBytes
    let numImported = wasmModule.Imports |> List.filter (fun i -> match i.Desc with | Wasm.ImportFunc _ -> true | _ -> false) |> List.length
    wasmModule.Functions
    |> List.mapi (fun i typeIdx ->
        let funcIdx = numImported + i
        let funcType = wasmModule.Types.[typeIdx]
        (funcIdx, funcType))
    |> Map.ofList

/// Get memory requirements from parsed WASM bytes (initial pages)
let getMemoryPages (wasmBytes: byte[]) : int =
    let wasmModule = parse wasmBytes
    match wasmModule.Memories with
    | [] -> 0
    | mem :: _ -> mem.Min

/// Compile WASM file to executable function
let compileWasmFile (jit: JitCompiler) (path: string) (memPtr: int64) : CompiledFunc =
    let bytes = System.IO.File.ReadAllBytes(path)
    compileWasm jit bytes memPtr

// ============================================================================
// Execution
// ============================================================================

/// Run a compiled WASM function with the given context pointer
/// The caller must provide the JS RuntimeContext pointer (e.g. from Js.Runtime.Context.contextPtr)
let run (func: CompiledFunc) (contextPtr: nativeint) : int64 =
    func.Invoke(contextPtr)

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
    printfn "Main:"
    printfn "  %s" (HL.prettyPrint prog.Main)
