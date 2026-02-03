/// Prelude loader - compiles and runs prelude.js to initialize global objects
/// The prelude has access to __ builtins that user code cannot access
module Js.Runtime.Prelude

open System
open System.IO
open Js.Lang.Parser
open Js.Compile.JsToIR
open Js.Compile.Compile
open Js.Runtime.Builtins

/// The prelude JavaScript source
/// Defines global objects that user code can access
/// Methods are real functions that call __ intrinsics
let private preludeSource = """
// Define Math methods as named functions
function mathAbs(x) { return __smi_abs(x); }
function mathMin(a, b) { return __smi_min(a, b); }
function mathMax(a, b) { return __smi_max(a, b); }
function mathFloor(x) { return __smi_floor(x); }

// Global objects container
var __globals = {
    Math: {
        PI: 3,
        E: 2,
        abs: mathAbs,
        min: mathMin,
        max: mathMax,
        floor: mathFloor
    }
};
__globals
"""

/// Compiled prelude state
type PreludeState = {
    /// Array constructor/prototype
    ArrayConstructor: int64
    ArrayPrototype: int64
    /// Promise constructor
    PromiseConstructor: int64
    /// Math object
    MathObject: int64
}

/// Load and compile the prelude
/// Returns the global bindings created by the prelude
let load (jit: Js.Asm.Jit.JitCompiler) (registry: IntrinsicRegistry) : unit =
    printfn "Loading prelude..."

    // Debug: print what we're compiling
    printfn "  Prelude source:\n%s" preludeSource

    // Parse and analyze
    let ast = Js.Lang.Parser.parse preludeSource
    printfn "  AST: %A" (ast |> List.truncate 3)

    // Compile to IR to see what's generated
    let prog = Js.Compile.JsToIR.compileProgramToIR (Some registry) ast
    printfn "  Functions: %A" (prog.Functions |> List.map (fun f -> f.Name, f.Params))
    printfn "  Main IR (truncated): %s" (Js.IR.HighLang.prettyPrint prog.Main |> fun s -> if s.Length > 8000 then s.Substring(0, 8000) + "..." else s)

    // Compile with builtin access (prelude mode)
    let func = compilePreludeSource jit registry preludeSource

    // Run to initialize globals - returns the __globals object
    let result = runWithHeap func

    // Check what we got back
    let tag = result &&& 7L
    printfn "  DEBUG: Prelude returned 0x%016X (tag=%d)" result tag

    if tag = 0L && result <> 0L then
        // Got the globals object
        let globalsPtr = nativeint result
        printfn "  DEBUG: __globals object at %A" globalsPtr

        // Helper to get property value
        let getGlobalProp name =
            let value = Js.Object.JsObject.getProperty globalsPtr name
            value.Bits

        // Debug: Check Math object immediately
        let mathBits = getGlobalProp "Math"
        printfn "  DEBUG: Math object bits = 0x%016X (tag=%d)" mathBits (mathBits &&& 7L)
        if mathBits &&& 7L = 0L && mathBits <> 0L then
            let mathPtr = nativeint mathBits
            let mathShape = Js.Object.JsObject.readShapeId mathPtr
            printfn "  DEBUG: Math at %A, shapeId=%d" mathPtr mathShape
            // Dump raw bytes for first 24 bytes of Math object
            for i in 0..5 do
                let offset = i * 4
                let raw = System.Runtime.InteropServices.Marshal.ReadInt32(mathPtr + nativeint offset)
                printfn "  DEBUG: Math[%d] (offset %d) = 0x%08X" i offset raw

        // Extract and register each global
        let globalNames = ["Math"; "console"; "Array"; "Object"]
        let mutable registered = 0
        for name in globalNames do
            let value = getGlobalProp name
            if value <> Js.Value.Tagged.jsUndefined then
                Js.Runtime.Builtins.setGlobal name value
                registered <- registered + 1

        printfn "  Prelude loaded (%d globals)" registered
    else
        printfn "  Prelude failed to return globals object (tag=%d)" tag

/// Check if a name is a global (defined by prelude)
let isGlobal (name: string) : bool =
    match name with
    | "Array" | "Promise" | "Math" | "Object" | "console" -> true
    | "undefined" | "null" | "true" | "false" -> true
    | "globalThis" -> true
    | _ -> false
