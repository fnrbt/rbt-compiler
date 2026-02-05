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
/// Simplified to avoid crashes during development
let private preludeSource = """
// Simplified prelude - return globals object with Math
var Math = { PI: 3 };
var __globals = {
    Math: Math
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
let load (jit: Js.Asm.Jit.JitCompiler) : unit =
    printfn "Loading prelude..."

    // Debug: print what we're compiling
    printfn "  Prelude source:\n%s" preludeSource

    // Parse and analyze
    let ast = Js.Lang.Parser.parse preludeSource
    printfn "  AST: %A" (ast |> List.truncate 3)

    // Compile to IR to see what's generated
    let prog = Js.Compile.JsToIR.compileProgramToIR ast
    printfn "  Functions: %A" (prog.Functions |> List.map (fun f -> f.Name, f.Params))
    printfn "  Main IR (truncated): %s" (Js.IR.HighLang.prettyPrint prog.Main |> fun s -> if s.Length > 8000 then s.Substring(0, 8000) + "..." else s)

    // Compile with builtin access
    let func = compileWithFunctions jit preludeSource

    // Run to initialize globals - returns the __globals object
    let result = runWithHeap func

    // Check what we got back
    let tag = result &&& 7L

    if tag = 0L && result <> 0L then
        // Got the globals object
        let globalsPtr = nativeint result

        // Helper to get property value
        let getGlobalProp name =
            let value = Js.Object.JsObject.getProperty globalsPtr name
            value.Bits

        // Extract and register each global
        let globalNames = ["Math"; "console"; "Array"; "Object"]
        let mutable registered = 0
        for name in globalNames do
            let value = getGlobalProp name
            if value <> Js.Value.Tagged.jsUndefined then
                Js.Runtime.Builtins.setGlobal name value
                registered <- registered + 1

        // Set Math.PI to actual value (JIT can't handle float literals)
        match Js.Runtime.Builtins.tryGetGlobal "Math" with
        | Some mathAddr ->
            let mathPtr = nativeint mathAddr
            let piValue = Js.Runtime.Heap.allocNumber System.Math.PI
            Js.Object.JsObject.setProperty mathPtr "PI" piValue |> ignore
        | None -> ()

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
