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
/// For now, objects are markers - methods are handled by the compiler
let private preludeSource = """
// Global objects container with numeric constants
var __globals = {
    Math: {
        PI: 3,
        E: 2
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

    // Compile with builtin access (prelude mode)
    let func = compilePreludeSource jit registry preludeSource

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
