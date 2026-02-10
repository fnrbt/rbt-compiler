/// Prelude loader - compiles and runs prelude.js to initialize global objects
/// The prelude has access to __ builtins that user code cannot access
module Js.Runtime.Prelude

open System
open System.IO
open Js.Lang.Parser
open Js.Compile.JsToIR
open Js.Compile.Compile
open Js.Runtime.NetRuntime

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
    // Parse and analyze
    let ast = Js.Lang.Parser.parse preludeSource

    // Compile with builtin access
    let func = compileWithFunctions jit preludeSource

    // Run to initialize globals - returns the __globals object
    let result = runWithHeap func

    // Check what we got back (raw 32-bit tagged value in int64)
    let tag = result &&& 7L

    if tag = 0L && result <> 0L then
        // Got the globals object - convert heap offset to absolute pointer
        let globalsPtr = nativeint (Js.Compile.Compile.jitValueToAbsolute result)

        // Helper to get property value
        let getGlobalProp name =
            let value = Js.Object.JsObject.getProperty globalsPtr name
            int64 value.Bits

        // Extract and register each global
        let globalNames = ["Math"; "console"; "Array"; "Object"]
        let mutable registered = 0
        for name in globalNames do
            let value = getGlobalProp name
            if int32 value <> Js.Value.Tagged.jsUndefined then
                Js.Runtime.NetRuntime.setGlobal name value
                registered <- registered + 1

        // Set Math.PI to actual value (JIT can't handle float literals)
        match Js.Runtime.NetRuntime.tryGetGlobal "Math" with
        | Some mathAddr ->
            // mathAddr is a tagged heap offset (int64), convert to absolute pointer
            let mathPtr = nativeint (Js.Value.Tagged.heapAbsolute (int32 mathAddr))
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
    | "parseInt" | "Number" | "String" -> true
    | "undefined" | "null" | "true" | "false" -> true
    | "globalThis" -> true
    | _ -> false
