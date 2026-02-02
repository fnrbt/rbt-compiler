/// BuiltinRegistry: Pre-compiled runtime functions
/// Builtins are implemented in QuoteLang, compiled once, and called by name
module Js.Runtime.BuiltinRegistry

open System
open System.Collections.Generic
open Microsoft.FSharp.Quotations
open Js.Asm.Jit
open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.QuoteLang.TypedPtr
open Js.QuoteLang.QuoteLang  // For allocPtr, allocPtrSet
open Js.Runtime.Promise
open Js.Runtime.Microtask

module HL = Js.IR.HighLang
module Low = Js.IR.LowIR
module ANF = Js.IR.ANF
module CpsConvert = Js.IR.CpsConvert
module Linearity = Js.IR.Linearity
module LowerToLowIR = Js.IR.LowerToLowIR
module QLang = Js.QuoteLang.Compile

// ============================================================================
// Registry State
// ============================================================================

/// Compiled builtin: name, address, parameter count
type CompiledBuiltin = {
    Name: string
    Address: int64
    ParamCount: int
}

/// Global registry state
let mutable private builtins: Map<string, CompiledBuiltin> = Map.empty
let mutable private jit: JitCompiler option = None
let mutable private initialized = false

// ============================================================================
// Compilation Pipeline
// ============================================================================

/// Compile a QuoteLang body to machine code as a callable function
/// Uses internal calling convention (args on stack at [rbp+16], [rbp+24], ...)
let private compileBuiltin (jitCompiler: JitCompiler) (backend: IBackend) (name: string) (parameters: string list) (body: HL.Expr) : int64 =
    // Create function definition
    let funDef: HL.FunDef = {
        Name = name
        Params = parameters
        ResultCount = 1
        Body = body
    }

    // Wrap in module for pipeline - use dummy main since we only extract the function
    let hlModule: HL.Module = {
        Functions = [funDef]
        Main = HL.Return [HL.Const 0L]
    }

    // Compile through proper pipeline: HL → ANF → CPS → Linearity → LowIR
    let anfModule = ANF.anfModule hlModule
    let cpsModule = CpsConvert.convertModule anfModule
    let linearModule = Linearity.linearizeProgram cpsModule
    // Debug: print Linear CPS
    let linearFunc = linearModule.Functions |> List.find (fun f -> f.Name = name)
    printfn "    Linear for %s: %s" name (Linearity.prettyExpr "      " linearFunc.Body)
    let lowModule = LowerToLowIR.lowerProgram linearModule

    // Find the function in the compiled module
    let lowFun = lowModule.Functions |> List.find (fun f -> f.Name = name)
    let code = Js.IR.LowCodeGen.compileFunctionToBytes backend Js.IR.Types.BuiltinRegistry.empty lowFun

    // Write to executable memory and return address
    int64 (jitCompiler.WriteCode(code))

/// Extract parameters and body from a quotation
let private extractParams (expr: Expr) : string list * Expr =
    let rec go acc e =
        match e with
        | Patterns.Lambda(v, body) -> go (v.Name :: acc) body
        | _ -> (List.rev acc, e)
    go [] expr

// ============================================================================
// Public API
// ============================================================================

/// Initialize the builtin registry
/// Must be called before any builtin lookup
let initialize (jitCompiler: JitCompiler) =
    if initialized then ()
    else
        jit <- Some jitCompiler
        let backend = X64Backend() :> IBackend

        printfn "Compiling builtins..."

        let define name (quotation: Expr<_>) =
            let (parameters, body) = extractParams quotation.Raw
            let hlBody = QLang.compileTypedQuotation body
            let addr = compileBuiltin jitCompiler backend name parameters hlBody
            let builtin = { Name = name; Address = addr; ParamCount = parameters.Length }
            builtins <- Map.add name builtin builtins
            printfn "  compiled %s(%d params) @ 0x%X" name parameters.Length addr

        // =========================================================================
        // Promise builtins
        // =========================================================================

        define "__promise_create" <@ fun (unitVar0: int64) ->
            let baseAddr = allocPtr()
            ignore (allocPtrSet (baseAddr + PromiseSize))
            let p: Ptr<PromiseHeader> = ptr baseAddr
            (p .*-> fun h -> h.State) *<- StatePending
            (p .*-> fun h -> h.Value) *<- 0
            (p .*-> fun h -> h.Continuation) *<- 0L
            baseAddr ||| 1L
        @>

        define "__promise_get_state" <@ fun (promise: int64) ->
            let p: Ptr<PromiseHeader> = ptr (promise &&& ~~~1L)
            int64 ((p .*-> fun h -> h.State) |> deref)
        @>

        define "__promise_get_value" <@ fun (promise: int64) ->
            let p: Ptr<PromiseHeader> = ptr (promise &&& ~~~1L)
            let compressed = int64 ((p .*-> fun h -> h.Value) |> deref)
            let signbit = (compressed >>> 31) &&& 1L
            compressed ||| (signbit * 0xFFFFFFFF00000000L)
        @>

        define "__promise_set_continuation" <@ fun (promise: int64) (cont: int64) ->
            let p: Ptr<PromiseHeader> = ptr (promise &&& ~~~1L)
            (p .*-> fun h -> h.Continuation) *<- cont
            0L
        @>

        define "__promise_get_continuation" <@ fun (promise: int64) ->
            let p: Ptr<PromiseHeader> = ptr (promise &&& ~~~1L)
            (p .*-> fun h -> h.Continuation) |> deref
        @>

        printfn "Compiled %d builtins" builtins.Count
        initialized <- true

/// Get address of a builtin by name
let getAddress (name: string) : int64 =
    if not initialized then
        failwith "BuiltinRegistry not initialized - call initialize first"
    match Map.tryFind name builtins with
    | Some b -> b.Address
    | None -> failwithf "Unknown builtin: %s" name

/// Try to get a builtin by name
let tryGet (name: string) : CompiledBuiltin option =
    Map.tryFind name builtins

/// Check if a name is a builtin
let isBuiltin (name: string) : bool =
    Map.containsKey name builtins

/// Get all builtin names
let getAllNames () : string list =
    builtins |> Map.toList |> List.map fst
