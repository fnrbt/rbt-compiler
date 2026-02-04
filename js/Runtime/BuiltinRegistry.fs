/// BuiltinRegistry: Pre-compiled runtime functions with MethodInfo-based registration
/// Builtins are implemented in QuoteLang, compiled once, and called by MethodInfo
module Js.Runtime.BuiltinRegistry

open System
open System.Reflection
open System.Collections.Generic
open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.Patterns
open Js.Asm.Jit
open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.QuoteLang.TypedPtr
open Js.QuoteLang.QuoteLang  // For allocPtr, allocPtrSet, load32i, load8i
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
    MethodInfo: MethodInfo option
}

/// Global registry state - now indexed by MethodInfo
/// Using Dictionary instead of Map because MethodInfo doesn't support comparison
let private builtinsByMethod = Dictionary<MethodInfo, CompiledBuiltin>()
let mutable private builtinsByName: Map<string, CompiledBuiltin> = Map.empty
let mutable private jit: JitCompiler option = None
let mutable private backend: IBackend option = None
let mutable private initialized = false

// ============================================================================
// MethodInfo Extraction
// ============================================================================

/// Extract MethodInfo from a quotation containing a method call
let getMethodInfo (expr: Expr) : MethodInfo =
    let rec extract e =
        match e with
        | Call(_, mi, _) -> mi
        | Lambda(_, body) -> extract body
        | Let(_, _, body) -> extract body
        | _ -> failwithf "Expected method call in quotation, got: %A" e
    extract expr

/// Extract MethodInfo from a typed quotation
let getMethodInfoTyped<'T> (expr: Expr<'T>) : MethodInfo =
    getMethodInfo expr.Raw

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
    // Use current builtins registry so one builtin can call another
    let registry = Js.IR.Types.BuiltinRegistry.fromMap (builtinsByName |> Map.map (fun _ b -> b.Address))
    let code = Js.IR.LowCodeGen.compileFunctionToBytes backend registry lowFun

    // Write to executable memory and return address
    int64 (jitCompiler.WriteCode(code))

/// Extract parameters and body from a quotation
let private extractParams (expr: Expr) : string list * Expr =
    let rec go acc e =
        match e with
        | Lambda(v, body) -> go (v.Name :: acc) body
        | _ -> (List.rev acc, e)
    go [] expr

// ============================================================================
// Public API - MethodInfo-based Registration
// ============================================================================

/// Register a builtin by its marker function quotation and implementation quotation
/// The marker is the function signature, the impl is the actual code
let registerBuiltin (marker: Expr) (impl: Expr) =
    match jit, backend with
    | Some jitCompiler, Some be ->
        let mi = getMethodInfo marker
        let name = mi.Name
        let (parameters, body) = extractParams impl
        let hlBody = QLang.compileTypedQuotation body
        let addr = compileBuiltin jitCompiler be name parameters hlBody
        let builtin = { Name = name; Address = addr; ParamCount = parameters.Length; MethodInfo = Some mi }
        builtinsByMethod.[mi] <- builtin
        builtinsByName <- Map.add name builtin builtinsByName
        // Register with QuoteLang compiler for builtin call recognition
        QLang.registerBuiltinMethod mi
        printfn "  compiled %s(%d params) @ 0x%X" name parameters.Length addr
    | _ ->
        failwith "BuiltinRegistry not initialized - call initialize first"

/// Register a builtin with typed marker
let registerBuiltinTyped<'T> (marker: Expr<'T>) (impl: Expr) =
    registerBuiltin marker.Raw impl

/// Check if a MethodInfo is a registered builtin
let isBuiltinMethod (mi: MethodInfo) : bool =
    builtinsByMethod.ContainsKey(mi)

/// Get builtin by MethodInfo
let tryGetByMethod (mi: MethodInfo) : CompiledBuiltin option =
    match builtinsByMethod.TryGetValue(mi) with
    | true, b -> Some b
    | false, _ -> None

/// Get address of a builtin by MethodInfo
let getAddressByMethod (mi: MethodInfo) : int64 =
    match builtinsByMethod.TryGetValue(mi) with
    | true, b -> b.Address
    | false, _ -> failwithf "Unknown builtin method: %s.%s" mi.DeclaringType.Name mi.Name

// ============================================================================
// Legacy API - Name-based (for backward compatibility)
// ============================================================================

/// Define a builtin by name (legacy API)
let private define (name: string) (quotation: Expr<_>) =
    match jit, backend with
    | Some jitCompiler, Some be ->
        let (parameters, body) = extractParams quotation.Raw
        let hlBody = QLang.compileTypedQuotation body
        let addr = compileBuiltin jitCompiler be name parameters hlBody
        let builtin = { Name = name; Address = addr; ParamCount = parameters.Length; MethodInfo = None }
        builtinsByName <- Map.add name builtin builtinsByName
        printfn "  compiled %s(%d params) @ 0x%X" name parameters.Length addr
    | _ ->
        failwith "BuiltinRegistry not initialized"

/// Initialize the builtin registry
/// Must be called before any builtin lookup
let initialize (jitCompiler: JitCompiler) =
    if initialized then ()
    else
        jit <- Some jitCompiler
        backend <- Some (X64Backend() :> IBackend)

        printfn "Compiling builtins..."

        // =========================================================================
        // Promise builtins
        // =========================================================================

        define "__promise_create" <@ fun (unitVar0: int64) ->
            let baseAddr = allocPtr()
            allocPtrSet (baseAddr + PromiseSize) |> ignore
            let p: Ptr<PromiseHeader> = ptr baseAddr
            (p .*-> fun h -> h.State) *<- StatePending
            (p .*-> fun h -> h.Value) *<- 0
            (p .*-> fun h -> h.Continuation) *<- 0L
            baseAddr  // 3-bit tagging: heap pointers have tag 000 (no bits set)
        @>

        define "__promise_get_state" <@ fun (promise: int64) ->
            let p: Ptr<PromiseHeader> = ptr promise  // 3-bit tagging: heap pointer is raw address
            int64 ((p .*-> fun h -> h.State) |> deref)
        @>

        define "__promise_get_value" <@ fun (promise: int64) ->
            let p: Ptr<PromiseHeader> = ptr promise  // 3-bit tagging: heap pointer is raw address
            let compressed = int64 ((p .*-> fun h -> h.Value) |> deref)
            let signbit = (compressed >>> 31) &&& 1L
            compressed ||| (signbit * 0xFFFFFFFF00000000L)
        @>

        define "__promise_set_continuation" <@ fun (promise: int64) (cont: int64) ->
            let p: Ptr<PromiseHeader> = ptr promise  // 3-bit tagging: heap pointer is raw address
            (p .*-> fun h -> h.Continuation) *<- cont
            0L
        @>

        define "__promise_get_continuation" <@ fun (promise: int64) ->
            let p: Ptr<PromiseHeader> = ptr promise  // 3-bit tagging: heap pointer is raw address
            (p .*-> fun h -> h.Continuation) |> deref
        @>

        // =========================================================================
        // Strict equality builtin (reference equality only for now)
        // =========================================================================

        // Strict equality (===):
        // Currently just reference equality - string content comparison
        // is handled by the __str_eq intrinsic which uses typed pointers
        // TODO: Call __str_eq for heap string comparison once builtin-to-intrinsic
        // calls are supported
        define "__strict_eq" <@ fun (a: int64) (b: int64) ->
            if a = b then 1L else 0L
        @>

        printfn "Compiled %d builtins" builtinsByName.Count
        initialized <- true

/// Get address of a builtin by name (legacy API)
let getAddress (name: string) : int64 =
    if not initialized then
        failwith "BuiltinRegistry not initialized - call initialize first"
    match Map.tryFind name builtinsByName with
    | Some b -> b.Address
    | None -> failwithf "Unknown builtin: %s" name

/// Try to get a builtin by name (legacy API)
let tryGet (name: string) : CompiledBuiltin option =
    Map.tryFind name builtinsByName

/// Check if a name is a builtin (legacy API)
let isBuiltin (name: string) : bool =
    Map.containsKey name builtinsByName

/// Get all builtin names
let getAllNames () : string list =
    builtinsByName |> Map.toList |> List.map fst

/// Get JIT compiler (for spec builtins registration)
let getJit () : JitCompiler option = jit

/// Get backend (for spec builtins registration)
let getBackend () : IBackend option = backend
