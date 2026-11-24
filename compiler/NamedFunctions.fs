/// Named function compilation for System F#
/// Compiles F# quotation lambdas to callable native functions
/// Includes lambda lifting for local function definitions
module Js.IR.NamedFunctions

open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.Patterns
open Microsoft.FSharp.Quotations.DerivedPatterns
open Js.QuoteLang.QuoteLang  // Markers
open Js.QuoteLang.Compile    // Compiler

/// Alias for HighLang to avoid conflicts with Quotations.Expr
module HL = Js.IR.HighLang

let private typeEnvForParams (parameters: Var list) : TypeEnv =
    let pairs =
        parameters
        |> List.map (fun p ->
            let id = parameterIdent p
            p, id)
    {
        Types = parameters |> List.map (fun p -> p.Name, TInt64) |> Map.ofList
        VarIds = pairs |> Map.ofList
        NameIds = pairs |> List.map (fun (p, id) -> p.Name, id) |> Map.ofList
        Functions = Set.empty
    }

// ============================================================================
// Free variable analysis
// ============================================================================

/// Find all free variables in an expression
let freeVars (expr: Expr) : Set<Var> =
    let pending = System.Collections.Generic.Stack<Expr * Set<Var>>()
    let mutable free = Set.empty
    pending.Push((expr, Set.empty))
    while pending.Count <> 0 do
        let e, bound = pending.Pop()
        let push child = pending.Push((child, bound))
        match e with
        | Var v -> if not (bound.Contains v) then free <- free.Add v
        | Lambda(v, body) -> pending.Push((body, bound.Add v))
        | Let(v, value, body) ->
            pending.Push((body, bound.Add v))
            push value
        | Call(target, _, args) | PropertyGet(target, _, args) ->
            for arg in List.rev args do push arg
            Option.iter push target
        | PropertySet(target, _, args, value) ->
            push value
            for arg in List.rev args do push arg
            Option.iter push target
        | IfThenElse(c, t, f) -> push f; push t; push c
        | Application(a, b) | Sequential(a, b) | WhileLoop(a, b) -> push b; push a
        | _ -> ()  // Unknown patterns contribute no free variables.
    free

// ============================================================================
// Lambda extraction
// ============================================================================

/// Extract parameters from nested lambdas
let extractLambdaParams (expr: Expr) : Var list * Expr =
    let rec collect acc = function
        | Lambda(param, body) -> collect (param :: acc) body
        | body -> List.rev acc, body
    collect [] expr

/// A lifted function definition (before conversion to Expr)
type LiftedFunc = {
    Name: string
    Params: Var list        // Original params
    FreeVars: Var list      // Captured variables (become extra params)
    Body: Expr
}

/// Result of lambda lifting
type LiftedProgram = {
    Functions: LiftedFunc list
    Main: Expr
}

// ============================================================================
// Compilation to Program
// ============================================================================

/// Compile a function body (quotation with lambda) to imperative statement
/// Parameters are added to the environment as TInt64 (all values are 64-bit)
let compileFunctionBody (expr: Expr) : string list * HL.Expr =
    let (parameters, body) = extractLambdaParams expr

    // Create environment with parameters
    let paramEnv = typeEnvForParams parameters

    // Compile body with parameters in scope
    let (stmt, _, _) = compileExpr paramEnv body
    (parameters |> List.map (fun p -> p.Name), stmt)
