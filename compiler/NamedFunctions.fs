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
let rec freeVars (expr: Expr) : Set<Var> =
    match expr with
    | Var v -> Set.singleton v
    | Lambda(param, body) -> Set.remove param (freeVars body)
    | Let(v, value, body) ->
        Set.union (freeVars value) (Set.remove v (freeVars body))
    | Call(objOpt, _, args) ->
        let objVars = objOpt |> Option.map freeVars |> Option.defaultValue Set.empty
        let argVars = args |> List.map freeVars |> Set.unionMany
        Set.union objVars argVars
    | Application(f, arg) ->
        Set.union (freeVars f) (freeVars arg)
    | IfThenElse(cond, t, e) ->
        Set.unionMany [freeVars cond; freeVars t; freeVars e]
    | Sequential(a, b) ->
        Set.union (freeVars a) (freeVars b)
    | WhileLoop(cond, body) ->
        Set.union (freeVars cond) (freeVars body)
    | PropertyGet(objOpt, _, args) ->
        let objVars = objOpt |> Option.map freeVars |> Option.defaultValue Set.empty
        let argVars = args |> List.map freeVars |> Set.unionMany
        Set.union objVars argVars
    | PropertySet(objOpt, _, args, value) ->
        let objVars = objOpt |> Option.map freeVars |> Option.defaultValue Set.empty
        let argVars = args |> List.map freeVars |> Set.unionMany
        Set.unionMany [objVars; argVars; freeVars value]
    | Value _ -> Set.empty
    | _ -> Set.empty  // Conservative: unknown patterns have no free vars

// ============================================================================
// Lambda extraction
// ============================================================================

/// Extract parameters from nested lambdas
let rec extractLambdaParams (expr: Expr) : Var list * Expr =
    match expr with
    | Lambda(param, body) ->
        let (moreParams, innerBody) = extractLambdaParams body
        (param :: moreParams, innerBody)
    | body -> ([], body)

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
