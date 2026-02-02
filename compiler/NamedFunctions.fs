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

/// Lambda lift an expression, extracting local function definitions
/// Returns lifted functions and transformed main expression
let lambdaLift (expr: Expr) : LiftedProgram =
    let mutable lifted : LiftedFunc list = []
    let mutable counter = 0

    let freshName base' =
        counter <- counter + 1
        sprintf "%s_%d" base' counter

    /// Transform expression, lifting let-bound lambdas
    let rec transform (expr: Expr) : Expr =
        match expr with
        | Let(f, (Lambda(_, _) as lambda), body) ->
            // This is a local function definition
            let (funcParams, funcBody) = extractLambdaParams lambda

            // Find free variables in the function body (excluding its own params)
            let paramSet = funcParams |> List.map (fun v -> v) |> Set.ofList
            let bodyFreeVars = freeVars funcBody
            let captured = Set.difference bodyFreeVars paramSet |> Set.toList

            // Create lifted function
            let liftedFunc = {
                Name = f.Name
                Params = funcParams
                FreeVars = captured
                Body = funcBody
            }
            lifted <- liftedFunc :: lifted

            // Transform the body (don't need to rewrite calls - Expr handles it)
            transform body

        | Let(v, value, body) ->
            Expr.Let(v, transform value, transform body)

        | Lambda(param, body) ->
            Expr.Lambda(param, transform body)

        | IfThenElse(cond, t, e) ->
            Expr.IfThenElse(transform cond, transform t, transform e)

        | Sequential(a, b) ->
            Expr.Sequential(transform a, transform b)

        | WhileLoop(cond, body) ->
            Expr.WhileLoop(transform cond, transform body)

        | _ -> expr  // Other expressions unchanged

    let mainExpr = transform expr
    { Functions = List.rev lifted; Main = mainExpr }

// ============================================================================
// Compilation to Program
// ============================================================================

/// Compile a function body (quotation with lambda) to imperative statement
/// Parameters are added to the environment as TInt64 (all values are 64-bit)
let compileFunctionBody (expr: Expr) : string list * HL.Expr =
    let (parameters, body) = extractLambdaParams expr

    // Create environment with parameters
    let paramEnv =
        parameters
        |> List.map (fun p -> (p.Name, TInt64))
        |> Map.ofList

    // Compile body with parameters in scope
    let (stmt, _) = quotationToStmtTyped paramEnv body
    (parameters |> List.map (fun p -> p.Name), stmt)

/// Compile a quotation to a Module (with lifted local functions)
let compileToProgram (expr: Expr) : HL.Module =
    // First, lambda lift to extract local functions
    let lifted = lambdaLift expr

    // Build context with local function info
    let localFuncNames = lifted.Functions |> List.map (fun lf -> lf.Name) |> Set.ofList
    let funcFreeVars =
        lifted.Functions
        |> List.map (fun lf -> (lf.Name, lf.FreeVars |> List.map (fun v -> v.Name)))
        |> Map.ofList

    // Compile each lifted function
    let funDefs = lifted.Functions |> List.map (fun lf ->
        // All params = original params + captured free vars
        let allParams = lf.Params @ lf.FreeVars
        let paramEnv =
            allParams
            |> List.map (fun p -> (p.Name, TInt64))
            |> Map.ofList

        // Use context-aware compilation for function bodies (they may call other local funcs)
        let ctx = { TypeEnv = paramEnv; LocalFuncs = localFuncNames; FuncFreeVars = funcFreeVars }
        let (stmt, _) = quotationToStmtWithCtx ctx lf.Body
        {
            Name = lf.Name
            Params = allParams |> List.map (fun p -> p.Name)
            ResultCount = 1
            Body = stmt
        } : HL.FunDef
    )

    // Compile main expression with local function context
    let mainCtx = { TypeEnv = Map.empty; LocalFuncs = localFuncNames; FuncFreeVars = funcFreeVars }
    let (mainStmt, _) = quotationToStmtWithCtx mainCtx lifted.Main

    { Functions = funDefs; Main = mainStmt }

/// Compile a top-level lambda to a Module (for external named functions)
let compileNamedFunction (name: string) (expr: Expr) : HL.Module =
    let (parameters, body) = extractLambdaParams expr

    // Lambda lift the body to extract any nested local functions
    let lifted = lambdaLift body

    // Build context with local function info
    let localFuncNames = lifted.Functions |> List.map (fun lf -> lf.Name) |> Set.ofList
    let funcFreeVars =
        lifted.Functions
        |> List.map (fun lf -> (lf.Name, lf.FreeVars |> List.map (fun v -> v.Name)))
        |> Map.ofList

    // Compile lifted functions
    let localFunDefs = lifted.Functions |> List.map (fun lf ->
        let allParams = lf.Params @ lf.FreeVars
        let paramEnv =
            allParams
            |> List.map (fun p -> (p.Name, TInt64))
            |> Map.ofList
        let ctx = { TypeEnv = paramEnv; LocalFuncs = localFuncNames; FuncFreeVars = funcFreeVars }
        let (stmt, _) = quotationToStmtWithCtx ctx lf.Body
        { Name = lf.Name; Params = allParams |> List.map (fun p -> p.Name); ResultCount = 1; Body = stmt } : HL.FunDef
    )

    // Compile main function body
    let paramEnv =
        parameters
        |> List.map (fun p -> (p.Name, TInt64))
        |> Map.ofList
    let mainCtx = { TypeEnv = paramEnv; LocalFuncs = localFuncNames; FuncFreeVars = funcFreeVars }
    let (mainBody, _) = quotationToStmtWithCtx mainCtx lifted.Main

    // The named function itself
    let mainFunDef : HL.FunDef = {
        Name = name
        Params = parameters |> List.map (fun p -> p.Name)
        ResultCount = 1
        Body = mainBody
    }

    { Functions = mainFunDef :: localFunDefs; Main = HL.Return [HL.Lit(HL.LInt 0L)] }
