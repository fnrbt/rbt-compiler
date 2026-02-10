/// JavaScript AST (Abstract Syntax Tree)
module Js.Lang.Ast

/// Binary operators
type BinOp =
    | Add | Sub | Mul | Div | Mod | Exp
    | Lt | Gt | Le | Ge
    | Eq | Ne | StrictEq | StrictNe
    | And | Or | NullCoalesce
    | BitAnd | BitOr | BitXor | Shl | Shr | UShr
    | In | InstanceOf

/// Compound assignment operators
type CompoundOp =
    | AddAssign | SubAssign | MulAssign | DivAssign | ModAssign | ExpAssign
    | BitAndAssign | BitOrAssign | BitXorAssign | ShlAssign | ShrAssign | UShrAssign
    | AndAssign | OrAssign | NullCoalesceAssign

/// Unary operators
type UnaryOp =
    | Neg | Not | TypeOf | BitNot | Void | Delete
    | PreInc | PreDec | PostInc | PostDec

/// Property key for object literals
type PropKey = PropName of string | PropExpr of Expr | PropSpread

/// Expression AST
and Expr =
    // Literals
    | ENumber of float
    | EString of string
    | EBool of bool
    | ENull
    | EUndefined
    | EThis
    // Variables
    | EVar of string
    // Binary operations
    | EBinary of BinOp * Expr * Expr
    // Unary operations
    | EUnary of UnaryOp * Expr
    // Property access
    | EProperty of Expr * string         // obj.prop
    | EIndex of Expr * Expr              // obj[expr]
    // Function call
    | ECall of Expr * Expr list          // fn(args)
    // New expression
    | ENew of Expr * Expr list           // new Ctor(args)
    // Object literal
    | EObject of (PropKey * Expr) list    // { a: 1, b: 2, [expr]: 3 }
    // Array literal
    | EArray of Expr list                // [1, 2, 3]
    // Assignment expression
    | EAssign of Expr * Expr             // lhs = rhs (returns value)
    // Compound assignment
    | ECompoundAssign of CompoundOp * Expr * Expr  // lhs op= rhs
    // Conditional
    | ETernary of Expr * Expr * Expr     // cond ? then : else
    // Function expression
    | EFunction of string option * string list * Stmt list  // function name(params) { body }
    // Async/await
    | EAwait of Expr                     // await expr
    | EAsyncFunction of string option * string list * Stmt list  // async function name(params) { body }
    // Generators
    | EYield of Expr                     // yield expr
    | EYieldStar of Expr                 // yield* expr
    | EGeneratorFunction of string option * string list * Stmt list  // function* name(params) { body }
    // Template literal
    | ETemplateLiteral of string list * Expr list  // `hello ${expr} world` -> (["hello "; " world"], [expr])
    // Spread expression (in array literals and call arguments)
    | ESpread of Expr  // ...expr
    // Comma operator (evaluate all, return last)
    | EComma of Expr list  // (a, b, c) -> evaluates all, returns c
    // Regex literal
    | ERegex of string * string  // /pattern/flags

/// Statement AST
and Stmt =
    // Variable declarations
    | SVar of string * Expr option       // var x = expr; (function-scoped, hoisted)
    | SLet of string * Expr option       // let x = expr; (block-scoped)
    | SConst of string * Expr            // const x = expr; (block-scoped, immutable)
    // Expression statement
    | SExpr of Expr                      // expr;
    // Block
    | SBlock of Stmt list                // { stmts }
    // If statement
    | SIf of Expr * Stmt * Stmt option   // if (cond) then [else]
    // While loop
    | SWhile of Expr * Stmt              // while (cond) body
    // Do-while loop
    | SDoWhile of Stmt * Expr            // do body while (cond)
    // For loop
    | SFor of Stmt option * Expr option * Expr option * Stmt  // for (init; cond; incr) body
    // For-in loop (iterate property names)
    | SForIn of ForVarDecl * Expr * Stmt  // for (var/let/const x in obj) body
    // For-of loop (iterate values)
    | SForOf of ForVarDecl * Expr * Stmt  // for (var/let/const x of iterable) body
    // Function declaration
    | SFunction of string * string list * Stmt list  // function name(params) { body }
    // Async function declaration
    | SAsyncFunction of string * string list * Stmt list  // async function name(params) { body }
    // Generator function declaration
    | SGeneratorFunction of string * string list * Stmt list  // function* name(params) { body }
    // Return
    | SReturn of Expr option             // return [expr];
    // Break/Continue (optional label for labeled loops)
    | SBreak of string option
    | SContinue of string option
    // Labeled statement
    | SLabel of string * Stmt
    // Empty statement
    | SEmpty
    // Exception handling
    | SThrow of Expr                     // throw expr;
    | STry of Stmt list * string * Stmt list * Stmt list option  // try { body } catch(e) { handler } finally { cleanup }
    // Switch statement
    | SSwitch of Expr * SwitchCase list  // switch (expr) { cases }
    // ES Modules
    | SImport of ImportClause * string           // import { ... } from "path"
    | SExport of ExportClause                    // export ...
    | SExportDefault of Expr                     // export default expr

/// Import clause variants
and ImportClause =
    | ImportNamed of (string * string) list      // import { foo, bar as baz } from "..."
    | ImportDefault of string                    // import foo from "..."
    | ImportNamespace of string                  // import * as foo from "..."
    | ImportSideEffect                           // import "..."

/// Export clause variants
and ExportClause =
    | ExportNames of (string * string) list              // export { foo, bar as baz }
    | ExportDecl of Stmt                                 // export function foo() {} / export const x = 5
    | ExportFrom of (string * string) list * string      // export { foo } from "..."
    | ExportAllFrom of string                            // export * from "..."

/// Switch case: Some expr for case, None for default
and SwitchCase = {
    Test: Expr option      // None = default
    Body: Stmt list        // Statements in this case (fall-through if no break)
}

/// Variable declaration kind in for-in/for-of
and ForVarDecl =
    | ForVar of string   // var x
    | ForLet of string   // let x
    | ForConst of string // const x

/// Source type (script vs module)
type SourceType = Script | Module

/// Program is a list of statements
type Program = Stmt list

/// Helper functions
module Expr =
    let isLValue = function
        | EVar _ -> true
        | EProperty _ -> true
        | EIndex _ -> true
        | _ -> false

/// Mutually recursive free variable analysis
let rec exprFreeVars (expr: Expr) : Set<string> =
    match expr with
    | ENumber _ | EString _ | EBool _ | ENull | EUndefined | EThis -> Set.empty
    | EVar name -> Set.singleton name
    | EBinary(_, a, b) -> Set.union (exprFreeVars a) (exprFreeVars b)
    | EUnary(_, e) -> exprFreeVars e
    | EProperty(obj, _) -> exprFreeVars obj
    | EIndex(obj, idx) -> Set.union (exprFreeVars obj) (exprFreeVars idx)
    | ECall(fn, args) ->
        args |> List.map exprFreeVars |> List.fold Set.union (exprFreeVars fn)
    | ENew(ctor, args) ->
        args |> List.map exprFreeVars |> List.fold Set.union (exprFreeVars ctor)
    | EObject props ->
        props |> List.map (fun (k, v) ->
            let kVars = match k with PropExpr e -> exprFreeVars e | PropName _ | PropSpread -> Set.empty
            Set.union kVars (exprFreeVars v)) |> List.fold Set.union Set.empty
    | EArray items ->
        items |> List.map exprFreeVars |> List.fold Set.union Set.empty
    | EAssign(lhs, rhs) -> Set.union (exprFreeVars lhs) (exprFreeVars rhs)
    | ECompoundAssign(_, lhs, rhs) -> Set.union (exprFreeVars lhs) (exprFreeVars rhs)
    | ETernary(cond, t, f) ->
        Set.union (exprFreeVars cond) (Set.union (exprFreeVars t) (exprFreeVars f))
    | EFunction(_, parameters, body) ->
        let bodyVars = body |> List.collect stmtFreeVars |> Set.ofList
        let cleanParams = parameters |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        Set.difference bodyVars (Set.ofList cleanParams)
    | EAwait expr -> exprFreeVars expr
    | EAsyncFunction(_, parameters, body) ->
        let bodyVars = body |> List.collect stmtFreeVars |> Set.ofList
        let cleanParams = parameters |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        Set.difference bodyVars (Set.ofList cleanParams)
    | EYield expr -> exprFreeVars expr
    | EYieldStar expr -> exprFreeVars expr
    | EGeneratorFunction(_, parameters, body) ->
        let bodyVars = body |> List.collect stmtFreeVars |> Set.ofList
        let cleanParams = parameters |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        Set.difference bodyVars (Set.ofList cleanParams)
    | ETemplateLiteral(_, exprs) ->
        exprs |> List.map exprFreeVars |> List.fold Set.union Set.empty
    | ESpread e -> exprFreeVars e
    | EComma exprs -> exprs |> List.map exprFreeVars |> List.fold Set.union Set.empty
    | ERegex _ -> Set.empty

and stmtFreeVars (stmt: Stmt) : string list =
    match stmt with
    | SVar(name, Some expr) -> Set.remove name (exprFreeVars expr) |> Set.toList
    | SVar(_, None) -> []
    | SLet(name, Some expr) -> Set.remove name (exprFreeVars expr) |> Set.toList
    | SLet(_, None) -> []
    | SConst(name, expr) -> Set.remove name (exprFreeVars expr) |> Set.toList
    | SExpr e -> exprFreeVars e |> Set.toList
    | SBlock stmts -> stmts |> List.collect stmtFreeVars
    | SIf(cond, thenBranch, elseBranch) ->
        let condVars = exprFreeVars cond
        let thenVars = stmtFreeVars thenBranch |> Set.ofList
        let elseVars = elseBranch |> Option.map (stmtFreeVars >> Set.ofList) |> Option.defaultValue Set.empty
        Set.unionMany [condVars; thenVars; elseVars] |> Set.toList
    | SWhile(cond, body) ->
        Set.union (exprFreeVars cond) (stmtFreeVars body |> Set.ofList) |> Set.toList
    | SDoWhile(body, cond) ->
        Set.union (exprFreeVars cond) (stmtFreeVars body |> Set.ofList) |> Set.toList
    | SFor(init, cond, incr, body) ->
        let initVars = init |> Option.map (stmtFreeVars >> Set.ofList) |> Option.defaultValue Set.empty
        let condVars = cond |> Option.map exprFreeVars |> Option.defaultValue Set.empty
        let incrVars = incr |> Option.map exprFreeVars |> Option.defaultValue Set.empty
        let bodyVars = stmtFreeVars body |> Set.ofList
        Set.unionMany [initVars; condVars; incrVars; bodyVars] |> Set.toList
    | SForIn(varDecl, obj, body) ->
        let varName = match varDecl with ForVar n | ForLet n | ForConst n -> n
        let objVars = exprFreeVars obj
        let bodyVars = stmtFreeVars body |> Set.ofList |> Set.remove varName
        Set.union objVars bodyVars |> Set.toList
    | SForOf(varDecl, iterable, body) ->
        let varName = match varDecl with ForVar n | ForLet n | ForConst n -> n
        let iterVars = exprFreeVars iterable
        let bodyVars = stmtFreeVars body |> Set.ofList |> Set.remove varName
        Set.union iterVars bodyVars |> Set.toList
    | SFunction(name, parameters, body) ->
        let bodyVars = body |> List.collect stmtFreeVars |> Set.ofList
        // Strip "..." prefix from rest params for free var analysis
        let cleanParams = parameters |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        Set.difference bodyVars (Set.ofList (name :: cleanParams)) |> Set.toList
    | SAsyncFunction(name, parameters, body) ->
        let bodyVars = body |> List.collect stmtFreeVars |> Set.ofList
        Set.difference bodyVars (Set.ofList (name :: parameters)) |> Set.toList
    | SGeneratorFunction(name, parameters, body) ->
        let bodyVars = body |> List.collect stmtFreeVars |> Set.ofList
        let cleanParams = parameters |> List.map (fun p -> if p.StartsWith("...") then p.Substring(3) else p)
        Set.difference bodyVars (Set.ofList (name :: cleanParams)) |> Set.toList
    | SReturn(Some e) -> exprFreeVars e |> Set.toList
    | SReturn None -> []
    | SBreak _ | SContinue _ | SEmpty -> []
    | SLabel(_, inner) -> stmtFreeVars inner
    | SThrow e -> exprFreeVars e |> Set.toList
    | STry(tryBody, exnVar, catchBody, finallyBody) ->
        let tryVars = tryBody |> List.collect stmtFreeVars |> Set.ofList
        let catchVars = catchBody |> List.collect stmtFreeVars |> Set.ofList
        // exnVar is bound in catch, so remove it
        let catchFree = Set.remove exnVar catchVars
        let finallyVars = finallyBody |> Option.map (List.collect stmtFreeVars >> Set.ofList) |> Option.defaultValue Set.empty
        Set.unionMany [tryVars; catchFree; finallyVars] |> Set.toList
    | SSwitch(expr, cases) ->
        let exprVars = exprFreeVars expr
        let caseVars =
            cases
            |> List.collect (fun c ->
                let testVars = c.Test |> Option.map exprFreeVars |> Option.defaultValue Set.empty
                let bodyVars = c.Body |> List.collect stmtFreeVars |> Set.ofList
                Set.union testVars bodyVars |> Set.toList)
            |> Set.ofList
        Set.union exprVars caseVars |> Set.toList
    | SImport _ -> []  // imports introduce bindings, no free vars
    | SExport(ExportNames _) -> []
    | SExport(ExportDecl s) -> stmtFreeVars s
    | SExport(ExportFrom _) -> []
    | SExport(ExportAllFrom _) -> []
    | SExportDefault e -> exprFreeVars e |> Set.toList

/// Classify a program as Script or Module based on presence of import/export
let classifySource (program: Program) : SourceType =
    let hasModule =
        program |> List.exists (fun s ->
            match s with
            | SImport _ | SExport _ | SExportDefault _ -> true
            | _ -> false)
    if hasModule then Module else Script
